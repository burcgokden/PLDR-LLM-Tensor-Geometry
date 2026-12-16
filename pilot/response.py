"""PLDR-LLM prefix reader and decoder for the last-layer intervention study.
The parameterization follows the five public v51-SOC-110M checkpoints.
Use only local, pinned safetensors files. This is a binary64 reimplementation.
Its smooth derivatives do not model rounding or deployment kernels."""
import argparse
import csv
import math
import re
import time
from pathlib import Path

import numpy as np
import pyarrow.parquet as pq
import torch
import torch.nn.functional as F
from safetensors.torch import load_file
from tokenizers import Tokenizer

LENGTHS = (64, 128, 256, 512, 1024)
SPLITS = ("validation", "test")


def contexts(split):
    rows = pq.read_table(split+".parquet", columns=["text"])["text"].to_pylist()
    articles = []
    for row in rows:
        if re.fullmatch(r"= [^=]+ =", row.strip()):
            articles.append("")
        if articles:
            articles[-1] += row
    tokenizer = Tokenizer.from_file("1/tokenizer.json")
    windows, keys = [], []
    for docid, text in enumerate(articles):
        ids = tokenizer.encode(text, add_special_tokens=False).ids
        if len(ids) < 1032:
            continue
        rng = np.random.default_rng(82000 + docid + 1000*SPLITS.index(split))
        for j in sorted(rng.choice(len(ids)-1024, size=8, replace=False)):
            keys.append((docid, int(j+1024)))
            windows.append(ids[j:j+1025])
    return np.array(windows, dtype=np.int64), keys


class Decoder:
    def __init__(self, i, device):
        self.w = {k:v.double() for k,v in load_file(f"{i}/model.safetensors", device=device).items()}
        assert len(self.w)==690
        self.dev = device
        pos = torch.arange(1024).double()
        freq = 1./(10000.**(torch.arange(0,64,2).double()/64))
        angle = torch.outer(pos, freq)
        self.co = angle.cos().to(device)[None,:,None,:]
        self.si = angle.sin().to(device)[None,:,None,:]

    def affine(self, x, p):
        return F.linear(x, self.w[p+'.weight'], self.w[p+'.bias'])

    def ln(self, x, p):
        return F.layer_norm(x, (x.shape[-1],), self.w[p+'.weight'], self.w[p+'.bias'], 1.e-6)

    def gate(self, x, p):
        a = F.silu(self.affine(x, p+'.gluw1'))
        return self.affine(a*self.affine(x,p+'.gluw2'), p+'.gluw3')

    def rotate(self, x):
        n = x.shape[1]
        a,b = x[...,0::2], x[...,1::2]
        c,s = self.co[:,:n], self.si[:,:n]
        return torch.stack((a*c-b*s,b*c+a*s),-1).flatten(-2)

    def metric(self, q, p):
        return self.gram(q.transpose(-1,-2)@q,p)

    def gram(self,D,p,rows=False):
        A = self.ln(D, p+'layernorm1')
        for i in range(8):
            t = p+f'reslayerAs.{i}.'
            Y = self.gate(A,t+'denseAs.0')
            A = self.ln(A+self.gate(Y,t+'denseAs.1'),t+'layernormA')
        if rows:return A
        w = lambda suffix: self.w[p+'plgatt_layer.'+suffix+'lst']
        y = w('W')@A+w('b')
        M = (F.silu(y)*y+1.e-9).pow(w('pw'))
        return w('a')@M+w('ba')


    def last_inputs(self,ids):
        B,n=ids.shape
        x=self.ln(self.w['decoder.embedding.weight'][ids]*math.sqrt(896),'decoder.layernorm1')
        mask=torch.ones((n,n),dtype=torch.bool,device=ids.device).triu(1)
        for i in range(5):
            p=f'decoder.dec_layers.{i}.'
            a=p+'mha1.'
            q,k,v=(self.affine(x,a+'w'+s).reshape(B,n,14,64) for s in 'qkv')
            q,k=(self.rotate(y).transpose(1,2) for y in (q,k))
            v=v.transpose(1,2)
            G=self.metric(q,a)
            E=(((q@G)@k.transpose(-1,-2))/8).masked_fill(mask,-torch.inf).softmax(-1)
            h=(E@v).transpose(1,2).contiguous().reshape(B,n,896)
            if i==4: return x[:,-1],q,k,v,E[:,:,-1],h[:,-1]
            u=self.ln(x+self.affine(h,a+'dense'),p+'layernorm1')
            x=self.ln(u+self.gate(u,p+'ffn'),p+'layernorm2')

    def post(self,h,x):
        p='decoder.dec_layers.4.'
        u=self.ln(x+self.affine(h,p+'mha1.dense'),p+'layernorm1')
        return self.ln(u+self.gate(u,p+'ffn'),p+'layernorm2')

    def basis(self):
        W=self.w['final_layer.weight']
        W=W-W.mean(0,keepdim=True)
        # L^T L = W^T W / vocabulary size for centered-logit RMS.
        self.L=torch.linalg.cholesky(W.T@W/len(W)).T
        i,j=torch.triu_indices(64,64,device=self.dev)
        self.i,self.j=i,j
        self.sc=torch.where(i==j,1.,math.sqrt(2.))
        z=self.sc/64
        z=z.clone();z[0]-=1
        self.house=z/torch.linalg.vector_norm(z)

    def compress(self,J):
        # Isometric coordinates of the symmetric part, then Householder removal of 11^T/64.
        i,j=self.i,self.j
        y=.5*(J[...,i,j]+J[...,j,i])*self.sc
        z=self.house
        return (y-2*(y@z)[...,None]*z)

    def differential(self,state,check):
        x,q,k,v,e,h=state
        D=q.transpose(-1,-2)@q
        pref='decoder.dec_layers.4.mha1.'
        A=self.gram(D,pref,True)
        relative=torch.linalg.vector_norm(A-A.mean(-2,keepdim=True),dim=(-1,-2))/torch.linalg.vector_norm(A,dim=(-1,-2))
        # Derivatives of disjoint examples and heads. Summing over these axes
        # retrieves the per-example, per-head blocks in one reverse-mode pass.
        q0=q[:,:,-1:]
        def rows(T):
            return (q0@self.gram(T,pref)).sum((0,1,2))
        J=torch.func.jacrev(rows,chunk_size=16)(D).permute(1,2,0,3,4)
        sym=self.compress(J)
        relative_null=torch.linalg.vector_norm(sym[...,0],dim=-1)/torch.linalg.vector_norm(sym,dim=(-1,-2))
        vf=v-(e[...,None]*v).sum(2,keepdim=True)
        C=(vf.transpose(-1,-2)*e[:,:,None])@k/8
        H=C@sym[...,1:]
        post=torch.func.jacrev(lambda H:self.post(H,x).sum(0),chunk_size=128)(h).transpose(0,1)
        out=(self.L@post).reshape(len(D),896,14,64).transpose(1,2)
        # QR preserves column inner products and the stacked right Gram.
        Jout=torch.linalg.qr(out,mode='r').R@H
        err=0.
        if check:
            # Independent mixed second derivative directly in the remote query rows.
            # An orthonormal basis of the nullspace of q_remote^T supplies U.
            U=torch.linalg.qr(q[0,0,:-1],mode='complete').Q[:,-2:]
            assert torch.linalg.vector_norm(q[0,0,:-1].T@U)<1.e-9
            axis=torch.arange(128,device=self.dev,dtype=D.dtype).reshape(2,64)
            P,R=torch.sin(axis+.15),torch.cos(1.73*axis)
            Z=self.compress(.5*(P.T@R+R.T@P))[1:]
            def probe(t):
                qq=torch.cat((q[0,0,:-1]+U@(t[0]*P+t[1]*R),q[0,0,-1:]))
                inp=torch.cat((qq[None,None],q[:1,1:]),dim=1)
                G=self.metric(inp,pref)[0,0]
                prob=((qq[-1]@G)@k[0,0].T/8).softmax(-1)
                y=torch.cat((prob@v[0,0],h[0,64:]))
                return self.post(y,x[0])
            value=torch.func.jacfwd(torch.func.jacfwd(probe))(torch.zeros(2,device=self.dev))
            true=.5*value[:,0,1]
            pred=post[0,:,:64]@(H[0,0]@Z)
            err=float(torch.linalg.vector_norm(true-pred)/torch.linalg.vector_norm(pred))
            a=torch.linalg.vector_norm(self.L@true)
            b=torch.linalg.vector_norm(Jout[0,0]@Z)
            print('relative mixed error',err,'RMS',float(a),'predicted',float(b),flush=True)
            assert err<2e-5 and abs(float(a/b)-1)<2e-5
        return Jout,relative,relative_null,err


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--models',nargs='+',type=int,default=[1,2,3,4,5])
    parser.add_argument('--device',default='cuda:0')
    parser.add_argument('--quick',action='store_true')
    args=parser.parse_args()
    torch.set_num_threads(1)
    torch.set_default_dtype(torch.float64)
    data={}
    for split in SPLITS:
        tokens,keys=contexts(split)
        ix=np.arange(len(tokens)).reshape(-1,8).T.ravel()[:64]
        data[split]=tokens[ix,-129:-1]
        assert len(set(keys[i][0] for i in ix))==(59 if split=='validation' else 58)
    for model in args.models:
        start=time.time()
        net=Decoder(model,args.device)
        net.basis()
        for split in SPLITS:
            batch=[]
            for k in range(0,2 if args.quick else 64,2):
                ids=torch.as_tensor(data[split][k:k+2],device=args.device)
                with torch.no_grad():
                    state=net.last_inputs(ids)
                out=net.differential(state,k==0)
                batch.append(tuple(y.detach() if torch.is_tensor(y) else y for y in out))
                del state,out
                if k%16==0:
                    print(model,split,k+2,time.time()-start,flush=True)
            X,A,N,E=zip(*batch)
            M=torch.cat(X,dim=0).transpose(0,1).reshape(14,-1,2079)
            if args.quick:
                print('check',M.shape,M.norm().item(),torch.cat(N).max().item())
                continue
            from scipy.linalg import svdvals
            S=np.stack([svdvals(Y.cpu().numpy(),check_finite=True) for Y in M])
            np.savez_compressed(f'{split}{model}.npz',s=S,relative=torch.cat(A).cpu().numpy(),
                     null=torch.cat(N).cpu().numpy(),mixed=E[0])
            print(model,split,'done',S[:,0].min(),S[:,0].max(),S[:,-1].max(),time.time()-start,flush=True)
            del M,X
        del net
if __name__=='__main__':main()
