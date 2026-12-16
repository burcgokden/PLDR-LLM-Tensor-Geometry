"""Check validation-derived directions on test data via Gram JVPs.
Does not use the compressed Jacobian or its QR factors in evaluating a direction.
"""
import argparse
import numpy as np
import torch
from directions import directions
from response import Decoder,contexts

def run(m,device):
    net=Decoder(m,device)
    # Work in centered logits using the actual output map.
    W=net.w['final_layer.weight']
    W=W-W.mean(0,keepdim=True)
    V,ids=directions(m)
    T=torch.as_tensor(V,device=device)
    data,_=contexts('test')
    idx=np.arange(len(data)).reshape(-1,8).T.ravel()[:64]
    acc=0.
    for b in range(0,64,2):
        x,q,k,v,e,h=net.last_inputs(torch.as_tensor(data[idx[b:b+2],-129:-1],device=device))
        D=q.transpose(-1,-2)@q
        def output(M):
            G=net.gram(M,'decoder.dec_layers.4.mha1.')
            attn=((q[:,:,-1:]@G@k.transpose(-1,-2))/8).softmax(-1)
            alt=attn@v
            mask=torch.eye(14,device=device)[None,:,:,None].bool()
            per_head=torch.where(mask,alt.transpose(1,2),h[:,None].reshape(2,1,14,64))
            return net.post(per_head.flatten(-2),x[:,None])
        Y=torch.stack([torch.func.jvp(output,(D,),(U[None].expand_as(D),))[1] for U in T])
        acc=acc+((Y@W.T)**2).mean(-1).sum(1)
    stats=np.load('transfer%d.npz'%m)
    a=acc.cpu().numpy()
    np.testing.assert_allclose(a[0],stats['c'],rtol=2e-7,atol=0.)
    np.savez_compressed('ranktwo%d.npz'%m,energies=a,indices=ids)
    print(m,'median test response energy fractions',np.median(a/stats['d'],axis=1),
          'maximum relative disagreement',np.max(abs(a[0]/stats['c']-1)),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--device',default='cuda:0')
    parser.add_argument('--models',nargs='+',type=int,default=list(range(1,6)))
    opt=parser.parse_args()
    torch.set_default_dtype(torch.float64)
    torch.set_num_threads(1)
    with torch.no_grad():
        for m in opt.models: run(m,opt.device)
