"""Final-layer arithmetic check for the test-panel cache intervention.
Keeps exactly the same binary64 final-layer inputs and projections. Recomputes
the Gram, operator, attention and every subsequent stage in extended precision.
"""
from concurrent.futures import ThreadPoolExecutor
import argparse
import numpy as np
import torch
from response import contexts,Decoder,SPLITS

T=np.longdouble
assert np.finfo(T).eps < 2e-19, "Requires extended-precision long double"
p='decoder.dec_layers.4.'
a=p+'mha1.'

def softmax(z):
    y=np.exp(z-z.max(-1,keepdims=True))
    return y/y.sum(-1,keepdims=True)

def run(model,workers,device):
    torch.set_num_threads(1)
    torch.set_default_dtype(torch.float64)
    net=Decoder(model,device)
    w={k:v.cpu().numpy().astype(T) for k,v in net.w.items()
       if k.startswith(p) or k.startswith('final_layer.')}
    panels=[]
    with torch.no_grad():
        for split in SPLITS:
            X,_=contexts(split)
            ind=np.arange(len(X)).reshape(-1,8).T.ravel()[:64]
            calls=[]
            for i in range(0,64,2):
                inp=torch.as_tensor(X[ind[i:i+2],-129:-1],device=device)
                rows=net.last_inputs(inp)[:4]
                for k in range(2):
                    calls.append(tuple(r[k].cpu().numpy().copy() for r in rows))
            panels.append(calls)
    del net
    def linear(x,name): return x@w[name+'.weight'].T+w[name+'.bias']
    def norm(x,name):
        y=x-x.mean(-1,keepdims=True)
        return (y/np.sqrt(np.mean(y*y,axis=-1,keepdims=True)+T('1e-6')))*w[name+'.weight']+w[name+'.bias']
    def gate(x,name):
        r=linear(x,name+'.gluw1')
        return linear(r/(1+np.exp(-r))*linear(x,name+'.gluw2'),name+'.gluw3')
    def metric(state):
        Q=state[1].astype(T)
        A=norm(Q.transpose(0,2,1)@Q,a+'layernorm1')
        for i in range(8):
            pref=a+f'reslayerAs.{i}.'
            A=norm(A+gate(gate(A,pref+'denseAs.0'),pref+'denseAs.1'),pref+'layernormA')
        def parameter(k):return w[a+'plgatt_layer.'+k+'lst']
        R=parameter('W')@A+parameter('b')
        B=R*R/(1+np.exp(-R))+T('1e-9')
        return parameter('a')@np.exp(parameter('pw')*np.log(B))+parameter('ba')
    with ThreadPoolExecutor(max_workers=workers) as pool:
        cache=np.mean(list(pool.map(metric,panels[0])),axis=0)
        print(model, 'calibration done',flush=True)
        def compare(state):
            G=metric(state)
            x,Q,K,V=[r.astype(T) for r in state]
            def final(g):
                z=(Q[:,-1:]@g)@K.transpose(0,2,1)/8
                h=(softmax(z)@V).reshape(896)
                u=norm(x+linear(h,a+'dense'),p+'layernorm1')
                return norm(u+gate(u,p+'ffn'),p+'layernorm2')
            u=final(G)
            y=linear(u,'final_layer')
            shifts = []
            for j in range(14):
                single = G.copy()
                single[j] = cache[j]
                shifts.append(final(single)-u)
            shifts.append(final(cache)-u)
            dy = np.stack(shifts) @ w['final_layer.weight'].T
            change = np.sqrt(np.mean((dy-dy.mean(-1,keepdims=True))**2,axis=-1))
            prob = softmax(y)
            b = np.expm1(dy)
            mu = (prob*b).sum(-1,keepdims=True)
            tv = (prob*abs(b-mu)).sum(-1)/(2*(1+mu[:,0]))
            return np.stack((change,tv),axis=-1)
        result = np.stack(list(pool.map(compare,panels[1])))
    assert result.shape == (64,15,2) and np.isfinite(result).all()
    print(model,'spacing at one',np.finfo(T).eps,'joint RMS, mean TV, max TV',
          np.sqrt(np.mean(result[:,-1,0]**2)),np.mean(result[:,-1,1]),
          result[:,-1,1].max(),flush=True)
    # Save portable binary64 values only after all within-call operations.
    np.savez_compressed(f'extended{model}.npz',change=result[:,:,0].astype(float),
                        tv=result[:,:,1].astype(float),spacing=float(np.finfo(T).eps))
    if model == 5:
        np.savetxt('longdouble5.csv',result[:,-1],delimiter=',',
                   header='change,tv',comments='',fmt='%.16e')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--device',default='cuda:0')
    parser.add_argument('--workers',type=int,default=8)
    parser.add_argument('--models',nargs='+',type=int,default=list(range(1,6)))
    opts=parser.parse_args()
    for model in opts.models:
        run(model,opts.workers,opts.device)
