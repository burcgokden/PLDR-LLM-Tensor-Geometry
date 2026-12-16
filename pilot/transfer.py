"""Validation to test transfer and direct last-layer operator substitution."""
import argparse,time
from diagnostics import transfer_summary
from response import Decoder,contexts,SPLITS
import torch
import numpy as np

def substitutions(net, state, anchor):
    """Return (RMS, TV) for the reference layout and for paired final-row calls.

    Each panel uses 14 single-head replacements and one joint replacement.
    Native replay uses each prefix's own operator, without a validation mean.
    """
    x, q, k, v, _, h = state
    dev = net.dev
    active = torch.cat((torch.eye(14, device=dev), torch.ones((1, 14), device=dev)))
    active = active.bool()[None, :, :, None]

    def final_rows(g):
        scores = (q[:, :, -1:] @ g @ k.transpose(-1, -2)) / 8
        return (scores.softmax(-1) @ v).squeeze(2)[:, None]

    def suffix(replacement, rest):
        rows = torch.where(active, replacement, rest).flatten(-2)
        return net.post(rows, x[:, None])

    def metrics(update, reference, stable):
        dy = update @ net.w['final_layer.weight'].T
        logits = net.affine(reference, 'final_layer')
        p = logits.softmax(-1)
        if stable:
            b = torch.expm1(dy)
            mu = (p*b).sum(-1, keepdim=True)
            tv = (p*(b-mu).abs()).sum(-1) / (2*(1+mu.squeeze(-1)))
        else:
            tv = .5*((logits[:, None]+dy).softmax(-1)-p[:, None]).abs().sum(-1)
        return torch.stack((torch.linalg.vector_norm(update @ net.L.T, dim=-1), tv))

    native = net.metric(q, 'decoder.dec_layers.4.mha1.')
    old = h.reshape(len(h), 1, 14, 64)
    original = net.post(h, x)
    def mixed(g):
        return metrics(suffix(final_rows(g), old)-original[:, None], original, False)

    # Identical row selection, contiguous operators, head masks and suffix shapes.
    def matched(g):
        return suffix(final_rows(g.expand_as(native).contiguous()), final_rows(native))

    reference = matched(native)
    def paired(g):
        return metrics(matched(g)-reference, reference, True)

    return torch.stack((mixed(anchor), mixed(native), paired(anchor), paired(native)))


def features(net,tokens,anchor=None):
    dev=net.dev
    effects=[]; operators=[]; measurements=[]
    for i in range(0,len(tokens),2):
        ids=torch.as_tensor(tokens[i:i+2],device=dev)
        with torch.no_grad():
            state=net.last_inputs(ids)
        x,q,k,v,e,h=state
        effects.append(net.differential(state,False)[0].detach())
        with torch.no_grad():
            if anchor is None:
                operators.append(net.metric(q,'decoder.dec_layers.4.mha1.'))
            else:
                measurements.append(substitutions(net, state, anchor))
        del state
    M=torch.cat(effects).transpose(0,1).reshape(14,-1,2079)
    if anchor is None:
        return M,torch.cat(operators).mean(0)
    return M,torch.cat(measurements,dim=2)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--models',nargs='+',type=int,default=list(range(1,6)))
    parser.add_argument('--device',default='cuda:0')
    args=parser.parse_args()
    torch.set_num_threads(1)
    torch.set_default_dtype(torch.float64)
    data=[]
    for split in SPLITS:
        sample,_=contexts(split)
        idx=np.arange(len(sample)).reshape(-1,8).T.ravel()[:64]
        data.append(sample[idx,-129:-1])
    for m in args.models:
        t=time.time()
        net=Decoder(m,args.device)
        net.basis()
        M,cache=features(net,data[0])
        print('val done',m,time.time()-t,flush=True)
        # Power iteration in the Gram matrix, scaling separately by head.
        # The achieved objective is checked against a separate direct SVD.
        T=M.transpose(1,2)@M
        seed=(torch.arange(2079,device=args.device)+.1).sin()
        r=seed[None,:,None].expand(14,-1,-1)
        for _ in range(150):
            y=T@r
            r=y/torch.linalg.vector_norm(y,dim=1,keepdim=True)
        def stats(X):
            return (torch.linalg.vector_norm(X@r,dim=(-1,-2))**2,
                    torch.linalg.vector_norm(X,dim=(-1,-2))**2)
        a,b=stats(M)
        del M,T
        N,results=features(net,data[1],cache)
        assert results.shape == (4,2,64,15) and torch.isfinite(results).all()
        change,tv=results[0]
        np.savez_compressed(f'replay{m}.npz',mixed_native=results[1].cpu().numpy(),
                            matched=results[2].cpu().numpy(),matched_native=results[3].cpu().numpy())
        c,d=stats(N)
        np.savez_compressed(f'transfer{m}.npz',a=a.cpu().numpy(),b=b.cpu().numpy(),
                 c=c.cpu().numpy(),d=d.cpu().numpy(),r=r.squeeze(-1).cpu().numpy(),
                 change=change.cpu().numpy(),tv=tv.cpu().numpy())
        summary = transfer_summary(c.cpu().numpy(), d.cpu().numpy(),
                                   results[2, 0].cpu().numpy(), change.cpu().numpy())
        print("test done", m, time.time()-t, flush=True)
        for name, value in summary.items():
            print(m, name, float(value), flush=True)
        del net,N
if __name__=='__main__':main()
