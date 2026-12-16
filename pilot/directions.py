"""Select directions on validation and project inside a two-dimensional plane.
The rank bound applies to exact arithmetic. The dense binary64 approximation
can have full rank. See check_ranks.py for the exact tests on the stored fits.
"""
import numpy as np

def unpack(v):
    d=64
    i,j=np.triu_indices(d)
    sc=np.where(i==j,1.,np.sqrt(2.))
    z=sc/64; z[0]-=1; z/=np.linalg.norm(z)
    s=np.column_stack([np.zeros(len(v)),v])
    a=s-2*(s@z)[:,None]*z
    V=np.zeros((len(v),d,d))
    V[:,i,j]=V[:,j,i]=a/sc
    return V


def directions(m):
    d = 64
    V = unpack(np.load('transfer%d.npz'%m)['r'])
    E=np.ones((d,d))/d
    ev,vec=np.linalg.eigh(V)
    ix=np.argsort(abs(ev),axis=1)[:,-2:]
    U=np.take_along_axis(vec,ix[:,None,:],axis=2)
    P=U@U.transpose(0,2,1)
    B=P@V@P
    D=P@E@P
    scale=(D*D).sum((1,2),keepdims=True)
    W=B-np.divide((B*D).sum((1,2),keepdims=True),scale,out=np.zeros_like(scale),where=scale>0)*D
    def normal(X):
        return X/np.sqrt((X**2).sum((1,2),keepdims=True))
    W=normal(W)
    np.testing.assert_allclose((W*E).sum((1,2)),0,atol=1.e-11)
    assert np.linalg.svd(W,compute_uv=False)[:,2].max()<1.e-10
    assert np.linalg.svd(W,compute_uv=False)[:,1].min()>1.e-4
    tr=np.tile(normal((np.eye(d)-E)[None]),(14,1,1))
    # Best single-row centered direction, chosen by its overlap with V.
    A=V-V.mean(-1,keepdims=True)
    H=2*(A-np.diagonal(A,axis1=1,axis2=2)[:,:,None]*(np.eye(d)-E)/(2-1/d))
    ids=(A*H).sum(2).argmax(1)
    one=np.zeros_like(V)
    one[np.arange(14),ids,:]=H[np.arange(14),ids,:]
    one=normal(one+one.transpose(0,2,1))
    return np.stack([V,W,one,tr]),ids

def validation_controls(V):
    """Rank-one quotient alignment and one unit direction shared within a model."""
    d = V.shape[-1]
    C = np.eye(d) - np.ones((d, d))/d
    eig, vec = np.linalg.eigh(C @ V @ C)
    u = vec[np.arange(len(V)), :, np.argmax(abs(eig), axis=1)]
    one = u[:, :, None] * u[:, None, :]
    # The top right singular axis is invariant to independent row sign flips.
    rows = V.reshape(len(V), -1)
    _, basis = np.linalg.eigh(rows @ rows.T)
    shared = basis[:, -1] @ rows
    common = np.broadcast_to(shared.reshape(d, d)/np.linalg.norm(shared), V.shape)
    return one, common


if __name__=='__main__':
    for m in range(1,6):
        allv,ids=directions(m)
        ov=(allv*allv[0]).sum((2,3))**2
        print('model',m,'rank2 overlap median/min',np.median(ov[1]),ov[1].min(),
              'one-row median',np.median(ov[2]),'one-based indices',ids+1)
