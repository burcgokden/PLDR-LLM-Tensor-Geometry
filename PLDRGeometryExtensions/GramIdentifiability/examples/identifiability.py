"""Two length-one collisions."""
import numpy as np


def require(ok, label):
    if not ok:
        raise ValueError(label)


def observe(q, gain):
    gram = np.outer(q,q)
    x = gram-gram.mean(axis=1, keepdims=True)
    return gain*x/np.sqrt(1+np.mean(x*x,axis=1,keepdims=True))


zero = np.zeros(3)
require(np.array_equal(observe(zero,1), observe(np.ones(3),1)),
        'np.array_equal(observe(zero,1), observe(np.ones(3),1))')
q = np.array([1,-1,0])
gain = np.array([0,0,1])
require(np.array_equal(observe(zero,gain),observe(q,gain)) and (q[0]-q[1])**2 == 4,
        'np.array_equal(observe(zero,gain),observe(q,gain)) and (q[0]-q[1])**2 == 4')
require(np.any(observe(q,[0,1,1])),
        'np.any(observe(q,[0,1,1]))')
print("Fiber origin and two missing gains checked")
