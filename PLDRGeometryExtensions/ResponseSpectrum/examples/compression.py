"""Output covariance, tied cutoff and zero-probability words."""
from fractions import Fraction as F
from itertools import product
import numpy as np


def require(ok, label):
    if not ok:
        raise ValueError(label)


j = np.diag([3,1,0])
h = np.vstack([j,0*j,0*j,j])
require(np.array_equal(h.T@h, 2*j@j.T),
        'np.array_equal(h.T@h, 2*j@j.T)')
p = [F(int(n),20) for n in (h.T@h).diagonal()]
masses = sorted((a*b for a,b in product(p,repeat=2)),reverse=True)
require(masses[1] == masses[2] and masses.count(0) == 5,
        'masses[1] == masses[2] and masses.count(0) == 5')
for b,err in zip([0,1,2,3,4,10],[100,19,10,1,0,0]):
    require(1-sum(masses[:b]) == F(err,100),
            '1-sum(masses[:b]) == F(err,100)')
require(masses[0]+masses[2] == F(9,10),
        'masses[0]+masses[2] == F(9,10)')
print("Two-copy losses 1, .19, .10, .01, 0 and saturation checked")
