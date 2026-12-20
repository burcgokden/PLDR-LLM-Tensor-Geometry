"""Check the unrestricted threshold separately from the covering budget."""
from math import ceil, log


def require(ok, label):
    if not ok:
        raise ValueError(label)


def minimum(d, centered, n):
    rank = d*(d+1)//2 - centered
    return -(-(d**(2*n)) // rank**n)


require([minimum(64,c,10) for c in [0,1]] == [877,882],
        '[minimum(64,c,10) for c in [0,1]] == [877,882]')
require(minimum(4,1,4) == 10,
        'minimum(4,1,4) == 10')
require(minimum(4,1,0) == 1,
        'minimum(4,1,0) == 1')
require(ceil((1+log(4**8))*(16/9)**4) > 10,
        'ceil((1+log(4**8))*(16/9)**4) > 10')
print("Exact thresholds at widths 4 and 64 checked")
