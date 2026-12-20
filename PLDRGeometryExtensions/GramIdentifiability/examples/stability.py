"""Numerical check of the rank-one lower-bound curve."""
from math import sqrt, isclose
from fractions import Fraction


def require(ok, label):
    if not ok:
        raise ValueError(label)


u = 1
lam = 4+2*sqrt(2)
x,y = 2,lam-6
require(lam < 7,
        'lam < 7')
for h in [1e-3,1e-5,1e-7]:
    a,t = u-h*(x+u*y/2),1+h*y/2
    require(0 < a/t < u,
            '0 < a/t < u')
    delta,b,k = u*u-a*a,u-a*t,1-t*t
    ratio = (delta*delta+2*b*b+k*k)/(b*b+k*k)
    require(ratio <= lam,
            'ratio <= lam')
require(isclose(ratio,lam,rel_tol=1e-6),
        'isclose(ratio,lam,rel_tol=1e-6)')
print("Width-two completion limit 4 + 2 sqrt(2) checked")


def completion(radius):
    if radius == 0:
        return 1
    a, d, b = 2+4*radius**2, 1+radius**4, 2*radius**3
    return (a+d+sqrt((a-d)**2+4*b*b))/2


require(completion(0) == 1 and isclose(completion(1e-6), 2, abs_tol=5e-12),
        "separate endpoint and right limit")
require(isclose(completion(1), 4+2*sqrt(2)) and completion(1) < 7, "unit radius")


# The normalized width-two objective need not be maximal at the radius.
def entries(r):
    a, b = 2*r-r*r, -2*r-r*r
    h = (1-r)/(1+r)
    p, q = 8, (1+h*h)**3
    return p*(a*a+3), q*(b*b+3), p*q*(a*b-1)**2


def objective(r):
    a, b, c = entries(r)
    return sqrt((a+b+sqrt((a-b)**2+4*c))/4)


a, b, c = entries(Fraction(1, 2))
require(32-a == Fraction(7, 2) and (32-a)*(32-b)-c == Fraction(35648, 729),
        "positive leading minors at half radius")
require(objective(0) == 4 and objective(.5) < 4, "endpoint test")
best = max(objective(i/10000) for i in range(10001))
require(round(best, 3) == 4.307 and round(sqrt(8*completion(1)), 3) == 7.391,
        "normalized width-two scan")
print("Normalized inverse scan", best, "product bound", sqrt(8*completion(1)))
