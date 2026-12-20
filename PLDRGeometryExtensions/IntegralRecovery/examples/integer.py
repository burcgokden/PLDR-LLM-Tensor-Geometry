"""Check the exceptional case and the distinction between mod-two and integral rank."""
from math import gcd


def require(ok, label):
    if not ok:
        raise ValueError(label)


require(9*9**4 < 4**8 <= 10*9**4,
        '9*9**4 < 4**8 <= 10*9**4')
require(20*3748 == 74960,
        '20*3748 == 74960')
require(3 % 2 == 1 and 3 % 3 == 0,
        '3 % 2 == 1 and 3 % 3 == 0')
# Rank one at each prime can come from a different column of the same test.
require(gcd(6, 10, 15) == 1 and 6+10-15 == 1,
        'gcd(6, 10, 15) == 1 and 6+10-15 == 1')
print("Ten-label inequalities, accumulator bound and gcd example checked")
