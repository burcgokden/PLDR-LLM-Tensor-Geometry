"""Exact boundary arithmetic for the fixed-grid zero-loss theorem."""
from fractions import Fraction

cases = 0
for width in (3, 4, 5, 64):
    for centered in (False, True):
        rank = width * (width + 1) // 2 - int(centered)
        for power in range(1, 9):
            rows, columns = width ** (2 * power), rank ** power
            ceiling = (rows + columns - 1) // columns
            for grid in (0, 1, 5, 20):
                for budget in (ceiling - 1, ceiling, ceiling + 1):
                    floor = max(0, 1 - Fraction(budget * columns, rows)) / 4 ** grid
                    if (floor > 0) != (budget < ceiling):
                        raise ValueError((width, centered, power, grid, budget))
                    cases += 1
print(f"Fixed-grid bound checked at {cases} boundary cases")

# Centered fourth power at width four. The budget changes by one label.
for b in (0, 1, 5, 20):
    for m in (9, 10):
        bound = max(0, 1 - m * Fraction(9, 16) ** 4) / 4**b
        expected = Fraction(6487, 65536 * 4**b) if m == 9 else 0
        if bound != expected:
            raise ValueError((b, m, bound))

# Two token blocks at width three and power one. With free real maps this
# is an arithmetic check of the loss coordinates, independent of realizability.
for a in (0, 1, 3):
    for b in (0, 2, 7):
        loss = Fraction()
        mass = 0
        for t in range(2):
            for u in range(2):
                for i in range(9):
                    for j in range(9):
                        y = int(t == u and i == j)
                        z = t - u + i - 2*j
                        h = int(i == j) - t
                        error = y - Fraction(z, 2**b) - 2**a * h
                        loss += error**2 / (2 * 9)
                        mass += (2**b * y - z - 2**(a+b) * h)**2
        if loss * 4**b * 2 * 9 != mass:
            raise ValueError((a, b, loss, mass))
print("Centered fourth power and exact scaling across all token pairs checked")

# A singleton token at power zero gives one scalar coefficient on each side.
# With m = 1 take both feature maps and the common second map to be [1].
# With no labels D is necessarily zero, so forbidding H forces unit loss.
for centered in (False, True):
    rank = 6 - int(centered)
    for ints in (False, True):
        for no_g in (False, True):
            for m in (0, 1):
                target = 3**0
                identity = [[1]]
                d = sum(identity[0][0] * identity[0][0] * rank**0 * identity[0][0]
                        for _ in range(m))
                if (d == target) != (m >= 1) or (ints and not isinstance(d, int)):
                    raise ValueError(("singleton", centered, m, d))
                for a in (0, 1):
                    h = 0 if no_g or a else target - d
                    loss = (target - d - 2**a * h)**2
                    if loss != int(m == 0 and (no_g or a > 0)):
                        raise ValueError((ints, no_g, m, a, loss))
                    if a > 0 and m == 0 and (target - d - 2**a * h) % 2 != 1:
                        raise ValueError("positive exponent must leave an odd scalar residual")
if not 9 * 9**4 < 65536 <= 10 * 9**4:
    raise ValueError("centered fourth power threshold")
if (1 - 2 * Fraction(5, 9)**2) / 4 != Fraction(31, 324):
    raise ValueError("centered width three")
print("Singleton identity, empty budget and both correction flags checked")

# At zero budget the realized array is zero for either kind of site map.
# Take the target with two diagonal identity blocks at width three, power two.
# For a > 0 the closest multiples of 2**a to 1 leave distance one.
tokens, size = 2, 3**4
for a in (0, 1, 3):
    for b in (0, 1, 5):
        for no_g in (False, True):
            mass = 0
            for t in range(tokens):
                for u in range(tokens):
                    for i in range(size):
                        for j in range(size):
                            y = int(t == u and i == j)
                            h = 0 if no_g else y // 2**a
                            residual = 2**b * (y - 2**a*h)
                            mass += residual**2
            loss = Fraction(mass, 4**b * tokens * size)
            if loss != int(no_g or a > 0):
                raise ValueError((a, b, no_g, loss))
print("Two-token zero-label loss with and without corrections checked")
