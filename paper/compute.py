"""Recompute the decimal values in the paper and check its inequalities."""
from fractions import Fraction
from math import acos, floor, isclose, log, pi, sqrt

from ouropen_emit import Emitter

LOW, HIGH = Fraction(333, 106), Fraction(22, 7)


def kernel(s):
    """Second moment of two rectified linear units at correlation s."""
    return (sqrt(max(0.0, 1 - s * s)) + s * (pi - acos(s))) / (2 * pi)


def simplex_energy(p):
    if p == 1:
        return 0.5
    return (kernel(1) + (p - 1) * kernel(-1 / (p - 1))) / p


def series_energy(p, terms=20000):
    """The same number from the power series of the kernel."""
    total, central = 1 / (2 * pi), 1.0
    for k in range(terms):
        coefficient = central / (2 * pi * (2 * k + 1) * (2 * k + 2))
        total += coefficient * (1 + (p - 1.0)**(-1 - 2 * k)) / p
        central *= (2 * k + 1) / (2 * k + 2)
    return total


def solve(matrix, right):
    """Gaussian elimination with pivoting."""
    n = len(right)
    rows = [list(r) + [b] for r, b in zip(matrix, right)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(rows[r][c]))
        rows[c], rows[p] = rows[p], rows[c]
        for r in range(n):
            if r != c:
                f = rows[r][c] / rows[c][c]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[c])]
    return [rows[i][n] / rows[i][i] for i in range(n)]


def main():
    out = Emitter()
    out.check('e2', isclose(simplex_energy(2), 0.25, abs_tol=1e-15))
    out.emit('e2', Fraction(1, 4), note='Energy of an antipodal pair')
    for p in (3, 4):
        value = simplex_energy(p)
        out.check(f'series{p}', abs(value - series_energy(p)) < 1e-6)
        out.emit(f'e{p}', value, fmt='.4f',
                 note=f'Energy of the uniform simplex with {p} vertices')

    # Two orthonormal vectors and their normalized sum.
    side = kernel(1 / sqrt(2))
    gram = [[0.5, kernel(0), side], [kernel(0), 0.5, side], [side, side, 0.5]]
    x = solve(gram, [1.0, 1.0, 1.0])
    out.emit('signed', 1 / sum(x), fmt='.4f',
             note='Least energy on the three vectors, any signs')
    out.emit('bisector', x[2] / sum(x), fmt='.3f',
             note='Weight of the normalized sum at that minimum')
    pair = 0.25 + 1 / (4 * pi)
    out.check('face', side > pair)
    out.emit('unsigned', pair, fmt='.4f',
             note='Least energy on the three vectors, nonnegative weights')

    # Excess of the limit loss over the limit of infinitely many units.
    for m in (2, 10):
        out.emit(f'loss{m}', 1 - 1 / (2 * pi * simplex_energy(m)),
                 fmt='.3f', note=f'Relative excess for {m} units')

    # Dimensions excluded by the trivial bound, for the constant 400.
    trivial = (1 / sqrt(2) + 1 / sqrt(2 * pi))**2
    out.emit('threshold', floor(400 / (log(2) * trivial)),
             note='Dimension below which the bound is trivial')

    # The three inequalities for c = 1/(2 pi), from rational bounds on pi.
    low, high = 1 / (2 * HIGH), 1 / (2 * LOW)
    out.check('pi', float(LOW) < pi < float(HIGH))
    out.check('square', 8 * low * (1 - low) > 1 and high < Fraction(1, 2))
    out.check('hessian', 7 * low > 1)
    out.check('wide_pair', 29 * low > Fraction(9, 2))

    # Constants of the lower bounds, with beta at least 2/pi.
    beta, a = 2 / pi, 1 / (4 * pi)
    out.check('orientation', beta * a >= 1 / 100)
    out.check('tilt', beta * (1 / (8 * sqrt(2)) - 1 / 192) >= 1 / 100)
    out.save()


if __name__ == '__main__':
    main()
