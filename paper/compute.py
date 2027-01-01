"""Numbers printed in the paper on double descent at fixed nodes.

Rates for equispaced nodes come from the integral of artanh a(s), written as
an integral over a. The limits V_+ are one-dimensional integrals. The
variances V(n,p) for equispaced nodes and the Chebyshev weight come from
the closed form of the matrix A A^T in double precision. No proof uses these
numbers.
"""
from __future__ import annotations

import math
from operator import mul

from ouropen_emit import Emitter

SIZE = 1600
CONSTANTS = (0.3, 0.9, 1.2)


def elliptic(a: float) -> float:
    """G(a) for equispaced nodes, by the arithmetic-geometric mean."""
    if a == 1:
        return 1.0
    x, y, c, total, power = 1.0, math.sqrt(1 - a * a), a, a * a / 2, 1.0
    while abs(c) > 1e-16:
        x, y, c = (x + y) / 2, math.sqrt(x * y), (x - y) / 2
        total += power * c * c
        power *= 2
    return math.pi / (2 * x) * (1 - total)


def gauss(order: int) -> list[tuple[float, float]]:
    """Nodes and weights of the Gauss-Legendre rule on [-1, 1]."""
    rule = []
    for i in range(order):
        x = math.cos(math.pi * (i + 0.75) / (order + 0.5))
        for _ in range(20):
            before, now = 1.0, x
            for k in range(2, order + 1):
                before, now = now, ((2 * k - 1) * x * now -
                                    (k - 1) * before) / k
            slope = order * (x * now - before) / (x * x - 1)
            x -= now / slope
        rule.append((x, 2 / ((1 - x * x) * slope * slope)))
    return rule


def rate_above(gamma: float, mean=elliptic) -> float:
    """Lambda(gamma) = 2 int_0^a (G(t) - gamma) / (1 - t^2) dt, G(a)=gamma."""
    low, high = 0.0, 1.0
    for _ in range(80):
        mid = (low + high) / 2
        low, high = (mid, high) if mean(mid) > gamma else (low, mid)
    total = 0.0
    for point, weight in gauss(60):
        t = low * (point + 1) / 2
        total += weight * (mean(t) - gamma) / (1 - t * t)
    return low * total


def limit_variance(weight: str) -> float:
    """V_+ for equispaced nodes: integral of v(1/sin t) against w.

    On 1/(j+1) < sin t < 1/j the integrand is elementary, so each piece has
    a smooth integrand. The pieces beyond the last one are smaller than the
    length of their interval.
    """
    rule = gauss(20)
    total = 0.0
    for j in range(1, 4001):
        left, right = math.asin(1 / (j + 1)), math.asin(1 / j)
        half = (right - left) / 2
        for point, share in rule:
            sine = math.sin(left + half * (point + 1))
            value = 1 / j - (1 / sine - j) / (j * (j + 1))
            if weight == 'legendre':
                value *= sine * math.pi / 2
            total += half * share * value * 2 / math.pi
    return total


def width(n: int) -> float:
    return n**(1 / 3) * math.log(n)**(2 / 3)


def inverse_trace(rows: list[list[float]]) -> float:
    """Trace of the inverse of a positive definite matrix (Cholesky)."""
    lower = []
    for i, row in enumerate(rows):
        line = []
        for j in range(i):
            other = lower[j]
            line.append((row[j] - sum(map(mul, line, other))) / other[j])
        line.append(math.sqrt(row[i] - sum(map(mul, line, line))))
        lower.append(line)
    # The trace is the sum of the squares of the entries of the inverse of
    # the triangular factor, found here column by column.
    total = 0.0
    for j in range(len(rows)):
        column = [1 / lower[j][j]]
        for i in range(j + 1, len(rows)):
            line = lower[i]
            column.append(-sum(map(mul, line[j:], column)) / line[i])
        total += sum(map(mul, column, column))
    return total


def variance(n: int, p: int) -> float:
    """V(n,p) for even n <= p, equispaced nodes, Chebyshev weight."""
    half = n // 2
    theta = [math.acos(-1 + 2 * i / (n - 1)) for i in range(n)]

    def kernel(t):
        sine = math.sin(t / 2)
        if abs(sine) < 1e-13:
            return 2 * p - 1
        return math.sin((p - 0.5) * t) / sine

    def entry(i, j):
        return (kernel(theta[i] - theta[j]) + kernel(theta[i] + theta[j])) / 2

    # The nodes are symmetric, so even and odd vectors split the matrix.
    even, odd = [], []
    for i in range(half):
        near = [entry(i, j) for j in range(half)]
        far = [entry(i, n - 1 - j) for j in range(half)]
        even.append([a + b for a, b in zip(near, far)])
        odd.append([a - b for a, b in zip(near, far)])
    return inverse_trace(even) + inverse_trace(odd)


def direct(n: int, p: int) -> float:
    """The same variance from the matrix A, without the closed form."""
    theta = [math.acos(-1 + 2 * i / (n - 1)) for i in range(n)]
    rows = [[1.0] + [math.sqrt(2) * math.cos(k * t) for k in range(1, p)]
            for t in theta]
    return inverse_trace([[sum(map(mul, a, b)) for b in rows] for a in rows])


def main() -> None:
    output = Emitter()
    constant = (9 * math.pi / 128)**(1 / 3)
    output.check('constant', 0.6044 < constant < 0.6045)
    output.emit('cstar', '0.6044', note='(9 pi/128)^(1/3), cut off')
    output.check('peak', abs(rate_above(1 + 1e-9) - 2 * math.log(2)) < 1e-3)
    u = 0.5
    closed = 2 * (math.sqrt(u) - (1 - u) * math.atanh(math.sqrt(u)))
    parabola = rate_above(1.5, lambda a: 2 - a * a)
    output.check('semicircle', abs(parabola - closed) < 1e-9)
    output.emit('lam_a', f'{rate_above(1.25):.3f}', note='rate at 5/4')
    output.emit('lam_b', f'{rate_above(1.5):.3f}', note='rate at 3/2')
    output.emit('vp_leg', f'{limit_variance("legendre"):.3f}',
                note='V_+ for the Legendre weight')
    cheb = limit_variance('chebyshev')
    output.emit('vp_che', f'{cheb:.3f}', note='V_+ for the Chebyshev weight')
    output.check('kernel', abs(variance(60, 90) / direct(60, 90) - 1) < 1e-6)
    for letter, c in zip('abc', CONSTANTS):
        p = math.floor(math.pi * SIZE / 2 - c * width(SIZE))
        value = variance(SIZE, p)
        shown = f'{value:.2f}' if value < 100 else f'{value:.0f}'
        output.emit(f'v_c{letter}', shown, note=f'V for n={SIZE}, C={c}, p={p}')
    output.save()


if __name__ == '__main__':
    main()
