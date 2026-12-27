"""Exact examples for Sections 12, 13, 22 and 23. Python 3.10+, standard library.

This reference implementation is for small rational instances. It uses
integer coefficients and exact division, never a floating Vandermonde solve.
All signal positions in the paper start at 1, lists here start at 0.
"""
from fractions import Fraction as F
from math import comb, factorial, lcm


def _rat(x):
    if isinstance(x, (int, F)):
        return F(x)
    raise TypeError("expected an integer or a Fraction")


def _design(n, r):
    if not isinstance(n, int) or not isinstance(r, int) or n <= 0 or not 0 <= r <= n:
        raise ValueError("use a positive length n and an integer 0 <= r <= n")


def _step(q):
    q = _rat(q)
    if q <= 0:
        raise ValueError("step q must be positive")
    return q


def rnd(x):
    """Round to nearest with ties toward positive infinity."""
    y = _rat(x) + F(1, 2)
    return y.numerator // y.denominator


def target(a):
    """Compute S_N independently, by prefix sums in the original coordinates."""
    a = tuple(map(_rat, a))
    prefix = [F(0)]
    for x in a:
        prefix.append(prefix[-1] + x)
    return sum((x * prefix[len(a) - i - 1] for i, x in enumerate(a)), F(0))


def moments(a, r=0):
    """Raw readings on the requested observation set, keyed by (order, lag)."""
    a = tuple(map(_rat, a))
    n = len(a)
    _design(n, r)
    out = {}
    for k in range(n):
        values = [a[t] * a[t+k] / n for t in range(n-k)]
        nodes = [F(2+2*t+k, 2*n) for t in range(n-k)]
        for s in range(n-k + (r if k < r else 0)):
            out[s, k] = sum(values, F(0))
            values = [v*x for v, x in zip(values, nodes)]
    return out


def record(a, q, r=0):
    q = _step(q)
    return {key: rnd(x/q) for key, x in moments(a, r).items()}


def _mul_linear(p, a, b):
    """Ascending coefficients of p(X) (a+bX)."""
    return [a*p[0], *(a*y + b*x for x, y in zip(p, p[1:])), b*p[-1]]


def _omit(p, d, y):
    """Divide an integer product by dX-y and verify the division."""
    row = [0] * (len(p)-1)
    val = 0
    for i in range(len(row)-1, -1, -1):
        val, rem = divmod(p[i+1] + y*val, d)
        if rem:
            raise ArithmeticError("nonintegral quotient")
        row[i] = val
    if -y*val != p[0]:
        raise ArithmeticError("nonzero remainder")
    return row


def row(n, k, r=0):
    """Coefficients of the lag cut before the factors N and 1 or 2.

    For node t, the common denominator 2^m m! leaves a signed binomial
    multiplier. A second common denominator accommodates the extra orders.
    """
    _design(n, r)
    if not isinstance(k, int) or not 0 <= k < n:
        raise ValueError("lag outside the triangle")
    d, m = 2*n, n-k-1
    y = [2+k+2*j for j in range(m+1)]
    prod = [1]
    for b in y:
        prod = _mul_linear(prod, -b, d)
    width = r if k < r else 0
    end = (n-k)//2
    start = (m+2)//3 if width else end
    common = lcm(*[(d+y[t])**width for t in range(start, end)])
    early = [0] * (m+1)
    later = [0] * (m+1)
    for t in range(end):
        card = _omit(prod, d, y[t])
        weight = (-1)**(m-t) * comb(m, t)
        if t < start:
            dest = early
            weight *= common
        else:
            dest = later
            weight *= d**width * (common // (d+y[t])**width)
        for j, x in enumerate(card):
            dest[j] += weight*x
    for _ in range(width):
        later = _mul_linear(later, 1, 1)
    denom = 2**m * factorial(m) * common
    return tuple(F(v + (early[j] if j <= m else 0), denom) for j, v in enumerate(later))


def weights(n, r=0):
    """Map each (order, lag) to the coefficient of its dequantized reading."""
    _design(n, r)
    return {(s, k): (n if k == 0 else 2*n)*v
            for k in range(n) for s, v in enumerate(row(n, k, r))}


def decode(w, codes, q):
    """Use the selected codes. Additional entries are ignored."""
    q = _step(q)
    if any(not isinstance(codes[key], int) for key in w):
        raise TypeError("integer codes required")
    return q * sum((v * codes[key] for key, v in w.items()), F(0))


def radius(w, q):
    """Upper bound from per-entry error q/2. It need not be attained."""
    return _step(q) * sum(map(abs, w.values()), F(0)) / 2


if __name__ == "__main__":
    a = (1, -1, 0, 1, 0, 0, -1, 0)
    q = F(1, 2**24)
    print("target", target(a))
    for r in (0, 1):
        w = weights(len(a), r)
        v = decode(w, record(a, q, r), q)
        print("width", r, "entries", len(w), "estimate", v,
              "error", abs(v-target(a)), "upper bound", radius(w, q))
