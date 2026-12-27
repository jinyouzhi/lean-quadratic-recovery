"""Exact rational decoding for OW04 and three all-support extensions.

Only the standard library is needed. Rows use the order in LocalTable/Base.lean.
Readings are squares, with at most one None. Decimal strings are exact. Floats
are deliberately rejected. A valid but inconsistent rational data set has no
rational preimage and returns (). No recovery claim is made for rounded data.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt, lcm
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
N, M = 171, 184
SCALE = 13_547_760
LENGTH = {"original": M, "ramps": M + 2, "binary": M + 9, "joint": M}


def _masks():
    text = (ROOT / "LocalTable/Base.lean").read_text(encoding="utf8")
    raw = text.split("def codes : List ℕ := [", 1)[1].split("]", 1)[0]
    masks = tuple(map(int, raw.split(",")))
    if len(masks) != M or len(set(masks)) != M or not all(0 < x < 1 << N for x in masks):
        raise RuntimeError("Bad signed rows")
    return masks


MASKS = _masks()
ROWS = tuple(tuple(i for i in range(N) if (s >> i) & 1) for s in MASKS)
LATER = tuple(sum(1 << j for j in range(i + 1, M) if s & MASKS[j])
              for i, s in enumerate(MASKS))
ALL = (1 << M) - 1


def _cliques(allowed=ALL, front=()):
    """All candidate negative sign sets, including the empty one, exactly once."""
    yield front
    while allowed:
        low = allowed & -allowed
        i = low.bit_length() - 1
        allowed ^= low
        yield from _cliques(allowed & LATER[i], front + (i,))


def _dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def _signed(x):
    total = sum(x)
    return tuple(total - 2 * sum(x[i] for i in row) for row in ROWS)


@cache
def _certificates():
    """Unpack OW01's inverse in base 2^40. Check all identities over Z."""
    data = ROOT / "Conjectures/TriangleLogSaving/Ow01"
    inv = []
    for start in range(0, N, 44):
        width = min(44, N - start)
        src = (data / f"Left{start}.lean").read_text(encoding="utf8")
        block = {int(k): int(v, 16) for k, v in
                 re.findall(r"if block = (\d+) then 0x([a-f0-9A-F]+)", src)}
        for k in range(width):
            column = tuple(((block[i // 4] >> (40 * (k + (i % 4) * width))) &
                            ((1 << 40) - 1)) - (1 << 26) for i in range(M))
            if any(column[N:]):
                raise RuntimeError("Not a prefix inverse")
            inv.append(column[:N])
    # A0 C = d I gives the inverse on the first N rows. Store the rest of
    # A C as well, to form the left annihilator G = [-A1 C, d I].
    product = tuple(zip(*(_signed(col) for col in zip(*inv, strict=True)), strict=True))
    if any(v != SCALE * (i == j) for i, row in enumerate(product[:N])
           for j, v in enumerate(row)):
        raise RuntimeError("OW01 inverse does not match the signed table")
    G = tuple(tuple(-u for u in row) + tuple(SCALE * (i == j) for j in range(M - N))
              for i, row in enumerate(product[N:]))
    if not all(any(col) for col in zip(*G, strict=True)):
        raise RuntimeError("A missing coordinate could be undetectable")
    return tuple(inv), G


def _as_fraction(x):
    if not isinstance(x, (int, F, str)) or isinstance(x, bool):
        raise TypeError("Use an integer, a Fraction or a rational string")
    return F(x)


def _extra(x, mode):
    if mode == "original":
        return ()
    if mode == "ramps":
        start = sum((i + 1) * t for i, t in enumerate(x))
        return start, start + sum(x)
    if mode == "binary":
        parity = sum(t for i, t in enumerate(x) if i.bit_count() % 2)
        return (parity,) + tuple(sum(t for i, t in enumerate(x) if i & (1 << k))
                                 for k in range(8))
    raise ValueError("Use original, ramps, binary or joint")


def measure(x, mode="original"):
    """Read the squared measurements of a nonnegative rational signal."""
    v = tuple(map(_as_fraction, x))
    if len(v) != N or min(v) < 0:
        raise ValueError(f"Expected {N} nonnegative coordinates")
    z = _signed(v)
    if mode == "joint":
        ramp = sum((i + 1) * t for i, t in enumerate(v))
        pairs = tuple((s*s + 5*ramp*ramp, 2*s*ramp) for s in z[-3:])
        return tuple(s*s for s in z[:-3]) + pairs
    return tuple(t * t for t in z + _extra(v, mode))


def _constraints(G, erased):
    """Eliminate the erased entry by exact cross products. Orient pivot positively."""
    if erased is None:
        return 1, None, G
    pivot = next(g for g in G if g[erased])
    h = abs(pivot[erased])
    row = pivot if pivot[erased] > 0 else tuple(-t for t in pivot)
    reduced = tuple(tuple(h * a - g[erased] * b for a, b in zip(g, row, strict=True))
                    for g in G if g is not pivot)
    return h, row, reduced


def _root(t):
    """Exact nonnegative rational square root, or None if it does not exist."""
    if t < 0:
        return None
    r = F(isqrt(t.numerator), isqrt(t.denominator))
    return r if r*r == t else None


def _decode_joint(squares):
    """Each of the last three squares is a pair a,b denoting a + b sqrt(5).

    Extract its old signed square and the common ramp measurement. A final
    comparison to *both* components rejects incorrect signs or disagreements.
    See JointReadings.lean for the identities and the uniqueness of the pair.
    """
    if len(squares) != M or squares.count(None) > 1:
        raise ValueError(f"Expected {M} entries with at most one None")
    initial = tuple(None if x is None else _as_fraction(x) for x in squares[:-3])
    if any(v is not None and v < 0 for v in initial):
        raise ValueError("A squared reading cannot be negative")
    ordinary, pairs = list(initial), []
    ramp = None
    for pair in squares[-3:]:
        if pair is None:
            ordinary.append(None)
            pairs.append(None)
            continue
        if not isinstance(pair, (tuple, list)) or len(pair) != 2:
            raise ValueError("Each surviving joint row must be [a,b] denoting a+b sqrt(5)")
        a, b = map(_as_fraction, pair)
        r = _root(a*a - 5*b*b)
        if r is None or a < r:
            return ()
        x = _root((a+r) / 10)
        if x is None or (ramp is not None and ramp != x):
            return ()
        ramp = x
        ordinary.append((a-r) / 2)
        pairs.append((a, b))
    answers = []
    for v in decode(ordinary):
        if sum((i + 1)*t for i, t in enumerate(v)) != ramp:
            continue
        readings = measure(v, "joint")[-3:]
        if all(pair is None or pair == z for pair, z in zip(pairs, readings, strict=True)):
            answers.append(v)
    return tuple(answers)



def decode(squares, mode="original"):
    """Enumerate *all* nonnegative rational preimages as tuples of Fractions.

    The unaugmented singleton case has 171 solutions. Unequal positive weights
    on two points give two. An eligible OW04 input or any augmented table
    gives only one solution, including if the erased label was supplementary.
    """
    if mode == "joint":
        return _decode_joint(tuple(squares))
    if mode not in LENGTH:
        raise ValueError("Use original, ramps, binary or joint")
    r = tuple(None if v is None else _as_fraction(v) for v in squares)
    if len(r) != LENGTH[mode] or r.count(None) > 1:
        raise ValueError(f"Expected {LENGTH[mode]} entries with at most one None")
    if any(v is not None and v < 0 for v in r):
        raise ValueError("A squared reading cannot be negative")
    roots = []
    for v in r[:M]:
        t = F(0) if v is None else v
        y = _root(t)
        if y is None:
            return ()
        roots.append(y)
    den = lcm(*(v.denominator for v in roots))
    y = tuple(int(v * den) for v in roots)
    erased = r.index(None) if None in r[:M] else None
    inv, G = _certificates()
    h, pivot, checks = _constraints(G, erased)
    # Evaluate a single necessary relation first. Only survivors need all
    # the remaining relations and an exact matrix-vector multiplication.
    first, *rest = sorted(checks, key=lambda g: -sum(bool(v) for v in g))
    total = _dot(first, y)
    twice = tuple(2 * a * b for a, b in zip(first, y, strict=True))
    candidates = sum(1 << i for i, v in enumerate(y) if v)
    solutions = []
    for neg in _cliques(candidates):
        if total != sum(twice[i] for i in neg):
            continue
        z = list(y)
        for i in neg:
            z[i] = -z[i]
        if any(_dot(row, z) for row in rest):
            continue
        if pivot is not None:
            z = _fill(pivot, h, z, erased)
        prefix = z[:N]
        x = tuple(_dot(row, prefix) for row in inv)
        if min(x) < 0:
            continue
        if _signed(x) != tuple(SCALE * v for v in z):
            raise ArithmeticError("Invalid reconstruction")
        denominator = den * h * SCALE
        if any(v is not None and a * a * v.denominator != v.numerator * denominator**2
               for a, v in zip(_extra(x, mode), r[M:], strict=True)):
            continue
        solutions.append(tuple(F(t, denominator) for t in x))
    return tuple(solutions)


def _fill(pivot, h, z, erased):
    scaled = [h * v for v in z]
    scaled[erased] = -_dot(pivot, z)
    return scaled


if __name__ == "__main__":
    import argparse
    import json
    import sys
    parser = argparse.ArgumentParser(description="Read a JSON array of exact squares from stdin")
    parser.add_argument("--mode", choices=tuple(LENGTH), default="original")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    print(json.dumps([[str(x) for x in v] for v in decode(data, args.mode)]))
