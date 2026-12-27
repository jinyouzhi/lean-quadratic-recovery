"""Reproduce the choice of orders with python3 -m scripts.search32.

The search is a source of candidate supports, not an optimality certificate.
It uses exact arithmetic. Neither the Lean checker nor design32.solve
depends on this search routine.
"""
from fractions import Fraction as F
from pathlib import Path
import json

from cut import _mul_linear, row

ROOT = Path(__file__).resolve().parents[1]


def columns(k):
    """Express unused powers on a fixed lag in the initial monomial basis."""
    m = 32-k
    p = [1]
    for t in range(m):
        p = _mul_linear(p, -(2+k+2*t), 64)
    # Reduce X^m modulo the product vanishing on all m nodes.
    base = [F(-a, p[-1]) for a in p[:-1]]
    out = [base]
    for _ in range(64-m-1):
        last = out[-1]
        out.append([last[-1]*b+t for b, t in zip(base, [0]+last[:-1])])
    return out


def objective(v):
    return sum(map(abs, v), F(0))


def choose_step(v, d):
    """A weighted median minimizes |t| + sum_i |v_i - t d_i|."""
    knots = [(a/b, abs(b)) for a, b in zip(v, d) if b]
    slope = -1-objective(d)
    for t, w in sorted(knots + [(F(0), 1)]):
        slope += 2*w
        if slope >= 0:
            return t
    raise ArithmeticError("invalid median")


def sequence(k):
    """At each iteration exchange one active power for one unused power."""
    v = list(row(32, k))
    m = 32-k
    cols = columns(k)
    orders = list(range(m))
    unused = list(range(m, 64))
    for _ in range(180):
        yield sorted(zip(orders, v))
        # A deterministic score chooses a candidate direction. The final
        # certificate does not use an assumption of optimality or convergence.
        slopes = [sum((a if b > 0 else -a for a, b in zip(d, v)), F(0)) for d in cols]
        j = max(range(len(slopes)), key=lambda index: abs(slopes[index]))
        if abs(slopes[j]) <= 1:
            return
        d = cols[j]
        t = choose_step(v, d)
        if not t:
            return
        u = [a-t*b for a, b in zip(v, d)]
        i = next(i for i in range(m) if not u[i] and d[i])
        u[i] = t
        orders[i], unused[j] = unused[j], orders[i]
        # Express all unused columns, including the leaving column,
        # in the new basis by eliminating coordinate i.
        for h in range(len(cols)):
            z = cols[h] if h != j else [F(int(a == i)) for a in range(m)]
            ratio = z[i]/d[i]
            new = [a-ratio*b for a, b in zip(z, d)]
            new[i] = ratio
            cols[h] = new
        v = u
    yield sorted(zip(orders, v))


def candidates(k):
    """Retain the cheapest visited row at each replacement count."""
    plans = {}
    rows = sequence(k) if k < 16 else [list(enumerate(row(32, k)))]
    for entries in rows:
        orders = [s for s, _ in entries]
        edits = sum(s+k >= 32 for s in orders)
        c = objective(a for _, a in entries) * (1 if k == 0 else 2)
        if edits not in plans or c < plans[edits][0]:
            plans[edits] = c, orders
    return plans


def choose():
    # Integer round-up per row ensures the bound remains valid when summed.
    plans = {0: (0, [])}
    for k in range(32):
        rows = candidates(k)
        updated = {}
        for a, (cap, orders) in plans.items():
            for b, (cost, new) in rows.items():
                z = a+b
                bound = cap + (cost.numerator+cost.denominator-1)//cost.denominator
                if z not in updated or bound < updated[z][0]:
                    updated[z] = bound, orders+[new]
        plans = updated
    edits = min(z for z, (cap, _) in plans.items() if cap <= 52*10**18)
    return edits, *plans[edits]


if __name__ == "__main__":
    edits, cap, support = choose()
    if support != json.loads((ROOT / "design32.json").read_text()):
        raise SystemExit("different choices of orders")
    print(f"Reproduced design32.json, {edits} replacements, sum of row bounds {cap}")
