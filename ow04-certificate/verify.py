#!/usr/bin/env python3
"""Finite arithmetic check of the public three-mask OW04 solution.
No network, no Lean, no solver. NumPy is used for exact int64 array operations.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import re
import sys
import numpy as np

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")
target = Path(__file__).with_name("target.txt").read_text(encoding="utf8")
print("Frozen statement (UTF-8 SHA-256)", sha256(target.encode()).hexdigest(), flush=True)
N = 171
D = (1 << N) - 1
P = int(sys.argv[1]) if len(sys.argv) > 1 else 1000003
assert 2 < P <= 2**31-1 and all(P % t for t in range(2, int(P**0.5)+1))
# Products never add more than one already-reduced residue before reduction.
assert (P-1)**2 + (P-1) < 2**63

def mask(items):
    value = 0
    for x in items:
        value |= 1 << int(x)
    return value

def bits(x):
    while x:
        i = (x & -x).bit_length()-1
        yield i
        x ^= 1 << i

def numbers(s):
    return map(int, re.findall(r"\d+", s))

def table():
    assert "let D := Finset.range 171" in target and "let I := Finset.range 175" in target
    n = int(re.search(r"tape : ℕ := (\d+)", target)[1])
    tape = n.to_bytes(6*N, "little")
    remove = set(numbers(re.search(r"let L : [^=]+= \{(.*?)\}", target)[1]))
    assert remove == {30,37,47,103,121,173}
    raw = [mask(x for x in range(N) if k+1 in tape[6*x:6*x+6])
           for k in range(175) if k not in remove]
    h = re.search(r"let H₀ : [^=]+= \{(.*?)\}\n", target)[1]
    rows = raw+[mask(numbers(s)) for s in re.findall(r"\{(.*?)\}", h)]
    add = [mask(q) for q in ((20,29,31),(29,50),(37,53))]
    assert len(set(raw)) == 169 and len(set(rows)) == 181 and len(set(rows+add)) == 184
    assert all(0 < r < D and r.bit_count() <= 85 for r in rows+add)
    # Membership in span_F2(1, B) implies perpendicular to every even law.
    piv = {}
    def residual(x):
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        return x
    for r in [D]+raw:
        w = residual(r)
        if w:
            piv[w.bit_length()] = w
    assert all(residual(x) == 0 for x in add)
    print("B, M, H, parity rank", len(raw), len(rows), [list(bits(r)) for r in add], len(piv))
    return rows+add

R = table()
nr = len(R)
I = (1 << nr)-1
def signed(rows):
    return np.array([[1-2*(c >> i & 1) for i in range(N)] for c in rows], dtype=np.int64)

def reduce_at(B, n, j):
    """Perform one invertible modular row reduction, using the last possible pivot."""
    ids = np.flatnonzero(B[n:, j])
    if not len(ids):
        return n
    k = n + int(ids[-1])
    B[[n,k]] = B[[k,n]]
    v = B[n] * pow(int(B[n,j]), -1, P) % P
    B -= B[:, j:j+1] * v
    B %= P
    B[n] = v
    return n+1

def inverse(rows):
    A = signed(rows)
    B = np.hstack((A, np.eye(len(rows), dtype=np.int64)))
    for j in range(N):
        assert reduce_at(B, j, j) == j+1
    E = B[:, N:]
    assert np.array_equal(E @ A % P, np.eye(len(rows), N, dtype=np.int64))
    return E

def repairs():
    for r in R[-3:]:
        special = R[:-3]+[r]
        G = inverse(special)[N:]
        # Nonzero, pairwise projectively distinct columns give double erasure rank.
        columns = set()
        for v in G.T:
            assert v.any()
            h = int(v[np.flatnonzero(v)[0]])
            columns.add(tuple(v*pow(h,-1,P) % P))
        assert len(columns) == len(special)
    print("Double deletion rank passed at prime", P, flush=True)

def equality_set(q):
    """Every balance on q forces support inside this set."""
    a,b,c,d = [R[i] for i in q]
    z = D
    for i,j in combinations((a,b,c,d), 2):
        if not i&j or not D&~(i|j):
            z &= i^j
        if not i&~j or not j&~i:
            z &= ~(i^j)
    # Complementing balanced sets preserves balance. If a sum of two
    # indicators dominates another, equality holds everywhere with mass.
    for u,v,w in product((0,D), repeat=3):
        s,t,h = b^u, c^v, d^w
        low,high = a|s, a&s
        low2,high2 = t|h, t&h
        if ((low&~low2)==0 and (high&~high2)==0) or ((low2&~low)==0 and (high2&~high)==0):
            z &= ~((low^low2)|(high^high2))
    return z

def cliques(f=(), remaining=I):
    # Enumerate every nonempty clique once by adding its largest vertex.
    while remaining:
        i = (remaining&-remaining).bit_length()-1
        remaining ^= (1 << i)
        yield f+(i,)
        yield from cliques(f+(i,), remaining & neighbors[i])

neighbors = [mask(j for j in range(nr) if j>i and c&R[j]) for i,c in enumerate(R)]

def all_rank(B,f):
    # A d supported in z has measured vector y subject to B y=0.
    # All columns in f plus any extra column must be independent.
    n = 0
    for j in f:
        if reduce_at(B,n,j) != n+1:
            return False
        n += 1
    return mask(np.flatnonzero(~np.any(B[n:],axis=0))) == mask(f)

def intersecting():
    E = inverse(R)
    freq = Counter()
    fine = Counter()
    # No disjoint pair can balance a strictly positive vector, since |C|<=85.
    forced = {f:equality_set(f) for f in cliques() if len(f)==4}
    assert all(z != D for z in forced.values())
    print("Four-row certificates", len(forced), flush=True)
    assert all_rank(E[N:].copy(), ())
    for f in cliques():
        freq[len(f)] += 1
        if all_rank(E[N:].copy(), f):
            continue
        z = D
        for q in combinations(f, 4):
            z &= forced[q]
        fine[len(f)] += 1
        assert z != D
        assert all_rank(E[[*range(N,nr), *bits(D^z)]], f), f
    print("All cliques by size", sorted(freq.items()), "refined", sorted(fine.items()), flush=True)


def tighten(z, rows):
    """Two balanced sets split supported mass equally on both sides."""
    pairs = list(combinations(rows,2))
    while True:
        old = z
        for f,g in pairs:
            if not f&g&z or not ~f&~g&z:
                z &= f^g
            if not f&~g&z or not ~f&g&z:
                z &= ~(f^g)
        if z == old or z.bit_count()<3:
            return z

def two_points():
    terms = Counter()
    for i,j in combinations(range(N),2):
        sep = [c for c in R if (c>>i ^ c>>j)&1]
        assert sep
        # Erasing a nonseparating row can only leave more constraints.
        for e in sep:
            rows = [c for c in sep if c != e]
            z = tighten(D,rows)
            terms[z.bit_count()] += 1
            assert z>>i & z>>j & 1
            if z.bit_count() <= 2:
                continue
            M = signed(rows)[:,list(bits(z))].copy()
            n = 0
            for k in range(z.bit_count()):
                n = reduce_at(M,n,k)
            assert n == z.bit_count()-1, (i,j,z)
    print("Two-point differences, sizes after closure", sorted(terms.items()), flush=True)

def disjoint():
    # Among disjoint active pairs take one of minimum sum of positions.
    order = sorted(range(nr), key=lambda k:(R[k].bit_count(), k))
    pos = {j:t for t,j in enumerate(order)}
    count = Counter()
    def solve(i,j,one):
        u,v = R[i],R[j]
        w = u|v
        minx = 1 if one else 2
        # Only rows meeting u or v can be active. An earlier disjoint
        # partner would contradict the choice of the pair (i,j).
        T = [(k,c&w,(pos[k]<pos[i] and not c&v) or (pos[k]<pos[j] and not c&u))
             for k,c in enumerate(R) if c&w and k!=i and k!=j]
        pure = [(k,t) for k,t,_ in T if not t&u or (not one and not t&v)]

        def check(z,s,p,e,F):
            # supp(m) within z and p within supp(d) within s.
            count["nodes"] += 1
            while True:
                x,y = s&u,s&v
                if x.bit_count()<minx or y.bit_count()<2 or p&~s or z.bit_count()<3:
                    return
                if x.bit_count()==minx:
                    p |= x
                if y.bit_count()==2:
                    p |= y
                option = 0
                for k,c,early in T:
                    t = c&s
                    if not t or t==s or k==e or c in F:
                        continue
                    small = t if t.bit_count()==1 else s^t if (s^t).bit_count()==1 else 0
                    if not small and t!=x and t!=y:
                        continue
                    # With the singleton nonzero this row is necessarily
                    # active. Reject it if balancing it contradicts the bounds.
                    required = t==x or t==y or (small & p)
                    nz = 0 if early else tighten(z, F+(c,))
                    allowed = (nz.bit_count()>=3 and not (p|small)&~nz and
                               (nz&x).bit_count()>=minx and (nz&y).bit_count()>=2)
                    if required or not allowed:
                        if e<0:
                            check(z,s,p,k,F)
                        if required:
                            if not allowed:
                                return
                            F += (c,)
                            z = nz
                            s &= z
                        else:
                            assert small
                            s &= ~small
                        break
                    option = small
                else:
                    if option:
                        check(z,s,p|option,e,F)
                        s &= ~option
                        continue
                    left = s&~p
                    if left:
                        q = left&-left
                        check(z,s,p|q,e,F)
                        s &= ~q
                        continue
                    # Exact d support. All rows that cannot balance must
                    # have d-sum zero. Test this homogeneous system for rank.
                    count["exact"] += 1
                    for erased in ([e] if e>=0 else [k for k,_,_ in T]+[-1]):
                        zero = [s]
                        for k,c,early in T:
                            if k != erased and (early or s&~tighten(z,F+(c,))):
                                zero.append(c)
                        B = np.array([[(c>>r)&1 for r in bits(s)] for c in zero], dtype=np.int64)
                        n = 0
                        for col in range(s.bit_count()):
                            n = reduce_at(B,n,col)
                        assert n==s.bit_count(), (i,j,erased,list(bits(s)),n)
                    return

        def peel(s,e):
            # A pure row hitting a wide side on just one possible
            # nonzero coordinate cannot balance if that coordinate is used.
            while True:
                if (s&v).bit_count()<2 or (not one and (s&u).bit_count()<2):
                    return
                for k,c in pure:
                    t = c&s
                    if k!=e and t and not (t&(t-1)):
                        if e<0:
                            peel(s,k)
                        s &= ~t
                        break
                else:
                    if not one:
                        check(w,s,0,e,(u,v))
                    else:
                        for a in bits(u):
                            mark = 1<<a
                            earlier = [k for k,c,low in T if low and k!=e and c&mark and not c&v]
                            if earlier and (e>=0 or len(earlier)>1):
                                continue
                            check(w,(s&v)|mark,mark,earlier[0] if earlier else e,(u,v))
                    return
        peel(w,-1)

    for i,j in combinations(range(nr),2):
        if R[i]&R[j]:
            continue
        count["pairs"] += 1
        assert sum(not r&(R[i]|R[j]) for r in R) >= 2
        solve(i,j,False)
        solve(i,j,True)
        solve(j,i,True)
    print("Disjoint verification", dict(count), flush=True)

if __name__=="__main__":
    repairs()
    intersecting()
    two_points()
    disjoint()
    print("PASS. Integer computation only. Not a Lean verdict.")
