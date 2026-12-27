"""Independent rational checks of the small design examples."""
from fractions import Fraction as F
from random import Random
import unittest

import cut
import design32


class Moments(unittest.TestCase):
    def test_rounding_cells(self):
        for m in range(-9, 10):
            x = F(m) + F(1, 2)
            self.assertEqual(cut.rnd(x), m+1)
            self.assertEqual(cut.rnd(x-F(1, 997)), m)
            self.assertEqual(cut.rnd(x+F(1, 997)), m+1)

    def test_domains(self):
        for n, r in ((0, 0), (11, -1), (2, 3)):
            with self.assertRaises(ValueError):
                cut.weights(n, r)
        for q in (0, -1):
            with self.assertRaises(ValueError):
                cut.record([1], q)
        with self.assertRaises(TypeError):
            cut.record([0.125], F(1, 8))
        with self.assertRaises(KeyError):
            cut.decode({(3, 0): F(1)}, {}, F(1, 8))

    def test_nodes(self):
        for n in range(1, 20):
            for r in sorted({0, 1, n//8, n}):
                for k in range(n):
                    p = cut.row(n, k, r)
                    self.assertEqual(len(p), n-k+(r if k < r else 0))
                    for i in range(1, n-k+1):
                        x = F(2*i+k, 2*n)
                        y = F(0)
                        for c in reversed(p):
                            y = y*x+c
                        self.assertEqual(y, int(2*i+k <= n))

    def test_signals(self):
        rng = Random(73)
        for n in (1, 3, 5, 8, 16, 24):
            for r in sorted({0, 1, n//8}):
                w = cut.weights(n, r)
                self.assertEqual(len(w), n*(n+1)//2+r*r)
                a = [F(rng.randint(-8, 9), 7) for _ in range(n)]
                direct = sum(x*y for i, x in enumerate(a, 1)
                             for j, y in enumerate(a, 1) if i+j <= n)
                self.assertEqual(cut.target(a), direct)
                x = cut.moments(a, r)
                self.assertEqual(set(w), set(x))
                self.assertEqual(sum(w[j]*x[j] for j in w), direct)
                for q in (F(1, 3), F(1, 2**76)):
                    obs = cut.record(a, q, r)
                    v = cut.decode(w, obs, q)
                    self.assertLessEqual(abs(v-direct), cut.radius(w, q))

    def test_constants(self):
        for n in (8, 16, 32, 48):
            for r in range(n//8+1):
                upper = cut.radius(cut.weights(n, r), 1)
                if r == 0:
                    self.assertLessEqual(upper, 8**n)
                self.assertLessEqual(upper, 3*n*F(4, 5)**r*8**n)
                if 16*r <= n:
                    self.assertLessEqual(upper, 3*F(4, 5)**r*8**n)

    def test_unit_collision(self):
        for n in range(3, 19):
            m = (n+1)//4
            a = [int(m <= i < 2*m)-int(n-m < i <= n) for i in range(1, n+1)]
            d = [int(i <= m)-int(n-2*m < i <= n-m) for i in range(1, n+1)]
            for z, sign in ((a, 1), (d, -1)):
                z = [F(t, 2) for t in z]
                self.assertEqual(sum(z), 0)
                self.assertEqual(cut.target(z), sign*F(m*m, 4))
                self.assertTrue(all(v == 0 for v in cut.record(z, 1, 3).values()))

    def test_certificate32(self):
        self.assertEqual(design32.source(), design32.TABLE.read_text())
        w = design32.weights32()
        old = {(s, k) for k in range(32) for s in range(32-k)}
        self.assertEqual((len(w), len(w.keys()-old), len(old-w.keys())), (528, 81, 81))
        self.assertEqual(max(s for s, _ in w), 63)
        cap = sum(row[1] for row in design32.table())
        self.assertEqual(cap, 51666026283748295709)
        self.assertLessEqual(cut.radius(w, 1), 16*cap)
        self.assertLess(32*(65536*256*16*cap)**2, 8**64)
        self.assertEqual(8*32*(2*32)**32, 2**200)

    def test_design32_record(self):
        w = design32.weights32()
        q = F(1, 2**200)
        rng = Random(32)
        a = [F(rng.randint(-17, 17), 37) for _ in range(32)]
        y = design32.record32(a, q)
        # Sum the integer numerators first. The selected design may use
        # order 63 even at positive lags, outside the r=32 padded grid.
        nums = [int(t*37) for t in a]
        ref = {}
        for s, k in w:
            value = sum(nums[t] * nums[t+k] * (2+2*t+k)**s for t in range(32-k))
            den = 37**2 * 32 * 64**s
            ref[s, k] = (2*value*2**200 + den)//(2*den)
        self.assertEqual(y, ref)
        estimate = cut.decode(w, y, q)
        self.assertLessEqual(abs(estimate-cut.target(a)), cut.radius(w, q))

    def test_worst_case_is_not_pointwise(self):
        a = [0]*32
        a[0], a[-1] = 1, -1
        q = F(1, 2**200)
        y = cut.record(a, q)
        base = cut.decode(cut.weights(32), y, q)
        new = cut.decode(design32.weights32(), design32.record32(a, q), q)
        self.assertEqual(base, cut.target(a))
        self.assertNotEqual(new, cut.target(a))


if __name__ == "__main__":
    unittest.main()
