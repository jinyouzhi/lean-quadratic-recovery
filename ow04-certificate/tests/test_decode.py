"""Exact checks and regression cases for decode.py (Python 3.10 or later)."""
import hashlib
import json
import random
import re
import subprocess
import sys
import unittest
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import decode as d  # noqa: E402


def vector(entries):
    return tuple(entries.get(i, 0) for i in range(d.N))


def erase(readings, e):
    return readings[:e] + (None,) + readings[e + 1:]


class TestDecode(unittest.TestCase):
    def test_cliques_and_table(self):
        cliques = set(d._cliques())
        self.assertEqual(len(cliques), 21702)
        self.assertEqual(Counter(map(len, cliques)),
                         {0: 1, 1: 184, 2: 1978, 3: 6774, 4: 7783, 5: 3879, 6: 966, 7: 129, 8: 8})
        for c in cliques:
            for a in c:
                for b in c:
                    self.assertTrue(d.MASKS[a] & d.MASKS[b])
        self.assertEqual(d.ROWS[-3:], ((20, 29, 31), (29, 50), (37, 53)))
        # Independent extraction of the table from the CLI statement.
        text = (ROOT / "target.txt").read_text(encoding="utf8")
        self.assertEqual(hashlib.sha256(text.encode()).hexdigest(),
                         "4fe0c2e24ba2914020a9edb8d2a502769403734c594dfdf2e14087df122f024a")
        n = int(re.search(r"tape : ℕ := (\d+)", text)[1])
        raw = [tuple(j for j in range(171) if any(
            (n >> (48*j + 8*k)) % 256 == i + 1 for k in range(6)))
               for i in range(175) if i not in {30, 37, 47, 103, 121, 173}]
        extra = re.search(r"let H₀ : [^=]+= \{(.*?)\}\n", text)[1]
        raw += [tuple(sorted(map(int, re.findall(r"\d+", row))))
                for row in re.findall(r"\{(.*?)\}", extra)]
        self.assertEqual(tuple(raw), d.ROWS[:-3])

    def test_every_erasure(self):
        # Cover all 184 + 186 + 193 + 184 possible erased labels, including check rows.
        rng = random.Random(426)
        dense = tuple(F(rng.randint(1, 200), rng.randint(1, 97)) for _ in range(d.N))
        skew = vector({0: F(41, 3), 170: F(5, 7)})
        for mode, n in d.LENGTH.items():
            x = dense if mode == "original" else skew
            r = d.measure(x, mode)
            self.assertEqual(d.decode(r, mode), (x,))
            for e in range(n):
                with self.subTest(mode=mode, erased=e):
                    self.assertEqual(d.decode(erase(r, e), mode), (x,))

    def test_singletons(self):
        c = F(7, 11)
        x = vector({127: c})
        all_impulses = {vector({i: c}) for i in range(d.N)}
        for e in (None, 5):
            r = d.measure(x)
            self.assertEqual(set(d.decode(r if e is None else erase(r, e))), all_impulses)
        for mode in ("ramps", "binary", "joint"):
            r = d.measure(x, mode)
            for e in (0, 182, len(r) - 1):
                self.assertEqual(d.decode(erase(r, e), mode), (x,))

    def test_swaps_zeros_and_huge_integers(self):
        for i, j in ((0, 1), (29, 50), (90, 170)):
            x = vector({i: 10**82 + 1, j: F(1, 10**64 + 3)})
            v = vector({j: x[i], i: x[j]})
            self.assertEqual(set(d.decode(erase(d.measure(x), 12))), {x, v})
            t = vector({i: 1, j: 1})
            self.assertEqual(d.decode(erase(d.measure(t), 12)), (t,))
        for mode in d.LENGTH:
            x = vector({})
            self.assertEqual(d.decode(erase(d.measure(x, mode), 15), mode), (x,))

    def test_negative_and_exact_zero_rows(self):
        # Force a large set of simultaneous strict negatives, then exact ties.
        for x in (vector({31: 41, 120: 7, 170: 9}), vector({31: 16, 120: 7, 170: 9})):
            self.assertLessEqual(min(d._signed(x)), 0)
            for e in (0, 29, 89, 170, 171, 182):
                self.assertEqual(d.decode(erase(d.measure(x), e)), (x,))

    def test_impossible_and_bad_data(self):
        self.assertEqual(d.decode((F(2),) + (0,) * 183), ())
        self.assertEqual(d.decode((1,) + (0,) * 183), ())
        self.assertEqual(d.decode((0,) * 185 + (1,), "ramps"), ())
        with self.assertRaises(TypeError):
            d.decode((1.0,) * 184)
        with self.assertRaises(ValueError):
            d.measure((-1,) * d.N)
        for data in ((-1,) * 184, (0,) * 185, (None,) * 184):
            with self.assertRaises(ValueError):
                d.decode(data)
        with self.assertRaises(ValueError):
            d.decode((), "other")

    def test_joint(self):
        x = vector({20: F(1, 3), 29: 3, 50: 4, 53: 8, 159: F(20, 7)})
        y = d.measure(x, "joint")
        self.assertEqual(d.decode(y, "joint"), (x,))
        for e in (None, 8, 179, 181, 182, 183):
            r = y if e is None else erase(y, e)
            self.assertEqual(d.decode(r, "joint"), (x,))
        a, b = y[-1]
        self.assertEqual(d.decode(y[:-1] + ((a, -b),), "joint"), ())
        self.assertEqual(d.decode(y[:-1] + ((a, b+1),), "joint"), ())
        with self.assertRaises(ValueError):
            d.decode(y[:-1] + (a,), "joint")
        with self.assertRaises(ValueError):
            d.decode(y[:-2] + (None, None), "joint")
        data = [str(t) for t in y[:-3]] + [[str(t),str(u)] for t,u in y[-3:]]
        text = subprocess.check_output([sys.executable, str(ROOT / "decode.py"), "--mode", "joint"],
                                       text=True, input=json.dumps(data))
        self.assertEqual(json.loads(text), [[str(t) for t in x]])

    def test_cli(self):
        x = vector({2: 5, 81: F(8, 5), 120: 3})
        data = [str(v) if v is not None else None for v in erase(d.measure(x, "binary"), 191)]
        text = subprocess.check_output([sys.executable, str(ROOT / "decode.py"), "--mode", "binary"],
                                       text=True, input=json.dumps(data))
        self.assertEqual(json.loads(text), [[str(t) for t in x]])


if __name__ == "__main__":
    unittest.main()
