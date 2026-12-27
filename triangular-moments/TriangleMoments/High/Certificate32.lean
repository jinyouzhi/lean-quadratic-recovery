import Mathlib

/-! An integer verifier for a 32-point design. Clearing the denominator 64^63
makes all 528 interpolation conditions finite equalities of integers. -/
namespace TriangleMoments.Design32

abbrev Entry := ℕ × ℤ

structure Row where
  den : ℕ
  cap : ℕ
  coeffs : List Entry
  deriving Inhabited

def orders (r : Row) := r.coeffs.map Prod.fst

def changes (k : ℕ) (r : Row) := ((orders r).filter fun s => 32 ≤ s+k).length

def cost (xs : List Entry) := (xs.map fun v => v.2.natAbs).sum

def integerValue (xs : List Entry) (x : ℕ) : ℤ :=
  (xs.map fun v => v.2 * (x:ℤ)^v.1 * (64:ℤ)^(63-v.1)).sum

def cutWeight (k i : ℕ) : ℕ :=
  if 2*i+k ≤ 32 then (if k=0 then 1 else 2) else 0

def checkRow (k : ℕ) (r : Row) : Bool :=
  decide (0 < r.den) && decide ((orders r).length = 32-k) && decide (orders r).Nodup &&
  (r.coeffs.all fun v => decide (v.1 ≤ 63)) &&
  decide (cost r.coeffs ≤ r.cap*r.den) &&
  ((List.range (32-k)).all fun t =>
    integerValue r.coeffs (2*(t+1)+k) ==
      (cutWeight k (t+1):ℤ) * r.den * 64^63)

end TriangleMoments.Design32
