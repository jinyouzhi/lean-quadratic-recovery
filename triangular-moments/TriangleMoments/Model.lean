import TriangleMoments.Tools.Windows
import TriangleMoments.Recovery

namespace TriangleMoments

/-! The admissibility constraints of the JT08 task by Amaori (formal solution by jinyouzhi),
with the short-window hypothesis exposed as a separate predicate. -/
noncomputable section
namespace Model
open Windows Finset
open scoped Classical

def Admissible (N : ℕ) (a : Seq) : Prop :=
 (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0 ∧
 (∀ d r l v : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ v → v ≤ N →
   let J := Icc l v
   |∑ j ∈ J.filter (fun j => j % d = r), a j| ≤
     256*Real.sqrt (1+(J.card:ℝ)/d)*Real.log N^2) ∧
 Windows.LogEnergy N a
end Model

namespace Moments
open Windows Finset
theorem total_eq (a : Signal) (N : ℕ) : triangular N a = S a N N := by
  simp only [triangular,S,min_self,min_eq_right (Nat.sub_le _ _),mul_sum]
end Moments
end

end TriangleMoments
