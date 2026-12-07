import Mathlib.Tactic
import Foundation.Hilbert.WeakConvergence
namespace AttouchFadiliKungurtsevHessianDamping2023
/-- A weak sequential cluster point along times tending to infinity. -/
def IsWeakSequentialClusterPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : ℝ → H) (xbar : H) : Prop :=
  ∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n => toWeakSpace ℝ H (x (t n))) Filter.atTop
      (nhds (toWeakSpace ℝ H xbar))

/-- Foundation's bounded weak-subsequence theorem is the canonical compactness result. -/
recall bounded_sequence_has_weakly_convergent_subsequence
end AttouchFadiliKungurtsevHessianDamping2023
