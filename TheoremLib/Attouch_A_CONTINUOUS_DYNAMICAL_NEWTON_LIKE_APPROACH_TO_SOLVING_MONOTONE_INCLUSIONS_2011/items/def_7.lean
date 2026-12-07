import Mathlib.Tactic
import Foundation.SetValued.Basic
import Foundation.Hilbert.WeakConvergence

namespace AttouchSvaiter2011

/-- Definition 3.12: weak--strong demiregularity of a set-valued operator. -/
def IsDemiregular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : SetValuedOperator H H) : Prop :=
  ∀ x z : ℕ → H, ∀ xbar zbar : H, (∀ n, z n ∈ T (x n)) →
    Filter.Tendsto (fun n => toWeakSpace ℝ H (x n)) Filter.atTop (nhds (toWeakSpace ℝ H xbar)) →
    Filter.Tendsto z Filter.atTop (nhds zbar) → Filter.Tendsto x Filter.atTop (nhds xbar)

end AttouchSvaiter2011
