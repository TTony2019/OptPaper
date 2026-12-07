import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_4
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_5

/-!
# Operator inclusion problem
-/

open SetValuedOperator

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The solution set of the operator inclusion problem `0 ∈ T x`, denoted `T⁻¹(0)` in the
paper. -/
def operatorInclusionSolutions (T : SetValuedOperator H H) : Set H :=
  SetValuedOperator.zeros T

/-- Membership in the solution set is exactly the inclusion `0 ∈ T x`. -/
theorem mem_operatorInclusionSolutions_iff (T : SetValuedOperator H H) (x : H) :
    x ∈ operatorInclusionSolutions T ↔ (0 : H) ∈ T x := by
  rfl
