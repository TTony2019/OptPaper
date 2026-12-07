import Mathlib.Tactic
import Foundation.SetValued.Resolvent
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_1

/-!
# Scalar multiple and identity plus scalar multiple
-/

open scoped Pointwise

variable {H : Type _} [AddCommGroup H] [Module ℝ H]

/-- The scalar multiple `(λ T)(x) = {λ • u | u ∈ T x}` of a set-valued operator. -/
def scalarMultipleOperator (lam : ℝ) (T : SetValuedOperator H H) : SetValuedOperator H H :=
  fun x => {lam • u | u ∈ T x}

/-- The operator `(I + λT)(x) = {x + λ • u | u ∈ T x}`. -/
recall SetValuedOperator.identityAddScaled
