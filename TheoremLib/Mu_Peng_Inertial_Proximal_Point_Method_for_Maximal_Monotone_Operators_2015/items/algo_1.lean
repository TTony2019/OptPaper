import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_2

/-!
# Proximal point method
-/

open scoped Pointwise

variable {H : Type _} [AddCommGroup H] [Module ℝ H]

/-- The proximal point method with variable positive parameters `λ_k`:
`x_(k+1) = J_(λ_k T)(x_k)`. -/
structure ProximalPointMethod (T : SetValuedOperator H H) where
  lam : ℕ → ℝ
  lam_pos : ∀ k, 0 < lam k
  J : ℕ → H → H
  hJ : ∀ k x, J k x ∈ (lam k • T).resolvent x
  x : ℕ → H
  step : ∀ k, x (k + 1) = J k (x k)

/-- The constant-parameter specialization `x_(k+1) = J_(λT)(x_k)`. -/
structure ConstantProximalPointMethod (T : SetValuedOperator H H) (lam : ℝ) where
  lam_pos : 0 < lam
  J : H → H
  hJ : ∀ x, J x ∈ (lam • T).resolvent x
  x : ℕ → H
  step : ∀ k, x (k + 1) = J (x k)
