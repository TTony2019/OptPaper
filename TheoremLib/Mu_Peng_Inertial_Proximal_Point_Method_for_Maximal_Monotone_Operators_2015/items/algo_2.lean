import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_2

/-!
# Inertial proximal point method
-/

open scoped Pointwise

variable {H : Type _} [AddCommGroup H] [Module ℝ H]

/-- The inertial proximal point method
`x_(k+1) = J_(λ_k T) (x_k + α_k • (x_k - x_(k-1)))`. The update is stated for
`k + 1`, avoiding a predecessor at `0`. -/
structure InertialProximalPointMethod (T : SetValuedOperator H H) where
  lam : ℕ → ℝ
  lam_pos : ∀ k, 0 < lam k
  alpha : ℕ → ℝ
  alpha_nonneg : ∀ k, 0 ≤ alpha k
  J : ℕ → H → H
  hJ : ∀ k x, J k x ∈ (lam k • T).resolvent x
  x : ℕ → H
  step : ∀ k, x (k + 2) = J (k + 1) (x (k + 1) + alpha (k + 1) • (x (k + 1) - x k))
