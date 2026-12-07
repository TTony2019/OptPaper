import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_2

/-!
# Alternating inertial proximal point method
-/

open scoped Pointwise

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The alternating inertial proximal point method with fixed `λ > 0`. -/
structure AlternatingInertialPPM (T : SetValuedOperator H H) (lam : ℝ) where
  lam_pos : 0 < lam
  alpha : ℕ → ℝ
  alpha_nonneg : ∀ k, 0 ≤ alpha k
  J : H → H
  hJ : ∀ x, J x ∈ (lam • T).resolvent x
  x : ℕ → H
  x0 : H
  initial : x 0 = x0
  xbar : ℕ → H
  xbar_even : ∀ k, xbar (2 * k) = x (2 * k)
  xbar_odd : ∀ k, xbar (2 * k + 1) = x (2 * k + 1) + alpha (2 * k + 1) • (x (2 * k + 1) - x (2 * k))
  step : ∀ k, x (k + 1) = J (xbar k)
