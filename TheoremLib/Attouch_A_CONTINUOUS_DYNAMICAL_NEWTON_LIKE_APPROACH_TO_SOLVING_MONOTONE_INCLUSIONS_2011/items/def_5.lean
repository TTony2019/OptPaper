import Mathlib.Tactic
import Foundation.SetValued.Basic

open scoped InnerProductSpace

/-! The zero set is canonically `SetValuedOperator.zeros`. -/
recall SetValuedOperator.zeros

namespace AttouchSvaiter2011

/-- The three Lyapunov functions of (59)--(61). -/
noncomputable def lyapunovG {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (T : SetValuedOperator H H) (xhat : H) (hxhat : 0 ∈ T xhat) (lambda : ℝ → ℝ)
    (x v : ℝ → H) : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x t - xhat + (lambda t)⁻¹ • v t‖ ^ 2
noncomputable def lyapunovH {H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    (T : SetValuedOperator H H) (xhat : H) (hxhat : 0 ∈ T xhat) (lambda : ℝ → ℝ)
    (x v : ℝ → H) : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖(lambda t) • (x t - xhat) + v t‖ ^ 2
noncomputable def lyapunovU {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : SetValuedOperator H H) (xhat : H) (hxhat : 0 ∈ T xhat) (lambda : ℝ → ℝ)
    (x v : ℝ → H) : ℝ → ℝ := fun t =>
  (1 / 2 : ℝ) * ‖x t - xhat‖ ^ 2 + (lambda t)⁻¹ * ⟪x t - xhat, v t⟫_ℝ

end AttouchSvaiter2011
