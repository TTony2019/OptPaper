import Mathlib
import Foundation.SetValued.Basic
import Foundation.Differentiation.Gateaux

namespace BurkeVariableMetric

/-- Set-valued Lipschitz continuity at a point, as in Definition 1. -/
def SetValuedLipschitzAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Psi : SetValuedOperator E E) (wbar : E) (alpha : ℝ) : Prop :=
  0 ≤ alpha ∧ (Psi wbar).Nonempty ∧ ∃ tau : ℝ, 0 < tau ∧
    ∀ w, ‖w - wbar‖ ≤ tau → ∀ z ∈ Psi w, ∃ zbar ∈ Psi wbar,
      ‖z - zbar‖ ≤ alpha * ‖w - wbar‖

/-- Set-valued differentiability at a point with a singleton value. -/
def SetValuedDifferentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Psi : SetValuedOperator E E) (wbar : E) : Prop :=
  ∃ zbar : E, Psi wbar = {zbar} ∧ ∃ J : E →L[ℝ] E,
    ∀ eps : ℝ, 0 < eps → ∃ tau : ℝ, 0 < tau ∧ ∀ w z,
      0 < ‖w - wbar‖ → ‖w - wbar‖ ≤ tau → (Psi w).Nonempty ∧
        (z ∈ Psi w → ‖z - zbar - J (w - wbar)‖ ≤ eps * ‖w - wbar‖)

/-- The quadratic growth condition of Definition 1. -/
def SetValuedQuadraticGrowthAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Psi : SetValuedOperator E E) (wbar : E) : Prop :=
  SetValuedDifferentiableAt Psi wbar ∧ ∃ zbar : E, ∃ J : E →L[ℝ] E, ∃ c tau : ℝ,
    0 ≤ c ∧ 0 < tau ∧ Psi wbar = {zbar} ∧ ∀ w z,
      ‖w - wbar‖ ≤ tau → z ∈ Psi w →
        ‖z - zbar - J (w - wbar)‖ ≤ c * ‖w - wbar‖ ^ 2

end BurkeVariableMetric
