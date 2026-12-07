import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1

/-- The quadratic lower bound in equation (23). -/
def HasStrongMinimum (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Phi : H → ℝ) (xStar : H) (mu : ℝ) : Prop :=
  ∀ x, Phi xStar + (mu / 2) * ‖x - xStar‖ ^ 2 ≤ Phi x
