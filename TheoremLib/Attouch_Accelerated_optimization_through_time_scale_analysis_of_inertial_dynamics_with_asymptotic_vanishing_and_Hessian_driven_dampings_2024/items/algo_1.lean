import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import Mathlib.Tactic

/-- The Nesterov accelerated-gradient recurrence. -/
structure NAG (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (alpha step : ℝ) (gradient : H → H) where
  stepPositive : 0 < step
  x : ℕ → H
  y : ℕ → H
  recurrence : ∀ k : ℕ, 1 ≤ k →
    y k = x k + (1 - alpha / (k : ℝ)) • (x k - x (k - 1)) ∧
    x (k + 1) = y k - step • gradient (y k)
