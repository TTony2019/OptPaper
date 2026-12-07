import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import Mathlib.Tactic

/-- The Ravine accelerated-gradient recurrence. -/
structure RAG (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (alpha step : ℝ) (gradient : H → H) where
  stepPositive : 0 < step
  y : ℕ → H
  w : ℕ → H
  recurrence : ∀ k : ℕ, 1 ≤ k →
    w k = y k - step • gradient (y k) ∧
    y (k + 1) = w k + (1 - alpha / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1))
