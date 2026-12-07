import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_1

namespace AttouchContinuousNewton

/-- Assumption 4, ensuring positivity of the Liouville--Green coefficient. -/
structure Assumption4 (α ε : ℝ → ℝ) (β lam : ℝ) : Prop where
  alpha_three_times_continuously_differentiable : ContDiff ℝ 3 α
  epsilon_three_times_continuously_differentiable : ContDiff ℝ 3 ε
  epsilon_zero_bound : ∀ t, 0 ≤ t → ε 0 < (β * lam)^2 / (2 * |deriv α t| + 4 * lam)

end AttouchContinuousNewton
