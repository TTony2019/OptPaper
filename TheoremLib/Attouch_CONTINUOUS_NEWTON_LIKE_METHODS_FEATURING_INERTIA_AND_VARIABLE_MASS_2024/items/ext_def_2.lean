import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_1

namespace AttouchContinuousNewton

/-- Assumption 2: the damping and mass derivative are controlled by mass. -/
structure Assumption2 (ε α : ℝ → ℝ) : Prop where
  bounds : ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧
    (∀ t : ℝ, 0 ≤ t → |(deriv ε) t| ≤ c1 * (ε t)) ∧
    ∀ t : ℝ, 0 ≤ t → α t ≤ c2 * (ε t)

end AttouchContinuousNewton
