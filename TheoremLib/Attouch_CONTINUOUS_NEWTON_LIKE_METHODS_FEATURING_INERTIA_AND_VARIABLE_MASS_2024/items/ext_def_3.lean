import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_1

namespace AttouchContinuousNewton

/-- Assumption 3: Assumption 1 and subexponential controls on both decays. -/
structure Assumption3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) : Prop where
  assumption1 : Assumption1 f grad α ε
  bounds : ∃ c1 c2 : ℝ, 0 ≤ c1 ∧ 0 ≤ c2 ∧
    (∀ t : ℝ, 0 ≤ t → |(deriv ε) t| ≤ c1 * (ε t)) ∧
    ∀ t : ℝ, 0 ≤ t → |(deriv α) t| ≤ c2 * (α t)

end AttouchContinuousNewton
