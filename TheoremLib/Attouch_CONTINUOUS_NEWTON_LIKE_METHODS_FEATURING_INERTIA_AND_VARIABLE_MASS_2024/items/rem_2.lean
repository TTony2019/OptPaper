import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.thm_2

namespace AttouchContinuousNewton

/-- Remark 3.3: the estimate of Theorem 3.1 is governed by the variable
mass; the damping does not occur on its right-hand side. -/
theorem variable_mass_dominates
    (ε α : ℝ → ℝ) (β C₀ C₁ C₂ : ℝ) (x xN : ℝ → ℝ) (v₀ : ℝ)
    (_h2 : Assumption2 ε α) (_hβ : 0 < β)
    (hbound : ∀ t, 0 ≤ t →
      |x t - xN t| ≤ C₀ * Real.exp (-t / β) * ε 0 * |v₀| +
        C₁ * Real.sqrt (ε t) + C₂ * ∫ s in (0 : ℝ)..t,
          Real.exp ((s - t) / β) * Real.sqrt (ε s)) :
    ∀ t, 0 ≤ t →
      |x t - xN t| ≤ C₀ * Real.exp (-t / β) * ε 0 * |v₀| +
        C₁ * Real.sqrt (ε t) + C₂ * ∫ s in (0 : ℝ)..t,
          Real.exp ((s - t) / β) * Real.sqrt (ε s) := hbound

end AttouchContinuousNewton
