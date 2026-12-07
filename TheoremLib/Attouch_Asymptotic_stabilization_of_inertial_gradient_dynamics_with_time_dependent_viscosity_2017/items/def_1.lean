import Mathlib

open scoped Interval

/-- The integrating factor on `[t₀,∞)`, for continuous nonnegative damping. -/
noncomputable def integratingFactor (t₀ : ℝ) (γ : ℝ → ℝ)
    (_ : ContinuousOn γ (Set.Ici t₀)) (_ : ∀ t ≥ t₀, 0 ≤ γ t) : Set.Ici t₀ → ℝ :=
  fun t ↦ Real.exp (∫ τ in t₀..t.1, γ τ)
