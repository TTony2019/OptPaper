import Mathlib

/-- The integrating factor `p(t) = exp (∫_{t₀}^t γ)`. -/
noncomputable def dampingIntegratingFactor (t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) (_ht : t₀ ≤ t) : ℝ :=
  Real.exp (∫ s in t₀..t, γ s)
