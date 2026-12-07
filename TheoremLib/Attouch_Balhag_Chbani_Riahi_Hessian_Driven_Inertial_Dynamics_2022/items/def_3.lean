import Mathlib

namespace AttouchBalhagChbaniRiahi2022

/-- The integrating factor `p_γ(t) = exp (∫_{t₀}^t γ)`. -/
noncomputable def pGamma (t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ u in t₀..t, γ u)

end AttouchBalhagChbaniRiahi2022
