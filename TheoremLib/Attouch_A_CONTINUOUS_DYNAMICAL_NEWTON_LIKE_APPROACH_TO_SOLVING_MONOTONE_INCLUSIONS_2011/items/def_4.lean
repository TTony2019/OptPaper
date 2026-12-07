import Mathlib.Tactic

namespace AttouchSvaiter2011

/-- The auxiliary variable (z=x+\lambda^{-1}v). -/
noncomputable def auxiliaryZ {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (lambda : ℝ → ℝ)
    (hlambda : ∀ t, 0 ≤ t → 0 < lambda t)
    (x v : ℝ → H) : ℝ → H := fun t => x t + (lambda t)⁻¹ • v t

end AttouchSvaiter2011
