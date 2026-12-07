import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_1

namespace AttouchContinuousNewton

/-- The scalar quadratic VM-DIN-AVD model with curvature `λ > 0`. -/
def Q1VMDINAVD (ε α : ℝ → ℝ) (β lam : ℝ) (hLam : 0 < lam) (x : ℝ → ℝ) : Prop :=
  let _ := hLam
  ∀ ⦃t : ℝ⦄, 0 ≤ t →
    ε t * deriv (deriv x) t + (α t + β * lam) * deriv x t + lam * x t = 0

end AttouchContinuousNewton
