import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_3

open ERealFunction

namespace AttouchFadiliKungurtsevHessianDamping2023

/-- The first-order Cauchy system (13) for implicit generalized Hessian damping. -/
def IsImplicitPerturbedCauchySolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β dβ : ℝ → ℝ) (f : H → EReal) (e x y dx dy : ℝ → H)
    (x₀ y₀ : H) (t₀ : ℝ) : Prop :=
  IsGamma0 f ∧ y₀ ∈ ERealFunction.dom f ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧
  ∀ t ∈ Set.Ici t₀,
    0 ≤ α t ∧ 0 < β t ∧
    HasDerivWithinAt β (dβ t) (Set.Ici t₀) t ∧
    HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
    HasDerivWithinAt y (dy t) (Set.Ici t₀) t ∧
    dx t + (1 / β t) • x t - (1 / β t) • y t = 0 ∧
    ∃ ξ ∈ subdifferential f (y t),
      dy t + β t • (ξ + e t) +
        ((1 - α t * β t + dβ t) / β t) • (x t - y t) = 0

end AttouchFadiliKungurtsevHessianDamping2023
