import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1

open ERealFunction

namespace AttouchFadiliKungurtsevHessianDamping2023

/-- The first-order Cauchy system (4) for explicit generalized Hessian damping. -/
def IsExplicitPerturbedCauchySolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β t₀ : ℝ) (f : H → EReal) (e x y dx dy : ℝ → H) (x₀ y₀ : H) : Prop :=
  0 ≤ α ∧ 0 < β ∧ 0 < t₀ ∧ IsGamma0 f ∧
  x₀ ∈ ERealFunction.dom f ∧ x t₀ = x₀ ∧ y t₀ = y₀ ∧
  ∀ t ∈ Set.Ici t₀,
    HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
    HasDerivWithinAt y (dy t) (Set.Ici t₀) t ∧
    (∃ ξ ∈ subdifferential f (x t),
      dx t + β • (ξ + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0) ∧
    dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0

end AttouchFadiliKungurtsevHessianDamping2023
