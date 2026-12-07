import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1

namespace AttouchChbaniRiahi2019

/-- The strengthened damping-growth condition `(H)⁺_{γ,β}`. -/
def HGammaBetaPlus (t0 : ℝ) (γ β : ℝ → ℝ) : Prop :=
  H0 t0 γ ∧ (∀ t ≥ t0, 0 < γ t) ∧ (∀ t ≥ t0, 0 < β t) ∧
  ∃ t1 ≥ t0, ∃ ρ > 0, ∀ t ≥ t1, ∃ dβ : ℝ,
    HasDerivWithinAt β dβ (Set.Ici t0) t ∧
      Gamma t0 γ t * dβ + β t * (2 * γ t * Gamma t0 γ t - 3) ≤ -ρ * β t

end AttouchChbaniRiahi2019
