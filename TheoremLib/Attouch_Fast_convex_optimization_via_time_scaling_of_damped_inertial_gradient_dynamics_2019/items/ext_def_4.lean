import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1

namespace AttouchChbaniRiahi2019

open Filter

def H1 (t0 α : ℝ) : Prop :=
  1 < α ∧ 0 < t0 ∧ ∀ t : Set.Ici t0, (α / t) * (t / (α - 1)) ≤ 3 / 2
def H1Plus (t0 α : ℝ) : Prop :=
  1 < α ∧ 0 < t0 ∧ Filter.limsup
    (fun t : Set.Ici t0 => (α / t) * (t / (α - 1))) atTop < 3 / 2
def H2 (t0 α : ℝ) (γ β : ℝ → ℝ) : Prop :=
  1 < α ∧ 0 < t0 ∧ (∀ t : Set.Ici t0, γ t = α / t) ∧
    (∀ t : Set.Ici t0, 0 < β t) ∧
    ∀ t ≥ t0, ∃ dβ : ℝ, HasDerivWithinAt β dβ (Set.Ici t0) t ∧
      t * dβ ≤ (α - 3) * β t
def H2Plus (t0 α : ℝ) (γ β : ℝ → ℝ) : Prop :=
  1 < α ∧ 0 < t0 ∧ (∀ t ≥ t0, γ t = α / t) ∧ (∀ t ≥ t0, 0 < β t) ∧
    (∃ t1 ≥ t0, ∀ t ≥ t1, DifferentiableWithinAt ℝ β (Set.Ici t0) t) ∧
    Filter.limsup
      (fun t : ℝ => (↑(t * derivWithin β (Set.Ici t0) t / β t) : EReal)) atTop <
      (↑(α - 3) : EReal)

end AttouchChbaniRiahi2019
