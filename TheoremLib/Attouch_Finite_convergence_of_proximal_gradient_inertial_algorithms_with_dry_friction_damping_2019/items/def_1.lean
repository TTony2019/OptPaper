import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_lem_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_7

open scoped InnerProductSpace

open ERealFunction

namespace Attouch2019

/-- The dry-friction property `(DF)_r` for a normalized continuous convex potential
on a real Hilbert space. The ball inclusion implies that zero minimizes the potential. -/
structure HasDryFriction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (subd : H → Set H) (r : ℝ) : Prop where
  subd_eq : subd = subdifferential φ
  radius_pos : 0 < r
  ball_subset : Metric.ball 0 r ⊆ subdifferential φ 0
  complete : CompleteSpace H
  convex : ConvexOn ℝ Set.univ φ
  continuous : Continuous φ
  zero_value : φ 0 = 0

end Attouch2019
