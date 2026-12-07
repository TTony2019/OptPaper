import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2

open ERealFunction

/-- The dry-friction property for a convex friction potential. -/
structure HasDryFriction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (phi : H → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ phi
  continuous : Continuous phi
  minimum_at_zero : ∀ x, 0 ≤ phi x
  value_at_zero : phi 0 = 0
  interior_subdifferential : (0 : H) ∈ interior
    (subdifferential (fun x => (phi x : EReal)) 0)
