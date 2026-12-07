import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_1

open ERealFunction

/-- The quantitative dry-friction property with radius `r`. -/
structure HasDryFrictionAtRadius {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (phi : H → ℝ) (r : ℝ) : Prop extends HasDryFriction phi where
  ball_subset : (Metric.ball (0 : H) r : Set H) ⊆
    subdifferential (fun x => (phi x : EReal)) 0
