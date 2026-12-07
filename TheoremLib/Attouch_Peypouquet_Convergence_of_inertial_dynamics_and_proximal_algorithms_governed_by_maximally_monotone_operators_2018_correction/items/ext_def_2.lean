import Mathlib

/-! Strong solutions of forward second-order Cauchy problems with a specified right-hand side. -/
structure StrongSecondOrderSolution (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℝ → H) (t0 : ℝ) (rhs : ℝ → H → H → H) (x0 v0 : H) : Prop where
  x_locally_absolutely_continuous : ∀ T > t0, AbsolutelyContinuousOnInterval x t0 T
  velocity_locally_absolutely_continuous : ∀ T > t0,
    AbsolutelyContinuousOnInterval (derivWithin x (Set.Ici t0)) t0 T
  equation_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t0)),
    DifferentiableWithinAt ℝ x (Set.Ici t0) t ∧
      HasDerivWithinAt (derivWithin x (Set.Ici t0))
        (rhs t (x t) (derivWithin x (Set.Ici t0) t)) (Set.Ici t0) t
  initial_position : x t0 = x0
  initial_velocity : HasDerivWithinAt x v0 (Set.Ici t0) t0
