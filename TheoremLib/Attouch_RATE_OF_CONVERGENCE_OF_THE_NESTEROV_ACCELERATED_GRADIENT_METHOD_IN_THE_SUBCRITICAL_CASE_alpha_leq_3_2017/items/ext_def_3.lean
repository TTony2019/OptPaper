import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1

/-- A classical solution of AVD on the forward time interval. -/
structure ClassicalAVDSolution (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H) (alpha t0 : ℝ) where
  x : ℝ → H
  velocity : ℝ → H
  acceleration : ℝ → H
  t0_pos : 0 < t0
  twice_continuously_differentiable : ContDiffOn ℝ 2 x (Set.Ici t0)
  velocity_is_deriv : ∀ t ∈ Set.Ici t0, HasDerivWithinAt x (velocity t) (Set.Ici t0) t
  acceleration_is_deriv :
    ∀ t ∈ Set.Ici t0, HasDerivWithinAt velocity (acceleration t) (Set.Ici t0) t
  gradPhi_isGradient : ∀ t ∈ Set.Ici t0, HasGradientAt Phi (gradPhi (x t)) (x t)
  equation : ∀ t ∈ Set.Ici t0, acceleration t + (alpha / t) • velocity t + gradPhi (x t) = 0

/-- A classical solution of the AVD equation with forcing term `g`. -/
structure PerturbedAVDSolution (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H) (g : ℝ → H) (alpha t0 : ℝ) where
  x : ℝ → H
  velocity : ℝ → H
  acceleration : ℝ → H
  t0_pos : 0 < t0
  twice_continuously_differentiable : ContDiffOn ℝ 2 x (Set.Ici t0)
  velocity_is_deriv : ∀ t ∈ Set.Ici t0, HasDerivWithinAt x (velocity t) (Set.Ici t0) t
  acceleration_is_deriv :
    ∀ t ∈ Set.Ici t0, HasDerivWithinAt velocity (acceleration t) (Set.Ici t0) t
  gradPhi_isGradient : ∀ t ∈ Set.Ici t0, HasGradientAt Phi (gradPhi (x t)) (x t)
  equation : ∀ t ∈ Set.Ici t0, acceleration t + (alpha / t) • velocity t + gradPhi (x t) = g t
