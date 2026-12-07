import Mathlib

/-- A classical second-order trajectory with prescribed Cauchy data. -/
structure ClassicalCauchyTrajectory (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 : ℝ) (force : ℝ → H → H → H) (x0 x1 : H) where
  x : ℝ → H
  velocity : ℝ → H
  acceleration : ℝ → H
  positionDerivative : ∀ t, t0 ≤ t → HasDerivAt x (velocity t) t
  velocityDerivative : ∀ t, t0 ≤ t → HasDerivAt velocity (acceleration t) t
  satisfies : ∀ t, t0 ≤ t → acceleration t + force t (x t) (velocity t) = 0
  initialPosition : x t0 = x0
  initialVelocity : velocity t0 = x1
