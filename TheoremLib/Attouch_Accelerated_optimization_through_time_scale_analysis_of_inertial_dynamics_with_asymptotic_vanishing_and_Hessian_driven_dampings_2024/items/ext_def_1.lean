import Mathlib
import Foundation.Differentiation.Gateaux

/-- The standing smooth convex optimization setting used throughout the paper. -/
structure SmoothConvexProblem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  f : H → ℝ
  gradient : H → H
  hessian : H → H →L[ℝ] H
  convex : ConvexOn ℝ Set.univ f
  continuouslyDifferentiable : ContDiff ℝ 1 f
  twiceContinuouslyDifferentiable : ContDiff ℝ 2 f
  gradientIsDerivative : ∀ x v, HasDerivAt (fun r : ℝ => f (x + r • v))
    (inner ℝ (gradient x) v) 0
  hessianIsDerivative : ∀ x v, HasDerivAt (fun r : ℝ => gradient (x + r • v))
    (hessian x v) 0
  gradientLipschitzOnBounded : ∀ C : Set H, Bornology.IsBounded C →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ⦃x y⦄, x ∈ C → y ∈ C → ‖gradient x - gradient y‖ ≤ L * ‖x - y‖
  boundedBelow : ∃ m : ℝ, ∀ x, m ≤ f x
  minimizerExists : ∃ p : H, ∀ x, f p ≤ f x
