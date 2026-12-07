import Mathlib

namespace AttouchComplexity

/-- Data defining the potential and its gradient in the AVD dynamics. -/
structure AVDProblem (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  f : H → ℝ
  grad : H → H

/-- `P.grad` is the Hilbert-space gradient of `P.f`. -/
def HasGradient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    (P : AVDProblem H) : Prop :=
  Differentiable ℝ P.f ∧ ∀ z w, fderiv ℝ P.f z w = inner ℝ (P.grad z) w

/-- A solution trajectory of `(AVD)_α` on the half-line beginning at `t0`. -/
def IsAVDTrajectory {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    (P : AVDProblem H) (α t0 : ℝ) (x v a : ℝ → H) : Prop :=
  HasGradient P ∧ 0 < t0 ∧
    (∀ t, t0 ≤ t → HasDerivAt x (v t) t) ∧
    (∀ t, t0 ≤ t → HasDerivAt v (a t) t) ∧
    ∀ t, t0 ≤ t → a t + (α / t) • v t + P.grad (x t) = 0

end AttouchComplexity
