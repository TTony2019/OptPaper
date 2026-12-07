import Mathlib

namespace AttouchContinuousNewton

/-- Assumption 1: a smooth coercive function, strong convexity on bounded
sets, and the stated regularity and monotonicity of `α` and `ε`. -/
structure Assumption1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  twice_continuously_differentiable : ContDiff ℝ 2 f
  grad_is_gradient : ∀ x v : E,
    HasDerivAt (fun t : ℝ => f (x + t • v)) (inner ℝ (grad x) v) 0
  coercive : ∀ M : ℝ, Bornology.IsBounded {y : E | f y ≤ M}
  strongly_convex_on_bounded : ∀ K : Set E, Bornology.IsBounded K →
    ∃ μ : ℝ, 0 < μ ∧ ∀ y₁ ∈ K, ∀ y₂ ∈ K,
      μ * ‖y₁ - y₂‖^2 ≤ inner ℝ (grad y₁ - grad y₂) (y₁ - y₂)
  alpha_antitone : AntitoneOn α (Set.Ici 0)
  alpha_nonnegative : ∀ t, 0 ≤ t → 0 ≤ α t
  alpha_differentiable : DifferentiableOn ℝ α (Set.Ici 0)
  epsilon_positive : ∀ t, 0 ≤ t → 0 < ε t
  epsilon_antitone : AntitoneOn ε (Set.Ici 0)
  epsilon_twice_continuously_differentiable : ContDiffOn ℝ 2 ε (Set.Ici 0)
  epsilon_second_derivative_bounded : ∃ C : ℝ, ∀ t, 0 ≤ t → |deriv (deriv ε) t| ≤ C
  epsilon_zero_positive : 0 < ε 0
  epsilon_deriv_zero_nonpositive : deriv ε 0 ≤ 0
  alpha_zero_nonnegative : 0 ≤ α 0

end AttouchContinuousNewton
