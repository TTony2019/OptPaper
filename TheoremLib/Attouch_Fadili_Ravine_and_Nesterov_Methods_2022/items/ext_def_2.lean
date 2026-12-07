import Mathlib

/-- A real-valued function is `μ`-strongly convex when its quadratic shift is convex. -/
def IsStronglyConvex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : ℝ) (f : H → ℝ) : Prop :=
  0 < μ ∧ ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * ‖x‖ ^ 2)
