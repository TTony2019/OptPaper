import Mathlib

/-!
# Distance to a set and positive part

The two elementary scalar quantities used in the level-set formulation.
-/

noncomputable section

namespace OsherSethian1988

universe u

/-- For a point `x` and a nonempty set `A` in a finite-dimensional real
inner-product space, `distanceToSet x A hA` is
`inf {‖x - a‖ | a ∈ A}`. -/
def distanceToSet
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (x : E) (A : Set E) (_hA : A.Nonempty) : ℝ :=
  Metric.infDist x A

/-- The positive part `r₊ = max r 0` of a real scalar. -/
def positivePart (r : ℝ) : ℝ :=
  max r 0

end OsherSethian1988
