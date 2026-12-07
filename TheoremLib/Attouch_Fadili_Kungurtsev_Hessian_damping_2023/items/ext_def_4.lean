import Foundation.Analysis.ExtendedRealFunctions

namespace AttouchFadiliKungurtsevHessianDamping2023

/-- The generic infimum-equality formula used by the existing convergence proofs. -/
def minimizers {H R : Type*} [ConditionallyCompleteLattice R] (f : H → R) : Set H :=
  {x | f x = sInf (Set.range f)}

/-- The paper's minimizer set for objectives valued in `ℝ ∪ {+∞}`. -/
def extendedRealMinimizers {H : Type*}
    (f : {f : H → EReal // ∀ x, f x ≠ ⊥}) : Set H :=
  minimizers f.val

/-- Strong convexity expressed through convexity after subtracting the quadratic term. -/
def IsStronglyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (μ : ℝ) : Prop := 0 < μ ∧
  ∀ (x y : H) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤
      a * f x + b * f y - μ / 2 * a * b * ‖x - y‖ ^ 2

/-- Strong convexity of an `ℝ ∪ {+∞}`-valued objective, using the epigraph of
the objective minus the quadratic. -/
def IsERealStronglyConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : {f : H → EReal // ∀ x, f x ≠ ⊥}) (μ : ℝ) : Prop :=
  0 < μ ∧ Convex ℝ (ERealFunction.epigraph fun x => f.val x - (μ / 2 * ‖x‖ ^ 2 : ℝ))

end AttouchFadiliKungurtsevHessianDamping2023
