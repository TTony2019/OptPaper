import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.SetValued.Basic

namespace Guler1991

/-- An extended-real-valued function satisfying the Jensen convexity inequality. -/
def ConvexFunction {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (_ : Type*) (f : H → EReal) : Prop :=
  ∀ x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y

/-- The convex subdifferential of an extended-real-valued function. -/
def subdifferential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (_hproper : ERealFunction.IsProper f) (_hconvex : ConvexFunction ℝ f) : SetValuedOperator H H :=
  fun x ↦ {y | ∀ z, f z ≥ f x + (inner ℝ y (z - x) : ℝ)}

end Guler1991
