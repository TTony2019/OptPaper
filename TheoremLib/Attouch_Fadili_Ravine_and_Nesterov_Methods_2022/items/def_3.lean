import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Analysis.Semicontinuity

/-- Convexity for extended-real-valued functions, with real weights embedded in `EReal`. -/
def IsERealConvex {H : Type*} [AddCommMonoid H] [Module ℝ H] (g : H → EReal) : Prop :=
  ∀ x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    g (a • x + b • y) ≤ (a : EReal) * g x + (b : EReal) * g y

/-- Assumption (H) for the composite objective `θ = f + g`. -/
structure CompositeAssumption (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  f : H → ℝ
  g : H → EReal
  L : ℝ
  L_nonneg : 0 ≤ L
  grad : H → H
  g_proper : ERealFunction.IsProper g
  f_convex : ConvexOn ℝ Set.univ f
  grad_is_gradient : ∀ x : H, HasFDerivAt f (innerSL ℝ (grad x)) x
  g_convex : IsERealConvex g
  g_lowerSemicontinuous : LowerSemicontinuous g
  grad_lipschitz : LipschitzWith L.toNNReal grad
  theta : H → EReal
  theta_eq : ∀ x, theta x = (f x : EReal) + g x
  minimizers_nonempty : ∃ x : H, IsMinOn theta Set.univ x
