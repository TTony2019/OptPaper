import Mathlib
import Foundation.Convex.Conjugate

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Fenchel conjugate of a function with values in `ℝ ∪ {+∞}`. -/
theorem fenchelConjugate_apply [CompleteSpace H]
    (F : H → EReal) (_hF : ∀ x, F x ≠ ⊥) (g : H) :
    ERealFunction.conjugate F g = ⨆ x : H, (⟪g, x⟫_ℝ : EReal) - F x := by
  simp only [ERealFunction.conjugate_apply, real_inner_comm g]
