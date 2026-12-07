import Foundation.SetValued.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Foundation.Convex.Subdifferential

open scoped InnerProductSpace

/-! Convex subdifferential: `v ∈ ∂φ(u)` exactly when the subgradient inequality holds.
Supplied canonically by Foundation (Bauschke--Combettes Def 16.1); recalled here for
paper-local use. Real-valued functions are used via the canonical coercion `H → ℝ → EReal`. -/
recall ERealFunction.subdifferential

/-- Item `ext_def_1`. -/
theorem ext_def_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (u : H) :
    ERealFunction.subdifferential φ u =
      {v : H | ∀ w : H,
        (⟪w - u, v⟫_ℝ : EReal) + (φ u : EReal) ≤ (φ w : EReal)} := rfl
