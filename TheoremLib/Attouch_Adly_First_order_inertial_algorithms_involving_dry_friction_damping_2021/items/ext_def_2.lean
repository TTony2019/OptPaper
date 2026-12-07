import Mathlib
import Foundation.SetValued.Basic
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Subdifferential

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subgradient inequality for a proper convex function at an effective-domain point. -/
theorem convexSubdifferential_mem_iff [CompleteSpace H]
    (F : H → EReal) (_hF : ERealFunction.IsProper F)
    (_hconvex : Convex ℝ (ERealFunction.epigraph F))
    {x : H} (_hx : x ∈ ERealFunction.effectiveDom F) (u : H) :
    u ∈ ERealFunction.subdifferential F x ↔
      ∀ y : H, F x + (⟪u, y - x⟫_ℝ : EReal) ≤ F y := by
  change (∀ y : H, (⟪y - x, u⟫_ℝ : EReal) + F x ≤ F y) ↔ _
  simp only [real_inner_comm u, add_comm (F x)]

/-- The graph of the convex subdifferential consists of the subgradient pairs. -/
theorem convexSubdifferential_graph [CompleteSpace H]
    (F : H → EReal) (_hF : ERealFunction.IsProper F)
    (_hconvex : Convex ℝ (ERealFunction.epigraph F)) :
    SetValuedOperator.graph (ERealFunction.subdifferential F) =
      {p : H × H | p.2 ∈ ERealFunction.subdifferential F p.1} := rfl
