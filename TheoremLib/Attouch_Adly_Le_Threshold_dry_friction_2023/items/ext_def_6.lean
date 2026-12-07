import Foundation.Convex.Gamma0

/-- A proper, lower-semicontinuous, convex extended-real function. -/
def IsProperClosedConvex {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (f : H → EReal) : Prop :=
  ERealFunction.IsProper f ∧ LowerSemicontinuous f ∧ ERealFunction.IsConvex f

/-- The independent criteria for properness, closedness, and convexity. -/
theorem ext_def_6 {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    (f : H → EReal) :
    (ERealFunction.IsProper f ↔
      (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
    (IsClosed (ERealFunction.epigraph f) ↔ LowerSemicontinuous f) ∧
    (ERealFunction.IsConvex f ↔ ∀ x y (t : ℝ), 0 ≤ t → t ≤ 1 →
      f ((1 - t) • x + t • y) ≤ (1 - (t : EReal)) * f x + (t : EReal) * f y) := by
  refine ⟨?_, (ERealFunction.lowerSemicontinuous_iff_isClosed_epigraph f).symm, ?_⟩
  · change ((∀ x, f x ≠ ⊥) ∧ (∃ x, f x < ⊤)) ↔ _
    constructor
    · rintro ⟨hbot, x, hxt⟩
      exact ⟨hbot, x, hbot x, ne_of_lt hxt⟩
    · rintro ⟨hbot, x, _, hxt⟩
      exact ⟨hbot, x, lt_top_iff_ne_top.mpr hxt⟩
  · constructor
    · intro h x y t ht0 ht1
      simpa only [add_comm] using @h y x t ht0 ht1
    · intro h x y t ht0 ht1
      simpa only [add_comm] using h y x t ht0 ht1
