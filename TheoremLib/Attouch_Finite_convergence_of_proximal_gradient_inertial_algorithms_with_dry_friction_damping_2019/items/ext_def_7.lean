import Mathlib

namespace Attouch2019

/-- The strict open ball used in the dry-friction threshold. -/
def openBall {H : Type*} [PseudoMetricSpace H] (a : H) (r : ℝ) : Set H := Metric.ball a r

/-- The Minkowski sum of two sets. -/
def minkowskiSum {H : Type*} [Add H] (A B : Set H) : Set H :=
  {x | ∃ a ∈ A, ∃ b ∈ B, a + b = x}

/-- Interior characterized by an open ball and the Minkowski sum of sets. -/
theorem interior_and_minkowski_sum {H : Type*} [NormedAddCommGroup H] (C A B : Set H) :
    (∀ a, a ∈ interior C ↔ ∃ r > 0, openBall a r ⊆ C) ∧
      (minkowskiSum A B = {x | ∃ a ∈ A, ∃ b ∈ B, a + b = x}) := by
  constructor
  · intro a
    constructor
    · intro ha
      have hnhds : C ∈ nhds a := mem_interior_iff_mem_nhds.mp ha
      rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr, hball⟩
      exact ⟨r, hr, by simpa only [openBall] using hball⟩
    · rintro ⟨r, hr, hball⟩
      apply mem_interior_iff_mem_nhds.mpr
      apply Metric.mem_nhds_iff.mpr
      exact ⟨r, hr, by simpa only [openBall] using hball⟩
  · rfl

end Attouch2019
