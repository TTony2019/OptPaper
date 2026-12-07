import Mathlib
import Foundation.SetValued.Basic
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Subdifferential

/-! The convex subdifferential is supplied canonically by Foundation; recalled here for
paper-local use. Real-valued functions are used via the coercion `H → ℝ → EReal`. Its
monotonicity (`0 ≤ ⟪u - v, x - y⟫` for `u ∈ ∂φ x`, `v ∈ ∂φ y`) is supplied by
`isMonotone_subdifferential`. -/
recall ERealFunction.subdifferential

open ERealFunction

/-- The paper's proper extended-real-valued convex-function hypothesis. -/
def IsProperExtendedConvex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (φ : H → EReal) : Prop :=
  Convex ℝ (ERealFunction.epigraph φ) ∧ (∃ x, φ x ≠ ⊤) ∧ (∀ x, φ x ≠ ⊥)

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The subdifferential value has a unique member of smallest norm under the stated conditions. -/
theorem existsUnique_subdifferential_minimalNorm (φ : H → EReal) (u : H)
    (hne : (subdifferential φ u).Nonempty) (hclosed : IsClosed (subdifferential φ u))
    (hconvex : Convex ℝ (subdifferential φ u)) :
    ∃! v, v ∈ subdifferential φ u ∧ ∀ w ∈ subdifferential φ u, ‖v‖ ≤ ‖w‖ := by
  let K := subdifferential φ u
  letI : Nonempty K := hne.to_subtype
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconvex (0 : H)
  have hb : BddBelow (Set.range fun w : K ↦ ‖(0 : H) - w‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  refine ⟨v, ⟨hv, ?_⟩, ?_⟩
  · intro w hw
    simpa using hmin.le.trans (ciInf_le hb (⟨w, hw⟩ : K))
  · rintro w ⟨hw, hwmin⟩
    have hw' : ‖(0 : H) - w‖ = ⨅ z : K, ‖(0 : H) - z‖ := by
      refine le_antisymm (le_ciInf fun z ↦ ?_) (ciInf_le hb ⟨w, hw⟩)
      simpa using hwmin z z.property
    have hvw := (norm_eq_iInf_iff_real_inner_le_zero hconvex hv).1 hmin w hw
    have hwv := (norm_eq_iInf_iff_real_inner_le_zero hconvex hw).1 hw' v hv
    have hnorm : ‖w - v‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      simp only [zero_sub, inner_neg_left] at hvw hwv
      rw [show v - w = -(w - v) by abel, inner_neg_right] at hwv
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w - v)]))

/-- The minimal section of the convex subdifferential at `u`. -/
noncomputable def subdifferentialMinimalSection (φ : H → EReal) (u : H)
    (hne : (subdifferential φ u).Nonempty) (hclosed : IsClosed (subdifferential φ u))
    (hconvex : Convex ℝ (subdifferential φ u)) : H :=
  (existsUnique_subdifferential_minimalNorm φ u hne hclosed hconvex).exists.choose

theorem subdifferentialMinimalSection_spec (φ : H → EReal) (u : H)
    (hne : (subdifferential φ u).Nonempty) (hclosed : IsClosed (subdifferential φ u))
    (hconvex : Convex ℝ (subdifferential φ u)) :
    subdifferentialMinimalSection φ u hne hclosed hconvex ∈ subdifferential φ u ∧
      ∀ w ∈ subdifferential φ u, ‖subdifferentialMinimalSection φ u hne hclosed hconvex‖ ≤ ‖w‖ :=
  (existsUnique_subdifferential_minimalNorm φ u hne hclosed hconvex).exists.choose_spec

theorem subdifferential_inner_ge_sub_zero {φ : H → EReal}
    (hφ : IsProperExtendedConvex φ) {u v : H}
    (hzero : 0 ∈ subdifferential φ (0 : H)) (hv : v ∈ subdifferential φ u) :
    φ u ≠ ⊤ ∧ φ 0 ≠ ⊤ ∧ (φ u).toReal - (φ 0).toReal ≤ inner ℝ v u := by
  obtain ⟨z, hz⟩ := hφ.2.1
  have finite (x s : H) (hs : s ∈ subdifferential φ x) : φ x ≠ ⊤ := by
    change ∀ y : H, (inner ℝ (y - x) s : EReal) + φ x ≤ φ y at hs
    intro hx
    have h := hs z
    rw [hx, EReal.add_top_of_ne_bot (by simp)] at h
    exact hz (top_le_iff.mp h)
  have hu := finite u v hv
  have h0 := finite 0 0 hzero
  refine ⟨hu, h0, ?_⟩
  change ∀ y : H, (inner ℝ (y - u) v : EReal) + φ u ≤ φ y at hv
  have h := hv 0
  rw [← EReal.coe_toReal hu (hφ.2.2 u), ← EReal.coe_toReal h0 (hφ.2.2 0),
    ← EReal.coe_add, EReal.coe_le_coe_iff, zero_sub, inner_neg_left,
    real_inner_comm v u] at h
  linarith

end
