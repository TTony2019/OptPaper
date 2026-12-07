import Foundation.Convex.Subdifferential
import Mathlib

open scoped InnerProductSpace

open ERealFunction

namespace Attouch2019

/-- Membership in the subdifferential at the normalized minimizer `0`. -/
theorem mem_convexSubdifferential_zero_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (hzero : φ 0 = 0) (u : H) :
    u ∈ subdifferential φ 0 ↔ ∀ ξ : H, inner ℝ u ξ ≤ φ ξ := by
  rw [subdifferential]
  constructor <;> intro h ξ
  · have hξ := h ξ
    change (⟪ξ - 0, u⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ ξ : EReal) at hξ
    norm_cast at hξ
    simp [hzero] at hξ
    rw [real_inner_comm] at hξ
    exact hξ
  · change (⟪ξ - 0, u⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ ξ : EReal)
    norm_cast
    simp [hzero]
    rw [real_inner_comm]
    exact h ξ

/-- A ball of subgradients at `0` is equivalent to a linear lower bound. -/
theorem dryFriction_ball_iff_linear_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (hzero : φ 0 = 0) :
    (∃ r > 0, Metric.ball 0 r ⊆ subdifferential φ 0) ↔
      (∃ r > 0, ∀ ξ : H, φ ξ ≥ r * ‖ξ‖) := by
  constructor
  · rintro ⟨r, hr, hball⟩
    refine ⟨r / 2, by linarith, ?_⟩
    intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ, hzero]
    · have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      let u : H := (r / 2 / ‖ξ‖) • ξ
      have hu_norm : ‖u‖ = r / 2 := by
        dsimp [u]
        rw [norm_smul]
        have hcoeff : 0 < r / 2 / ‖ξ‖ := div_pos (by linarith) hnorm
        rw [Real.norm_eq_abs]
        rw [abs_of_pos hcoeff]
        field_simp
      have hu_ball : u ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball]
        simpa [sub_zero, hu_norm] using (show r / 2 < r by linarith)
      have hu : u ∈ subdifferential φ 0 := hball hu_ball
      have huξ := (mem_convexSubdifferential_zero_iff φ hzero u).mp hu ξ
      have hinner : inner ℝ u ξ = (r / 2) * ‖ξ‖ := by
        dsimp [u]
        rw [inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [starRingEnd_apply, star_trivial]
        field_simp
      linarith [huξ]
  · rintro ⟨r, hr, hlower⟩
    refine ⟨r, hr, ?_⟩
    intro f hf
    rw [mem_convexSubdifferential_zero_iff φ hzero]
    intro ξ
    have hnormf : ‖f‖ < r := by
      simpa [Metric.mem_ball, sub_zero] using hf
    exact le_trans (real_inner_le_norm f ξ)
      (le_trans (mul_le_mul_of_nonneg_right (le_of_lt hnormf) (norm_nonneg ξ)) (hlower ξ))

/-- The first three equivalent formulations of dry friction. -/
theorem dryFriction_first_three_formulations_equivalent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (subd : H → Set H)
    (hsubd : ∀ x, subd x = subdifferential φ x) (hzero : φ 0 = 0) :
    (0 ∈ interior (subd 0)) ↔
      (∃ r > 0, Metric.ball 0 r ⊆ subd 0) ∧
      (∃ r > 0, ∀ ξ, φ ξ ≥ r * ‖ξ‖) := by
  constructor
  · intro hinterior
    rw [mem_interior_iff_mem_nhds] at hinterior
    rcases Metric.mem_nhds_iff.mp hinterior with ⟨r, hr, hball⟩
    refine ⟨⟨r, hr, hball⟩, ?_⟩
    rw [hsubd 0] at hball
    exact dryFriction_ball_iff_linear_lower_bound φ hzero |>.mp ⟨r, hr, hball⟩
  · rintro ⟨⟨r, hr, hball⟩, _⟩
    rw [mem_interior_iff_mem_nhds]
    exact Metric.mem_nhds_iff.mpr ⟨r, hr, hball⟩

/-- The extended-real Fenchel conjugate of a real-valued function. -/
noncomputable def fenchelConjugate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (f : H) : EReal :=
  ⨆ ξ : H, ((inner ℝ f ξ - φ ξ : ℝ) : EReal)

/-- Fenchel subdifferential inversion at a normalized global minimizer. -/
theorem zero_mem_fenchelConjugate_subdiff_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (hmin : ∀ ξ, φ 0 ≤ φ ξ) (hzero : φ 0 = 0) (f : H) :
    0 ∈ subdifferential (fenchelConjugate φ) f ↔
      f ∈ subdifferential φ 0 := by
  have hconj_nonneg (g : H) : (0 : EReal) ≤ fenchelConjugate φ g := by
    apply le_iSup_of_le (0 : H)
    simp [hzero]
  have hconj_zero : fenchelConjugate φ 0 = 0 := by
    apply le_antisymm
    · rw [fenchelConjugate]
      apply iSup_le
      intro ξ
      rw [show inner ℝ (0 : H) ξ = 0 by simp, zero_sub, EReal.coe_neg]
      exact EReal.coe_nonpos.mpr (by linarith [hmin ξ])
    · exact hconj_nonneg 0
  constructor
  · intro hf
    have hle : fenchelConjugate φ f ≤ fenchelConjugate φ 0 := by
      have hf0 := hf 0
      change (⟪0 - f, 0⟫_ℝ : EReal) + (fenchelConjugate φ f : EReal) ≤
        (fenchelConjugate φ 0 : EReal) at hf0
      simp [inner_zero_right] at hf0
      exact hf0
    have hf_nonpos : fenchelConjugate φ f ≤ 0 := by simpa [hconj_zero] using hle
    rw [mem_convexSubdifferential_zero_iff φ hzero]
    intro ξ
    have hterm : ((inner ℝ f ξ - φ ξ : ℝ) : EReal) ≤ fenchelConjugate φ f :=
      le_iSup (fun z : H => ((inner ℝ f z - φ z : ℝ) : EReal)) ξ
    have hterm_nonpos : ((inner ℝ f ξ - φ ξ : ℝ) : EReal) ≤ 0 :=
      hterm.trans hf_nonpos
    exact sub_nonpos.mp (EReal.coe_nonpos.mp hterm_nonpos)
  · intro hf
    have hupper : fenchelConjugate φ f ≤ 0 := by
      rw [fenchelConjugate]
      apply iSup_le
      intro ξ
      exact EReal.coe_nonpos.mpr (sub_nonpos.mpr
        ((mem_convexSubdifferential_zero_iff φ hzero f).mp hf ξ))
    have hlower : (0 : EReal) ≤ fenchelConjugate φ f := hconj_nonneg f
    have hvalue : fenchelConjugate φ f = 0 := le_antisymm hupper hlower
    intro g
    change (⟪g - f, 0⟫_ℝ : EReal) + (fenchelConjugate φ f : EReal) ≤
      (fenchelConjugate φ g : EReal)
    rw [hvalue, inner_zero_right]
    change (0 : EReal) + (0 : EReal) ≤ fenchelConjugate φ g
    simpa using hconj_nonneg g

/-- The four equivalent formulations of dry friction. -/
theorem dryFriction_formulations_equivalent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (_hconv : ConvexOn ℝ Set.univ φ)
    (_hcont : Continuous φ) (hmin : ∀ ξ, φ 0 ≤ φ ξ) (hzero : φ 0 = 0) :
    let C : Set H := {p | ∀ ξ : H, inner ℝ p ξ ≤ φ ξ}
    ((0 ∈ interior C) ↔ (∃ r > 0, Metric.ball 0 r ⊆ C)) ∧
    ((0 ∈ interior C) ↔ (∃ r > 0, ∀ ξ, φ ξ ≥ r * ‖ξ‖)) ∧
    ((0 ∈ interior C) ↔ (∃ r > 0, ∀ f, ‖f‖ ≤ r →
      fenchelConjugate φ f < ⊤ ∧ ∀ g : H, fenchelConjugate φ f ≤ fenchelConjugate φ g)) := by
  dsimp only
  have hC : {p : H | ∀ ξ : H, inner ℝ p ξ ≤ φ ξ} = subdifferential φ 0 := by
    ext p
    exact (mem_convexSubdifferential_zero_iff φ hzero p).symm
  rw [hC]
  have hball : (0 ∈ interior (subdifferential φ 0)) ↔
      (∃ r > 0, Metric.ball 0 r ⊆ subdifferential φ 0) :=
    mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff
  refine ⟨hball, hball.trans (dryFriction_ball_iff_linear_lower_bound φ hzero), ?_⟩
  have hzeroSubgradient (f : H) :
      (fenchelConjugate φ f < ⊤ ∧ ∀ g : H, fenchelConjugate φ f ≤ fenchelConjugate φ g) ↔
        f ∈ subdifferential φ 0 := by
    rw [← zero_mem_fenchelConjugate_subdiff_iff φ hmin hzero f]
    constructor
    · intro hf g
      change (⟪g - f, (0 : H)⟫_ℝ : EReal) + fenchelConjugate φ f ≤ fenchelConjugate φ g
      simpa using hf.2 g
    · intro hf
      have hsub := (zero_mem_fenchelConjugate_subdiff_iff φ hmin hzero f).mp hf
      have hbound : fenchelConjugate φ f ≤ 0 :=
        iSup_le fun ξ => EReal.coe_nonpos.mpr
          (sub_nonpos.mpr ((mem_convexSubdifferential_zero_iff φ hzero f).mp hsub ξ))
      refine ⟨hbound.trans_lt (EReal.coe_lt_top 0), fun g => ?_⟩
      have hg := hf g
      change (⟪g - f, (0 : H)⟫_ℝ : EReal) + fenchelConjugate φ f ≤ fenchelConjugate φ g at hg
      simpa using hg
  apply hball.trans
  constructor
  · rintro ⟨r, hr, hrball⟩
    refine ⟨r / 2, by linarith, fun f hf => (hzeroSubgradient f).mpr (hrball ?_)⟩
    rw [Metric.mem_ball]
    simpa [sub_zero] using (lt_of_le_of_lt hf (by linarith : r / 2 < r))
  · rintro ⟨r, hr, hrsub⟩
    refine ⟨r, hr, fun f hf => (hzeroSubgradient f).mp (hrsub f ?_)⟩
    exact le_of_lt (by simpa [Metric.mem_ball, sub_zero] using hf)

end Attouch2019
