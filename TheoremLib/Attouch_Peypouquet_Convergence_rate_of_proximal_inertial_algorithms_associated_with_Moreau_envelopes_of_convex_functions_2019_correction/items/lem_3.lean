import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

open ERealFunction SetValuedOperator

/-- The proximal three-point inequalities and their weighted consequence. -/
theorem proximal_three_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (φ : H → EReal) (s : ℝ) (M : ExtendedMoreauData H φ s)
    (hs : 0 < s) (y u : H) :
    (φ (M.prox y) + ↑((2 * s)⁻¹ * ‖u - M.prox y‖^2) + ↑((2 * s)⁻¹ * ‖y - M.prox y‖^2)
      ≤ φ u + ↑((2 * s)⁻¹ * ‖u - y‖^2)) ∧
    (φ (M.prox y) + ↑(s⁻¹ * ‖y - M.prox y‖^2) +
      ↑(s⁻¹ * inner ℝ (y - M.prox y) (u - y)) ≤ φ u) ∧
    ∀ x xstar : H, ∀ t : ℝ, 1 ≤ t →
      (↑(t^2) : EReal) * φ (M.prox y) +
        ↑((2 * s)⁻¹ * ‖xstar - x + t • (x - M.prox y)‖^2) +
        ↑(t^2 * (2 * s)⁻¹ * ‖y - M.prox y‖^2)
      ≤ (↑(t^2 - t) : EReal) * φ x + (↑t : EReal) * φ xstar +
        ↑((2 * s)⁻¹ * ‖xstar - x + t • (x - y)‖^2) := by
  let p := M.prox y
  obtain ⟨hA, hp, _⟩ := M.prox_yosida
  have hsub : s⁻¹ • (y - p) ∈ subdifferential φ p := by
    dsimp [p]
    rw [hp]
    exact resolventMap_residual_mem _ hA s hs y
  have hsupport (v : H) : φ p + ↑(s⁻¹ * inner ℝ (y - p) (v - p)) ≤ φ v := by
    have h := (mem_subdifferential_iff φ p _).mp hsub v
    simpa only [real_inner_smul_right, real_inner_comm (y - p) (v - p), add_comm] using h
  have hsplit (v : H) : inner ℝ (y - p) (v - p) =
      ‖y - p‖^2 + inner ℝ (y - p) (v - y) := by
    rw [show v - p = (y - p) + (v - y) by abel, inner_add_right,
      real_inner_self_eq_norm_sq]
  have hthree (v : H) : φ p + ↑((2 * s)⁻¹ * ‖v - p‖^2) + ↑((2 * s)⁻¹ * ‖y - p‖^2)
      ≤ φ v + ↑((2 * s)⁻¹ * ‖v - y‖^2) := by
    have hnorm : ‖v - p‖^2 = ‖v - y‖^2 + 2 * inner ℝ (y - p) (v - y) + ‖y - p‖^2 := by
      rw [show v - p = (v - y) + (y - p) by abel, norm_add_sq_real, real_inner_comm (v - y)]
    have hscalar : (2 * s)⁻¹ * ‖v - p‖^2 + (2 * s)⁻¹ * ‖y - p‖^2 =
        s⁻¹ * inner ℝ (y - p) (v - p) + (2 * s)⁻¹ * ‖v - y‖^2 := by
      rw [hnorm, hsplit, mul_inv]
      norm_num
      ring
    rw [add_assoc, ← EReal.coe_add, hscalar, EReal.coe_add, ← add_assoc]
    exact add_le_add_left (hsupport v) _
  refine ⟨hthree u, ?_, ?_⟩
  · rw [add_assoc, ← EReal.coe_add, ← mul_add, ← hsplit]
    exact hsupport u
  intro x xstar t ht
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hcoeff : 0 ≤ 1 - t⁻¹ := sub_nonneg.mpr ((inv_le_one₀ htpos).2 ht)
  let z := t⁻¹ • xstar + (1 - t⁻¹) • x
  have hconv := M.convex xstar x t⁻¹ (1 - t⁻¹) (inv_nonneg.mpr htpos.le) hcoeff (by ring)
  have hcombined := (hthree z).trans (add_le_add_left hconv _)
  have hscaled := mul_le_mul_of_nonneg_left hcombined
    (EReal.coe_nonneg.mpr (sq_nonneg t))
  have hnorm (v : H) :
      t ^ 2 * ‖z - v‖ ^ 2 = ‖xstar - x + t • (x - v)‖ ^ 2 := by
    have hcoef : t * (1 - t⁻¹) = t - 1 := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ htpos.ne']
    have hzv : t • (z - v) = xstar - x + t • (x - v) := by
      dsimp [z]
      rw [smul_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ htpos.ne', hcoef]
      module
    rw [← hzv, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    ring
  have hquad (v : H) : t ^ 2 * ((2 * s)⁻¹ * ‖z - v‖ ^ 2) =
      (2 * s)⁻¹ * ‖xstar - x + t • (x - v)‖ ^ 2 := by
    rw [← hnorm]
    ring
  have hfirst : t ^ 2 * t⁻¹ = t := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]
  have hsecond : t ^ 2 * (1 - t⁻¹) = t ^ 2 - t := by rw [mul_sub, mul_one, hfirst]
  have hweightStar : (↑(t ^ 2) : EReal) * ((↑t⁻¹ : EReal) * φ xstar) =
      (↑t : EReal) * φ xstar := by
    rw [← mul_assoc, ← EReal.coe_mul, hfirst]
  have hweightX : (↑(t ^ 2) : EReal) * ((↑(1 - t⁻¹) : EReal) * φ x) =
      (↑(t ^ 2 - t) : EReal) * φ x := by
    rw [← mul_assoc, ← EReal.coe_mul, hsecond]
  have hdist := EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr (sq_nonneg t)) (EReal.coe_ne_top (t ^ 2))
  simp only [hdist] at hscaled
  simp only [hweightStar, hweightX, ← EReal.coe_mul, hquad] at hscaled
  simpa only [add_comm ((↑t : EReal) * φ xstar), mul_assoc] using hscaled
