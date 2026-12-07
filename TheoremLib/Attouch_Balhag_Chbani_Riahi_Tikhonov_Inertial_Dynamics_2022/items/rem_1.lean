import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.thm_1

namespace AttouchBalhagChbaniRiahi2022

private theorem quadratic_lower_endpoint_lt_delta {δ c : ℝ} (hδ : 0 < δ)
    (hδ_ge_two : 2 ≤ δ) (hc : δ < c) :
    (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < δ := by
  have hcpos : 0 < c := lt_trans hδ hc
  have hrpos : 0 < 1 / c := one_div_pos.mpr hcpos
  have hr_lt_delta : 1 / c < δ := by
    apply (div_lt_iff₀ hcpos).2
    nlinarith [mul_pos hδ (sub_pos.mpr hc)]
  have hprod : δ * (1 / c) < 1 := by
    simpa [div_eq_mul_inv] using (div_lt_iff₀ hcpos).2 (by simpa using hc)
  have hrad : 0 ≤ (δ + 1 / c) ^ 2 - 4 := by
    nlinarith [sq_nonneg (δ + 1 / c - 2)]
  have hspos : 0 ≤ δ - 1 / c := by linarith
  have hsq : (δ + 1 / c) ^ 2 - 4 < (δ - 1 / c) ^ 2 := by
    nlinarith
  have hsqrt : Real.sqrt ((δ + 1 / c) ^ 2 - 4) < δ - 1 / c :=
    (Real.sqrt_lt hrad hspos).2 hsq
  nlinarith

/-- Remark 1: the parameter constraints in `(H₁)` are consistent. -/
theorem theorem4_parameter_range_nonempty (δ : ℝ) (hδ : 0 < δ) :
    (δ < 2 → ∃ a > 1, ∃ c > 1, δ < 2 - 1 / c ∧ ∃ ell, δ / 2 < ell ∧ ell < a / (a + 1) * δ) ∧
    (2 ≤ δ → ∃ a > 1, ∃ c > 1, ∃ ell,
      (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < ell ∧ ell < a / (a + 1) * δ) := by
  constructor
  · intro hsmall
    have hden : 0 < 2 - δ := by linarith
    have hc_gt_one : 1 < 2 / (2 - δ) := by
      apply (lt_div_iff₀ hden).2
      linarith
    have hinv : 1 / (2 / (2 - δ)) = (2 - δ) / 2 := by
      field_simp [ne_of_gt hden]
    refine ⟨2, by norm_num, 2 / (2 - δ), hc_gt_one, ?_, 7 * δ / 12, ?_, ?_⟩
    · rw [hinv]
      linarith
    · nlinarith
    · norm_num
      nlinarith
  · intro hlarge
    let c : ℝ := δ + 1
    have hc_gt_one : 1 < c := by
      dsimp [c]
      linarith
    have hc_gt_delta : δ < c := by
      dsimp [c]
      linarith
    have hL :
        (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2 < δ :=
      quadratic_lower_endpoint_lt_delta hδ hlarge hc_gt_delta
    let L : ℝ := (δ + 1 / c + Real.sqrt ((δ + 1 / c) ^ 2 - 4)) / 2
    have hL_def : L < δ := by simpa [L] using hL
    let gap : ℝ := δ - L
    have hgap : 0 < gap := by
      dsimp [gap]
      linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (δ / gap))
    let a : ℝ := n
    have ha_gt_one : 1 < a := lt_of_le_of_lt (le_max_left _ _) hn
    have hdiv_lt_a : δ / gap < a := lt_of_le_of_lt (le_max_right _ _) hn
    have hdelta_lt_agap : δ < a * gap := (div_lt_iff₀ hgap).1 hdiv_lt_a
    have ha_add_one_pos : 0 < a + 1 := by linarith
    have hdelta_lt_gap : δ / (a + 1) < gap := by
      apply (div_lt_iff₀ ha_add_one_pos).2
      rw [mul_comm]
      calc
        δ < a * gap := hdelta_lt_agap
        _ < (a + 1) * gap := by nlinarith
    have ha_identity : a / (a + 1) * δ = δ - δ / (a + 1) := by
      field_simp [ne_of_gt ha_add_one_pos]
      ring
    have hLU : L < a / (a + 1) * δ := by
      rw [ha_identity]
      dsimp [gap] at hdelta_lt_gap
      linarith
    obtain ⟨ell, hLell, hellU⟩ := exists_between hLU
    exact ⟨a, ha_gt_one, c, hc_gt_one, ell, hLell, hellU⟩

end AttouchBalhagChbaniRiahi2022
