import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_7

/-- The discrete Lyapunov energy from equation (30). -/
noncomputable def discreteLyapunovEnergy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H) (s : ℝ) (hs : 0 < s)
    (p : ℝ) (_hp : 0 < p) (x : ℕ → H) (z : H) (hz : IsMinOn P.objective Set.univ z)
    (lam xi : ℕ+ → ℝ) (k : ℕ+) : EReal :=
  ((s ^ p * ((k : ℕ) : ℝ) ^ (2 * p) : ℝ) : EReal) * discreteEnergy H P s hs x z hz k +
    ((s ^ ((p - 1) / 2) * lam k * ((k : ℕ) : ℝ) ^ p *
      (anchorEnergy H P x z hz k - (1 / 2 : ℝ) * ‖x ((k : ℕ) - 1) - z‖ ^ 2) : ℝ) : EReal) +
    (((lam k ^ 2 + xi k) * ((1 / 2 : ℝ) * ‖x ((k : ℕ) - 1) - z‖ ^ 2) : ℝ) : EReal)

/-- The potential lower bound for nonnegative momentum and anchor weights. -/
theorem discreteLyapunovEnergy_lower_bound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H) (s : ℝ) (hs : 0 < s)
    (p : ℝ) (_hp : 0 < p) (x : ℕ → H) (z : H) (hz : IsMinOn P.objective Set.univ z)
    (lam xi : ℕ+ → ℝ) (k : ℕ+)
    (hlam : 0 ≤ lam k) (hxi : 0 ≤ xi k) :
    ((s ^ p * ((k : ℕ) : ℝ) ^ (2 * p) : ℝ) : EReal) *
      (P.objective (x k) - P.objective z) ≤
      discreteLyapunovEnergy H P s hs p _hp x z hz lam xi k := by
  let a : ℝ := s ^ ((p - 1) / 2) * ((k : ℕ) : ℝ) ^ p
  let v : H := x k - x ((k : ℕ) - 1)
  let b : H := x ((k : ℕ) - 1) - z
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.property
  have ha_pos : 0 < a := by
    dsimp [a]
    exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hk _)
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have hv_sq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have hb_sq : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
  have hkin : s ^ p * ((k : ℕ) : ℝ) ^ (2 * p) * (1 / (2 * s)) =
      (1 / 2 : ℝ) * a ^ 2 := by
    dsimp [a]
    have hs_pow : (s ^ ((p - 1) / 2)) ^ (2 : ℕ) = s ^ (p - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      ring
    have hk_pow : (((k : ℕ) : ℝ) ^ p) ^ (2 : ℕ) = ((k : ℕ) : ℝ) ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
      congr 1
      ring
    rw [mul_pow, hs_pow, hk_pow, Real.rpow_sub hs, Real.rpow_one]
    field_simp [hs.ne']
  have hanchor : anchorEnergy H P x z hz k - (1 / 2 : ℝ) * ‖b‖ ^ 2 =
      inner ℝ v b + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hxz : x (k : ℕ) - z = b + v := by
      dsimp [b, v]
      abel
    unfold anchorEnergy
    rw [hxz, norm_add_sq_real, real_inner_comm]
    ring
  let W : ℝ := s ^ p * ((k : ℕ) : ℝ) ^ (2 * p)
  let K : ℝ := (1 / (2 * s)) * ‖v‖ ^ 2
  let M : ℝ := s ^ ((p - 1) / 2) * lam k * ((k : ℕ) : ℝ) ^ p *
    (anchorEnergy H P x z hz k - (1 / 2 : ℝ) * ‖b‖ ^ 2)
  let X : ℝ := (lam k ^ 2 + xi k) * ((1 / 2 : ℝ) * ‖b‖ ^ 2)
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hk.le _)
  have hexcess : W * K + M + X =
      (1 / 2 : ℝ) * ‖(lam k) • b + a • v‖ ^ 2 +
        (1 / 2 : ℝ) * (a * lam k) * ‖v‖ ^ 2 +
        (xi k / 2) * ‖b‖ ^ 2 := by
    dsimp only [W, K, M, X]
    rw [hanchor, norm_add_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs]
    rw [abs_of_nonneg ha_nonneg, abs_of_nonneg hlam, real_inner_comm]
    dsimp [a] at hkin ⊢
    linear_combination ‖v‖ ^ 2 * hkin
  have hsquare : 0 ≤ (1 / 2 : ℝ) * ‖(lam k) • b + a • v‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hvelocity : 0 ≤ (1 / 2 : ℝ) * (a * lam k) * ‖v‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha_nonneg hlam)) hv_sq
  have hxi_term : 0 ≤ (xi k / 2) * ‖b‖ ^ 2 := by
    exact mul_nonneg (by linarith) hb_sq
  have hnonneg : 0 ≤ W * K + M + X := by
    rw [hexcess]
    exact add_nonneg (add_nonneg hsquare hvelocity) hxi_term
  change (W : EReal) * (P.objective (x k) - P.objective z) ≤
    (W : EReal) * ((P.objective (x k) - P.objective z) + (K : EReal)) +
      (M : EReal) + (X : EReal)
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hW) (EReal.coe_ne_top _),
    ← EReal.coe_mul, add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
  exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by linarith))
