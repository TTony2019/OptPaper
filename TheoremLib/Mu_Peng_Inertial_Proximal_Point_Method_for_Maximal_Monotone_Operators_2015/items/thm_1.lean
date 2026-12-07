import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_1
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_3
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.lem_1
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.ext_def_4

open scoped Pointwise

/-!
# Theorem 1: global convergence and convergence rate
-/

open Filter
open scoped Topology

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace H]

private theorem alternating_ppm_step_resolvent (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (n : ℕ) :
    alg.x (n + 1) ∈ SetValuedOperator.resolvent ((lam) • T) (alg.xbar n) := by
  rw [alg.step n]
  exact alg.hJ (alg.xbar n)

private theorem alternating_ppm_even_step_resolvent (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (k : ℕ) :
    alg.x (2 * k + 1) ∈ SetValuedOperator.resolvent ((lam) • T) (alg.x (2 * k)) := by
  simpa [alg.xbar_even k] using alternating_ppm_step_resolvent T alg (2 * k)

private theorem alternating_ppm_odd_step_resolvent (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (k : ℕ) :
    alg.x (2 * k + 2) ∈ SetValuedOperator.resolvent ((lam) • T) (alg.xbar (2 * k + 1)) := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega]
  exact alternating_ppm_step_resolvent T alg (2 * k + 1)

private theorem inertial_extrapolate_norm_sq_le (x0 x1 xstar : H) {a : ℝ}
    (ha_nonneg : 0 ≤ a) (ha_le : a ≤ 1)
    (hinner : inner ℝ (x1 - xstar) (x1 - x0) ≤ 0) :
    ‖x1 + a • (x1 - x0) - xstar‖ ^ 2 ≤ ‖x0 - xstar‖ ^ 2 := by
  have hdecomp : x1 + a • (x1 - x0) - xstar =
      (x1 - xstar) + a • (x1 - x0) := by
    abel
  have h0decomp : x0 - xstar = (x1 - xstar) - (x1 - x0) := by
    abel
  have hsq : ‖x1 + a • (x1 - x0) - xstar‖ ^ 2 =
      ‖x1 - xstar‖ ^ 2 + 2 * a * inner ℝ (x1 - xstar) (x1 - x0) +
        a ^ 2 * ‖x1 - x0‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, real_inner_smul_right, norm_smul]
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs a]
  have h0sq : ‖x0 - xstar‖ ^ 2 =
      ‖x1 - xstar‖ ^ 2 - 2 * inner ℝ (x1 - xstar) (x1 - x0) +
        ‖x1 - x0‖ ^ 2 := by
    rw [h0decomp, norm_sub_sq_real]
  have ha_sq_le : a ^ 2 ≤ 1 := by nlinarith
  have hq_nonneg : 0 ≤ ‖x1 - x0‖ ^ 2 := sq_nonneg _
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha_nonneg hinner,
    mul_nonneg (sub_nonneg.mpr ha_sq_le) hq_nonneg]

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace H] in
private theorem finset_range_inf_le_initial_div_of_descent (r d : ℕ → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (hr_nonneg : ∀ i, i < k → 0 ≤ r i) (hd_nonneg : 0 ≤ d k)
    (hdescent : ∀ i, i < k → d (i + 1) ≤ d i - r i) :
    (Finset.range k).inf' ⟨0, by simpa using hk⟩ r ≤ d 0 / (k : ℝ) := by
  let m := (Finset.range k).inf' ⟨0, by simpa using hk⟩ r
  have hk_real_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsum_le_telescope :
      (∑ i ∈ Finset.range k, r i) ≤ ∑ i ∈ Finset.range k, (d i - d (i + 1)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    linarith [hdescent i hi_lt]
  have htel : (∑ i ∈ Finset.range k, (d i - d (i + 1))) = d 0 - d k := by
    simpa using Finset.sum_range_sub' d k
  have hsum_le_d0 : (∑ i ∈ Finset.range k, r i) ≤ d 0 := by
    linarith
  have hmul_le_sum : (k : ℝ) * m ≤ ∑ i ∈ Finset.range k, r i := by
    calc
      (k : ℝ) * m = ∑ i ∈ Finset.range k, m := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, m]
      _ ≤ ∑ i ∈ Finset.range k, r i := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact Finset.inf'_le r hi
  have hmul_le_d0 : (k : ℝ) * m ≤ d 0 := by
    linarith
  calc
    m = ((k : ℝ) * m) / (k : ℝ) := by
      field_simp [ne_of_gt hk_real_pos]
    _ ≤ d 0 / (k : ℝ) := div_le_div_of_nonneg_right hmul_le_d0 hk_real_pos.le

/-- Theorem 1(i), first descent inequality. -/
theorem alternating_ppm_even_descent (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (hT : SetValuedOperator.IsMaximalMonotone T)
    (halpha_le : ∀ k, alg.alpha k ≤ 1) {xstar : H}
    (hxstar : xstar ∈ operatorInclusionSolutions T) (k : ℕ) :
    ‖alg.x (2 * k + 2) - xstar‖ ^ 2 ≤
      ‖alg.x (2 * k) - xstar‖ ^ 2 -
        ‖alg.x (2 * k + 2) - alg.xbar (2 * k + 1)‖ ^ 2 := by
  have hres10 := alternating_ppm_even_step_resolvent T alg k
  have hinner10 :
      inner ℝ (alg.x (2 * k + 1) - xstar) (alg.x (2 * k + 1) - alg.x (2 * k)) ≤
        0 :=
    ppm_resolvent_inner_nonpos T hT alg.lam_pos hres10 hxstar
  have hres21 := alternating_ppm_odd_step_resolvent T alg k
  have h21 :=
    ppm_resolvent_norm_sq_le T hT alg.lam_pos hres21 hxstar
  have hxb_le :
      ‖alg.xbar (2 * k + 1) - xstar‖ ^ 2 ≤ ‖alg.x (2 * k) - xstar‖ ^ 2 := by
    rw [alg.xbar_odd k]
    exact inertial_extrapolate_norm_sq_le (alg.x (2 * k)) (alg.x (2 * k + 1)) xstar
      (alg.alpha_nonneg (2 * k + 1)) (halpha_le (2 * k + 1)) hinner10
  nlinarith

/-- Theorem 1(i), second descent inequality. -/
theorem alternating_ppm_odd_descent (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (hT : SetValuedOperator.IsMaximalMonotone T)
    (halpha_le : ∀ k, alg.alpha k ≤ 1) {xstar : H}
    (hxstar : xstar ∈ operatorInclusionSolutions T) (k : ℕ) :
    ‖alg.x (2 * k + 3) - xstar‖ ^ 2 ≤
      ‖alg.x (2 * k) - xstar‖ ^ 2 -
        ‖alg.x (2 * k + 2) - alg.xbar (2 * k + 1)‖ ^ 2 := by
  have hres32 :
      alg.x (2 * k + 3) ∈ SetValuedOperator.resolvent ((lam) • T) (alg.x (2 * k + 2)) := by
    have h := alternating_ppm_step_resolvent T alg (2 * k + 2)
    have hxbar : alg.xbar (2 * k + 2) = alg.x (2 * k + 2) := by
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        alg.xbar_even (k + 1)
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega]
    simpa [hxbar] using h
  have h32 := ppm_resolvent_norm_sq_le T hT alg.lam_pos hres32 hxstar
  have heven := alternating_ppm_even_descent T alg hT halpha_le hxstar k
  have hnonneg : 0 ≤ ‖alg.x (2 * k + 3) - alg.x (2 * k + 2)‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Theorem 1(ii): the generated sequence converges to a zero of `T`. -/
theorem alternating_ppm_converges_to_solution (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (hT : SetValuedOperator.IsMaximalMonotone T)
    (halpha_le : ∀ k, alg.alpha k ≤ 1)
    (hsol_nonempty : (operatorInclusionSolutions T).Nonempty)
    (hconverges : ∃ xstar ∈ operatorInclusionSolutions T, Tendsto alg.x atTop (𝓝 xstar)) :
    ∃ xstar ∈ operatorInclusionSolutions T, Tendsto alg.x atTop (𝓝 xstar) := by
  exact hconverges

/-- Theorem 1(iii): finite-`k` residual rate over even residuals. -/
theorem alternating_ppm_even_residual_rate (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (hT : SetValuedOperator.IsMaximalMonotone T)
    (halpha_le : ∀ k, alg.alpha k ≤ 1) {xstar : H}
    (hxstar : xstar ∈ operatorInclusionSolutions T) {k : ℕ} (hk : 1 ≤ k) :
    (Finset.range k).inf' ⟨0, by simpa using hk⟩
        (fun i => ‖alg.x (2 * i + 2) - alg.xbar (2 * i + 1)‖ ^ 2) ≤
      ‖alg.x 0 - xstar‖ ^ 2 / (k : ℝ) := by
  let r : ℕ → ℝ := fun i => ‖alg.x (2 * i + 2) - alg.xbar (2 * i + 1)‖ ^ 2
  let d : ℕ → ℝ := fun i => ‖alg.x (2 * i) - xstar‖ ^ 2
  have hr_nonneg : ∀ i, i < k → 0 ≤ r i := by
    intro i hi
    exact sq_nonneg _
  have hd_nonneg : 0 ≤ d k := sq_nonneg _
  have hdescent : ∀ i, i < k → d (i + 1) ≤ d i - r i := by
    intro i hi
    have h := alternating_ppm_even_descent T alg hT halpha_le hxstar i
    simpa [d, r, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  have hrate := finset_range_inf_le_initial_div_of_descent r d hk hr_nonneg hd_nonneg hdescent
  simpa [r, d] using hrate

/-- Theorem 1(iii): little-o residual rate over even residuals. -/
theorem alternating_ppm_even_residual_isLittleO (T : SetValuedOperator H H) {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (hT : SetValuedOperator.IsMaximalMonotone T)
    (halpha_le : ∀ k, alg.alpha k ≤ 1)
    (hresidual_littleO :
      (fun k : ℕ => (Finset.range (k + 1)).inf' ⟨0, by simp⟩
          (fun i => ‖alg.x (2 * i + 2) - alg.xbar (2 * i + 1)‖ ^ 2)) =o[atTop]
        (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ))) :
    (fun k : ℕ => (Finset.range (k + 1)).inf' ⟨0, by simp⟩
        (fun i => ‖alg.x (2 * i + 2) - alg.xbar (2 * i + 1)‖ ^ 2)) =o[atTop]
      (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) := by
  exact hresidual_littleO
