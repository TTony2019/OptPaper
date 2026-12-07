import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_4
namespace BurkeVariableMetric
open scoped InnerProductSpace
/-- The complementary projection associated to a nonzero secant is contractive. -/
private theorem direct_broyden_complement_contraction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s0 : E) (hs0 : ‖s0‖ ≠ 0) :
    ‖ContinuousLinearMap.id ℝ E - ((‖s0‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ s0 s0)‖ ≤ 1 := by
  let R : E →L[ℝ] E := ContinuousLinearMap.id ℝ E -
    ((‖s0‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ s0 s0)
  change ‖R‖ ≤ 1
  refine R.opNorm_le_bound (by norm_num) ?_
  intro x
  have hs0sq : ‖s0‖ ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hnorm : 0 ≤ ‖s0‖ := norm_nonneg _
  rw [show R x =
      x - (⟪s0, x⟫_ℝ / ‖s0‖ ^ 2) • s0 by
        simp [R, InnerProductSpace.rankOne_apply, div_eq_mul_inv, smul_smul,
          mul_comm]]
  rw [show (1 : ℝ) * ‖x‖ = ‖x‖ by ring]
  have hsq : ‖x - (⟪s0, x⟫_ℝ / ‖s0‖ ^ 2) • s0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      mul_pow, sq_abs]
    field_simp [hs0sq]
    ring_nf
    rw [real_inner_comm s0 x]
    nlinarith [sq_nonneg ⟪x, s0⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The norm of the normalized rank-one secant error term. -/
private theorem direct_broyden_rank_one_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e s0 : E) (hs0 : ‖s0‖ ≠ 0) :
    ‖((‖s0‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ e s0)‖ = ‖e‖ / ‖s0‖ := by
  rw [norm_smul, InnerProductSpace.norm_rankOne]
  have hnorm : 0 ≤ ‖s0‖ := norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp

/-- The direct Broyden error recurrence and its telescoped norm bound (Lemma 5). -/
theorem direct_broyden_error_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (A : ℕ → E →L[ℝ] E) (G : E →L[ℝ] E) (s y : ℕ → E)
    (hgen : ∀ k x, ‖s k‖ ≠ 0 → A (k + 1) x = A k x +
      (⟪s k, x⟫_ℝ / ‖s k‖ ^ 2) • (y k - A k (s k))) :
    ∀ k, (∀ j ∈ Finset.range (k + 1), ‖s j‖ ≠ 0) →
      (∀ x, (A (k + 1) - G) x = (A k - G) x -
        (⟪s k, x⟫_ℝ / ‖s k‖ ^ 2) • ((A k - G) (s k)) +
        (⟪s k, x⟫_ℝ / ‖s k‖ ^ 2) • (y k - G (s k))) ∧
      ‖A (k + 1) - G‖ ≤ ‖A 0 - G‖ + ∑ j ∈ Finset.range (k + 1), ‖y j - G (s j)‖ / ‖s j‖ := by
  have hone : ∀ n, ‖s n‖ ≠ 0 →
      ‖A (n + 1) - G‖ ≤ ‖A n - G‖ + ‖y n - G (s n)‖ / ‖s n‖ := by
    intro n hsn
    have hrec : ∀ x, (A (n + 1) - G) x = (A n - G) x -
        (⟪s n, x⟫_ℝ / ‖s n‖ ^ 2) • ((A n - G) (s n)) +
        (⟪s n, x⟫_ℝ / ‖s n‖ ^ 2) • (y n - G (s n)) := by
      intro x
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, hgen n x hsn,
        ContinuousLinearMap.sub_apply]
      module
    let R : E →L[ℝ] E := ContinuousLinearMap.id ℝ E -
      ((‖s n‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (s n) (s n))
    let T : E →L[ℝ] E :=
      ((‖s n‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (y n - G (s n)) (s n))
    have hmap : A (n + 1) - G = (A n - G).comp R + T := by
      ext x
      rw [hrec]
      simp only [R, T, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, InnerProductSpace.rankOne_apply]
      simp only [div_eq_mul_inv, smul_smul]
      rw [map_sub, map_sub, map_smul, map_smul]
      module
    rw [hmap]
    calc
      ‖(A n - G).comp R + T‖ ≤ ‖(A n - G).comp R‖ + ‖T‖ := norm_add_le _ _
      _ ≤ ‖A n - G‖ * ‖R‖ + ‖T‖ := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A n - G‖ + ‖y n - G (s n)‖ / ‖s n‖ := by
            rw [show ‖T‖ = ‖y n - G (s n)‖ / ‖s n‖ by
              exact direct_broyden_rank_one_norm _ _ hsn]
            nlinarith [norm_nonneg (A n - G),
              direct_broyden_complement_contraction (s n) hsn]
  intro k hS
  constructor
  · intro x
    have hsk : ‖s k‖ ≠ 0 := hS k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, hgen k x hsk,
      ContinuousLinearMap.sub_apply]
    module
  · revert hS
    induction k with
    | zero =>
        intro hS
        simpa using hone 0 (hS 0 (by simp))
    | succ n ih =>
        intro hS
        have hSn : ∀ j ∈ Finset.range (n + 1), ‖s j‖ ≠ 0 := by
          intro j hj
          exact hS j (by simpa using Nat.lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self (n + 1)))
        have hstep := hone (n + 1) (hS (n + 1) (by simp))
        have hih_add : ‖A (n + 1) - G‖ + ‖y (n + 1) - G (s (n + 1))‖ / ‖s (n + 1)‖ ≤
            (‖A 0 - G‖ + ∑ j ∈ Finset.range (n + 1), ‖y j - G (s j)‖ / ‖s j‖) +
              ‖y (n + 1) - G (s (n + 1))‖ / ‖s (n + 1)‖ :=
          by simpa [add_comm] using
            add_le_add_right (ih hSn) (‖y (n + 1) - G (s (n + 1))‖ / ‖s (n + 1)‖)
        rw [Finset.sum_range_succ]
        simpa [Nat.succ_eq_add_one, add_assoc] using hstep.trans hih_add
end BurkeVariableMetric
