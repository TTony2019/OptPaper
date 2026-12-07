import Foundation.SetValued.Resolvent
import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_prop_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3

open scoped Pointwise
namespace BurkeVariableMetric
open scoped InnerProductSpace

/-- On a tail on which the proximal parameters agree, maximal monotonicity
forces the corresponding displacement maps to agree. -/
private theorem eventual_D_eq_of_eventual_lambda {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E)
    (hT : SetValuedOperator.IsMaximalMonotone alg.T) :
    (∀ᶠ k in Filter.atTop, alg.lam k = alg.lam (k + 1)) →
      ∀ᶠ k in Filter.atTop, ∀ x : E, alg.D k x = alg.D (k + 1) x := by
  intro hlam
  filter_upwards [hlam] with k hk x
  let P : E → E := fun z => z + alg.D k z
  let Q : E → E := fun z => z + alg.D (k + 1) z
  have hkpos : 0 < alg.lam k := lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one k)
  have hkp1pos : 0 < alg.lam (k + 1) :=
    lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one (k + 1))
  have hP : P x ∈ ((alg.lam k : ℝ) • alg.T).resolvent x := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    refine ⟨-(alg.lam k)⁻¹ • alg.D k x, alg.proximal_displacement k x, ?_⟩
    dsimp [P]
    have hne : alg.lam k ≠ 0 := ne_of_gt hkpos
    rw [neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel
  have hQ : Q x ∈ ((alg.lam k : ℝ) • alg.T).resolvent x := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    refine ⟨-(alg.lam (k + 1))⁻¹ • alg.D (k + 1) x,
      alg.proximal_displacement (k + 1) x, ?_⟩
    dsimp [Q]
    rw [hk]
    have hne : alg.lam (k + 1) ≠ 0 := ne_of_gt hkp1pos
    rw [neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hne, one_smul]
    abel
  have hPQ : P x = Q x := SetValuedOperator.resolvent_unique_of_monotone hT.1 hkpos hP hQ
  dsimp [P, Q] at hPQ
  exact add_left_cancel hPQ

/-- The BFGS curvature inequality holds eventually (Lemma 2). -/
theorem eventual_positive_curvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E) (zbar : E) (J : E →L[ℝ] E)
    (w : ℕ → E) (hseq : w = alg.w)
    (hT : SetValuedOperator.IsMaximalMonotone alg.T)
    (hdelta_nonneg : ∀ k, 0 ≤ alg.approximation_error k)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J)
    (hstep_ne : ∀ᶠ k in Filter.atTop, alg.z (k + 1) - alg.z k ≠ 0) :
    ∀ᶠ k in Filter.atTop, 0 < ⟪w k - w (k + 1), alg.z (k + 1) - alg.z k⟫_ℝ := by
  subst w
  rcases eventual_vmppa_estimates alg zbar J hT hdelta_nonneg hlocal with
    ⟨L0, L1, L2, L3, L4, hL0, hL1, hL2, hL3, hL4, hest⟩
  rcases hlocal.eventually_constant_lambda with ⟨k0, lam0, hlam0, hlamtail⟩
  have hlam : ∀ᶠ k in Filter.atTop, alg.lam k = alg.lam (k + 1) := by
    filter_upwards [Filter.eventually_ge_atTop k0] with k hk
    rw [hlamtail k hk, hlamtail (k + 1) (by omega)]
  have hD := eventual_D_eq_of_eventual_lambda alg hT hlam
  have hestnext := (Filter.tendsto_add_atTop_nat 1).eventually hest
  have hδlim := hlocal.local_criterion.2.tendsto_atTop_zero
  have hsmall0 : ∀ᶠ k in Filter.atTop, alg.approximation_error k < 1 / (16 * L0) :=
    hδlim.eventually (eventually_lt_nhds (by positivity))
  have hδnextlim := hδlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hsmall1 : ∀ᶠ k in Filter.atTop, alg.approximation_error (k + 1) < 1 / (16 * L0 * L4) :=
    hδnextlim.eventually (eventually_lt_nhds (by positivity))
  filter_upwards [hest, hestnext, hD, hstep_ne, hsmall0, hsmall1] with k hk hknext hDk hne hδ0 hδ1
  rcases hk with ⟨hwstep, hwD, hstep_lo, hstep_hi, hDstep, hnext, hres, hresstep, hdifference⟩
  let s : E := alg.z (k + 1) - alg.z k
  let d : E := alg.D k (alg.z k) - alg.D (k + 1) (alg.z (k + 1))
  let r : ℕ → E := fun i => alg.w i - alg.D i (alg.z i)
  have hdecomp : alg.w k - alg.w (k + 1) = d + r k - r (k + 1) := by
    dsimp [d, r]
    abel
  have hP : ∀ z : E, z + alg.D k z ∈ (alg.lam k • alg.T).resolvent z := by
    intro z
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    refine ⟨-(alg.lam k)⁻¹ • alg.D k z, alg.proximal_displacement k z, ?_⟩
    have hkpos : 0 < alg.lam k := lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one k)
    have hkne : alg.lam k ≠ 0 := ne_of_gt hkpos
    rw [neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ hkne, one_smul]
    abel
  have hPD : ∀ z : E, alg.D k z = (z + alg.D k z) - z := by intro z; abel
  have hkpos : 0 < alg.lam k := lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one k)
  have hfirm := (proximal_displacement_properties alg.T (alg.lam k) hT hkpos
    (fun z => z + alg.D k z) (alg.D k) hP hPD).2.2.1 (alg.z (k + 1)) (alg.z k)
  have hfirm' : 0 ≤ ⟪s, d⟫_ℝ - ‖d‖ ^ 2 := by
    have hfirst : (alg.z (k + 1) + alg.D k (alg.z (k + 1))) -
        (alg.z k + alg.D k (alg.z k)) = s - d := by
      dsimp [s, d]
      rw [hDk (alg.z (k + 1))]
      abel
    have hsecond : alg.D k (alg.z (k + 1)) - alg.D k (alg.z k) = -d := by
      dsimp [d]
      rw [hDk (alg.z (k + 1))]
      abel
    rw [hfirst, hsecond, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq] at hfirm
    nlinarith
  have hsq : (1 / 4 : ℝ) * ‖s‖ ^ 2 ≤ ‖d‖ ^ 2 := by
    have hhalf : (1 / 2 : ℝ) * ‖s‖ ≤ ‖d‖ := by
      simpa [s, d] using hdifference
    have hsquares : ((1 / 2 : ℝ) * ‖s‖) ^ 2 ≤ ‖d‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hhalf
    nlinarith only [hsquares]
  have hsd : (1 / 4 : ℝ) * ‖s‖ ^ 2 ≤ ⟪s, d⟫_ℝ := le_trans hsq (by nlinarith [hfirm'])
  have hrs : -‖s‖ * ‖r k‖ ≤ ⟪s, r k⟫_ℝ := by
    simpa [neg_mul] using (neg_le_of_abs_le (abs_real_inner_le_norm s (r k)))
  have hrsnext : -‖s‖ * ‖r (k + 1)‖ ≤ -⟪s, r (k + 1)⟫_ℝ := by
    have h := le_of_abs_le (abs_real_inner_le_norm s (r (k + 1)))
    have := neg_le_neg h
    simpa [neg_mul] using this
  have hrk : ‖r k‖ ≤ alg.approximation_error k * L0 * ‖s‖ := by
    dsimp [r, s]
    exact le_trans hres hresstep
  have hrnext : ‖r (k + 1)‖ ≤ alg.approximation_error (k + 1) * L0 * L4 * ‖s‖ := by
    dsimp [r, s]
    calc
      ‖alg.w (k + 1) - alg.D (k + 1) (alg.z (k + 1))‖ ≤
          alg.approximation_error (k + 1) * L0 * ‖alg.z (k + 2) - alg.z (k + 1)‖ := by
        simpa [Nat.add_assoc] using
          (le_trans hknext.2.2.2.2.2.2.1 hknext.2.2.2.2.2.2.2.1)
      _ ≤ alg.approximation_error (k + 1) * L0 * L4 * ‖alg.z (k + 1) - alg.z k‖ := by
        have hnonneg : 0 ≤ alg.approximation_error (k + 1) * L0 :=
          mul_nonneg (hdelta_nonneg _) hL0.le
        calc
          alg.approximation_error (k + 1) * L0 * ‖alg.z (k + 2) - alg.z (k + 1)‖ ≤
              (alg.approximation_error (k + 1) * L0) *
                (L4 * ‖alg.z (k + 1) - alg.z k‖) :=
            mul_le_mul_of_nonneg_left hnext hnonneg
          _ = alg.approximation_error (k + 1) * L0 * L4 *
                ‖alg.z (k + 1) - alg.z k‖ := by ring
  have hsnonneg : 0 ≤ ‖s‖ := norm_nonneg _
  have hspos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa [s] using hne))
  rw [hdecomp, inner_sub_left, inner_add_left]
  rw [real_inner_comm d s] at hsd
  have hcoef : 0 < (1 / 4 : ℝ) - alg.approximation_error k * L0 -
      alg.approximation_error (k + 1) * L0 * L4 := by
    have hsmall0' : alg.approximation_error k * L0 < 1 / 16 := by
      calc
        alg.approximation_error k * L0 < (1 / (16 * L0)) * L0 :=
          mul_lt_mul_of_pos_right hδ0 hL0
        _ = 1 / 16 := by field_simp
    have hsmall1' : alg.approximation_error (k + 1) * L0 * L4 < 1 / 16 := by
      calc
        alg.approximation_error (k + 1) * L0 * L4 <
            (1 / (16 * L0 * L4)) * L0 * L4 := by
          gcongr
        _ = 1 / 16 := by field_simp
    linarith
  have hbound : ((1 / 4 : ℝ) - alg.approximation_error k * L0 -
      alg.approximation_error (k + 1) * L0 * L4) * ‖s‖ ^ 2 ≤
      ⟪d, s⟫_ℝ + ⟪r k, s⟫_ℝ - ⟪r (k + 1), s⟫_ℝ := by
    have hrsk : -‖s‖ * ‖r k‖ ≤ ⟪r k, s⟫_ℝ := by
      simpa [real_inner_comm] using hrs
    have hrsnext' : -‖s‖ * ‖r (k + 1)‖ ≤ -⟪r (k + 1), s⟫_ℝ := by
      simpa [real_inner_comm] using hrsnext
    have hprod1 : ‖s‖ * ‖r k‖ ≤ alg.approximation_error k * L0 * ‖s‖ ^ 2 := by
      calc
        ‖s‖ * ‖r k‖ ≤ ‖s‖ * (alg.approximation_error k * L0 * ‖s‖) :=
          mul_le_mul_of_nonneg_left hrk hsnonneg
        _ = alg.approximation_error k * L0 * ‖s‖ ^ 2 := by ring
    have hprod2 : ‖s‖ * ‖r (k + 1)‖ ≤
        alg.approximation_error (k + 1) * L0 * L4 * ‖s‖ ^ 2 := by
      calc
        ‖s‖ * ‖r (k + 1)‖ ≤
            ‖s‖ * (alg.approximation_error (k + 1) * L0 * L4 * ‖s‖) :=
          mul_le_mul_of_nonneg_left hrnext hsnonneg
        _ = alg.approximation_error (k + 1) * L0 * L4 * ‖s‖ ^ 2 := by ring
    nlinarith only [hsd, hrsk, hrsnext', hprod1, hprod2]
  exact lt_of_lt_of_le (mul_pos hcoef hspos) hbound
end BurkeVariableMetric
