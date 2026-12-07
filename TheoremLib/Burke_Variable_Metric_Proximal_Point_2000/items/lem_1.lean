import Foundation.SetValued.Resolvent
import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_prop_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3

open scoped Pointwise
set_option maxHeartbeats 800000
namespace BurkeVariableMetric

private theorem vmppa_displacement_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E)
    (zbar : E) (hT : SetValuedOperator.IsMaximalMonotone alg.T)
    (hzmem : (0 : E) ∈ alg.T zbar) (k : ℕ) :
    ‖alg.D k (alg.z k)‖ ≤ ‖alg.z k - zbar‖ := by
  have hlam : 0 < alg.lam k := lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one k)
  let P : E → E := fun z => z + alg.D k z
  have hP : ∀ z, P z ∈ ((alg.lam k : ℝ) • alg.T).resolvent z := by
    intro z
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    refine ⟨-(alg.lam k)⁻¹ • alg.D k z, alg.proximal_displacement k z, ?_⟩
    have hne : alg.lam k ≠ 0 := ne_of_gt hlam
    dsimp [P]
    rw [neg_smul]
    rw [smul_neg]
    rw [smul_smul]
    rw [mul_inv_cancel₀ hne, one_smul]
    abel
  have hPD : ∀ z, alg.D k z = P z - z := by
    intro z
    dsimp [P]
    abel
  have hzbar : zbar ∈ ((alg.lam k : ℝ) • alg.T).resolvent zbar := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    exact ⟨0, hzmem, by simp⟩
  have hPzero : P zbar = zbar := by
    have huniq := SetValuedOperator.resolvent_unique_of_monotone hT.1 hlam (hP zbar) hzbar
    exact huniq
  have hfour := (proximal_displacement_properties alg.T (alg.lam k) hT hlam P (alg.D k) hP hPD).2.2.2
  have hsquare := hfour (alg.z k) zbar
  rw [hPzero] at hsquare
  have hDzero : alg.D k zbar = 0 := by
    rw [hPD, hPzero]
    abel
  rw [hDzero] at hsquare
  have hsq : ‖alg.D k (alg.z k)‖ ^ 2 ≤ ‖alg.z k - zbar‖ ^ 2 := by
    simpa using le_trans (le_add_of_nonneg_left (sq_nonneg ‖P (alg.z k) - zbar‖)) hsquare
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem div_bound_of_mul_le {a x y : ℝ} (ha : 0 < a)
    (h : a * x ≤ y) : x ≤ a⁻¹ * y := by
  simpa [div_eq_mul_inv, mul_comm] using (le_div_iff₀ ha).2 (by simpa [mul_comm] using h)

private theorem eventually_norm_sub_le_of_linear_convergence {E : Type*}
    [NormedAddCommGroup E] (z : ℕ → E) (zbar : E) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {k0 : ℕ}
    (hrate : ∀ k ≥ k0, ‖z (k + 1) - zbar‖ ≤ q * ‖z k - zbar‖) :
    ∀ r : ℝ, 0 < r → ∀ᶠ k in Filter.atTop, ‖z k - zbar‖ ≤ r := by
  intro r hr
  have hpow : ∀ n : ℕ, ‖z (k0 + n) - zbar‖ ≤ q ^ n * ‖z k0 - zbar‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        ‖z (k0 + (n + 1)) - zbar‖ = ‖z ((k0 + n) + 1) - zbar‖ := by congr 1 <;> omega
        _ ≤ q * ‖z (k0 + n) - zbar‖ := hrate _ (by omega)
        _ ≤ q * (q ^ n * ‖z k0 - zbar‖) :=
          mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (n + 1) * ‖z k0 - zbar‖ := by ring
  have htend : Filter.Tendsto (fun n : ℕ => q ^ n * ‖z k0 - zbar‖)
      Filter.atTop (nhds 0) :=
    by simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => ‖z k0 - zbar‖)
          Filter.atTop (nhds ‖z k0 - zbar‖)))
  have hev : ∀ᶠ n : ℕ in Filter.atTop, q ^ n * ‖z k0 - zbar‖ ≤ r :=
    htend.eventually (eventually_le_nhds hr)
  rcases Filter.eventually_atTop.1 hev with ⟨N, hN⟩
  refine Filter.eventually_atTop.2 ⟨k0 + N, fun k hk => ?_⟩
  have hk0 : k0 ≤ k := le_trans (Nat.le_add_right _ _) hk
  have hNk : N ≤ k - k0 := by omega
  have hindex : k0 + (k - k0) = k := Nat.add_sub_of_le hk0
  calc
    ‖z k - zbar‖ = ‖z (k0 + (k - k0)) - zbar‖ := by rw [hindex]
    _ ≤ q ^ (k - k0) * ‖z k0 - zbar‖ := hpow _
    _ ≤ r := hN _ hNk

private theorem vmppa_inverse_linearization {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E)
    (J : E →L[ℝ] E) (hzero : alg.T.inverse 0 = {zbar})
    {k : ℕ} {lam0 eps tau : ℝ} (hlam0 : 0 < lam0) (hlam : alg.lam k = lam0)
    (hlin : ∀ w z, 0 < ‖w‖ → ‖w‖ ≤ tau → z ∈ alg.T.inverse w →
      ‖z - zbar - J w‖ ≤ eps * ‖w‖)
    (hsmall : ‖alg.D k (alg.z k)‖ ≤ lam0 * tau) :
    ‖alg.z k - zbar + alg.D k (alg.z k) - J (-(lam0⁻¹) • alg.D k (alg.z k))‖ ≤
      eps * (lam0⁻¹ * ‖alg.D k (alg.z k)‖) := by
  let d : E := alg.D k (alg.z k)
  let u : E := -(lam0⁻¹) • d
  have hu_norm : ‖u‖ = lam0⁻¹ * ‖d‖ := by
    dsimp [u]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)]
  have hu_small : ‖u‖ ≤ tau := by
    rw [hu_norm]
    have := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hlam0.le)
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam0), one_mul] at this
    exact this
  have hmem : alg.z k + d ∈ alg.T.inverse u := by
    rw [SetValuedOperator.mem_inverse_iff]
    simpa [u, d, hlam] using alg.proximal_displacement k (alg.z k)
  by_cases hd : d = 0
  · have hz : alg.z k = zbar := by
      have : alg.z k ∈ alg.T.inverse 0 := by simpa [u, hd] using hmem
      rw [hzero] at this
      simpa using this
    rw [← hz]
    simpa [d, hd]
  · have hu_pos : 0 < ‖u‖ := by
      rw [hu_norm]
      exact mul_pos (inv_pos.mpr hlam0) (norm_pos_iff.mpr hd)
    have h := hlin u (alg.z k + d) hu_pos hu_small hmem
    rw [hu_norm] at h
    convert h using 1 <;> dsimp [d, u] <;> abel

/-- Equal proximal parameters give equal displacement maps, by uniqueness of
the positive resolvent of a maximal monotone operator. -/
private theorem vmppa_D_eq_of_lambda_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E)
    (hT : SetValuedOperator.IsMaximalMonotone alg.T) {i j : ℕ}
    (hlam : alg.lam i = alg.lam j) (x : E) : alg.D i x = alg.D j x := by
  let P : E := x + alg.D i x
  let Q : E := x + alg.D j x
  have hipos : 0 < alg.lam i := lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one i)
  have hjpos : 0 < alg.lam j := lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one j)
  have hP : P ∈ ((alg.lam i : ℝ) • alg.T).resolvent x := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    refine ⟨-(alg.lam i)⁻¹ • alg.D i x, alg.proximal_displacement i x, ?_⟩
    dsimp [P]
    rw [neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ (ne_of_gt hipos), one_smul]
    abel
  have hQ : Q ∈ ((alg.lam i : ℝ) • alg.T).resolvent x := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq]
    refine ⟨-(alg.lam j)⁻¹ • alg.D j x, alg.proximal_displacement j x, ?_⟩
    dsimp [Q]
    rw [hlam]
    rw [neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ (ne_of_gt hjpos), one_smul]
    abel
  have hPQ : P = Q := SetValuedOperator.resolvent_unique_of_monotone hT.1 hipos hP hQ
  dsimp [P, Q] at hPQ
  exact add_left_cancel hPQ

/-- Estimates (a)–(e) for an execution contracting to a zero of the operator.
The error criterion uses the current displacement map at each index. -/
theorem eventual_vmppa_basic_estimates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E)
    (hzero : (0 : E) ∈ alg.T zbar)
    (hdelta_nonneg : ∀ k, 0 ≤ alg.approximation_error k)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (kq : ℕ)
    (hrate : ∀ k ≥ kq, ‖alg.z (k + 1) - zbar‖ ≤ q * ‖alg.z k - zbar‖) :
    ∀ᶠ k in Filter.atTop,
      ‖alg.w k‖ ≤ (1 - q)⁻¹ ^ 2 * ‖alg.z (k + 1) - alg.z k‖ ∧
      ‖alg.w k‖ ≤ (1 - q)⁻¹ ^ 2 * ‖alg.D k (alg.z k)‖ ∧
      (1 - q) * ‖alg.z k - zbar‖ ≤ ‖alg.z (k + 1) - alg.z k‖ ∧
      ‖alg.z (k + 1) - alg.z k‖ ≤ (1 + q) * ‖alg.z k - zbar‖ ∧
      ‖alg.D k (alg.z k)‖ ≤ (1 - q)⁻¹ * ‖alg.z (k + 1) - alg.z k‖ ∧
      ‖alg.z (k + 2) - alg.z (k + 1)‖ ≤ q * (1 + q) * (1 - q)⁻¹ *
        ‖alg.z (k + 1) - alg.z k‖ ∧
      ‖alg.w k - alg.D k (alg.z k)‖ ≤ alg.approximation_error k * ‖alg.w k‖ ∧
      alg.approximation_error k * ‖alg.w k‖ ≤ alg.approximation_error k * (1 - q)⁻¹ ^ 2 *
        ‖alg.z (k + 1) - alg.z k‖ := by
  have hqm : 0 < 1 - q := sub_pos.mpr hq1
  have hcrit (k : ℕ) : ‖alg.w k - alg.D k (alg.z k)‖ ≤ alg.approximation_error k * ‖alg.w k‖ := by
    obtain ⟨_, ⟨p, hp, rfl⟩, herr⟩ := alg.approximation.1 k
    have hlam : 0 < alg.lam k := zero_lt_one.trans_le (alg.lambda_ge_one k)
    change p ∈ (alg.lam k • alg.T).resolvent (alg.z k) at hp
    have hp_eq := SetValuedOperator.resolvent_unique_of_monotone alg.maximal_monotone.1 hlam hp
      (SetValuedOperator.resolventMap_mem alg.T alg.maximal_monotone (alg.lam k) hlam (alg.z k))
    simpa only [VariableMetricProximalPoint.D, hp_eq] using herr
  have hdelta_tendsto := alg.approximation.2.tendsto_atTop_zero
  have hdelta_small : ∀ᶠ k in Filter.atTop, alg.approximation_error k < q :=
    hdelta_tendsto.eventually (eventually_lt_nhds hq0)
  rcases Filter.eventually_atTop.1 hdelta_small with ⟨kdelta, hdelta_tail⟩

  have htail : ∀ᶠ k in Filter.atTop, k ≥ kq ∧ k ≥ kdelta :=
    Filter.eventually_atTop.2 ⟨max kq kdelta, fun k hk =>
      ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩⟩
  filter_upwards [htail] with k hk
  have hkq : k ≥ kq := hk.1
  have hδ : alg.approximation_error k < q := hdelta_tail k hk.2
  have hδnonneg : 0 ≤ alg.approximation_error k := hdelta_nonneg k
  have hδm : 0 < 1 - alg.approximation_error k := by linarith
  have hstep_upper : ‖alg.z (k + 1) - alg.z k‖ ≤ (1 + q) * ‖alg.z k - zbar‖ := by
    calc
      ‖alg.z (k + 1) - alg.z k‖ = ‖(alg.z (k + 1) - zbar) - (alg.z k - zbar)‖ := by abel_nf
      _ ≤ ‖alg.z (k + 1) - zbar‖ + ‖alg.z k - zbar‖ := norm_sub_le _ _
      _ ≤ q * ‖alg.z k - zbar‖ + ‖alg.z k - zbar‖ := by gcongr; exact hrate k hkq
      _ = (1 + q) * ‖alg.z k - zbar‖ := by ring
  have hstep_lower : (1 - q) * ‖alg.z k - zbar‖ ≤ ‖alg.z (k + 1) - alg.z k‖ := by
    have htriangle : ‖alg.z k - zbar‖ ≤ ‖alg.z (k + 1) - alg.z k‖ + ‖alg.z (k + 1) - zbar‖ := by
      calc
        ‖alg.z k - zbar‖ = ‖(alg.z k - alg.z (k + 1)) + (alg.z (k + 1) - zbar)‖ := by abel_nf
        _ ≤ ‖alg.z k - alg.z (k + 1)‖ + ‖alg.z (k + 1) - zbar‖ := norm_add_le _ _
        _ = ‖alg.z (k + 1) - alg.z k‖ + ‖alg.z (k + 1) - zbar‖ := by rw [norm_sub_rev]
    nlinarith [hrate k hkq]
  have hdist_step : ‖alg.z k - zbar‖ ≤ (1 - q)⁻¹ * ‖alg.z (k + 1) - alg.z k‖ :=
    div_bound_of_mul_le hqm hstep_lower
  have hD : ‖alg.D k (alg.z k)‖ ≤ ‖alg.z k - zbar‖ :=
    vmppa_displacement_norm_le alg zbar alg.maximal_monotone hzero k
  have hresidual : ‖alg.w k‖ ≤ (1 - alg.approximation_error k)⁻¹ * ‖alg.D k (alg.z k)‖ := by
    have htri : ‖alg.w k‖ ≤ ‖alg.w k - alg.D k (alg.z k)‖ + ‖alg.D k (alg.z k)‖ := by
      calc
        ‖alg.w k‖ = ‖(alg.w k - alg.D k (alg.z k)) + alg.D k (alg.z k)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    exact div_bound_of_mul_le hδm (by nlinarith [hcrit k])
  have hinv : (1 - alg.approximation_error k)⁻¹ ≤ (1 - q)⁻¹ :=
    (inv_le_inv₀ hδm hqm).2 (by linarith)
  have hres_q : ‖alg.w k‖ ≤ (1 - q)⁻¹ * ‖alg.D k (alg.z k)‖ :=
    le_trans hresidual (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
  have hL0 : (1 - q)⁻¹ ≤ (1 - q)⁻¹ ^ 2 := by
    have hone : 1 ≤ (1 - q)⁻¹ := (one_le_inv₀ hqm).2 (by linarith)
    calc
      (1 - q)⁻¹ = (1 - q)⁻¹ * 1 := by ring
      _ ≤ (1 - q)⁻¹ * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hone (inv_nonneg.mpr hqm.le)
      _ = (1 - q)⁻¹ ^ 2 := by ring
  refine ⟨?_, ?_, hstep_lower, hstep_upper, ?_, ?_, hcrit k, ?_⟩
  · calc
      ‖alg.w k‖ ≤ (1 - q)⁻¹ * ‖alg.D k (alg.z k)‖ := hres_q
      _ ≤ (1 - q)⁻¹ * ‖alg.z k - zbar‖ := mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hqm.le)
      _ ≤ (1 - q)⁻¹ * ((1 - q)⁻¹ * ‖alg.z (k + 1) - alg.z k‖) :=
        mul_le_mul_of_nonneg_left hdist_step (inv_nonneg.mpr hqm.le)
      _ = (1 - q)⁻¹ ^ 2 * ‖alg.z (k + 1) - alg.z k‖ := by ring
  · exact le_trans hres_q (mul_le_mul_of_nonneg_right hL0 (norm_nonneg _))
  · exact le_trans hD hdist_step
  · have hnext_upper : ‖alg.z (k + 2) - alg.z (k + 1)‖ ≤ (1 + q) * ‖alg.z (k + 1) - zbar‖ := by
      calc
        ‖alg.z (k + 2) - alg.z (k + 1)‖ = ‖(alg.z (k + 2) - zbar) - (alg.z (k + 1) - zbar)‖ := by abel_nf
        _ ≤ ‖alg.z (k + 2) - zbar‖ + ‖alg.z (k + 1) - zbar‖ := norm_sub_le _ _
        _ ≤ q * ‖alg.z (k + 1) - zbar‖ + ‖alg.z (k + 1) - zbar‖ := by gcongr; exact hrate (k + 1) (by omega)
        _ = (1 + q) * ‖alg.z (k + 1) - zbar‖ := by ring
    calc
      ‖alg.z (k + 2) - alg.z (k + 1)‖ ≤ (1 + q) * (q * ‖alg.z k - zbar‖) := hnext_upper.trans (mul_le_mul_of_nonneg_left (hrate k hkq) (by positivity))
      _ ≤ (1 + q) * (q * ((1 - q)⁻¹ * ‖alg.z (k + 1) - alg.z k‖)) := by gcongr
      _ = q * (1 + q) * (1 - q)⁻¹ * ‖alg.z (k + 1) - alg.z k‖ := by ring
  · calc
      alg.approximation_error k * ‖alg.w k‖ ≤ alg.approximation_error k * ((1 - q)⁻¹ ^ 2 * ‖alg.z (k + 1) - alg.z k‖) := by
        apply mul_le_mul_of_nonneg_left
        · exact le_trans (le_trans hres_q (mul_le_mul_of_nonneg_left hD (inv_nonneg.mpr hqm.le)))
            (by simpa [mul_assoc, pow_two] using mul_le_mul_of_nonneg_left hdist_step (inv_nonneg.mpr hqm.le))
        · exact hδnonneg
      _ = alg.approximation_error k * (1 - q)⁻¹ ^ 2 * ‖alg.z (k + 1) - alg.z k‖ := by ring

/-- Eventual estimates (a)--(f) of Lemma 1 under the local hypotheses. -/
theorem eventual_vmppa_estimates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E) (J : E →L[ℝ] E)
    (hT : SetValuedOperator.IsMaximalMonotone alg.T)
    (hdelta_nonneg : ∀ k, 0 ≤ alg.approximation_error k)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J) :
    ∃ L0 L1 L2 L3 L4 : ℝ, 0 < L0 ∧ 0 < L1 ∧ 0 < L2 ∧ 0 < L3 ∧ 0 < L4 ∧
      ∀ᶠ k in Filter.atTop, ‖alg.w k‖ ≤ L0 * ‖alg.z (k + 1) - alg.z k‖ ∧
        ‖alg.w k‖ ≤ L0 * ‖alg.D k (alg.z k)‖ ∧
        L1 * ‖alg.z k - zbar‖ ≤ ‖alg.z (k + 1) - alg.z k‖ ∧ ‖alg.z (k + 1) - alg.z k‖ ≤ L2 * ‖alg.z k - zbar‖ ∧
        ‖alg.D k (alg.z k)‖ ≤ L3 * ‖alg.z (k + 1) - alg.z k‖ ∧
        ‖alg.z (k + 2) - alg.z (k + 1)‖ ≤ L4 * ‖alg.z (k + 1) - alg.z k‖ ∧
        ‖alg.w k - alg.D k (alg.z k)‖ ≤ alg.approximation_error k * ‖alg.w k‖ ∧
        alg.approximation_error k * ‖alg.w k‖ ≤ alg.approximation_error k * L0 * ‖alg.z (k + 1) - alg.z k‖ ∧
        ‖alg.D k (alg.z k) - alg.D (k + 1) (alg.z (k + 1))‖ ≥ (1 / 2 : ℝ) * ‖alg.z (k + 1) - alg.z k‖ := by
  rcases hlocal.linear_convergence with ⟨q, hq0, hq1, kq, hrate⟩
  have hqm : 0 < 1 - q := sub_pos.mpr hq1
  have hqnonneg : 0 ≤ q := hq0.le
  have hzmem : (0 : E) ∈ alg.T zbar := by
    rw [← SetValuedOperator.mem_inverse_iff, hlocal.inverse_zero]
    simp
  refine ⟨(1 - q)⁻¹ ^ 2, 1 - q, 1 + q, (1 - q)⁻¹,
    q * (1 + q) * (1 - q)⁻¹, by positivity, hqm, by positivity, by positivity,
    by positivity, ?_⟩
  rcases hlocal.eventually_constant_lambda with ⟨klam, lam0, hJlam, hlamtail⟩
  have hlam0 : 0 < lam0 := by
    rw [← hlamtail klam le_rfl]
    exact lt_of_lt_of_le zero_lt_one (alg.lambda_ge_one klam)
  let L4 : ℝ := q * (1 + q) * (1 - q)⁻¹
  have hL4 : 0 ≤ L4 := by dsimp [L4]; positivity
  have h1L4 : 0 < 1 + L4 := by linarith
  let eps : ℝ := lam0 * (1 - q) / (4 * (1 + L4))
  have heps : 0 < eps := by dsimp [eps]; positivity
  rcases hlocal.inverse_derivative with ⟨J', hJ', hderiv⟩
  subst J'
  rcases hderiv eps heps with ⟨tau, htau, hlin⟩
  have hsmall : ∀ᶠ k in Filter.atTop, ‖alg.z k - zbar‖ ≤ lam0 * tau :=
    eventually_norm_sub_le_of_linear_convergence alg.z zbar hq0 hq1 hrate _
      (mul_pos hlam0 htau)
  have hfinal : ∀ᶠ k in Filter.atTop,
      (1 / 2 : ℝ) * ‖alg.z (k + 1) - alg.z k‖ ≤
        ‖alg.D k (alg.z k) - alg.D (k + 1) (alg.z (k + 1))‖ := by
    filter_upwards [hsmall, (Filter.tendsto_add_atTop_nat 1).eventually hsmall,
      Filter.eventually_ge_atTop klam, Filter.eventually_ge_atTop kq] with k hk hk1 hkLam hkq
    have hlamk : alg.lam k = lam0 := hlamtail k hkLam
    have hlamk1 : alg.lam (k + 1) = lam0 := hlamtail _ (by omega)
    let s : E := alg.z (k + 1) - alg.z k
    let d0 : E := alg.D k (alg.z k)
    let d1 : E := alg.D (k + 1) (alg.z (k + 1))
    let d : E := d0 - d1
    let R : ℕ → E := fun i => alg.z i - zbar + alg.D i (alg.z i) - J (-(lam0⁻¹) • alg.D i (alg.z i))
    have hD0 : ‖alg.D k (alg.z k)‖ ≤ lam0 * tau :=
      (vmppa_displacement_norm_le alg zbar hT hzmem k).trans hk
    have hD1 : ‖alg.D (k + 1) (alg.z (k + 1))‖ ≤ lam0 * tau :=
      (vmppa_displacement_norm_le alg zbar hT hzmem (k + 1)).trans hk1
    have hR0 := vmppa_inverse_linearization alg zbar J hlocal.inverse_zero hlam0 hlamk hlin hD0
    have hR1 := vmppa_inverse_linearization alg zbar J hlocal.inverse_zero hlam0 hlamk1 hlin hD1
    have hstep_lower : (1-q) * ‖alg.z k-zbar‖ ≤ ‖s‖ := by
      have ht : ‖alg.z k-zbar‖ ≤ ‖s‖ + ‖alg.z (k+1)-zbar‖ := by
        dsimp [s]; calc
          ‖alg.z k-zbar‖ = ‖(alg.z k-alg.z (k+1)) + (alg.z (k+1)-zbar)‖ := by abel_nf
          _ ≤ _ := norm_add_le _ _
          _ = _ := by rw [norm_sub_rev]
      have hr := hrate k hkq
      dsimp [s] at ht ⊢
      nlinarith
    have hdist : ‖alg.z k-zbar‖ ≤ (1-q)⁻¹ * ‖s‖ := div_bound_of_mul_le hqm hstep_lower
    have hDstep : ‖alg.D k (alg.z k)‖ ≤ (1-q)⁻¹ * ‖s‖ :=
      (vmppa_displacement_norm_le alg zbar hT hzmem k).trans hdist
    have hnext : ‖alg.z (k+2)-alg.z (k+1)‖ ≤ L4 * ‖s‖ := by
      have hu : ‖alg.z (k+2)-alg.z (k+1)‖ ≤ (1+q) * ‖alg.z (k+1)-zbar‖ := by
        calc _ = ‖(alg.z (k+2)-zbar)-(alg.z (k+1)-zbar)‖ := by abel_nf
             _ ≤ _ := norm_sub_le _ _
             _ ≤ q*‖alg.z (k+1)-zbar‖+‖alg.z (k+1)-zbar‖ := by gcongr; exact hrate _ (by omega)
             _ = _ := by ring
      calc _ ≤ (1+q)*(q*‖alg.z k-zbar‖) := hu.trans (mul_le_mul_of_nonneg_left (hrate k hkq) (by positivity))
           _ ≤ (1+q)*(q*((1-q)⁻¹*‖s‖)) := by gcongr
           _ = L4*‖s‖ := by dsimp [L4]; ring
    have hstep_lower1 : (1-q) * ‖alg.z (k+1)-zbar‖ ≤ ‖alg.z (k+2)-alg.z (k+1)‖ := by
      have ht : ‖alg.z (k+1)-zbar‖ ≤ ‖alg.z (k+2)-alg.z (k+1)‖ + ‖alg.z (k+2)-zbar‖ := by
        calc _ = ‖(alg.z (k+1)-alg.z (k+2)) + (alg.z (k+2)-zbar)‖ := by abel_nf
             _ ≤ _ := norm_add_le _ _
             _ = _ := by rw [norm_sub_rev]
      nlinarith [hrate (k+1) (by omega)]
    have hD1step : ‖alg.D (k+1) (alg.z (k+1))‖ ≤ (1-q)⁻¹ * (L4*‖s‖) :=
      (vmppa_displacement_norm_le alg zbar hT hzmem _).trans
        ((div_bound_of_mul_le hqm hstep_lower1).trans
          (mul_le_mul_of_nonneg_left (by simpa [s] using hnext) (inv_nonneg.mpr hqm.le)))
    have hcoef : eps * (lam0⁻¹ * (1-q)⁻¹) = 1 / (4*(1+L4)) := by
      dsimp [eps]
      field_simp [ne_of_gt hlam0, ne_of_gt hqm, ne_of_gt h1L4]
    have hR0' : ‖R k‖ ≤ (1/(4*(1+L4))) * ‖s‖ := by
      rw [show R k = _ from rfl]
      calc _ ≤ eps*(lam0⁻¹*‖alg.D k (alg.z k)‖) := hR0
           _ ≤ eps*(lam0⁻¹*((1-q)⁻¹*‖s‖)) := by gcongr
           _ = _ := by calc
             eps*(lam0⁻¹*((1-q)⁻¹*‖s‖)) = (eps*(lam0⁻¹*(1-q)⁻¹))*‖s‖ := by ring
             _ = _ := by rw [hcoef]
    have hR1' : ‖R (k+1)‖ ≤ (1/(4*(1+L4))) * L4 * ‖s‖ := by
      rw [show R (k+1) = _ from rfl]
      calc _ ≤ eps*(lam0⁻¹*‖alg.D (k+1) (alg.z (k+1))‖) := hR1
           _ ≤ eps*(lam0⁻¹*((1-q)⁻¹*(L4*‖s‖))) := by gcongr
           _ = _ := by calc
             eps*(lam0⁻¹*((1-q)⁻¹*(L4*‖s‖)) ) = (eps*(lam0⁻¹*(1-q)⁻¹))*L4*‖s‖ := by ring
             _ = _ := by rw [hcoef]
    have hR : ‖R (k+1)-R k‖ ≤ (1/4:ℝ)*‖s‖ := by
      calc _ ≤ ‖R (k+1)‖+‖R k‖ := norm_sub_le _ _
           _ ≤ (1/(4*(1+L4)))*L4*‖s‖ + (1/(4*(1+L4)))*‖s‖ := by gcongr
           _ = _ := by field_simp [ne_of_gt h1L4]; ring
    have hid : s = (d - J (-(lam0⁻¹) • d)) + (R (k+1)-R k) := by
      dsimp [s,d,d0,d1,R]
      rw [smul_sub, map_sub]
      abel
    have hJ : ‖d - J (-(lam0⁻¹) • d)‖ ≤ (3/2:ℝ)*‖d‖ := by
      have hop : ‖J (-(lam0⁻¹) • d)‖ ≤ ‖J‖ * (lam0⁻¹*‖d‖) := by
        calc _ ≤ ‖J‖ * ‖-(lam0⁻¹) • d‖ := J.le_opNorm _
             _ = _ := by rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le)]
      have hj : ‖J‖ * lam0⁻¹ < 1/2 := by
        rw [← div_eq_mul_inv]
        exact (div_lt_iff₀ hlam0).2 (by nlinarith [hJlam])
      calc _ ≤ ‖d‖ + ‖J (-(lam0⁻¹) • d)‖ := norm_sub_le _ _
           _ ≤ ‖d‖ + ‖J‖*(lam0⁻¹*‖d‖) := by gcongr
           _ ≤ (3/2:ℝ)*‖d‖ := by nlinarith [norm_nonneg d]
    have hs : ‖s‖ ≤ (3/2:ℝ)*‖d‖ + (1/4:ℝ)*‖s‖ := by
      calc ‖s‖ = ‖(d - J (-(lam0⁻¹) • d)) + (R (k+1)-R k)‖ := by rw [hid]
           _ ≤ ‖d - J (-(lam0⁻¹) • d)‖ + ‖R (k+1)-R k‖ := norm_add_le _ _
           _ ≤ _ := add_le_add hJ hR
    dsimp [s,d,d0,d1] at hs ⊢
    nlinarith [norm_nonneg (alg.z (k+1)-alg.z k), norm_nonneg (alg.D k (alg.z k)-alg.D (k+1) (alg.z (k+1)))]
  filter_upwards [eventual_vmppa_basic_estimates alg zbar hzmem hdelta_nonneg q hq0 hq1 kq hrate,
    hfinal] with k hb hf
  exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
    hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, hf⟩

end BurkeVariableMetric

