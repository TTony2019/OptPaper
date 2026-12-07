import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3

namespace BurkeVariableMetric

open Filter SetValuedOperator
open scoped Topology InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem dennis_more_displacement_bound (alg : VariableMetricProximalPoint E)
    {zbar : E} (hzero : alg.T.inverse 0 = {zbar}) (k : ℕ) :
    ‖alg.D k (alg.z k)‖ ≤ ‖alg.z k - zbar‖ := by
  let d := alg.D k (alg.z k)
  let e := alg.z k - zbar
  have hpos : 0 < alg.lam k := zero_lt_one.trans_le (alg.lambda_ge_one k)
  have hz : (0 : E) ∈ alg.T zbar := by
    rw [← mem_inverse_iff, hzero]
    simp
  have hmon := alg.maximal_monotone.1 _ (alg.proximal_displacement k (alg.z k)) _ hz
  change 0 ≤ ⟪-(alg.lam k)⁻¹ • d - 0, alg.z k + d - zbar⟫_ℝ at hmon
  have hshift : alg.z k + d - zbar = e + d := by dsimp [e]; abel
  rw [hshift, sub_zero, real_inner_comm (e + d) (-(alg.lam k)⁻¹ • d), inner_smul_right,
    inner_add_left, real_inner_self_eq_norm_sq] at hmon
  have hinner : ⟪e, d⟫_ℝ + ‖d‖ ^ 2 ≤ 0 := by
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hpos)) h
    linarith
  have habs := abs_real_inner_le_norm e d
  have hsquare : ‖d‖ ^ 2 ≤ ‖e‖ * ‖d‖ := by linarith [neg_abs_le ⟪e, d⟫_ℝ]
  change ‖d‖ ≤ ‖e‖
  by_contra! h
  have hd : 0 < ‖d‖ := (norm_nonneg e).trans_lt h
  nlinarith [mul_lt_mul_of_pos_right h hd]

omit [FiniteDimensional ℝ E] in
private theorem dennis_more_small_iff {a b c : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (hab : ∀ k, b k ≤ a k + c k) (hac : ∀ k, a k ≤ b k + c k)
    (v : ℕ → E) (hvanish : ∀ᶠ k in atTop, b k = 0 → v k = 0)
    (herror_left : ∀ ε > 0, ∀ᶠ k in atTop, c k ≤ ‖v k‖ + ε * a k)
    (herror_right : ∀ ε > 0, ∀ᶠ k in atTop, ‖v k‖ ≤ c k + ε * a k)
    (hzero : ∀ᶠ k in atTop, a k = 0 → c k = 0) :
    Tendsto (fun k => c k / a k) atTop (𝓝 0) ↔
      Tendsto (fun k => (b k)⁻¹ • v k) atTop (𝓝 0) := by
  have hvnorm (k : ℕ) : ‖(b k)⁻¹ • v k‖ = ‖v k‖ / b k := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hb k)), div_eq_mul_inv, mul_comm]
  constructor
  · intro hr
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let ε := min (1 / 4 : ℝ) (δ / 8)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hquarter : ε ≤ 1 / 4 := min_le_left _ _
    have hδ8 : ε ≤ δ / 8 := min_le_right _ _
    filter_upwards [hr.eventually (eventually_lt_nhds hε), herror_right ε hε, hzero] with k hk herr hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hvnorm]
    by_cases hs : b k = 0
    · simp [hs, hδ]
    have hsb : 0 < b k := lt_of_le_of_ne (hb k) (Ne.symm hs)
    have hsmall : c k ≤ ε * a k := by
      by_cases he : a k = 0
      · simp [he, hz he]
      · exact ((div_lt_iff₀ (lt_of_le_of_ne (ha k) (Ne.symm he))).mp hk).le
    have hhalf : a k ≤ 2 * b k := by
      have hm := mul_le_mul_of_nonneg_right hquarter (ha k)
      linarith [hac k]
    have he2 := mul_le_mul_of_nonneg_left hhalf hε.le
    have hδb := mul_le_mul_of_nonneg_right hδ8 (hb k)
    apply (div_lt_iff₀ hsb).mpr
    nlinarith [mul_pos hδ hsb]
  · intro hr
    have hn : Tendsto (fun k => ‖v k‖ / b k) atTop (𝓝 0) :=
      (by simpa only [norm_zero] using hr.norm :
        Tendsto (fun k => ‖(b k)⁻¹ • v k‖) atTop (𝓝 0)).congr hvnorm
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let ε := min (1 / 4 : ℝ) (δ / 8)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hquarter : ε ≤ 1 / 4 := min_le_left _ _
    have hδ8 : ε ≤ δ / 8 := min_le_right _ _
    filter_upwards [hn.eventually (eventually_lt_nhds hε), hvanish, herror_left ε hε] with k hk hv herr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hc k) (ha k))]
    by_cases he : a k = 0
    · simp [he, hδ]
    have hea : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm he)
    have hsmall : ‖v k‖ ≤ ε * b k := by
      by_cases hs : b k = 0
      · simp [hs, hv hs]
      · exact ((div_lt_iff₀ (lt_of_le_of_ne (hb k) (Ne.symm hs))).mp hk).le
    have hsum := mul_le_mul_of_nonneg_left (hab k) hε.le
    have hquarterC := mul_le_mul_of_nonneg_right hquarter (hc k)
    have hδA := mul_le_mul_of_nonneg_right hδ8 (ha k)
    apply (div_lt_iff₀ hea).mpr
    nlinarith [mul_pos hδ hea]

/-- The Dennis–Moré characterization. Both quotients take value zero when their
denominator vanishes, including after exact termination. -/
theorem vmppa_superlinear_iff (alg : VariableMetricProximalPoint E) (zbar : E) (J : E →L[ℝ] E)
    (Hinv : ℕ → E →L[ℝ] E)
    (hleft : ∀ k x, Hinv k (alg.H k x) = x)
    (_hright : ∀ k x, alg.H k (Hinv k x) = x)
    (hzero : alg.T.inverse 0 = {zbar})
    (hdiff : ∀ ε > 0, ∃ r > 0, ∀ u, ‖u‖ ≤ r →
      (alg.T.inverse u).Nonempty ∧
        ∀ p ∈ alg.T.inverse u, ‖p - zbar - J u‖ ≤ ε * ‖u‖)
    (hD : Tendsto (fun k => ‖alg.D k (alg.z k)‖) atTop (𝓝 0)) :
    (Tendsto alg.z atTop (𝓝 zbar) ∧
      Tendsto (fun k => ‖alg.z (k + 1) - zbar‖ / ‖alg.z k - zbar‖) atTop (𝓝 0)) ↔
    Tendsto (fun k =>
      let step := alg.z (k + 1) - alg.z k
      ‖step‖⁻¹ • (ContinuousLinearMap.id ℝ E -
        (ContinuousLinearMap.id ℝ E + (alg.lam k)⁻¹ • J).comp (Hinv k)) step) atTop (𝓝 0) := by
  let d (k : ℕ) := alg.D k (alg.z k)
  let a (k : ℕ) := ‖alg.z k - zbar‖
  let s (k : ℕ) := alg.z (k + 1) - alg.z k
  let A (k : ℕ) := ContinuousLinearMap.id ℝ E + (alg.lam k)⁻¹ • J
  let v (k : ℕ) := s k - A k (Hinv k (s k))
  let r (k : ℕ) := alg.z k - zbar + A k (d k)
  let B := 1 + ‖J‖
  have hB : 0 < B := by dsimp [B]; positivity
  have hinv (k : ℕ) : 0 ≤ (alg.lam k)⁻¹ ∧ (alg.lam k)⁻¹ ≤ 1 := by
    have hp := zero_lt_one.trans_le (alg.lambda_ge_one k)
    exact ⟨(inv_pos.mpr hp).le, (inv_le_one₀ hp).mpr (alg.lambda_ge_one k)⟩
  have hA (k : ℕ) (x : E) : ‖A k x‖ ≤ B * ‖x‖ := by
    change ‖x + (alg.lam k)⁻¹ • J x‖ ≤ _
    calc
      _ ≤ ‖x‖ + ‖(alg.lam k)⁻¹ • J x‖ := norm_add_le _ _
      _ = ‖x‖ + (alg.lam k)⁻¹ * ‖J x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hinv k).1]
      _ ≤ ‖x‖ + ‖J‖ * ‖x‖ :=
        add_le_add_right
          ((mul_le_of_le_one_left (norm_nonneg _) (hinv k).2).trans (J.le_opNorm x)) _
      _ = _ := by dsimp [B]; ring
  have hr : ∀ ε > 0, ∀ᶠ k in atTop, ‖r k‖ ≤ ε * ‖d k‖ := by
    intro ε hε
    obtain ⟨τ, hτ, hderiv⟩ := hdiff ε hε
    filter_upwards [hD.eventually (eventually_le_nhds hτ)] with k hk
    let u := -(alg.lam k)⁻¹ • d k
    have hu : ‖u‖ ≤ ‖d k‖ := by
      dsimp [u]
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (hinv k).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hinv k).2
    have hmem : alg.z k + d k ∈ alg.T.inverse u := by
      rw [mem_inverse_iff]
      exact alg.proximal_displacement k (alg.z k)
    have hp := (hderiv u (hu.trans hk)).2 _ hmem
    have heq : r k = alg.z k + d k - zbar - J u := by
      have hu' : u = -((alg.lam k)⁻¹ • d k) := neg_smul _ _
      rw [hu', map_neg, map_smul]
      change alg.z k - zbar + (d k + (alg.lam k)⁻¹ • J (d k)) = _
      abel
    rw [heq]
    exact hp.trans (mul_le_mul_of_nonneg_left hu hε.le)
  have hz : Tendsto alg.z atTop (𝓝 zbar) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hbound : ∀ᶠ k in atTop, ‖alg.z k - zbar‖ ≤ (1 + B) * ‖d k‖ := by
      filter_upwards [hr 1 zero_lt_one] with k hk
      have he : alg.z k - zbar = r k - A k (d k) := by dsimp [r]; abel
      rw [he]
      calc
        _ ≤ ‖r k‖ + ‖A k (d k)‖ := norm_sub_le _ _
        _ ≤ (1 + B) * ‖d k‖ := by linarith [hA k (d k)]
    exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg (alg.z k - zbar)) hbound
      (by simpa [d] using hD.const_mul (1 + B))
  have hcrit (k : ℕ) : ‖alg.w k - d k‖ ≤ alg.approximation_error k * ‖alg.w k‖ := by
    obtain ⟨_, ⟨p, hp, rfl⟩, herr⟩ := alg.approximation.1 k
    have hpos : 0 < alg.lam k := zero_lt_one.trans_le (alg.lambda_ge_one k)
    change p ∈ (alg.lam k • alg.T).resolvent (alg.z k) at hp
    have hp' := resolvent_unique_of_monotone alg.maximal_monotone.1 hpos hp
      (resolventMap_mem alg.T alg.maximal_monotone (alg.lam k) hpos (alg.z k))
    simpa only [d, VariableMetricProximalPoint.D, hp'] using herr
  have hδ := alg.approximation.2.tendsto_atTop_zero
  have hw : ∀ᶠ k in atTop, ‖alg.w k‖ ≤ 2 * ‖d k‖ := by
    filter_upwards [hδ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have ht : ‖alg.w k‖ ≤ ‖alg.w k - d k‖ + ‖d k‖ := by
      simpa using norm_sub_le (alg.w k - d k) (-d k)
    linarith [hcrit k, mul_le_mul_of_nonneg_right hk (norm_nonneg (alg.w k))]
  have hs (k : ℕ) : Hinv k (s k) = alg.w k := by
    dsimp [s]
    rw [alg.update, add_sub_cancel_left, hleft]
  have herror : ∀ ε > 0, ∀ᶠ k in atTop,
      ‖(alg.z (k + 1) - zbar) - v k‖ ≤ ε * a k := by
    intro ε hε
    have hsmall : 0 < ε / (4 * B) := by positivity
    filter_upwards [hr (ε / 2) (by positivity), hw,
      hδ.eventually (eventually_le_nhds hsmall)] with k hk hwk hδk
    have heq : (alg.z (k + 1) - zbar) - v k = r k + A k (alg.w k - d k) := by
      dsimp [v]
      rw [hs, map_sub]
      dsimp [r, s]
      abel
    have hwerr : ‖alg.w k - d k‖ ≤ ε / (2 * B) * ‖d k‖ := by
      calc
        _ ≤ alg.approximation_error k * ‖alg.w k‖ := hcrit k
        _ ≤ (ε / (4 * B)) * ‖alg.w k‖ := mul_le_mul_of_nonneg_right hδk (norm_nonneg _)
        _ ≤ (ε / (4 * B)) * (2 * ‖d k‖) := mul_le_mul_of_nonneg_left hwk hsmall.le
        _ = _ := by ring
    have hmult : B * (ε / (2 * B) * ‖d k‖) = ε / 2 * ‖d k‖ := by
      field_simp [hB.ne']
    rw [heq]
    calc
      _ ≤ ‖r k‖ + ‖A k (alg.w k - d k)‖ := norm_add_le _ _
      _ ≤ ε * ‖d k‖ := by
        have h := (hA k _).trans (mul_le_mul_of_nonneg_left hwerr hB.le)
        rw [hmult] at h
        linarith
      _ ≤ ε * a k := mul_le_mul_of_nonneg_left (dennis_more_displacement_bound alg hzero k) hε.le
  have hrate := dennis_more_small_iff (E := E) (a := a) (b := fun k => ‖s k‖)
    (c := fun k => a (k + 1)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)
    (fun k => by
      dsimp [s, a]
      calc
        ‖alg.z (k + 1) - alg.z k‖ =
            ‖(alg.z (k + 1) - zbar) - (alg.z k - zbar)‖ := by
              congr 1
              abel
        _ ≤ ‖alg.z k - zbar‖ + ‖alg.z (k + 1) - zbar‖ := by
          simpa only [add_comm] using
            norm_sub_le (alg.z (k + 1) - zbar) (alg.z k - zbar))
    (fun k => by
      dsimp [s, a]
      calc
        ‖alg.z k - zbar‖ = ‖(alg.z (k + 1) - zbar) - (alg.z (k + 1) - alg.z k)‖ := by
          congr 1
          abel
        _ ≤ ‖alg.z (k + 1) - alg.z k‖ + ‖alg.z (k + 1) - zbar‖ := by
          simpa only [add_comm] using
            norm_sub_le (alg.z (k + 1) - zbar) (alg.z (k + 1) - alg.z k))
    v (Eventually.of_forall fun k hk => by
      have hsk := norm_eq_zero.mp hk
      simp [v, hsk])
    (fun ε hε => (herror ε hε).mono fun k hk =>
      (by simpa [a] using norm_sub_le (alg.z (k + 1) - zbar - v k) (-v k) :
        a (k + 1) ≤ ‖(alg.z (k + 1) - zbar) - v k‖ + ‖v k‖).trans (by linarith))
    (fun ε hε => (herror ε hε).mono fun k hk =>
      (by simpa [norm_sub_rev (v k) (alg.z (k + 1) - zbar), a] using
        norm_sub_le (alg.z (k + 1) - zbar) ((alg.z (k + 1) - zbar) - v k) :
        ‖v k‖ ≤ a (k + 1) + ‖(alg.z (k + 1) - zbar) - v k‖).trans (by linarith))
    (hw.mono fun k hk ha => by
      have hd := dennis_more_displacement_bound alg hzero k
      change ‖d k‖ ≤ a k at hd
      have hz0 := (norm_eq_zero.mp ha : alg.z k - zbar = 0)
      have hw0 : alg.w k = 0 := by
        apply norm_eq_zero.mp
        linarith [norm_nonneg (d k), norm_nonneg (alg.w k)]
      dsimp [a]
      rw [alg.update, hw0, map_zero, add_zero, hz0, norm_zero])
  exact ⟨fun h => hrate.mp h.2, fun h => ⟨hz, hrate.mpr h⟩⟩

end BurkeVariableMetric
