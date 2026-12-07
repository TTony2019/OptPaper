import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_thm_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_thm_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_thm_3

open ERealFunction

namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory
open scoped Topology

/-- For the zero potential and `α = 0`, `β = 1`, square-integrable forcing can
rule out Lipschitz continuity even on the interior interval `[2, 3]` with `t₀ = 1`. -/
private theorem square_integrable_forcing_obstructs_lipschitz :
    ∃ e : ℝ → ℝ, Measurable e ∧
      (∀ T, T ≠ 2 → ContinuousAt e T) ∧
      (∀ T, IntervalIntegrable e volume 1 T) ∧
      (∀ T, IntervalIntegrable (fun t => ‖e t‖ ^ 2) volume 1 T) ∧
      ¬ ∃ (x y dx ξ : ℝ → ℝ) (L : NNReal),
        LipschitzOnWith L x (Icc 2 3) ∧ ContinuousOn y (Icc 2 3) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 2 3), HasDerivAt x (dx t) t ∧
          ξ t ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t) ∧
          dx t + (ξ t + e t) - x t + y t = 0 := by
  classical
  let e : ℝ → ℝ := (Ioi 2).indicator (fun t : ℝ => (t - 2) ^ (-(1 / 4) : ℝ))
  have hpow : ContinuousOn (fun t : ℝ => (t - 2) ^ (-(1 / 4) : ℝ)) (Ioi 2) :=
    ((continuous_id.sub continuous_const).continuousOn).rpow_const fun t ht =>
      Or.inl (ne_of_gt (sub_pos.mpr ht))
  refine ⟨e, hpow.measurable_piecewise continuous_const.continuousOn measurableSet_Ioi,
    ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have hs' : s ∉ Ioi (2 : ℝ) := not_lt_of_ge (show s < 2 from hs).le
      exact indicator_of_notMem hs' _
    · apply (hpow.continuousAt (Ioi_mem_nhds hgt)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      exact indicator_of_mem hs _
  · intro T
    have hint := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 4))
      (a := 1 - 2) (b := T - 2) (by norm_num)).comp_sub_right 2
    rw [sub_add_cancel, sub_add_cancel, intervalIntegrable_iff] at hint
    exact intervalIntegrable_iff.mpr (hint.indicator measurableSet_Ioi)
  · intro T
    have hint := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2))
      (a := 1 - 2) (b := T - 2) (by norm_num)).comp_sub_right 2
    rw [sub_add_cancel, sub_add_cancel] at hint
    rw [intervalIntegrable_iff] at hint ⊢
    have heq : (fun t => ‖e t‖ ^ 2) =
        (Ioi 2).indicator (fun t : ℝ => (t - 2) ^ (-(1 / 2) : ℝ)) := by
      funext t
      by_cases ht : t ∈ Ioi (2 : ℝ)
      · have hpos : 0 ≤ t - 2 := sub_nonneg.mpr (le_of_lt ht)
        simp only [e, indicator_of_mem ht, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hpos _)]
        rw [← Real.rpow_mul_natCast hpos]
        norm_num
      · simp [e, indicator_of_notMem ht]
    rw [heq]
    exact hint.indicator measurableSet_Ioi
  · rintro ⟨x, y, dx, ξ, L, hx, hy, hsol⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hx.continuousOn.sub hy)
    let B : ℝ := (L : ℝ) + max M 0
    have hB : 0 ≤ B := add_nonneg L.coe_nonneg (le_max_right _ _)
    have hbound : ∀ᵐ t ∂volume.restrict (Ioo 2 3), e t ≤ B := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hsol] with t ht h
      obtain ⟨hderiv, hsub, heq⟩ := h
      have hξ := hsub (x t + ξ t)
      change ((inner ℝ (x t + ξ t - x t) (ξ t) : ℝ) : EReal) + (0 : EReal) ≤ 0 at hξ
      have hcancel : x t + ξ t - x t = ξ t := by ring
      rw [hcancel, add_zero, real_inner_self_eq_norm_sq] at hξ
      have hξzero : ξ t = 0 := by
        have hsq : ‖ξ t‖ ^ 2 ≤ 0 := EReal.coe_le_coe_iff.mp hξ
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ t)])
      have hdx : ‖dx t‖ ≤ (L : ℝ) := by
        rw [← hderiv.deriv]
        exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hx
      have hxy := hM t ⟨ht.1.le, ht.2.le⟩
      have hdx' : -(L : ℝ) ≤ dx t := by
        rw [Real.norm_eq_abs, abs_le] at hdx
        exact hdx.1
      have hxy' : x t - y t ≤ max M 0 := by
        rw [Real.norm_eq_abs, abs_le] at hxy
        exact hxy.2.trans (le_max_left _ _)
      rw [hξzero, zero_add] at heq
      dsimp [B]
      linarith
    let r : ℝ := (B + 1) ^ (-4 : ℝ)
    have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) _
    let s : ℝ := 2 + min 1 r
    have hs : 2 < s := by dsimp [s]; linarith [lt_min zero_lt_one hr]
    have hsubset : Ioo 2 s ⊆ Ioo (2 : ℝ) 3 := by
      apply Ioo_subset_Ioo le_rfl
      dsimp [s]
      linarith [min_le_left (1 : ℝ) r]
    have hlarge : ∀ t ∈ Ioo 2 s, B < e t := by
      intro t ht
      have htr : t - 2 < r := by
        have ht' := ht.2
        dsimp [s] at ht'
        linarith [min_le_right (1 : ℝ) r]
      have h := Real.rpow_lt_rpow_of_neg (sub_pos.mpr ht.1) htr
        (by norm_num : (-(1 / 4) : ℝ) < 0)
      have hrpow : r ^ (-(1 / 4) : ℝ) = B + 1 := by
        dsimp [r]
        rw [← Real.rpow_mul (by linarith : 0 ≤ B + 1)]
        norm_num
      rw [hrpow] at h
      have ht' : t ∈ Ioi (2 : ℝ) := ht.1
      simp only [e, indicator_of_mem ht']
      linarith
    have hnull : volume.restrict (Ioo 2 3) (Ioo 2 s) = 0 :=
      measure_mono_null (fun t ht => not_le.mpr (hlarge t ht)) (ae_iff.mp hbound)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsubset,
      Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith

/-- With `f = 0`, `α = 0`, `β = 1`, and `t₀ = 1`, there is locally `L²` forcing
for which the first equation of (4) is incompatible with clause (iv) of
Theorem 2.2, even when Lipschitz continuity is required only on interior compact intervals. -/
theorem theorem_2_2_counterexample :
    ∃ e : ℝ → ℝ, (∀ T > 1, MemLp e 2 (volume.restrict (Ioc 1 T))) ∧
      (∀ T > 1, IntervalIntegrable (fun t => ‖e t‖ ^ 2) volume 1 T) ∧
      ¬ ∃ (x y dx ξ : ℝ → ℝ),
        (∀ a b, 1 < a → a ≤ b → ∃ L : NNReal, LipschitzOnWith L x (Icc a b)) ∧
        (∀ t, 1 < t → ContinuousAt y t) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 1),
          ξ t ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 1), HasDerivAt x (dx t) t) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 1),
          dx t + (ξ t + e t) - x t + y t = 0) := by
  obtain ⟨e, he_meas, _, _, he, hbad⟩ := square_integrable_forcing_obstructs_lipschitz
  refine ⟨e, ?_, fun T _ => he T, ?_⟩
  · intro T hT
    exact (memLp_two_iff_integrable_sq_norm he_meas.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (he T))
  · rintro ⟨x, y, dx, ξ, hx, hy, hξ, hdx, heq⟩
    obtain ⟨L, hL⟩ := hx 2 3 (by norm_num) (by norm_num)
    apply hbad
    refine ⟨x, y, dx, ξ, L, hL, ?_, ?_⟩
    · intro t ht
      exact (hy t (lt_of_lt_of_le (by norm_num) ht.1)).continuousWithinAt
    · have hsubset : Ioo (2 : ℝ) 3 ⊆ Ioi 1 := fun _ ht => lt_trans (by norm_num) ht.1
      have hμ : volume.restrict (Ioo (2 : ℝ) 3) ≤ volume.restrict (Ioi 1) :=
        Measure.restrict_mono hsubset le_rfl
      filter_upwards [ae_mono hμ hdx, ae_mono hμ hξ, ae_mono hμ heq] with t hdt hsub hEq
      exact ⟨hdt, hsub, hEq⟩

/-- A global strong solution of (4) with zero initial data and zero potential,
for `t₀ = 1`, `α = 0`, and `β = 1`, can fail to be Lipschitz on `[2, 3]`. -/
theorem theorem_2_2_strong_solution_counterexample :
    ∃ e x y dx dy : ℝ → ℝ,
      (∀ T > 1, MemLp e 2 (volume.restrict (Ioc 1 T))) ∧
      x 1 = 0 ∧ y 1 = 0 ∧
      (∀ T > 1, AbsolutelyContinuousOnInterval x 1 T) ∧
      (∀ T > 1, MemLp dx 2 (volume.restrict (Ioc 1 T))) ∧ ContDiff ℝ 1 y ∧
      (∀ t, HasDerivAt y (dy t) t ∧ dy t - x t + y t = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 1), HasDerivAt x (dx t) t ∧
        (0 : ℝ) ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t) ∧
        dx t + (0 + e t) - x t + y t = 0) ∧
      ∀ L : NNReal, ¬ LipschitzOnWith L x (Icc 2 3) := by
  obtain ⟨e, he_meas, he_cont, he_int, he_sq, hbad⟩ :=
    square_integrable_forcing_obstructs_lipschitz
  have he_L2 (T : ℝ) (hT : 1 < T) : MemLp e 2 (volume.restrict (Ioc 1 T)) :=
    (memLp_two_iff_integrable_sq_norm he_meas.aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (he_sq T))
  let q (t : ℝ) := ∫ s in (1 : ℝ)..t, e s
  have hq : Continuous q := intervalIntegral.continuous_primitive (fun a b =>
    (he_int a).symm.trans (he_int b)) 1
  let y (t : ℝ) := ∫ s in (1 : ℝ)..t, -q s
  let x (t : ℝ) := y t - q t
  let dx (t : ℝ) := -q t - e t
  have hy (t : ℝ) : HasDerivAt y (-q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.neg.intervalIntegrable 1 t)
      hq.neg.aestronglyMeasurable.stronglyMeasurableAtFilter hq.neg.continuousAt
  have hx_equation : ∀ᵐ t, HasDerivAt x (dx t) t ∧
      (0 : ℝ) ∈ subdifferential (fun _ : ℝ => (0 : ℝ)) (x t) ∧
      dx t + (0 + e t) - x t + y t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ (2 : ℝ) := by simp [ae_iff]
    filter_upwards [hne] with t ht
    have hqt : HasDerivAt q (e t) t :=
      intervalIntegral.integral_hasDerivAt_right (he_int t)
        he_meas.aestronglyMeasurable.stronglyMeasurableAtFilter (he_cont t ht)
    refine ⟨(hy t).sub hqt, ?_, ?_⟩
    · intro z
      change ((inner ℝ (z - x t) (0 : ℝ) : ℝ) : EReal) + (0 : EReal) ≤ 0
      simp
    · dsimp [dx, x]
      ring
  refine ⟨e, x, y, dx, fun t => -q t, he_L2, by simp [x, y, q], by simp [y],
    ?_, ?_, ?_, ?_, ae_restrict_of_ae hx_equation, ?_⟩
  · intro T _
    have hmem : (1 : ℝ) ∈ uIcc 1 T := left_mem_uIcc
    exact ((hq.neg.intervalIntegrable 1 T).absolutelyContinuousOnInterval_intervalIntegral
      hmem).sub ((he_int T).absolutelyContinuousOnInterval_intervalIntegral hmem)
  · intro T hT
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hq.neg.continuousOn : ContinuousOn (fun t => -q t) (Icc 1 T))
    have hq_L2 : MemLp (fun t => -q t) 2 (volume.restrict (Ioc 1 T)) := by
      apply MemLp.of_bound hq.neg.aestronglyMeasurable B
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hB t ⟨ht.1.le, ht.2⟩
    exact hq_L2.sub (he_L2 T hT)
  · rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hy t).differentiableAt, (funext fun t => (hy t).deriv) ▸ hq.neg⟩
  · intro t
    refine ⟨hy t, ?_⟩
    dsimp [x]
    ring
  · intro L hL
    exact hbad ⟨x, y, dx, fun _ => 0, L, hL,
      fun t _ => (hy t).continuousAt.continuousWithinAt, ae_restrict_of_ae hx_equation⟩

private theorem strongSolutionOn_mono {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} {D : ℝ → H → H} {z : ℝ → H}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hz : BrezisStrongSolutionOn G D z a c) :
    BrezisStrongSolutionOn G D z a b := by
  obtain ⟨hAC, v, hv⟩ := hz
  refine ⟨hAC.mono ?_, v, ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hbc) le_rfl) hv⟩
  simpa only [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)] using
    (Icc_subset_Icc le_rfl hbc : Icc a b ⊆ Icc a c)

private theorem strongSolutionOn_congr {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} {D : ℝ → H → H} {z w : ℝ → H}
    {a b : ℝ} (hab : a ≤ b) (hzw : EqOn z w (Icc a b)) (hw : BrezisStrongSolutionOn G D w a b) :
    BrezisStrongSolutionOn G D z a b := by
  obtain ⟨hAC, v, hv⟩ := hw
  refine ⟨?_, v, ?_⟩
  · rw [absolutelyContinuousOnInterval_iff] at hAC ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hAC ε hε
    refine ⟨δ, hδ, fun I hI hlen => ?_⟩
    convert hbound I hI hlen using 1
    apply Finset.sum_congr rfl
    intro i hi
    have hEnds := hI.1 i hi
    rw [hzw (by simpa only [uIcc_of_le hab] using hEnds.1),
      hzw (by simpa only [uIcc_of_le hab] using hEnds.2)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hv] with t ht h
    have heq : z =ᶠ[𝓝 t] w := Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) hzw
    rw [hzw ⟨ht.1.le, ht.2.le⟩]
    exact ⟨h.1.congr_of_eventuallyEq heq, h.2⟩

private theorem global_strongSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {G : H → WithTop ℝ} {D : ℝ → H → H}
    {a : ℝ} {z₀ : H}
    (hlocal : ∀ b : Ici a, ∃ z : ℝ → H, z a = z₀ ∧
      BrezisStrongSolutionOn G D z a b ∧ ∀ w : ℝ → H, w a = z₀ →
        BrezisStrongSolutionOn G D w a b → EqOn w z (Icc a b)) :
    ∃ z : ℝ → H, z a = z₀ ∧ (∀ b ≥ a, BrezisStrongSolutionOn G D z a b) ∧
      ∀ w : ℝ → H, w a = z₀ → (∀ b ≥ a, BrezisStrongSolutionOn G D w a b) →
        EqOn w z (Ici a) := by
  classical
  choose z hz hstrong hunique using hlocal
  have hagree (b c : Ici a) (t : ℝ) (ht₁ : t ∈ Icc a b) (ht₂ : t ∈ Icc a c) :
      z b t = z c t := by
    rcases le_total (b : ℝ) (c : ℝ) with h | h
    · exact (hunique b (z c) (hz c) (strongSolutionOn_mono b.property h (hstrong c)) ht₁).symm
    · exact hunique c (z b) (hz b) (strongSolutionOn_mono c.property h (hstrong b)) ht₂
  let endpoint (t : ℝ) : Ici a := ⟨max a t, show a ≤ max a t from le_max_left _ _⟩
  let path (t : ℝ) : H := z (endpoint t) t
  have hEq (b : ℝ) (hb : a ≤ b) : EqOn path (z ⟨b, hb⟩) (Icc a b) := by
    intro t ht
    exact hagree (endpoint t) ⟨b, hb⟩ t ⟨ht.1, le_max_right _ _⟩ ht
  have hpath₀ : path a = z₀ := hz _
  refine ⟨path, hpath₀, fun b hb => strongSolutionOn_congr hb (hEq b hb) (hstrong _), ?_⟩
  intro w hw₀ hw t ht
  exact (hunique ⟨t, ht⟩ w hw₀ (hw t ht) ⟨ht, le_rfl⟩).trans
    (hEq t ht ⟨ht, le_rfl⟩).symm

private theorem ac_comp_continuousLinearMap {H K : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A : H →L[ℝ] K) {z : ℝ → H} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b) :
    AbsolutelyContinuousOnInterval (fun t => A (z t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hz ⊢
  intro ε hε
  obtain ⟨δ, hδ, hzδ⟩ := hz (ε / (‖A‖ + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hsum := hzδ E hE hlen
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (‖A‖ + 1) * dist (z (E.2 i).1) (z (E.2 i).2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (A.le_opNorm _).trans (by gcongr; linarith)
    _ < ε := by rw [← Finset.mul_sum, ← lt_div_iff₀' (by positivity : 0 < ‖A‖ + 1)]; exact hsum

private theorem ac_eq_integral_of_ae_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (hab : a ≤ b)
    {z v : ℝ → H} (hz : AbsolutelyContinuousOnInterval z a b)
    (hv : IntervalIntegrable v volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt z (v t) t) :
    z b - z a = ∫ t in a..b, v t := by
  let w := z b - z a - ∫ t in a..b, v t
  let A := innerSL ℝ w
  have hAz := ac_comp_continuousLinearMap A hz
  have hderiv : ∀ᵐ t ∂volume.restrict (uIoc a b),
      deriv (fun s => A (z s)) t = A (v t) := by
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [hd] with t ht
    exact (A.hasFDerivAt.comp_hasDerivAt t ht).deriv
  have heq := hAz.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict hderiv, A.intervalIntegral_comp_comm hv,
    ← map_sub] at heq
  have hw : A w = 0 := by dsimp only [w]; rw [map_sub, heq, sub_self]
  simpa only [w, sub_eq_zero] using
    (inner_self_eq_zero.mp (show inner ℝ w w = 0 from hw))

private theorem hessian_product_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ)
    (β : ℝ) (hβ : 0 < β) (z u : WithLp 2 (H × H)) :
    u ∈ brezisSubdifferential (fun p : WithLp 2 (H × H) => ↑(β * f p.fst)) z ↔
      β⁻¹ • u.fst ∈ subdifferential f z.fst ∧ u.snd = 0 := by
  change (∀ p : WithLp 2 (H × H),
    ((β * f z.fst : ℝ) : WithTop ℝ) +
      ((inner ℝ u.fst (p.fst - z.fst) + inner ℝ u.snd (p.snd - z.snd) : ℝ) : WithTop ℝ)
        ≤ ↑(β * f p.fst)) ↔ _
  simp only [← WithTop.coe_add, WithTop.coe_le_coe]
  constructor
  · intro hu
    have hs := hu (WithLp.toLp 2 (z.fst, z.snd + u.snd))
    change β * f z.fst + (inner ℝ u.fst (z.fst - z.fst) +
      inner ℝ u.snd (z.snd + u.snd - z.snd)) ≤ β * f z.fst at hs
    rw [sub_self, inner_zero_right, zero_add, add_sub_cancel_left,
      real_inner_self_eq_norm_sq] at hs
    have hz : u.snd = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u.snd])
    have hsub : β⁻¹ • u.fst ∈ subdifferential f z.fst := by
      intro x
      have hx := hu (WithLp.toLp 2 (x, z.snd))
      change β * f z.fst + (inner ℝ u.fst (x - z.fst) + inner ℝ u.snd (z.snd - z.snd))
        ≤ β * f x at hx
      simp only [sub_self, inner_zero_right, add_zero] at hx
      change ((inner ℝ (x - z.fst) (β⁻¹ • u.fst) : ℝ) : EReal) + ↑(f z.fst) ≤ ↑(f x)
      norm_cast
      rw [real_inner_smul_right, real_inner_comm u.fst (x - z.fst), ← div_eq_inv_mul]
      have hdiv : inner ℝ u.fst (x - z.fst) / β ≤ f x - f z.fst := by
        apply (div_le_iff₀ hβ).2
        nlinarith only [hx]
      linarith
    exact ⟨hsub, hz⟩
  · rintro ⟨hu, hz⟩ p
    have hp := hu p.fst
    change ((inner ℝ (p.fst - z.fst) (β⁻¹ • u.fst) : ℝ) : EReal) + ↑(f z.fst) ≤ ↑(f p.fst) at hp
    norm_cast at hp
    rw [real_inner_smul_right, real_inner_comm u.fst (p.fst - z.fst), ← div_eq_inv_mul] at hp
    rw [hz, inner_zero_left, add_zero]
    have hmul := (div_le_iff₀ hβ).mp
      (show inner ℝ u.fst (p.fst - z.fst) / β ≤ f p.fst - f z.fst by linarith)
    nlinarith only [hmul]

private theorem hessian_clamp_continuous {H : Type*} [TopologicalSpace H] {a : ℝ}
    {z : ℝ → H} (hz : ∀ b > a, ContinuousOn z (Icc a b)) :
    Continuous (fun t => z (max a t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm : Continuous (fun t : ℝ => max a t) := continuous_const.max continuous_id
  have hmem : ∀ᶠ s in 𝓝 t, max a s ∈ Icc a (max a t + 1) := by
    filter_upwards [hm.continuousAt.eventually (Iio_mem_nhds (lt_add_one (max a t)))] with s hs
    exact ⟨le_max_left _ _, hs.le⟩
  have hb : a < max a t + 1 := (le_max_left a t).trans_lt (lt_add_one _)
  have ht : max a t ∈ Icc a (max a t + 1) := ⟨le_max_left a t, (lt_add_one _).le⟩
  have hclamp : Tendsto (fun s : ℝ => max a s) (𝓝 t) (𝓝[Icc a (max a t + 1)] max a t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm.continuousAt, hmem⟩
  exact (hz (max a t + 1) hb (max a t) ht).tendsto.comp hclamp

private theorem globally_contDiff_of_ae_velocity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a : ℝ} {z v : ℝ → H}
    (hAC : ∀ b ≥ a, AbsolutelyContinuousOnInterval z a b)
    (hv : Continuous v)
    (hderiv : ∀ b > a, ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt z (v t) t) :
    ∃ q : ℝ → H, EqOn q z (Ici a) ∧ ∀ t, HasDerivAt q (v t) t := by
  let q (t : ℝ) := z a + ∫ s in a..t, v s
  refine ⟨q, ?_, fun t => ?_⟩
  · intro t ht
    have ht' : a ≤ t := ht
    rcases ht'.eq_or_lt with heq | hlt
    · simp [q, ← heq]
    · have heq := ac_eq_integral_of_ae_hasDerivAt ht' (hAC t ht')
        (hv.intervalIntegrable a t) (hderiv t hlt)
      dsimp [q]
      rw [← heq]
      abel
  · exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable a t)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_add _

private theorem hessian_evolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t₀ α β : ℝ) (ht₀ : 0 < t₀)
    (hβ : 0 < β) (f : H → ℝ) (hf : ConvexOn ℝ univ f) (hfc : Continuous f)
    (e : ℝ → H) (he : ContinuousOn e (Ici t₀)) (x₀ y₀ : H) :
    let P := WithLp 2 (H × H)
    let G : P → WithTop ℝ := fun z => ↑(β * f z.fst)
    let D : ℝ → P → P := fun t z => WithLp.toLp 2
      (β • e t - (1 / β - α / t) • z.fst + (1 / β) • z.snd,
        -((1 / β - α / t + α * β / t^2) • z.fst) + (1 / β) • z.snd)
    ∃ z : ℝ → P, Continuous z ∧ z t₀ = WithLp.toLp 2 (x₀, y₀) ∧
      (∀ b ≥ t₀, BrezisStrongSolutionOn G D z t₀ b) ∧
      ∀ w : ℝ → P, w t₀ = WithLp.toLp 2 (x₀, y₀) →
        (∀ b ≥ t₀, BrezisStrongSolutionOn G D w t₀ b) → EqOn w z (Ici t₀) := by
  dsimp only
  let P := WithLp 2 (H × H)
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let X := WithLp.fstL 2 ℝ H H
  let Y := WithLp.sndL 2 ℝ H H
  let G : P → WithTop ℝ := fun z => ↑(β * f z.fst)
  let D : ℝ → P → P := fun t z => WithLp.toLp 2
    (β • e t - (1 / β - α / t) • z.fst + (1 / β) • z.snd,
      -((1 / β - α / t + α * β / t^2) • z.fst) + (1 / β) • z.snd)
  have hGc : LowerSemicontinuous G :=
    (WithTop.continuous_coe.comp (continuous_const.mul (hfc.comp X.continuous))).lowerSemicontinuous
  have hGconv : Convex ℝ {p : P × ℝ | G p.1 ≤ p.2} := by
    intro u hu v hv a b ha hb hab
    change ((β * f u.1.fst : ℝ) : WithTop ℝ) ≤ ↑u.2 at hu
    change ((β * f v.1.fst : ℝ) : WithTop ℝ) ≤ ↑v.2 at hv
    change ((β * f (a • u.1.fst + b • v.1.fst) : ℝ) : WithTop ℝ) ≤ ↑(a * u.2 + b * v.2)
    exact WithTop.coe_le_coe.mpr <| (mul_le_mul_of_nonneg_left
      (hf.2 (mem_univ _) (mem_univ _) ha hb hab) hβ.le).trans (by
        have hu' := mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp hu) ha
        have hv' := mul_le_mul_of_nonneg_left (WithTop.coe_le_coe.mp hv) hb
        dsimp [smul_eq_mul]
        nlinarith only [hu', hv'])
  have hloc (b : Ici t₀) : ∃ z : ℝ → P, z t₀ = WithLp.toLp 2 (x₀, y₀) ∧
      BrezisStrongSolutionOn G D z t₀ b ∧ ∀ w : ℝ → P, w t₀ = WithLp.toLp 2 (x₀, y₀) →
        BrezisStrongSolutionOn G D w t₀ b → EqOn w z (Icc t₀ b) := by
    apply brezis_evolution_inclusion G D _ t₀ b b.property
      ⟨0, WithTop.coe_ne_top⟩ hGc hGconv
    · intro z
      have hd : ContinuousOn (fun t : ℝ => α / t) (Icc t₀ (b : ℝ)) :=
        continuousOn_const.div continuousOn_id (fun t ht => (ht₀.trans_le ht.1).ne')
      have hd₂ : ContinuousOn (fun t : ℝ => α * β / t^2) (Icc t₀ (b : ℝ)) :=
        continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
          pow_ne_zero _ (ht₀.trans_le ht.1).ne')
      exact E.symm.continuous.comp_continuousOn <|
        (((continuousOn_const.smul (he.mono Icc_subset_Ici_self)).sub
          ((continuousOn_const.sub hd).smul continuousOn_const)).add continuousOn_const).prodMk
          ((((continuousOn_const.sub hd).add hd₂).smul continuousOn_const).neg.add continuousOn_const)
    · intro t _
      refine ⟨E.symm.toContinuousLinearMap.comp
        (((-(1 / β - α / t)) • X + (1 / β) • Y).prod
          ((-(1 / β - α / t + α * β / t^2)) • X + (1 / β) • Y)), fun z => ?_⟩
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · change β • e t - (1 / β - α / t) • z.fst + (1 / β) • z.snd =
          (-(1 / β - α / t)) • z.fst + (1 / β) • z.snd +
            (β • e t - (1 / β - α / t) • (0 : H) + (1 / β) • (0 : H))
        simp only [neg_smul, smul_zero, sub_zero, add_zero, sub_eq_add_neg]
        abel
      · change -((1 / β - α / t + α * β / t^2) • z.fst) + (1 / β) • z.snd =
          (-(1 / β - α / t + α * β / t^2)) • z.fst + (1 / β) • z.snd +
            (-((1 / β - α / t + α * β / t^2) • (0 : H)) + (1 / β) • (0 : H))
        simp only [neg_smul, smul_zero, neg_zero, zero_add, add_zero]
    · exact WithTop.coe_ne_top
  obtain ⟨z, hz₀, hstrong, hunique⟩ := global_strongSolution hloc
  have hzClamp : EqOn (fun t => z (max t₀ t)) z (Ici t₀) := fun t ht => by
    change z (max t₀ t) = z t
    rw [max_eq_right ht]
  refine ⟨fun t => z (max t₀ t), hessian_clamp_continuous (fun b hb => ?_),
    (hzClamp (mem_Ici.mpr le_rfl)).trans hz₀, fun b hb =>
      strongSolutionOn_congr hb (hzClamp.mono Icc_subset_Ici_self) (hstrong b hb),
    fun w hw hws t ht => (hunique w hw hws ht).trans (hzClamp ht).symm⟩
  simpa only [uIcc_of_le hb.le] using (hstrong b hb.le).1.continuousOn

private theorem finite_subgradient_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ)
    (hf : ConvexOn ℝ univ f) (hc : Continuous f) (x : H) :
    (subdifferential f x).Nonempty := by
  let S : Set (H × ℝ) := {p | f p.1 < p.2}
  have hS : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    change f p.1 < p.2 at hp
    change f q.1 < q.2 at hq
    change f (a • p.1 + b • q.1) < a * p.2 + b * q.2
    refine (hf.2 (mem_univ _) (mem_univ _) ha hb hab).trans_lt ?_
    simp only [smul_eq_mul]
    rcases ha.eq_or_lt with ha₀ | ha₀
    · have hb₀ : 0 < b := by linarith
      rw [← ha₀, zero_mul, zero_add, zero_mul, zero_add]
      exact mul_lt_mul_of_pos_left hq hb₀
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp ha₀)
        (mul_le_mul_of_nonneg_left hq.le hb)
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hS
    (isOpen_lt (hc.comp continuous_fst) continuous_snd)
    (show (x, f x) ∉ S by change ¬ f x < f x; exact lt_irrefl _)
  let c : ℝ := L (0, 1)
  let A : H →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hsplit (y : H) (s : ℝ) : L (y, s) = A y + s * c := by
    have h := L.map_add (y, 0) (s • ((0, 1) : H × ℝ))
    rw [L.map_smul] at h
    simpa [A, c, smul_eq_mul] using h
  have hc₀ : 0 < c := by
    have h := hL (x, f x + 1) (show f x < f x + 1 by linarith)
    rw [hsplit, hsplit] at h
    linarith
  have hboundary (y : H) : L (x, f x) ≤ L (y, f y) := by
    have ht : Tendsto (fun r : ℝ => L (y, r)) (𝓝[>] f y) (𝓝 (L (y, f y))) :=
      (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (s := Ioi (f y))] with r hr
    exact (hL (y, r) hr).le
  let u := (InnerProductSpace.toDual ℝ H).symm ((-c⁻¹) • A)
  refine ⟨u, fun y => ?_⟩
  change ((inner ℝ (y - x) u : ℝ) : EReal) + ↑(f x) ≤ ↑(f y)
  norm_cast
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  change (-c⁻¹) * A (y - x) + f x ≤ f y
  rw [map_sub, neg_mul, ← div_eq_inv_mul]
  have h := hboundary y
  rw [hsplit, hsplit] at h
  have hdiv : (A y - A x) / c ≥ f x - f y :=
    (le_div_iff₀ hc₀).2 (by nlinarith only [h])
  linarith

private theorem subgradient_bound_on_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf : LocallyLipschitz f)
    {K : Set H} (hK : IsCompact K) :
    ∃ C : NNReal, ∀ y ∈ K, ∀ u ∈ subdifferential f y, ‖u‖ ≤ C := by
  classical
  have hloc (x : H) : ∃ C : NNReal, ∃ U ∈ 𝓝 x,
      ∀ y ∈ U, ∀ u ∈ subdifferential f y, ‖u‖ ≤ C := by
    obtain ⟨C, V, hV, hC⟩ := hf x
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨C, Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
    intro y hy u hu
    by_cases hu₀ : u = 0
    · simp [hu₀]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu₀
    let ε : ℝ := (r - dist y x) / (2 * ‖u‖)
    have hε : 0 < ε := div_pos (sub_pos.mpr hy) (by positivity)
    have hdist : dist (y + ε • u) y = ε * ‖u‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have heq : ε * ‖u‖ = (r - dist y x) / 2 := by
      dsimp [ε]
      field_simp
    have hy' : y + ε • u ∈ Metric.ball x r := by
      have h := dist_triangle (y + ε • u) y x
      rw [hdist, heq] at h
      exact h.trans_lt (by linarith [Metric.mem_ball.mp hy])
    have hupper := hC.dist_le_mul _ (hrV hy') _ (hrV hy)
    rw [Real.dist_eq, hdist] at hupper
    have hlower := hu (y + ε • u)
    change ((inner ℝ (y + ε • u - y) u : ℝ) : EReal) + ↑(f y) ≤ ↑(f (y + ε • u)) at hlower
    norm_cast at hlower
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hlower
    have h := le_trans (show ε * ‖u‖ ^ 2 ≤ f (y + ε • u) - f y by linarith)
      ((le_abs_self _).trans hupper)
    apply le_of_mul_le_mul_left _ (mul_pos hε hu_pos)
    convert h using 1 <;> ring
  choose C U hU hC using hloc
  obtain ⟨cover, _, hcover⟩ := hK.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨∑ x ∈ cover, C x, fun y hy u hu => ?_⟩
  obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hcover hy)
  exact (hC x y hyU u hu).trans (by
    exact_mod_cast Finset.single_le_sum (f := C) (fun a _ => zero_le (C a)) hx)

private theorem intervalIntegrable_of_ae_norm_le {H : Type*} [NormedAddCommGroup H]
    {v : ℝ → H} {a b C : ℝ} (hab : a ≤ b)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hC : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖v t‖ ≤ C) :
    IntervalIntegrable v volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ((integrable_const C).mono' hv hC)

private theorem lipschitzOn_of_ae_norm_deriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x v : ℝ → H} {a b : ℝ} {K : NNReal}
    (hab : a ≤ b) (hx : AbsolutelyContinuousOnInterval x a b)
    (hv : AEStronglyMeasurable v (volume.restrict (Ioc a b)))
    (hC : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖v t‖ ≤ K)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt x (v t) t) :
    LipschitzOnWith K x (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  suffices h : ∀ l ∈ Icc a b, ∀ r ∈ Icc a b, l ≤ r →
      dist (x r) (x l) ≤ (K : ℝ) * dist r l by
    rcases le_total q p with hqp | hpq
    · exact h q hq p hp hqp
    · rw [dist_comm (x p), dist_comm p]
      exact h p hp q hq hpq
  intro l hl r hr hlr
  have hsub : Ioc l r ⊆ Ioc a b := Ioc_subset_Ioc hl.1 hr.2
  have hbound := ae_restrict_of_ae_restrict_of_subset hsub hC
  have hi := intervalIntegrable_of_ae_norm_le hlr
    (hv.mono_measure (Measure.restrict_mono hsub le_rfl)) hbound
  have heq := ac_eq_integral_of_ae_hasDerivAt hlr
    (hx.mono (by simpa only [uIcc_of_le hab, uIcc_of_le hlr] using Icc_subset_Icc hl.1 hr.2))
    hi (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hl.1 hr.2) hd)
  rw [dist_eq_norm, Real.dist_eq, heq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  rw [uIoc_of_le hlr]
  exact (ae_restrict_iff' measurableSet_Ioc).mp hbound

private theorem compact_evolution_velocity_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} (hf : LocallyLipschitz f)
    {β : ℝ} (hβ : 0 < β) {a b : ℝ} {z : ℝ → WithLp 2 (H × H)}
    {D : ℝ → WithLp 2 (H × H) → WithLp 2 (H × H)}
    (hz : ContinuousOn z (Icc a b)) (hD : ContinuousOn (fun t => D t (z t)) (Icc a b))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioc a b),
      -deriv z t - D t (z t) ∈
        brezisSubdifferential (fun p : WithLp 2 (H × H) => ↑(β * f p.fst)) (z t)) :
    ∃ K : NNReal, ∀ᵐ t ∂volume.restrict (Ioc a b), ‖deriv z t‖ ≤ K := by
  let X := WithLp.fstL 2 ℝ H H
  obtain ⟨C, hC⟩ := subgradient_bound_on_compact hf
    (isCompact_Icc.image_of_continuousOn (X.continuous.comp_continuousOn hz))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  refine ⟨⟨β * C + max M 0, by positivity⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hsub] with t ht htSub
  let u := -deriv z t - D t (z t)
  obtain ⟨hu, hu₂⟩ := (hessian_product_subgradient f β hβ (z t) u).mp htSub
  have hu₁ : ‖β⁻¹ • u.fst‖ ≤ C :=
    hC _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩ _ hu
  have hnorm : ‖u‖ ≤ β * C := by
    have heq : u = WithLp.toLp 2 (u.fst, (0 : H)) := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext rfl hu₂
    have hs : u.fst = β • (β⁻¹ • u.fst) := by rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
    calc
      ‖u‖ = ‖u.fst‖ := by rw [heq, WithLp.norm_toLp_fst]; rfl
      _ = β * ‖β⁻¹ • u.fst‖ := by conv_lhs => rw [hs]; rw [norm_smul, Real.norm_of_nonneg hβ.le]
      _ ≤ β * C := mul_le_mul_of_nonneg_left hu₁ hβ.le
  have heq : deriv z t = -(u + D t (z t)) := by dsimp [u]; abel
  calc
    ‖deriv z t‖ = ‖u + D t (z t)‖ := by rw [heq, norm_neg]
    _ ≤ ‖u‖ + ‖D t (z t)‖ := norm_add_le _ _
    _ ≤ β * C + max M 0 := add_le_add hnorm ((hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))

private theorem lipschitzOn_of_interior_ac {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x v : ℝ → H} {a b : ℝ} {K : NNReal}
    (hab : a < b) (hx : ContinuousOn x (Icc a b))
    (hAC : ∀ l r, a < l → l ≤ r → r ≤ b → AbsolutelyContinuousOnInterval x l r)
    (hv : StronglyMeasurable v)
    (hC : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖v t‖ ≤ K)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt x (v t) t) :
    LipschitzOnWith K x (Icc a b) := by
  have hclosure : closure (Ioc a b ×ˢ Ioc a b) = Icc a b ×ˢ Icc a b := by
    rw [closure_prod_eq, closure_Ioc hab.ne]
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  refine le_on_closure (s := Ioc a b ×ˢ Ioc a b)
    (f := fun r : ℝ × ℝ => dist (x r.1) (x r.2))
    (g := fun r : ℝ × ℝ => (K : ℝ) * dist r.1 r.2) ?_ ?_ ?_ (x := (p, q)) ?_
  · rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hsub : Ioc (min s t) (max s t) ⊆ Ioc a b :=
      Ioc_subset_Ioc (le_min hs.1.le ht.1.le) (max_le hs.2 ht.2)
    have hsub' : Ioo (min s t) (max s t) ⊆ Ioo a b :=
      Ioo_subset_Ioo (le_min hs.1.le ht.1.le) (max_le hs.2 ht.2)
    have hL := lipschitzOn_of_ae_norm_deriv_le (v := v) (min_le_max (a := s) (b := t))
      (hAC _ _ (lt_min hs.1 ht.1) (min_le_max) (max_le hs.2 ht.2))
      hv.aestronglyMeasurable (ae_restrict_of_ae_restrict_of_subset hsub hC)
      (ae_restrict_of_ae_restrict_of_subset hsub' hd)
    exact hL.dist_le_mul _ ⟨min_le_left _ _, le_max_left _ _⟩ _ ⟨min_le_right _ _, le_max_right _ _⟩
  · rw [hclosure]
    have hfst : ContinuousOn (fun r : ℝ × ℝ => x r.1) (Icc a b ×ˢ Icc a b) :=
      hx.comp continuousOn_fst (fun _ h => h.1)
    have hsnd : ContinuousOn (fun r : ℝ × ℝ => x r.2) (Icc a b ×ˢ Icc a b) :=
      hx.comp continuousOn_snd (fun _ h => h.2)
    exact continuous_dist.comp_continuousOn (hfst.prodMk hsnd)
  · exact (continuous_const.mul (continuous_fst.dist continuous_snd)).continuousOn
  · rw [hclosure]
    exact ⟨hp, hq⟩

private theorem ae_on_open_tail {a : ℝ} {P : ℝ → Prop}
    (h : ∀ b > a, ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∀ᵐ t ∂volume.restrict (Ioi a), P t := by
  have hUnion : Ioi a = ⋃ n : ℕ, Ioo a (a + (n : ℝ) + 1) := by
    ext t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
      exact mem_iUnion.mpr ⟨n, ht, by linarith⟩
    · intro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact hn.1
  rw [hUnion, ae_restrict_iUnion_iff]
  exact fun n => h _ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- Theorem 2.2 for finite-valued potentials and continuous forcing. -/
theorem theorem_2_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ α β : ℝ) (f : H → ℝ) (e : ℝ → H) (x₀ y₀ : H)
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (hβ : 0 < β)
    (hf : ConvexOn ℝ univ f) (hlsc : LowerSemicontinuous f)
    (he : ContinuousOn e (Ici t₀)) :
    let P := WithLp 2 (H × H)
    let G : P → WithTop ℝ := fun z => ↑(β * f z.fst)
    let D : ℝ → P → P := fun t z => WithLp.toLp 2
      (β • e t - (1 / β - α / t) • z.fst + (1 / β) • z.snd,
        -((1 / β - α / t + α * β / t^2) • z.fst) + (1 / β) • z.snd)
    let Strong (z : ℝ → P) := ∀ T > t₀, ContinuousOn z (Icc t₀ T) ∧
      (∀ a b, t₀ < a → a ≤ b → b ≤ T → AbsolutelyContinuousOnInterval z a b) ∧
      (∃ v : ℝ → P, ∀ᵐ t ∂volume.restrict (Ioo t₀ T), HasDerivAt z (v t) t ∧
        -v t - D t (z t) ∈ brezisSubdifferential G (z t))
    ∃ z : ℝ → P, z t₀ = WithLp.toLp 2 (x₀, y₀) ∧ Strong z ∧
      (∀ w : ℝ → P, w t₀ = WithLp.toLp 2 (x₀, y₀) → Strong w → EqOn w z (Ici t₀)) ∧
      let x := fun t => (z t).fst
      let y := fun t => (z t).snd
      ∃ dx dy ξ : ℝ → H,
        ContDiffOn ℝ 1 y (Ici t₀) ∧
        (∀ t ≥ t₀, HasDerivWithinAt y (dy t) (Ici t₀) t ∧
          dy t - (1 / β - α / t + α * β / t^2) • x t + (1 / β) • y t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt x (dx t) t) ∧
        (∀ T > t₀, AbsolutelyContinuousOnInterval x t₀ T ∧
          MemLp dx 2 (volume.restrict (Ioo t₀ T))) ∧
        (∀ t > t₀, x t ∈ convexSubdifferentialDomain f) ∧
        (∀ T > t₀, ∃ L : NNReal, LipschitzOnWith L x (Icc t₀ T)) ∧
        (∀ T > t₀, AbsolutelyContinuousOnInterval (fun t => f (x t)) t₀ T) ∧
        (∀ t > t₀, ξ t ∈ subdifferential f (x t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi t₀),
          dx t + β • (ξ t + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0) ∧
        (∀ T > t₀, MemLp ξ 2 (volume.restrict (Ioo t₀ T))) ∧
        (∀ᵐ t ∂volume.restrict (Ioi t₀),
          HasDerivAt (fun s => f (x s)) (inner ℝ (ξ t) (dx t)) t) := by
  dsimp only
  classical
  let P := WithLp 2 (H × H)
  let G : P → WithTop ℝ := fun z => ↑(β * f z.fst)
  let D : ℝ → P → P := fun t z => WithLp.toLp 2
    (β • e t - (1 / β - α / t) • z.fst + (1 / β) • z.snd,
      -((1 / β - α / t + α * β / t^2) • z.fst) + (1 / β) • z.snd)
  let X := WithLp.fstL 2 ℝ H H
  let Y := WithLp.sndL 2 ℝ H H
  have hfLip := explicit_hessian_convex_finite_lsc_locallyLipschitz f hf hlsc
  obtain ⟨z, hzCont, hz₀, hzStrong, hUnique⟩ :=
    hessian_evolution t₀ α β ht₀ hβ f hf hfLip.continuous e he x₀ y₀
  have trajectory_force_continuousOn {w : ℝ → P} {T : ℝ}
      (hw : ContinuousOn w (Icc t₀ T)) : ContinuousOn (fun t => D t (w t)) (Icc t₀ T) := by
    have hDiv : ContinuousOn (fun t : ℝ => α / t) (Icc t₀ T) :=
      continuousOn_const.div continuousOn_id (fun t ht => (ht₀.trans_le ht.1).ne')
    have hDiv₂ : ContinuousOn (fun t : ℝ => α * β / t ^ 2) (Icc t₀ T) :=
      continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
        pow_ne_zero _ (ht₀.trans_le ht.1).ne')
    have hx := X.continuous.comp_continuousOn hw
    have hy := Y.continuous.comp_continuousOn hw
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp_continuousOn
      ((((continuousOn_const.smul (he.mono Icc_subset_Ici_self)).sub
        ((continuousOn_const.sub hDiv).smul hx)).add (continuousOn_const.smul hy)).prodMk
        ((((continuousOn_const.sub hDiv).add hDiv₂).smul hx).neg.add (continuousOn_const.smul hy)))
  have velocity_data {w : ℝ → P} {T : ℝ}
      (h : ∃ v : ℝ → P, ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
        HasDerivAt w (v t) t ∧ -v t - D t (w t) ∈ brezisSubdifferential G (w t)) :
      ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
        HasDerivAt w (deriv w t) t ∧ -deriv w t - D t (w t) ∈ brezisSubdifferential G (w t) := by
    obtain ⟨v, hv⟩ := h
    filter_upwards [hv] with t ht
    rw [ht.1.deriv]
    exact ht
  have hzDeriv (T : ℝ) (hT : t₀ ≤ T) := velocity_data (hzStrong T hT).2
  refine ⟨z, hz₀, ?_, ?_, ?_⟩
  · intro T hT
    refine ⟨hzCont.continuousOn, ?_, (hzStrong T hT.le).2⟩
    intro a b ha hab hb
    exact (hzStrong T hT.le).1.mono (by
      simpa only [uIcc_of_le hT.le, uIcc_of_le hab] using Icc_subset_Icc ha.le hb)
  · intro w hw₀ hw
    apply hUnique w hw₀
    intro T hT
    rcases hT.eq_or_lt with rfl | hT
    · apply strongSolutionOn_congr le_rfl _ (hzStrong t₀ le_rfl)
      intro t ht
      have ht₀' : t = t₀ := le_antisymm ht.2 ht.1
      rw [ht₀', hw₀, hz₀]
    obtain ⟨hwC, hwAC, hwInc⟩ := hw T hT
    have hwDeriv := velocity_data hwInc
    have hwData := hwDeriv
    rw [restrict_Ioo_eq_restrict_Ioc] at hwData
    obtain ⟨K, hK⟩ := compact_evolution_velocity_bound hfLip hβ hwC
      (trajectory_force_continuousOn hwC) (hwData.mono fun _ ht => ht.2)
    have hwLip := lipschitzOn_of_interior_ac hT hwC hwAC (stronglyMeasurable_deriv w)
      hK (hwDeriv.mono fun _ ht => ht.1)
    have hwLip' : LipschitzOnWith K w (uIcc t₀ T) := by
      rwa [uIcc_of_le hT.le]
    exact ⟨hwLip'.absolutelyContinuousOnInterval, hwInc⟩
  · let x : ℝ → H := fun t => X (z t)
    let y : ℝ → H := fun t => Y (z t)
    let dx : ℝ → H := fun t => X (deriv z t)
    let vy : ℝ → H := fun t =>
      (1 / β - α / t + α * β / t^2) • x t - (1 / β) • y t
    let dy : ℝ → H := fun t => vy (max t₀ t)
    let sub : ℝ → H := fun t => β⁻¹ • (-deriv z t - D t (z t)).fst
    have subNonempty (t : ℝ) := finite_subgradient_nonempty f hf hfLip.continuous (x t)
    let ξ (t : ℝ) : H := if sub t ∈ subdifferential f (x t) then sub t else (subNonempty t).choose
    have hξ (t : ℝ) : ξ t ∈ subdifferential f (x t) := by
      dsimp only [ξ]
      split_ifs with h
      · exact h
      · exact (subNonempty t).choose_spec
    have hdata (T : ℝ) (hT : t₀ ≤ T) :
        ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
          HasDerivAt x (dx t) t ∧ HasDerivAt y (dy t) t ∧ ξ t = sub t ∧
          dx t + β • (ξ t + e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0 := by
      filter_upwards [hzDeriv T hT, ae_restrict_mem measurableSet_Ioo] with t ht htI
      obtain ⟨hu₁, hu₂⟩ := (hessian_product_subgradient f β hβ _ _).mp ht.2
      have hξeq : ξ t = sub t := if_pos hu₁
      have hyEq : Y (deriv z t) = dy t := by
        change -Y (deriv z t) - (-((1 / β - α / t + α * β / t^2) • x t) +
          (1 / β) • y t) = 0 at hu₂
        rw [show dy t = vy t by dsimp only [dy]; rw [max_eq_right htI.1.le]]
        dsimp [vy]
        rw [← neg_inj, neg_sub]
        exact (eq_of_sub_eq_zero hu₂).trans (by abel)
      refine ⟨X.hasFDerivAt.comp_hasDerivAt t ht.1,
        hyEq ▸ (Y.hasFDerivAt.comp_hasDerivAt t ht.1), hξeq, ?_⟩
      rw [hξeq, smul_add]
      dsimp only [sub]
      rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
      change dx t + (-dx t - (β • e t - (1 / β - α / t) • x t + (1 / β) • y t) +
        β • e t) - (1 / β - α / t) • x t + (1 / β) • y t = 0
      abel
    have hdyCont : Continuous dy := by
      apply hessian_clamp_continuous
      intro b hb
      have hDiv : ContinuousOn (fun t : ℝ => α / t) (Icc t₀ b) :=
        continuousOn_const.div continuousOn_id (fun t ht => (ht₀.trans_le ht.1).ne')
      have hDiv₂ : ContinuousOn (fun t : ℝ => α * β / t ^ 2) (Icc t₀ b) :=
        continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
          pow_ne_zero _ (ht₀.trans_le ht.1).ne')
      exact (((continuousOn_const.sub hDiv).add hDiv₂).smul
        (X.continuous.comp hzCont).continuousOn).sub
        (continuousOn_const.smul (Y.continuous.comp hzCont).continuousOn)
    have hxAC (T : ℝ) (hT : t₀ ≤ T) : AbsolutelyContinuousOnInterval x t₀ T :=
      ac_comp_continuousLinearMap X (hzStrong T hT).1
    have hyAC (T : ℝ) (hT : t₀ ≤ T) : AbsolutelyContinuousOnInterval y t₀ T :=
      ac_comp_continuousLinearMap Y (hzStrong T hT).1
    obtain ⟨q, hqy, hq⟩ := globally_contDiff_of_ae_velocity hyAC hdyCont
      (fun T hT => (hdata T hT.le).mono fun _ ht => ht.2.1)
    have hqC : ContDiff ℝ 1 q := by
      rw [contDiff_one_iff_deriv]
      exact ⟨fun t => (hq t).differentiableAt, (funext fun t => (hq t).deriv) ▸ hdyCont⟩
    have hdMeas := stronglyMeasurable_deriv z
    have hdxMeas : StronglyMeasurable dx := X.continuous.comp_stronglyMeasurable hdMeas
    have hsubMeas (T : ℝ) : AEStronglyMeasurable sub (volume.restrict (Ioc t₀ T)) := by
      have hDCont := trajectory_force_continuousOn (w := z) (T := T) hzCont.continuousOn
      have hDMeas := (hDCont.mono Ioc_subset_Icc_self).aestronglyMeasurable
        (μ := volume) measurableSet_Ioc
      exact (continuous_const.smul X.continuous).comp_aestronglyMeasurable
        (hdMeas.aestronglyMeasurable.neg.sub hDMeas)
    have hregular (T : ℝ) (hT : t₀ < T) :
        (∃ L : NNReal, LipschitzOnWith L x (Icc t₀ T)) ∧
        (IntervalIntegrable (fun t => ‖dx t‖ ^ 2) volume t₀ T ∧
          MemLp dx 2 (volume.restrict (Ioo t₀ T))) ∧
        (IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume t₀ T ∧
          MemLp ξ 2 (volume.restrict (Ioo t₀ T))) := by
      have hd := hzDeriv T hT.le
      rw [restrict_Ioo_eq_restrict_Ioc] at hd
      obtain ⟨K, hK⟩ := compact_evolution_velocity_bound hfLip hβ hzCont.continuousOn
        (trajectory_force_continuousOn (w := z) hzCont.continuousOn) (hd.mono fun _ ht => ht.2)
      have hdxBound : ∀ᵐ t ∂volume.restrict (Ioc t₀ T), ‖dx t‖ ≤ K :=
        hK.mono fun t ht => (WithLp.norm_fst_le H (deriv z t)).trans ht
      have hxLip := lipschitzOn_of_ae_norm_deriv_le hT.le (hxAC T hT.le)
        hdxMeas.aestronglyMeasurable hdxBound ((hdata T hT.le).mono fun _ ht => ht.1)
      obtain ⟨C, hC⟩ := subgradient_bound_on_compact hfLip
        (isCompact_Icc.image (X.continuous.comp hzCont))
      have hξBound : ∀ᵐ t ∂volume.restrict (Ioc t₀ T), ‖ξ t‖ ≤ C := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hC _ ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩ _ (hξ t)
      have hξeq : ξ =ᶠ[ae (volume.restrict (Ioo t₀ T))] sub :=
        (hdata T hT.le).mono fun _ ht => ht.2.2.1
      rw [restrict_Ioo_eq_restrict_Ioc] at hξeq
      have hξMeas := (hsubMeas T).congr hξeq.symm
      have hdxInt : IntervalIntegrable (fun t => ‖dx t‖ ^ 2) volume t₀ T := by
        apply intervalIntegrable_of_ae_norm_le (C := (K : ℝ) ^ 2) hT.le
          (hdxMeas.aestronglyMeasurable.norm.pow 2)
        filter_upwards [hdxBound] with t ht
        change ‖‖dx t‖ ^ 2‖ ≤ (K : ℝ) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg ‖dx t‖)]
        exact pow_le_pow_left₀ (norm_nonneg _) ht 2
      have hξInt : IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume t₀ T := by
        apply intervalIntegrable_of_ae_norm_le (C := (C : ℝ) ^ 2) hT.le (hξMeas.norm.pow 2)
        filter_upwards [hξBound] with t ht
        change ‖‖ξ t‖ ^ 2‖ ≤ (C : ℝ) ^ 2
        rw [Real.norm_of_nonneg (sq_nonneg ‖ξ t‖)]
        exact pow_le_pow_left₀ (norm_nonneg _) ht 2
      refine ⟨⟨K, hxLip⟩, ⟨hdxInt, ?_⟩, ⟨hξInt, ?_⟩⟩
      · rw [restrict_Ioo_eq_restrict_Ioc]
        exact (memLp_two_iff_integrable_sq_norm hdxMeas.aestronglyMeasurable).2 hdxInt.1
      · rw [restrict_Ioo_eq_restrict_Ioc]
        exact (memLp_two_iff_integrable_sq_norm hξMeas).2 hξInt.1
    have hchain (T : ℝ) (hT : t₀ < T) := by
      have hdx := (hdata T hT.le).mono fun _ ht => ht.1
      rw [restrict_Ioo_eq_restrict_Ioc] at hdx
      exact brezis_convex_subdifferential_chain_rule t₀ T hT f hf hlsc x dx ξ
        (hxAC T hT.le) hdx (hregular T hT).2.1.1 (hregular T hT).2.2.1 (ae_of_all _ hξ)
    refine ⟨dx, dy, ξ, hqC.contDiffOn.congr hqy.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨(hq t).hasDerivWithinAt.congr hqy.symm (hqy ht).symm, ?_⟩
      change dy t - (1 / β - α / t + α * β / t^2) • x t + (1 / β) • y t = 0
      dsimp only [dy]
      rw [max_eq_right ht]
      dsimp only [vy]
      abel
    · exact ae_on_open_tail (fun T hT => (hdata T hT.le).mono fun _ ht => ht.1)
    · exact fun T hT => ⟨hxAC T hT.le, (hregular T hT).2.1.2⟩
    · exact fun t _ => ⟨ξ t, hξ t⟩
    · exact fun T hT => (hregular T hT).1
    · exact fun T hT => (hchain T hT).1
    · exact fun t _ => hξ t
    · exact ae_on_open_tail (fun T hT => (hdata T hT.le).mono fun _ ht => ht.2.2.2)
    · exact fun T hT => (hregular T hT).2.2.2
    · apply ae_on_open_tail
      intro T hT
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact (hchain T hT).2
end AttouchFadiliKungurtsevHessianDamping2023
