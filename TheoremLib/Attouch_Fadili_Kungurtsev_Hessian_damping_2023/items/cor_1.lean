import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory
open scoped Topology NNReal

private theorem cor_ac_comp_linear {H K : Type*} [NormedAddCommGroup H]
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

private theorem cor_ac_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ} (hab : a ≤ b)
    {z v : ℝ → H} (hz : AbsolutelyContinuousOnInterval z a b)
    (hv : IntervalIntegrable v volume a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt z (v t) t) :
    z b - z a = ∫ t in a..b, v t := by
  let w := z b - z a - ∫ t in a..b, v t
  let A := innerSL ℝ w
  have hAz := cor_ac_comp_linear A hz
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

private theorem cor_subgradient_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x ξ : H}
    (hf : DifferentiableAt ℝ f x) (hξ : ξ ∈ ERealFunction.subdifferential f x) :
    ξ = gradient f x := by
  let F := fun u : H => f u - inner ℝ (u - x) ξ
  have hmin : IsLocalMin F x := by
    apply IsMinOn.isLocalMin (s := univ) _ Filter.univ_mem
    intro z _
    have hz := hξ z
    change ((inner ℝ (z - x) ξ : ℝ) : EReal) + (f x : EReal) ≤ (f z : EReal) at hz
    norm_cast at hz
    dsimp [F]
    simp only [sub_self, inner_zero_left, sub_zero]
    linarith
  have hF : HasFDerivAt F (fderiv ℝ f x - innerSL ℝ ξ) x := by
    have hlin := (innerSL ℝ ξ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    simpa only [F, Function.comp_def, ContinuousLinearMap.comp_id, real_inner_comm] using
      hf.hasFDerivAt.sub hlin
  have hzero := hmin.fderiv_eq_zero
  rw [hF.fderiv, sub_eq_zero] at hzero
  change ξ = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)
  rw [hzero]
  exact ((InnerProductSpace.toDual ℝ H).symm_apply_apply ξ).symm

private theorem cor_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ}
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ univ f) (x z : H) :
    f x + inner ℝ (gradient f x) (z - x) ≤ f z := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x z
  have hline : ConvexOn ℝ univ (fun s : ℝ => f (x + s • (z - x))) := by
    simpa [line, Function.comp_def, AffineMap.lineMap_apply_module, sub_eq_add_neg,
      add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hconv.comp_affineMap line
  have hv : HasDerivAt (fun s : ℝ => x + s • (z - x)) (z - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x
  have hg : HasGradientAt f (gradient f x) x := (hf x).hasGradientAt
  have hd : HasDerivAt (fun s : ℝ => f (x + s • (z - x)))
      (inner ℝ (gradient f x) (z - x)) 0 := by
    have hAt : HasFDerivAt f ((InnerProductSpace.toDual ℝ H) (gradient f x))
        (x + (0 : ℝ) • (z - x)) := by simpa only [zero_smul, add_zero] using hg.hasFDerivAt
    simpa only [InnerProductSpace.toDual_apply_apply] using hAt.comp_hasDerivAt 0 hv
  have hs := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ univ by simp)
    (show (1 : ℝ) ∈ univ by simp) zero_lt_one hd
  rw [slope] at hs
  norm_num at hs
  simpa using (show f x + inner ℝ (gradient f x) (z - x) ≤ f z by linarith)

private theorem cor_upgrade_velocity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {a : ℝ} {x v : ℝ → H}
    (hv : ContinuousOn v (Ici a)) (hAC : ∀ b > a, AbsolutelyContinuousOnInterval x a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt x (v t) t) :
    ∀ t ∈ Ici a, HasDerivWithinAt x (v t) (Ici a) t := by
  let vExt (t : ℝ) := v (max a t)
  have hExt : Continuous vExt :=
    hv.comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left a s)
  let q (t : ℝ) := x a + ∫ s in a..t, vExt s
  have hq (t : ℝ) : HasDerivAt q (vExt t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hExt.intervalIntegrable a t)
      hExt.aestronglyMeasurable.stronglyMeasurableAtFilter hExt.continuousAt).const_add _
  have heq : EqOn q x (Ici a) := by
    intro t ht
    rcases (show a ≤ t from ht).eq_or_lt with h | h
    · simp [q, ← h]
    · have hsub : Ioo a t ⊆ Ioi a := fun _ hs => hs.1
      have hae := ae_mono (Measure.restrict_mono hsub le_rfl) hderiv
      have haderiv : ∀ᵐ s ∂volume.restrict (Ioo a t), HasDerivAt x (vExt s) s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with s hs hd
        simpa only [vExt, max_eq_right hs.1.le] using hd
      have heq := cor_ac_integral ht (hAC t h) (hExt.intervalIntegrable a t) haderiv
      dsimp [q]
      rw [← heq]
      abel
  intro t ht
  refine ((hq t).hasDerivWithinAt.congr heq.symm (heq ht).symm).congr_deriv ?_
  exact congrArg v (max_eq_right ht)

private theorem cor_ode_unique {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {a b : ℝ} {z w : ℝ → E}
    (hz : IsIntegralCurveOn z (fun _ => F) (Icc a b))
    (hw : IsIntegralCurveOn w (fun _ => F) (Icc a b))
    (hF : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 F (z t)) (h₀ : z a = w a) :
    EqOn z w (Icc a b) := by
  let S := {t | z t = w t}
  have hclosed : IsClosed (S ∩ Icc a b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hz.continuousOn hw.continuousOn
  apply hclosed.Icc_subset_of_forall_exists_gt h₀
  intro s hs t hst
  have hsi : s ∈ Icc a b := ⟨hs.2.1, hs.2.2.le⟩
  obtain ⟨K, U, hU, hLip⟩ := (hF s hsi).exists_lipschitzOnWith
  have hzu : ∀ᶠ r in 𝓝[Icc a b] s, z r ∈ U := hz.continuousOn s hsi hU
  have hwu : ∀ᶠ r in 𝓝[Icc a b] s, w r ∈ U :=
    hw.continuousOn s hsi (show U ∈ 𝓝 (w s) from hs.1 ▸ hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hzu.and hwu)
  let r := min b (min t (s + ε / 2))
  have hsr : s < r := lt_min hs.2.2 (lt_min hst (by linarith))
  have hrb : r ≤ b := min_le_left _ _
  have hrt : r ≤ t := (min_le_right _ _).trans (min_le_left _ _)
  have hre : r ≤ s + ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc s r ⊆ Icc a b := Icc_subset_Icc hs.2.1 hrb
  have hmem (u : ℝ) (hu : u ∈ Ico s r) : z u ∈ U ∧ w u ∈ U := by
    apply hball
    refine ⟨?_, hsub ⟨hu.1, hu.2.le⟩⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      linarith [hu.2]
  have hright (u : ℝ) (hu : u ∈ Ico s r) : Icc a b ∈ 𝓝[Ici u] u := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hu.2.trans_le hrb))] with v hv hvb
    exact ⟨hs.2.1.trans (hu.1.trans hv), hvb.le⟩
  have hEq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => U) (fun _ _ => hLip) (hz.continuousOn.mono hsub)
    (fun u hu => (hz u (hsub ⟨hu.1, hu.2.le⟩)).mono_of_mem_nhdsWithin (hright u hu))
    (fun u hu => (hmem u hu).1) (hw.continuousOn.mono hsub)
    (fun u hu => (hw u (hsub ⟨hu.1, hu.2.le⟩)).mono_of_mem_nhdsWithin (hright u hu))
    (fun u hu => (hmem u hu).2) hs.1
  exact ⟨r, hEq ⟨hsr.le, le_rfl⟩, hsr, hrt⟩

private theorem cor_ode_time {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : (ℝ × H × H) → (ℝ × H × H)} (hF : ∀ p, (F p).1 = 1)
    {z : ℝ → ℝ × H × H} {a b : ℝ} (h₀ : (z a).1 = a)
    (hz : IsIntegralCurveOn z (fun _ => F) (Icc a b)) :
    ∀ t ∈ Icc a b, (z t).1 = t := by
  apply eq_of_has_deriv_right_eq (f' := fun _ => 1) (g := id)
  · intro t ht
    have hd := (hz t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    have h := (ContinuousLinearMap.fst ℝ ℝ (H × H)).hasFDerivAt.comp_hasDerivWithinAt t hd
    change HasDerivWithinAt (fun r => (z r).1) (F (z t)).1 (Ici t) t at h
    rwa [hF] at h
  · exact fun t _ => (hasDerivAt_id t).hasDerivWithinAt
  · exact continuous_fst.comp_continuousOn hz.continuousOn
  · exact continuous_id.continuousOn
  · exact h₀

private theorem cor_tendsto_left_of_lipschitz {H : Type*} [NormedAddCommGroup H]
    [CompleteSpace H] {a b : ℝ} (hab : a < b) {g : ℝ → H} {K : ℝ≥0}
    (h : LipschitzOnWith K g (Ioo a b)) : ∃ q, Tendsto g (𝓝[<] b) (𝓝 q) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let δ := ε / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U := Ioo a b ∩ Metric.ball b δ
  have hU : U ∈ 𝓝[<] b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds b hδ)] with t ht ht' hball
    exact ⟨⟨ht', ht⟩, hball⟩
  refine ⟨g '' U, Filter.mem_map.mpr (Filter.mem_of_superset hU (fun t ht => ⟨t, ht, rfl⟩)), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  have hdist : dist s t < δ + δ :=
    (dist_triangle_right s t b).trans_lt (add_lt_add hs.2 ht.2)
  have hK : (K : ℝ) ≥ 0 := K.2
  calc
    dist (g s) (g t) ≤ (K : ℝ) * dist s t := h.dist_le_mul s hs.1 t ht.1
    _ ≤ (K : ℝ) * (δ + δ) := mul_le_mul_of_nonneg_left hdist.le hK
    _ < ε := by
      dsimp [δ]
      have hden : 0 < 2 * ((K : ℝ) + 1) := by positivity
      have heq : (K : ℝ) * (ε / (2 * ((K : ℝ) + 1)) +
          ε / (2 * ((K : ℝ) + 1))) = ((K : ℝ) * ε) / ((K : ℝ) + 1) := by
        field_simp
        <;> ring
      rw [heq]
      exact (div_lt_iff₀ (by positivity)).2 (by nlinarith)

private theorem cor_continue_ode {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : E → E) (time : E → ℝ)
    (a : ℝ) (z₀ : E) (ha : 0 < a) (hz₀ : time z₀ = a)
    (hF : ∀ p, 0 < time p → ContDiffAt ℝ 1 F p)
    (htime : ∀ z : ℝ → E, ∀ s t, s < t → time (z s) = s →
      IsIntegralCurveOn z (fun _ => F) (Icc s t) →
      ∀ r ∈ Icc s t, time (z r) = r)
    (hlim : ∀ b > a, ∀ z : ℝ → E,
      IsIntegralCurveOn z (fun _ => F) (Ico a b) → z a = z₀ →
      (∀ t ∈ Ico a b, time (z t) = t) →
      ∃ q, time q = b ∧ Tendsto z (𝓝[<] b) (𝓝 q)) :
    ∃ z : ℝ → E, z a = z₀ ∧ IsIntegralCurveOn z (fun _ => F) (Ici a) ∧
      ∀ t ≥ a, time (z t) = t := by
  classical
  let Good (b : ℝ) (z : ℝ → E) :=
    z a = z₀ ∧ IsIntegralCurveOn z (fun _ => F) (Icc a b)
  let S := {b | a < b ∧ ∃ z, Good b z}
  have hlocal (s : ℝ) (q : E) (heq : time q = s) (hs : 0 < s) :
      ∃ t > s, ∃ w : ℝ → E, w s = q ∧ IsIntegralCurveOn w (fun _ => F) (Icc s t) := by
    obtain ⟨w, hw, ε, hε, hd⟩ :=
      (hF q (heq ▸ hs)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ s
    refine ⟨s + ε / 2, by linarith, w, hw, fun r hr => (hd r ⟨?_, ?_⟩).hasDerivWithinAt⟩
    · linarith [hr.1]
    · linarith [hr.2]
  have hSn : S.Nonempty := by
    obtain ⟨b, hb, w, h₀, hw⟩ := hlocal a z₀ hz₀ ha
    exact ⟨b, hb, w, h₀, hw⟩
  let z (r : ℝ) : E := if h : ∃ b ∈ S, r ≤ b then
    ((Classical.choose_spec h).1.2.choose) r else z₀
  have hzAgree (b : ℝ) (hb : b ∈ S) (w : ℝ → E) (hw : Good b w) :
      EqOn z w (Icc a b) := by
    intro r hr
    have h : ∃ d ∈ S, r ≤ d := ⟨b, hb, hr.2⟩
    let d := Classical.choose h
    have hd : d ∈ S := (Classical.choose_spec h).1
    let v := hd.2.choose
    have hv : Good d v := hd.2.choose_spec
    have hdb : a < min d b := lt_min hd.1 hb.1
    have hv' := hv.2.mono (Icc_subset_Icc_right (min_le_left d b))
    have hw' := hw.2.mono (Icc_subset_Icc_right (min_le_right d b))
    have htv := htime v a (min d b) hdb ((congrArg time hv.1).trans hz₀) hv'
    have hh := cor_ode_unique hv' hw' (fun s hs => hF _ (by rw [htv s hs]; exact ha.trans_le hs.1))
      (hv.1.trans hw.1.symm)
    simpa only [z, dif_pos h] using hh ⟨hr.1, le_min (Classical.choose_spec h).2 hr.2⟩
  have hz0 : z a = z₀ := by
    obtain ⟨b, hb⟩ := hSn
    exact (hzAgree b hb _ hb.2.choose_spec ⟨le_rfl, hb.1.le⟩).trans hb.2.choose_spec.1
  have hforward (r : ℝ) (hr : a ≤ r) (hb : ∃ b ∈ S, r < b) :
      (∀ D : Set ℝ, Icc a (Classical.choose hb) ∈ 𝓝[D] r →
        HasDerivWithinAt z (F (z r)) D r) ∧ time (z r) = r := by
    let b := Classical.choose hb
    obtain ⟨hbS, hrb⟩ := Classical.choose_spec hb
    obtain ⟨w, hw⟩ := hbS.2
    have hEq := hzAgree b hbS w hw
    have hm : r ∈ Icc a b := ⟨hr, hrb.le⟩
    rw [hEq hm]
    exact ⟨fun D hD => ((hw.2 r hm).congr_of_mem hEq hm).mono_of_mem_nhdsWithin hD,
      htime w a b hbS.1 ((congrArg time hw.1).trans hz₀) hw.2 r hm⟩
  have hcurve (B : ℝ) (hb : ∀ r ∈ Ico a B, ∃ b ∈ S, r < b) :
      IsIntegralCurveOn z (fun _ => F) (Ico a B) := by
    intro r hr
    let h := hb r hr
    exact (hforward r hr.1 h).1 _ (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (Classical.choose_spec h).2)] with t ht ht'
      exact ⟨ht.1, ht'.le⟩)
  have hUnbounded : ¬ BddAbove S := by
    intro hB
    let B := sSup S
    have hAB : a < B := by
      obtain ⟨b, hb⟩ := hSn
      exact hb.1.trans_le (le_csSup hB hb)
    have hprefix (r : ℝ) (hr : r ∈ Ico a B) : ∃ b ∈ S, r < b :=
      exists_lt_of_lt_csSup hSn hr.2
    have hc := hcurve B hprefix
    have htE (r : ℝ) (hr : r ∈ Ico a B) := (hforward r hr.1 (hprefix r hr)).2
    obtain ⟨q, hqt, hq⟩ := hlim B hAB z hc hz0 htE
    obtain ⟨b, hb, w, hwB, hw⟩ := hlocal B q hqt (ha.trans hAB)
    let v : ℝ → E := (Iio B).piecewise z w
    have hv₀ : v a = z₀ := (piecewise_eq_of_mem (Iio B) z w hAB).trans hz0
    have hvB : v B = q := (piecewise_eq_of_notMem _ _ _ (lt_irrefl B)).trans hwB
    have hvEq : EqOn v z (Ico a B) := fun _ ht => piecewise_eq_of_mem _ _ _ ht.2
    have hvleft : IsIntegralCurveOn v (fun _ => F) (Icc a B) := by
      have hvC : ContinuousOn v (Icc a B) := by
        intro t ht
        rcases ht.2.lt_or_eq with hlt | heq
        · have hl := ((hc t ⟨ht.1, hlt⟩).congr_of_mem hvEq ⟨ht.1, hlt⟩).continuousWithinAt
          apply hl.mono_of_mem_nhdsWithin
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
            with r hr hs
          exact ⟨hr.1, hs⟩
        · subst t
          rw [← continuousWithinAt_diff_self]
          change Tendsto v (𝓝[Icc a B \ {B}] B) (𝓝 (v B))
          rw [hvB]
          have hle : 𝓝[Icc a B \ {B}] B ≤ 𝓝[<] B := by
            apply nhdsWithin_mono
            exact fun _ hr => lt_of_le_of_ne hr.1.2 hr.2
          apply (hq.mono_left hle).congr'
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact (hvEq ⟨hr.1.1, lt_of_le_of_ne hr.1.2 hr.2⟩).symm
      have hFC : ContinuousOn (fun t => F (v t)) (Icc a B) := by
        intro t ht
        have hpos : 0 < time (v t) := by
          rcases ht.2.lt_or_eq with hlt | heq
          · rw [hvEq ⟨ht.1, hlt⟩, htE t ⟨ht.1, hlt⟩]
            exact ha.trans_le ht.1
          · rw [heq, hvB, hqt]
            exact ha.trans hAB
        exact (hF _ hpos).continuousAt.comp_continuousWithinAt (hvC t ht)
      let G (t : ℝ) := F (v (projIcc a B hAB.le t))
      have hG : Continuous G :=
        (continuousOn_iff_continuous_restrict.mp hFC).comp continuous_projIcc
      have hGeq (t : ℝ) (ht : t ∈ Icc a B) : G t = F (v t) := by
        simp only [G, projIcc_of_mem hAB.le ht]
      let P (t : ℝ) := v a + ∫ r in a..t, G r
      have hP (t : ℝ) : HasDerivAt P (G t) t :=
        (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
          hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt).const_add _
      have hPC : Continuous P := continuous_iff_continuousAt.mpr fun r => (hP r).continuousAt
      have heq : EqOn P v (Icc a B) := by
        apply eq_of_has_deriv_right_eq (fun t _ => (hP t).hasDerivWithinAt)
        · intro t ht
          rw [hGeq t ⟨ht.1, ht.2.le⟩]
          rw [hvEq ht]
          apply ((hc t ht).congr_of_mem hvEq ht).mono_of_mem_nhdsWithin
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
            with r hr hs
          exact ⟨ht.1.trans hr, hs⟩
        · exact hPC.continuousOn
        · exact hvC
        · simp [P]
      intro t ht
      exact ((hGeq t ht) ▸ (hP t).hasDerivWithinAt).congr_of_mem heq.symm ht
    have hvright : IsIntegralCurveOn v (fun _ => F) (Icc B b) := by
      intro t ht
      have heq : EqOn v w (Icc B b) := fun _ hs => piecewise_eq_of_notMem _ _ _ (not_lt.mpr hs.1)
      exact heq ht ▸ (hw t ht).congr_of_mem heq ht
    have hv : IsIntegralCurveOn v (fun _ => F) (Icc a b) := by
      intro t ht
      rw [← Icc_union_Icc_eq_Icc hAB.le hb.le]
      rcases lt_trichotomy t B with h | h | h
      · apply (hvleft t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr hrB
        exact ⟨hr.elim And.left (fun h' => hAB.le.trans h'.1), hrB.le⟩
      · subst t
        exact (hvleft B ⟨hAB.le, le_rfl⟩).union (hvright B ⟨le_rfl, hb.le⟩)
      · apply (hvright t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr hrB
        exact ⟨hrB.le, hr.elim (fun h' => h'.2.trans hb.le) And.right⟩
    exact (not_lt_of_ge (le_csSup hB (show b ∈ S from ⟨hAB.trans hb, v, hv₀, hv⟩))) hb
  refine ⟨z, hz0, ?_, ?_⟩
  · intro r hr
    have h := not_bddAbove_iff.mp hUnbounded r
    exact (hforward r hr h).1 _ (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (Classical.choose_spec h).2)] with t ht ht'
      exact ⟨ht, ht'.le⟩)
  · intro r hr
    exact (hforward r hr (not_bddAbove_iff.mp hUnbounded r)).2

/-- Corollary 2.1: unique global classical solution in the smooth convex case. -/
theorem corollary_2_1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (e : ℝ → H) (x₀ dx₀ : H)
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_C2 : ContDiff ℝ 2 f) (he_C1 : ContDiffOn ℝ 1 e (Set.Ici t₀)) :
    let Sol := fun x : ℝ → H => ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∃ dx ddx dforce de : ℝ → H,
        IsExplicitPerturbedTrajectory α β t₀ f e x dx ddx dforce de ∧
        x t₀ = x₀ ∧ dx t₀ = dx₀
    ∃ x, Sol x ∧ ∀ w, Sol w → Set.EqOn w x (Set.Ici t₀) := by
  dsimp only
  rcases eq_or_lt_of_le hβ with hβzero | hβpos
  · subst β
    let R := Ici t₀
    let err (t : ℝ) := e (max t₀ t)
    have herr : Continuous err :=
      he_C1.continuousOn.comp_continuous (continuous_const.max continuous_id)
        (fun s => mem_Ici.mpr (le_max_left t₀ s))
    let P (t : ℝ) := ∫ s in t₀..t, err s
    have hP (t : ℝ) : HasDerivAt P (err t) t :=
      intervalIntegral.integral_hasDerivAt_right (herr.intervalIntegrable t₀ t)
        herr.aestronglyMeasurable.stronglyMeasurableAtFilter herr.continuousAt
    have hPC : ContDiff ℝ 1 P := by
      rw [contDiff_one_iff_deriv]
      exact ⟨fun t => (hP t).differentiableAt, herr.congr fun t => (hP t).deriv.symm⟩
    let F (p : ℝ × H × H) : ℝ × H × H :=
      (1, p.2.2 - P p.1, -(α / p.1) • (p.2.2 - P p.1) - gradient f p.2.1)
    have hgC : ContDiff ℝ 1 (gradient f) := by
      let A := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
      exact A.contDiff.comp (hf_C2.fderiv_right (m := 1) (by norm_num))
    have hF (p : ℝ × H × H) (hp : 0 < p.1) : ContDiffAt ℝ 1 F p := by
      have hvel := contDiffAt_snd.snd.sub (hPC.contDiffAt.comp p contDiffAt_fst)
      exact contDiffAt_const.prodMk (hvel.prodMk
        (((contDiffAt_const.div contDiffAt_fst hp.ne').neg.smul hvel).sub
          (hgC.contDiffAt.comp p contDiffAt_snd.fst)))
    have hconvert {w dw ddw df de : ℝ → H}
        (htraj : IsExplicitPerturbedTrajectory α 0 t₀ f e w dw ddw df de) :
        IsIntegralCurveOn (fun t => (t, w t, dw t + P t)) (fun _ => F) R := by
      intro t ht
      obtain ⟨hw, hdw, _, _, _, hode⟩ := htraj.2 t ht
      have ha : ddw t + e t = -(α / t) • dw t - gradient f (w t) := by
        simp only [zero_smul, add_zero, neg_smul] at hode ⊢
        apply sub_eq_zero.mp
        rw [← hode]
        abel
      have hPt := (hP t).hasDerivWithinAt (s := R)
      rw [show err t = e t from congrArg e (max_eq_right ht)] at hPt
      simpa only [F, add_sub_cancel_right, ha] using
        (hasDerivAt_id t).hasDerivWithinAt.prodMk (hw.prodMk (hdw.add hPt))
    have hexist : ∃ w : ℝ → H, ContDiffOn ℝ 2 w R ∧
        ∃ dw ddw df de : ℝ → H,
          IsExplicitPerturbedTrajectory α 0 t₀ f e w dw ddw df de ∧
          w t₀ = x₀ ∧ dw t₀ = dx₀ := by
      have hlim (b : ℝ) (hb : t₀ < b) (z : ℝ → ℝ × H × H)
          (hz : IsIntegralCurveOn z (fun _ => F) (Ico t₀ b))
          (hz₀ : z t₀ = (t₀, x₀, dx₀)) (ht : ∀ t ∈ Ico t₀ b, (z t).1 = t) :
          ∃ q, q.1 = b ∧ Tendsto z (𝓝[<] b) (𝓝 q) := by
        let I := Ico t₀ b
        let J := Ioo t₀ b
        let x (t : ℝ) := (z t).2.1
        let v (t : ℝ) := (z t).2.2 - P t
        let acc (t : ℝ) := -(α / t) • v t - gradient f (x t) - err t
        let A : (ℝ × H × H) →L[ℝ] (H × H) := ContinuousLinearMap.snd ℝ ℝ (H × H)
        let B : (H × H) →L[ℝ] H := ContinuousLinearMap.fst ℝ H H
        let C : (H × H) →L[ℝ] H := ContinuousLinearMap.snd ℝ H H
        have hx (t : ℝ) (hr : t ∈ I) : HasDerivWithinAt x (v t) I t := by
          have h := (B.comp A).hasFDerivAt.comp_hasDerivWithinAt t (hz t hr)
          change HasDerivWithinAt x ((z t).2.2 - P (z t).1) I t at h
          rwa [ht t hr] at h
        have hv (t : ℝ) (hr : t ∈ I) : HasDerivWithinAt v (acc t) I t := by
          have h := ((C.comp A).hasFDerivAt.comp_hasDerivWithinAt t (hz t hr)).sub
            (hP t).hasDerivWithinAt
          change HasDerivWithinAt v
            (-(α / (z t).1) • ((z t).2.2 - P (z t).1) - gradient f (x t) - err t) I t at h
          rwa [ht t hr] at h
        let g₀ := gradient f x₀
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (herr.const_add g₀).continuousOn (s := Icc t₀ b)
        let L (t : ℝ) := ‖v t‖ ^ 2 / 2 + f (x t) - f x₀ - inner ℝ g₀ (x t - x₀)
        have hL_nonneg (t : ℝ) : ‖v t‖ ^ 2 / 2 ≤ L t := by
          have hs := cor_gradient_support (hf_C2.differentiable (by norm_num))
            hf_convex x₀ (x t)
          dsimp [L, g₀]
          linarith
        let dL (t : ℝ) := inner ℝ (v t) (acc t) +
          inner ℝ (gradient f (x t)) (v t) - inner ℝ g₀ (v t)
        have hL (t : ℝ) (hr : t ∈ I) : HasDerivWithinAt L (dL t) I t := by
          have hg := (hf_C2.differentiable (by norm_num) (x t)).hasGradientAt.hasFDerivAt
          have hObj : HasDerivWithinAt (fun s => f (x s))
              (inner ℝ (gradient f (x t)) (v t)) I t := by
            simpa only [InnerProductSpace.toDual_apply_apply] using hg.comp_hasDerivWithinAt t (hx t hr)
          have hi := (innerSL ℝ g₀).hasFDerivAt.comp_hasDerivWithinAt t ((hx t hr).sub_const x₀)
          simpa only [L, dL, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
            ((((hv t hr).norm_sq.div_const 2).add hObj).sub_const (f x₀)).sub hi
        have hD (t : ℝ) (hr : t ∈ I) : dL t ≤ L t + M^2 / 2 := by
          have hn := hM t ⟨hr.1, hr.2.le⟩
          have hc : 0 ≤ α / t := div_nonneg hα (ht₀.trans_le hr.1).le
          have hcs := real_inner_le_norm (v t) (-(g₀ + err t))
          rw [norm_neg] at hcs
          have heq : dL t = -(α / t) * ‖v t‖^2 + inner ℝ (v t) (-(g₀ + err t)) := by
            dsimp [dL, acc]
            simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
              inner_neg_right, inner_add_right]
            rw [real_inner_comm (gradient f (x t)) (v t), real_inner_comm g₀ (v t)]
            ring
          rw [heq]
          nlinarith only [hcs, mul_le_mul_of_nonneg_left hn (norm_nonneg (v t)),
            sq_nonneg (‖v t‖ - M), mul_nonneg hc (sq_nonneg ‖v t‖), hL_nonneg t]
        let W (t : ℝ) := Real.exp (-t) * (L t + M^2 / 2)
        have hW (t : ℝ) (hr : t ∈ I) : HasDerivWithinAt W
            (Real.exp (-t) * (dL t - (L t + M^2 / 2))) I t := by
          have h := (((hasDerivAt_id t).neg.exp).hasDerivWithinAt (s := I)).mul
            ((hL t hr).add_const (M^2 / 2))
          convert h using 1 <;> simp [W, id] <;> ring
        have hanti : AntitoneOn W I :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico _ _)
            (fun t hr => (hW t hr).continuousWithinAt)
            (fun t hr => (hW t (interior_subset hr)).mono interior_subset)
            (fun t hr => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
              (sub_nonpos.mpr (hD t (interior_subset hr))))
        have hvel (t : ℝ) (hr : t ∈ I) : ‖v t‖ ≤ 2 * (Real.exp b * (W t₀ + 1)) + 1 := by
          have hWt := hanti ⟨le_rfl, hb⟩ hr hr.1
          have hW0 : 0 ≤ W t₀ := mul_nonneg (Real.exp_pos _).le
            (by linarith [hL_nonneg t₀, sq_nonneg ‖v t₀‖, sq_nonneg M])
          have hm := mul_le_mul_of_nonneg_left hWt (Real.exp_pos t).le
          have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          change Real.exp t * (Real.exp (-t) * (L t + M^2 / 2)) ≤ _ at hm
          rw [← mul_assoc, hexp, one_mul] at hm
          have hB := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hr.2.le) hW0
          nlinarith only [hm, hB, hL_nonneg t, sq_nonneg M, sq_nonneg (‖v t‖ - 1),
            Real.exp_pos b]
        let D : ℝ≥0 := ⟨2 * (Real.exp b * (W t₀ + 1)) + 1, by
          have hW0 : 0 ≤ W t₀ := mul_nonneg (Real.exp_pos _).le
            (by linarith [hL_nonneg t₀, sq_nonneg ‖v t₀‖, sq_nonneg M])
          positivity⟩
        have hLipX : LipschitzOnWith D x J :=
          (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
            (fun t hr => (hx t ⟨hr.1.le, hr.2⟩).mono Ioo_subset_Ico_self)
            (fun t hr => hvel t ⟨hr.1.le, hr.2⟩)
        obtain ⟨xb, hxb⟩ := cor_tendsto_left_of_lipschitz hb hLipX
        have haccB : ∃ c < b, t₀ < c ∧ ∃ N : ℝ≥0, ∀ t ∈ Ioo c b, ‖acc t‖₊ ≤ N := by
          have hgB := (hgC.continuous.continuousAt.tendsto.comp hxb)
          have hnear : ∀ᶠ t in 𝓝[<] b,
              gradient f (x t) ∈ Metric.ball (gradient f xb) 1 :=
            hgB (Metric.ball_mem_nhds _ zero_lt_one)
          obtain ⟨ε, hε, hh⟩ := Metric.mem_nhdsWithin_iff.mp hnear
          let c := max ((b + t₀) / 2) (b - ε / 2)
          have hc : c < b := max_lt (by linarith) (by linarith)
          have hc₀ : t₀ < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          obtain ⟨Mₑ, hMₑ⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (herr.continuousOn (s := Icc t₀ b))
          let total := (α / t₀) * (D : ℝ) + (1 + ‖gradient f xb‖) + |Mₑ|
          refine ⟨c, hc, hc₀, ⟨total, by dsimp [total]; positivity⟩, fun t hr => ?_⟩
          have hi : t ∈ I := ⟨hc₀.le.trans hr.1.le, hr.2⟩
          have hg : ‖gradient f (x t)‖ ≤ 1 + ‖gradient f xb‖ := by
            have ht : t ∈ Metric.ball b ε ∩ Iio b := by
              refine ⟨?_, hr.2⟩
              rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
              have hh' : b - ε / 2 < t := (le_max_right _ _).trans_lt hr.1
              linarith
            have hh' : gradient f (x t) ∈ Metric.ball (gradient f xb) 1 := hh ht
            rw [Metric.mem_ball, dist_eq_norm] at hh'
            exact (norm_le_norm_sub_add _ _).trans (by linarith)
          have ha : 0 ≤ α / t := div_nonneg hα (ht₀.trans_le hi.1).le
          have hcoef : α / t ≤ α / t₀ := div_le_div_of_nonneg_left hα ht₀ hi.1
          have hsmul : ‖-(α / t) • v t‖ ≤ (α / t₀) * (D : ℝ) := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha]
            exact mul_le_mul hcoef (hvel t hi) (norm_nonneg _) (div_nonneg hα ht₀.le)
          change ‖acc t‖ ≤ total
          calc
            ‖acc t‖ ≤ ‖-(α / t) • v t - gradient f (x t)‖ + ‖err t‖ := norm_sub_le _ _
            _ ≤ total := by
              dsimp [total]
              linarith [norm_sub_le (-(α / t) • v t) (gradient f (x t)), hMₑ t
                ⟨hi.1, hi.2.le⟩, le_abs_self Mₑ]
        obtain ⟨c, hc, hc₀, N, hN⟩ := haccB
        have hLipV : LipschitzOnWith N v (Ioo c b) :=
          (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
            (fun t hr => (hv t ⟨hc₀.le.trans hr.1.le, hr.2⟩).mono
              (fun _ hs => ⟨hc₀.le.trans hs.1.le, hs.2⟩)) hN
        obtain ⟨vb, hvb⟩ := cor_tendsto_left_of_lipschitz hc hLipV
        have hPb : Tendsto P (𝓝[<] b) (𝓝 (P b)) := (hP b).continuousAt.continuousWithinAt
        refine ⟨(b, xb, vb + P b), rfl, ?_⟩
        apply (continuousWithinAt_id (s := Iio b) (x := b)).prodMk_nhds
          (hxb.prodMk_nhds (hvb.add hPb)) |>.congr'
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)]
          with t ht₁ ht₂
        exact Prod.ext (ht t ⟨ht₂.le, ht₁⟩).symm (Prod.ext rfl (sub_add_cancel _ _))
      obtain ⟨z, hz₀, hz, ht⟩ := cor_continue_ode F Prod.fst t₀ (t₀, x₀, dx₀)
        ht₀ rfl hF (fun z a b _ h₀ hd => cor_ode_time (fun _ => rfl) h₀ hd) hlim
      let w (t : ℝ) := (z t).2.1
      let v (t : ℝ) := (z t).2.2 - P t
      let acc (t : ℝ) := -(α / t) • v t - gradient f (w t) - e t
      let A : (ℝ × H × H) →L[ℝ] (H × H) := ContinuousLinearMap.snd ℝ ℝ (H × H)
      let B : (H × H) →L[ℝ] H := ContinuousLinearMap.fst ℝ H H
      let C : (H × H) →L[ℝ] H := ContinuousLinearMap.snd ℝ H H
      have hw (t : ℝ) (hr : t ∈ R) : HasDerivWithinAt w (v t) R t := by
        have h := (B.comp A).hasFDerivAt.comp_hasDerivWithinAt t (hz t hr)
        change HasDerivWithinAt w ((z t).2.2 - P (z t).1) R t at h
        rwa [ht t hr] at h
      have hv (t : ℝ) (hr : t ∈ R) : HasDerivWithinAt v (acc t) R t := by
        have h := ((C.comp A).hasFDerivAt.comp_hasDerivWithinAt t (hz t hr)).sub
          (hP t).hasDerivWithinAt
        change HasDerivWithinAt v
          (-(α / (z t).1) • ((z t).2.2 - P (z t).1) - gradient f (w t) - err t) R t at h
        rwa [ht t hr, show err t = e t from congrArg e (max_eq_right hr)] at h
      have hR := uniqueDiffOn_Ici t₀
      have hwC : ContDiffOn ℝ 1 w R := by
        apply (contDiffOn_one_iff_derivWithin hR).2
        refine ⟨fun t hr => (hw t hr).differentiableWithinAt, ?_⟩
        have hvCont : ContinuousOn v R := fun t hr => (hv t hr).continuousWithinAt
        exact hvCont.congr fun t hr => (hw t hr).derivWithin (hR t hr)
      have hvC : ContDiffOn ℝ 1 v R := by
        apply (contDiffOn_one_iff_derivWithin hR).2
        refine ⟨fun t hr => (hv t hr).differentiableWithinAt, ?_⟩
        have hc : ContinuousOn (fun t : ℝ => -(α / t)) R :=
          (continuousOn_const.div continuousOn_id fun t hr => (ht₀.trans_le hr).ne').neg
        have ha : ContinuousOn acc R :=
          ((hc.smul (fun t hr => (hv t hr).continuousWithinAt)).sub
            (hgC.continuous.comp_continuousOn hwC.continuousOn)).sub he_C1.continuousOn
        exact ha.congr (fun t hr => (hv t hr).derivWithin (hR t hr))
      have hwC₂ : ContDiffOn ℝ 2 w R := by
        apply (contDiffOn_succ_iff_derivWithin (n := 1) hR).2
        exact ⟨fun t hr => (hw t hr).differentiableWithinAt, by simp,
          hvC.congr fun t hr => (hw t hr).derivWithin (hR t hr)⟩
      let force (t : ℝ) := gradient f (w t) + e t
      have hforce : ContDiffOn ℝ 1 force R := (hgC.comp_contDiffOn hwC).add he_C1
      refine ⟨w, hwC₂, v, acc, derivWithin force R, derivWithin e R,
        ⟨ht₀, fun t hr => ?_⟩, ?_, ?_⟩
      · refine ⟨hw t hr, hv t hr, hf_C2.differentiable (by norm_num) _,
          (hforce.differentiableOn (by norm_num) t hr).hasDerivWithinAt,
          (he_C1.differentiableOn (by norm_num) t hr).hasDerivWithinAt, ?_⟩
        simp only [acc, zero_smul, add_zero, neg_smul]
        abel
      · exact congrArg (fun p : ℝ × H × H => p.2.1) hz₀
      · simp [v, P, hz₀]
    obtain ⟨w, hwC, dw, ddw, df, de, htraj, hw₀, hdw₀⟩ := hexist
    refine ⟨w, ⟨hwC, dw, ddw, df, de, htraj, hw₀, hdw₀⟩, ?_⟩
    intro y hy t ht
    obtain ⟨_, dy, ddy, dfy, dey, hytraj, hy₀, hdy₀⟩ := hy
    have hsub : Icc t₀ t ⊆ R := fun _ hs => hs.1
    have heq := cor_ode_unique ((hconvert hytraj).mono hsub) ((hconvert htraj).mono hsub)
      (fun s hs => hF _ (ht₀.trans_le hs.1)) (by simp only [hw₀, hdw₀, hy₀, hdy₀])
    exact congrArg (fun p : ℝ × H × H => p.2.1) (heq ⟨ht, le_rfl⟩)
  let S := Ici t₀
  let g := gradient f
  let de := derivWithin e S
  let initY := -β • (dx₀ + β • g x₀) + (1 - β * α / t₀) • x₀ - β^2 • e t₀
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_Ici t₀
  obtain ⟨heD, heC⟩ := (contDiffOn_one_iff_derivWithin hS).mp he_C1
  have he (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt e (de t) S t :=
    (heD t ht).hasDerivWithinAt
  have hgC : ContDiff ℝ 1 g := by
    let A := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact A.contDiff.comp (hf_C2.fderiv_right (m := 1) (by norm_num))
  obtain ⟨z, hz₀, hzStrong, hUnique, v, dy, ξ, hyC, hdy, hv, hxAC, _, _, _, hξ, hfirst, _, _⟩ :=
    theorem_2_2 t₀ α β f e x₀ initY ht₀ hα hβpos hf_convex
      hf_C2.continuous.lowerSemicontinuous he_C1.continuousOn
  let x (t : ℝ) := (z t).fst
  let y (t : ℝ) := (z t).snd
  let c (t : ℝ) := 1 / β - α / t
  let dx (t : ℝ) := c t • x t - (1 / β) • y t - β • (g (x t) + e t)
  have hx₀ : x t₀ = x₀ := congrArg WithLp.fst hz₀
  have hy₀ : y t₀ = initY := congrArg WithLp.snd hz₀
  have hxC : ContinuousOn x S := by
    intro t ht
    let T := t + 1
    have hT : t₀ < T := ht.trans_lt (lt_add_one t)
    have hloc : ContinuousWithinAt x (Icc t₀ T) t :=
      (WithLp.fstL 2 ℝ H H).continuous.comp_continuousOn (hzStrong T hT).1
        t ⟨ht, (lt_add_one t).le⟩
    apply hloc.mono_of_mem_nhdsWithin
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t)),
      self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs.le⟩
  have hc : ContDiffOn ℝ 1 c S := by
    exact contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
      fun t ht => (ht₀.trans_le ht).ne')
  have hdxC : ContinuousOn dx S :=
    ((hc.continuousOn.smul hxC).sub (continuousOn_const.smul hyC.continuousOn)).sub
      (continuousOn_const.smul ((hgC.continuous.comp_continuousOn hxC).add he_C1.continuousOn))
  have hD : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt x (dx t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hv, hfirst] with t ht hvt heq
    have hξg := cor_subgradient_eq (hf_C2.differentiable (by norm_num) (x t)) (hξ t ht)
    have heq' : v t + β • (ξ t + e t) - c t • x t + (1 / β) • y t = 0 := heq
    rw [hξg] at heq'
    have heq'' : v t = dx t := by
      apply (sub_eq_zero.mp (show v t - dx t = 0 from ?_))
      convert heq' using 1
      dsimp [dx, g]
      abel
    exact heq'' ▸ hvt
  have hdx := cor_upgrade_velocity hdxC (fun b hb => (hxAC b hb).1) hD
  have hxC1 : ContDiffOn ℝ 1 x S := by
    apply (contDiffOn_one_iff_derivWithin hS).mpr
    refine ⟨fun t ht => (hdx t ht).differentiableWithinAt, hdxC.congr ?_⟩
    exact fun t ht => (hdx t ht).derivWithin (hS t ht)
  have hdxC1 : ContDiffOn ℝ 1 dx S :=
    ((hc.smul hxC1).sub (contDiffOn_const.smul hyC)).sub
      (contDiffOn_const.smul ((hgC.comp_contDiffOn hxC1).add he_C1))
  have hxC2 : ContDiffOn ℝ 2 x S := by
    apply (contDiffOn_succ_iff_derivWithin (n := 1) hS).mpr
    refine ⟨fun t ht => (hdx t ht).differentiableWithinAt, by simp, hdxC1.congr ?_⟩
    exact fun t ht => (hdx t ht).derivWithin (hS t ht)
  have hsecond : ∀ t ∈ S, ∃ vel : H, HasDerivWithinAt y vel S t ∧
      vel - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0 :=
    fun t ht => ⟨dy t, hdy t ht⟩
  obtain ⟨hODE, _, hdx₀, _⟩ :=
    (theorem_2_1 t₀ α β f e de x dx y x₀ dx₀ hα hβpos ht₀ hf_C2 heC he hdx).mpr
      ⟨fun t _ => by dsimp [dx, c, g]; abel, hsecond, hx₀, hy₀⟩
  refine ⟨x, ⟨hxC2, dx, derivWithin dx S, 
    derivWithin (fun t => gradient f (x t) + e t) S, de, ?_, hx₀, hdx₀⟩, ?_⟩
  · refine ⟨ht₀, fun t ht => ?_⟩
    obtain ⟨a, ha, hEq⟩ := hODE t ht
    have hddx := ((hdxC1.differentiableOn (by norm_num)) t ht).hasDerivWithinAt
    have ha' : derivWithin dx S t = a := ha.derivWithin (hS t ht)
    have hgrad := ((hgC.comp_contDiffOn hxC1).differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hforce := hgrad.add (he t ht)
    have hforce' : derivWithin (fun s => gradient f (x s) + e s) S t =
        derivWithin (fun s => gradient f (x s)) S t + de t :=
      hforce.derivWithin (hS t ht)
    refine ⟨hdx t ht, hddx, hf_C2.differentiable (by norm_num) _, ?_, he t ht, ?_⟩
    · exact hforce.congr_deriv hforce'.symm
    · rw [ha', hforce']
      exact hEq
  · intro w hw
    obtain ⟨hwC, dw, ddw, dforce, de', htraj, hw₀, hdw₀⟩ := hw
    let η (t : ℝ) := -β • (dw t + β • g (w t)) +
      (1 - β * α / t) • w t - β ^ 2 • e t
    have hdw (t : ℝ) (ht : t ∈ S) : HasDerivWithinAt w (dw t) S t := (htraj.2 t ht).1
    have hwC1 : ContDiffOn ℝ 1 w S := hwC.of_le (by norm_num)
    have hdwC : ContDiffOn ℝ 1 dw S := by
      have := ((contDiffOn_succ_iff_derivWithin (n := 1) hS).mp hwC).2.2
      exact this.congr fun t ht => ((hdw t ht).derivWithin (hS t ht)).symm
    have hηC : ContDiffOn ℝ 1 η S := by
      have hcoef : ContDiffOn ℝ 1 (fun t : ℝ => 1 - β * α / t) S :=
        contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
          fun t ht => (ht₀.trans_le ht).ne')
      exact ((contDiffOn_const.smul (hdwC.add (contDiffOn_const.smul
        (hgC.comp_contDiffOn hwC1)))).add (hcoef.smul hwC1)).sub
        (contDiffOn_const.smul he_C1)
    have hsystem :=
      (theorem_2_1 t₀ α β f e de w dw η x₀ dx₀ hα hβpos ht₀ hf_C2 heC he hdw).mp (by
        refine ⟨fun t ht => ?_, hw₀, hdw₀, fun _ _ => rfl⟩
        obtain ⟨_, hddw, _, hdf, _, hode⟩ := htraj.2 t ht
        have hgr := ((hgC.comp_contDiffOn hwC1).differentiableOn (by norm_num)
          t ht).hasDerivWithinAt
        have hforce_eq : dforce t = derivWithin (fun s => gradient f (w s)) S t + de t :=
          (hdf.derivWithin (hS t ht)).symm.trans
            ((hgr.add (he t ht)).derivWithin (hS t ht))
        exact ⟨ddw t, hddw, by simpa only [hforce_eq] using hode⟩)
    let Z (t : ℝ) : WithLp 2 (H × H) := WithLp.toLp 2 (w t, η t)
    let A := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
    have hZC : ContDiffOn ℝ 1 Z S :=
      A.contDiff.comp_contDiffOn (hwC1.prodMk hηC)
    have hZ₀ : Z t₀ = WithLp.toLp 2 (x₀, initY) := by
      simp only [Z, hw₀, hsystem.2.2.2, initY, g]
    have hAgree := hUnique Z hZ₀ (by
      intro T hT
      refine ⟨hZC.continuousOn.mono (fun _ ht => ht.1), ?_, ?_⟩
      · intro a b ha hab hb
        apply ContDiffOn.absolutelyContinuousOnInterval
        rw [uIcc_of_le hab]
        exact hZC.mono (fun _ ht => ha.le.trans ht.1)
      · let v (t : ℝ) : WithLp 2 (H × H) :=
          WithLp.toLp 2 (dw t, (c t + α * β / t ^ 2) • w t - (1 / β) • η t)
        refine ⟨v, ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        obtain ⟨dη, hηd, hηeq⟩ := hsystem.2.1 t ht.1.le
        have hηeq' : dη = (c t + α * β / t ^ 2) • w t - (1 / β) • η t := by
          apply sub_eq_zero.mp
          convert hηeq using 1
          dsimp [c]
          abel
        have hA : HasDerivWithinAt Z (v t) S t := by
          rw [hηeq'] at hηd
          exact A.hasFDerivAt.comp_hasDerivWithinAt t ((hdw t ht.1.le).prodMk hηd)
        refine ⟨hA.hasDerivAt (Ici_mem_nhds ht.1), ?_⟩
        have hfirst := hsystem.1 t ht.1.le
        have h₁ : -dw t - (β • e t - c t • w t + (1 / β) • η t) =
            β • g (w t) := by
          have hx : dw t = -(β • (g (w t) + e t) - c t • w t + (1 / β) • η t) := by
            apply eq_neg_of_add_eq_zero_left
            convert hfirst using 1
            dsimp [c, g]
            abel
          rw [hx, smul_add]
          abel
        intro p
        change (↑(β * f (w t)) : WithTop ℝ) +
          ↑(inner ℝ (-dw t - (β • e t - c t • w t + (1 / β) • η t)) (p.fst - w t) +
            inner ℝ (-((c t + α * β / t ^ 2) • w t - (1 / β) • η t) -
              (-((c t + α * β / t ^ 2) • w t) + (1 / β) • η t)) (p.snd - η t)) ≤
            ↑(β * f p.fst)
        rw [h₁, show -((c t + α * β / t ^ 2) • w t - (1 / β) • η t) -
          (-((c t + α * β / t ^ 2) • w t) + (1 / β) • η t) = 0 by abel]
        simp only [inner_zero_left, add_zero, real_inner_smul_left, ← WithTop.coe_add,
          WithTop.coe_le_coe, ← mul_add]
        exact mul_le_mul_of_nonneg_left
          (cor_gradient_support (hf_C2.differentiable (by norm_num)) hf_convex (w t) p.fst)
          hβpos.le)
    intro t ht
    exact congrArg WithLp.fst (hAgree ht)
end AttouchFadiliKungurtsevHessianDamping2023
