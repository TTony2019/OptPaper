import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_2
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.cor_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_4

namespace AttouchChbaniRiahi2019

open Filter Asymptotics

private theorem gamma_pos_on_tail_thm2 (t0 : ℝ) (γ : ℝ → ℝ) (hH0 : H0 t0 γ)
    {t : ℝ} (ht : t0 ≤ t) : 0 < Gamma t0 γ t := by
  have hp : 0 < p t0 γ t := Real.exp_pos _
  have htail : 0 < ∫ s in Set.Ici t, (p t0 γ s)⁻¹ := by
    apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s =>
        (inv_pos.mpr (show 0 < p t0 γ s from Real.exp_pos _)).le)
      (hH0.mono_set (by intro s hs; exact ht.trans hs))).2
    have hsupp : Function.support (fun s : ℝ => (p t0 γ s)⁻¹) = Set.univ := by
      ext s
      simp [Function.mem_support, ne_eq, p]
    rw [hsupp]
    simp
  exact mul_pos hp htail

private theorem convex_support_prop1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (gradΦ : H → H) (hconvex : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y) (u w : H) :
    Φ u - Φ w ≤ inner ℝ (gradΦ u) (u - w) := by
  let L : ℝ → H := AffineMap.lineMap u w
  have hL : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconvex.comp_affineMap (AffineMap.lineMap u w)
  have hline : HasDerivAt L (w - u) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id 0).smul_const (w - u)) using 1
    · ext s
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hderiv : HasDerivAt (fun s : ℝ => Φ (L s))
      (inner ℝ (gradΦ u) (w - u)) 0 := by
    have hΦL : HasFDerivAt Φ (innerSL ℝ (gradΦ u)) (L 0) := by
      simpa [L, AffineMap.lineMap_apply_module'] using (hgrad u).hasFDerivAt
    simpa [L, AffineMap.lineMap_apply_module'] using hΦL.comp_hasDerivAt 0 hline
  have hslope := hL.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradΦ u) (w - u) = -inner ℝ (gradΦ u) (u - w) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

private theorem tendsto_of_nonneg_of_hasDerivAt_le_continuous_integrable_tail_thm2
    (a : ℝ) (f df q : ℝ → ℝ)
    (hf_deriv : ∀ t, a ≤ t → HasDerivAt f (df t) t)
    (hq_cont : ContinuousOn q (Set.Ici a))
    (hderiv_le : ∀ t, a ≤ t → df t ≤ q t)
    (hq_nonneg : ∀ t, a ≤ t → 0 ≤ q t)
    (hf_nonneg : ∀ t, a ≤ t → 0 ≤ f t)
    (hq_int : MeasureTheory.IntegrableOn q (Set.Ici a)) :
    ∃ L : ℝ, Tendsto f atTop (nhds L) := by
  let Q : ℝ → ℝ := fun t => ∫ u in a..t, q u
  let F : ℝ → ℝ := fun t => f t - Q t
  have hQ_deriv : ∀ ⦃t : ℝ⦄, a < t → HasDerivAt Q (q t) t := by
    intro t ht
    have hq_int_at : IntervalIntegrable q MeasureTheory.volume a t :=
      (hq_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le ht.le] at hu
        exact hu.1)).intervalIntegrable
    simpa [Q] using
      (intervalIntegral.integral_hasDerivAt_right hq_int_at
        ⟨Set.Ici a, Ici_mem_nhds ht, hq_cont.aestronglyMeasurable measurableSet_Ici⟩
        (hq_cont.continuousAt (Ici_mem_nhds ht)))
  have hQ_cont : ContinuousOn Q (Set.Ici a) := by
    intro t ht
    change a ≤ t at ht
    rcases ht.eq_or_lt with rfl | ht
    · have hlocal : ContinuousOn Q (Set.Icc a (a + 1)) := by
        have hq_local : MeasureTheory.IntegrableOn q (Set.Icc a (a + 1)) :=
          (hq_cont.mono (by intro u hu; exact hu.1)).integrableOn_Icc
        have hq_uIcc : MeasureTheory.IntegrableOn q (Set.uIcc a (a + 1)) := by
          simpa [Set.uIcc_of_le (by linarith : a ≤ a + 1)] using hq_local
        simpa [Q, Set.uIcc_of_le (by linarith : a ≤ a + 1)] using
          (intervalIntegral.continuousOn_primitive_interval hq_uIcc)
      apply (hlocal a ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Set.Iio (a + 1), Iio_mem_nhds (by linarith), ?_⟩
      intro u hu
      exact ⟨hu.2, hu.1.le⟩
    · exact (hQ_deriv ht).continuousAt.continuousWithinAt
  have hFanti : AntitoneOn F (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · intro t ht
      exact ((hf_deriv t ht).continuousAt.continuousWithinAt).sub (hQ_cont t ht)
    · intro t ht
      have ht' : a < t := by simpa only [interior_Ici] using ht
      exact ((hf_deriv t ht'.le).sub (hQ_deriv ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : a < t := by simpa only [interior_Ici] using ht
      change deriv (f - Q) t ≤ 0
      rw [((hf_deriv t ht'.le).sub (hQ_deriv ht')).deriv]
      linarith [hderiv_le t ht'.le]
  have hFanti_tail : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → F t ≤ F s := by
    intro s t hs hst
    exact hFanti (by simpa using hs) (by simpa using hs.trans hst) hst
  let I : ℝ := ∫ u in Set.Ioi a, q u
  have hQ_le_I : ∀ t, a ≤ t → Q t ≤ I := by
    intro t ht
    dsimp [Q, I]
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set (hq_int.mono_set Set.Ioi_subset_Ici_self)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact hq_nonneg u (le_of_lt hu)
    · exact Filter.Eventually.of_forall fun u (hu : u ∈ Set.Ioc a t) => hu.1
  have hF_lower : ∀ t, a ≤ t → -I ≤ F t := by
    intro t ht
    have hft := hf_nonneg t ht
    have hQt := hQ_le_I t ht
    dsimp [F]
    linarith
  let G : ℝ → ℝ := fun t => F (max t a)
  have hGanti : Antitone G := by
    intro s t hst
    exact hFanti_tail (le_max_right _ _) (max_le_max_right _ hst)
  have hGbelow : BddBelow (Set.range G) := by
    refine ⟨-I, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hF_lower _ (le_max_right _ _)
  have hGlim : Tendsto G atTop (nhds (⨅ t, G t)) :=
    tendsto_atTop_ciInf hGanti hGbelow
  have hGeq : G =ᶠ[atTop] F := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simp [G, max_eq_left ht]
  have hFlim : Tendsto F atTop (nhds (⨅ t, G t)) := hGlim.congr' hGeq
  have hq_int_Ioi : MeasureTheory.IntegrableOn q (Set.Ioi a) :=
    hq_int.mono_set Set.Ioi_subset_Ici_self
  have hQlim : Tendsto Q atTop (nhds I) := by
    simpa [Q, I] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hq_int_Ioi tendsto_id)
  refine ⟨(⨅ t, G t) + I, ?_⟩
  simpa [F] using hFlim.add hQlim

/-/ Join a compact continuous prefix to an integrable tail.  Keeping the
endpoint in both sets is harmless for `IntegrableOn.union`. -/
private theorem integrableOn_Ici_of_integrableOn_tail_of_continuous_prefix_thm2
    {a S : ℝ} (hAS : a ≤ S) (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc a S))
    (htail : MeasureTheory.IntegrableOn f (Set.Ici S)) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  have hprefix : MeasureTheory.IntegrableOn f (Set.Icc a S) :=
    hcont.integrableOn_Icc
  have hset : Set.Icc a S ∪ Set.Ici S = Set.Ici a := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (ht | ht) <;> linarith
    · intro ht
      by_cases h : t ≤ S
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_ge h)
  rw [← hset]
  exact hprefix.union htail

private theorem integrableOn_Ici_of_tail_lower_bound_thm2
    {a S c : ℝ} (f q : ℝ → ℝ) (haS : a ≤ S) (hc : 0 < c)
    (hf_prefix : ContinuousOn f (Set.Icc a S))
    (hf_cont_tail : ContinuousOn f (Set.Ici S))
    (hf_nonneg : ∀ t, a ≤ t → 0 ≤ f t)
    (hq_nonneg : ∀ t, S ≤ t → 0 ≤ q t)
    (hq_int : MeasureTheory.IntegrableOn q (Set.Ici S))
    (hle : ∀ t, S ≤ t → c * f t ≤ q t) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  apply integrableOn_Ici_of_integrableOn_tail_of_continuous_prefix_thm2 haS f hf_prefix
  change MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ici S))
  apply (hq_int.const_mul c⁻¹).mono'
  · exact hf_cont_tail.aestronglyMeasurable measurableSet_Ici
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have hf : 0 ≤ f t := hf_nonneg t (haS.trans ht)
    have hq : 0 ≤ q t := hq_nonneg t ht
    have hscaled : f t ≤ c⁻¹ * q t := by
      calc
        f t = c⁻¹ * (c * f t) := by field_simp [ne_of_gt hc]
        _ ≤ c⁻¹ * q t := mul_le_mul_of_nonneg_left (hle t ht) (inv_nonneg.mpr hc.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hf]
    exact hscaled

/-- Corollary 3, the pointwise little-oh rate for a constant time scale. -/
theorem corollary_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z) (hγcont : ContinuousOn γ (Set.Ici t0))
    (_hγnonneg : ∀ t ≥ t0, 0 ≤ γ t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-γ t • v t - (fun _ : ℝ => (1 : ℝ)) t • gradΦ (x t))
        (Set.Ici t0) t)
    (hH1 : ∀ t ≥ t0, γ t * Gamma t0 γ t ≤ 3 / 2)
    (hdiv : ¬ MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0))
    (hH1Plus : Filter.limsup (fun t : ℝ => γ t * Gamma t0 γ t) atTop < 3 / 2) :
    (fun t => Φ (x t) - m) =o[atTop] (fun t => (Gamma t0 γ t ^ 2)⁻¹) ∧
    (fun t => ‖v t‖) =o[atTop] (fun t => (Gamma t0 γ t)⁻¹) := by
  rcases hmin with ⟨z, hz, hm⟩
  let G := Gamma t0 γ
  let β : ℝ → ℝ := fun _ => 1
  let A : ℝ → ℝ := fun t => Φ (x t) - m
  let M := W β Φ m x v
  let q : ℝ → ℝ := fun t => G t * M t
  let K : ℝ → ℝ := fun t => G t ^ 2 * M t
  let E : ℝ → ℝ := fun t => K t + h x z t + G t * inner ℝ (v t) (x t - z)
  have hA : ∀ t, 0 ≤ A t := fun t => objective_gap_nonneg Φ m z (x t) hz hm
  have hG (t : ℝ) (ht : t0 ≤ t) : 0 < G t := gamma_pos_on_tail_thm2 t0 γ hH0 ht
  have hGc : ContinuousOn G (Set.Ici t0) := fun t ht =>
    (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht).continuousWithinAt
  have hMc : ContinuousOn M (Set.Ici t0) := by
    have hvcont : ContinuousOn v (Set.Ici t0) := fun t ht => (hvdiff t ht).continuousWithinAt
    intro t ht
    have hx := hC1.continuous.continuousAt.comp_continuousWithinAt
      (hxdiff t ht).continuousWithinAt
    change ContinuousWithinAt (fun s => (1 / 2) * ‖v s‖ ^ 2 + 1 * (Φ (x s) - m))
      (Set.Ici t0) t
    simpa only [one_mul, Pi.add_apply, Function.comp_apply] using
      ((hvcont t ht).norm.pow 2).const_mul (1 / 2 : ℝ) |>.add
        (hx.sub (continuousWithinAt_const (b := m)))
  have hM (t : ℝ) : 0 ≤ M t := by
    simpa [M, β, W, A] using add_nonneg
      (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (sq_nonneg ‖v t‖)) (hA t)
  have hqc : ContinuousOn q (Set.Ici t0) := hGc.mul hMc
  have hq (t : ℝ) (ht : t0 ≤ t) : 0 ≤ q t := mul_nonneg (hG t ht).le (hM t)
  have hMd (t : ℝ) (ht : t0 < t) : HasDerivAt M (-γ t * ‖v t‖ ^ 2) t := by
    have hb := hasDerivAt_const t (1 : ℝ)
    simpa [M, β] using W_hasDerivAt γ β Φ gradΦ m x v
      (by simpa [β] using hb) ((hxdiff t ht.le).hasDerivAt (Ici_mem_nhds ht))
      ((hvdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)) (hgrad (x t))
  let dK : ℝ → ℝ := fun t =>
    2 * G t * (γ t * G t - 1) * A t - G t * ‖v t‖ ^ 2
  have hKd (t : ℝ) (ht : t0 < t) : HasDerivAt K (dK t) t := by
    have hGt := (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht.le).hasDerivAt
      (Ici_mem_nhds ht)
    convert (hGt.pow 2).mul (hMd t ht) using 1
    simp only [dK, M, W, β, A, one_mul, G, Pi.pow_apply]
    ring
  have hKle (t : ℝ) (ht : t0 ≤ t) : dK t + G t * ‖v t‖ ^ 2 ≤ G t * A t := by
    have hcoef : 2 * (γ t * G t - 1) ≤ 1 := by linarith [hH1 t ht]
    have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (hG t ht).le (hA t))
    dsimp [dK]
    nlinarith only [hmul]
  let L : ℝ := Filter.limsup (fun t : ℝ => γ t * G t) atTop
  let c : ℝ := (3 / 2 - L) / 2
  have hc : 0 < c := by dsimp [c, L]; linarith
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t : ℝ => γ t * G t) :=
    isBoundedUnder_of_eventually_le (eventually_atTop.mpr ⟨t0, hH1⟩)
  have hL : L < 3 / 2 - c := by dsimp [c]; linarith [show L < 3 / 2 from hH1Plus]
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hL hbdd)
  let T := max (t0 + 1) S
  have ht0T : t0 < T := by dsimp [T]; linarith [le_max_left (t0 + 1) S]
  let F : ℝ → ℝ := fun t => E t + c * K t
  have hF (t : ℝ) (ht : T ≤ t) : 0 ≤ F t := by
    have ht0 := ht0T.trans_le ht
    have hd := (h_hasDerivAt x v z ((hxdiff t ht0.le).hasDerivAt (Ici_mem_nhds ht0))).deriv
    have he := (energy_completed_square t0 γ β Φ m x v z t hH0 hz hm
      (by norm_num [β]) ht0.le hd).2
    have he' : 0 ≤ E t := by simpa [energy, E, K, M, G, hd] using he
    exact add_nonneg he' (mul_nonneg hc.le (mul_nonneg (sq_nonneg _) (hM t)))
  let dF : ℝ → ℝ := fun t => dK t + G t * ‖v t‖ ^ 2 -
    G t * inner ℝ (gradΦ (x t)) (x t - z) + c * dK t
  have hFd (t : ℝ) (ht : T ≤ t) : HasDerivAt F (dF t) t := by
    have ht0 := ht0T.trans_le ht
    have hx := (hxdiff t ht0.le).hasDerivAt (Ici_mem_nhds ht0)
    have hv := (hvdiff t ht0.le).hasDerivAt (Ici_mem_nhds ht0)
    have hGt := (Gamma_hasDerivWithinAt t0 γ hγcont hH0 t ht0.le).hasDerivAt
      (Ici_mem_nhds ht0)
    convert (((hKd t ht0).add (h_hasDerivAt x v z hx)).add
      (hGt.mul (anchor_inner_hasDerivAt γ β gradΦ x v z hx hv))).add
        ((hKd t ht0).const_mul c) using 1
    simp only [dF, β, one_smul, inner_sub_left, real_inner_smul_left, G]
    ring
  have hFle (t : ℝ) (ht : T ≤ t) : dF t ≤ -(c * q t) := by
    have ht0 := (ht0T.trans_le ht).le
    have hsupport : A t ≤ inner ℝ (gradΦ (x t)) (x t - z) := by
      simpa [A, hm] using convex_support_prop1 Φ gradΦ hconvex hgrad (x t) z
    have hmul := mul_le_mul_of_nonneg_left hsupport (hG t ht0).le
    have hcoef : 2 * (γ t * G t - 1) - 1 ≤ -2 * c := by
      linarith [hS t ((le_max_right (t0 + 1) S).trans ht)]
    have hstrict := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (hG t ht0).le (hA t))
    have hkin := mul_le_mul_of_nonneg_left (hKle t ht0) hc.le
    have hvn := mul_nonneg (mul_nonneg hc.le (hG t ht0).le) (sq_nonneg ‖v t‖)
    change dF t ≤ -(c * (G t * M t))
    simp only [dF, dK, M, W, β, one_mul] at hkin ⊢
    change _ ≤ -(c * (G t * ((1 / 2) * ‖v t‖ ^ 2 + A t)))
    nlinarith only [hmul, hstrict, hkin, hvn]
  have hqtail : MeasureTheory.IntegrableOn q (Set.Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (b := fun R : ℝ => R) (l := atTop) (F T / c) T ?_ tendsto_id ?_
    · intro R
      exact ((hqc.mono (show Set.Icc T R ⊆ Set.Ici t0 from
        fun _ ht => ht0T.le.trans ht.1)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [eventually_ge_atTop T] with R hR
      have hnorm : (∫ t in T..R, ‖q t‖) = ∫ t in T..R, q t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hR] at ht
        exact Real.norm_of_nonneg (hq t (ht0T.le.trans ht.1))
      rw [hnorm, le_div_iff₀ hc]
      have hcmp := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
        (g := fun u => -F u) (g' := fun u => -dF u) (φ := fun u => c * q u) hR
        (fun t ht => (hFd t ht.1).neg.continuousAt.continuousWithinAt)
        (fun t ht => (hFd t ht.1.le).neg.hasDerivWithinAt)
        ((hqc.mono (by intro t ht; exact ht0T.le.trans ht.1)).integrableOn_Icc.const_mul c)
        (fun t ht => by simpa only [neg_neg] using neg_le_neg_iff.mpr (hFle t ht.1.le))
      rw [intervalIntegral.integral_const_mul] at hcmp
      linarith [hF R hR]
  have hqint : MeasureTheory.IntegrableOn q (Set.Ici t0) :=
    integrableOn_Ici_of_integrableOn_tail_of_continuous_prefix_thm2 ht0T.le q
      (hqc.mono Set.Icc_subset_Ici_self) hqtail
  have hK_nonneg (t : ℝ) : 0 ≤ K t := mul_nonneg (sq_nonneg _) (hM t)
  obtain ⟨k, hk⟩ := tendsto_of_nonneg_of_hasDerivAt_le_continuous_integrable_tail_thm2
    T K dK q (fun t ht => hKd t (ht0T.trans_le ht))
    (hqc.mono (Set.Ici_subset_Ici.mpr ht0T.le)) (by
      intro t ht
      have hn := mul_nonneg (hG t (ht0T.le.trans ht)).le (sq_nonneg ‖v t‖)
      have hle := hKle t (ht0T.le.trans ht)
      change dK t ≤ G t * ((1 / 2) * ‖v t‖ ^ 2 + 1 * A t)
      nlinarith only [hn, hle])
    (fun t ht => hq t (ht0T.le.trans ht)) (fun t _ => hK_nonneg t) hqtail
  have hkn : 0 ≤ k := ge_of_tendsto hk (Eventually.of_forall hK_nonneg)
  have hk0 : k = 0 := by
    by_contra hne
    have hkp : 0 < k := lt_of_le_of_ne hkn (Ne.symm hne)
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hk.eventually (lt_mem_nhds
      (show k / 2 < k by linarith)))
    let R := max t0 B
    have hR : t0 ≤ R := le_max_left _ _
    have hIc : ContinuousOn (fun t => (G t)⁻¹) (Set.Ici t0) := fun t ht =>
      (hGc t ht).inv₀ (hG t ht).ne'
    apply hdiv
    refine integrableOn_Ici_of_tail_lower_bound_thm2 (fun t => (G t)⁻¹) q hR
      (by linarith : 0 < k / 2) (hIc.mono Set.Icc_subset_Ici_self)
      (hIc.mono (Set.Ici_subset_Ici.mpr hR)) (fun t ht => inv_nonneg.mpr (hG t ht).le)
      (fun t ht => hq t (hR.trans ht)) (hqint.mono_set (Set.Ici_subset_Ici.mpr hR)) ?_
    intro t ht
    have hp := hG t (hR.trans ht)
    have hlow := (hB t ((le_max_right t0 B).trans ht)).le
    have heq : K t * (G t)⁻¹ = q t := by
      dsimp [K, q]
      field_simp [hp.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_right hlow (inv_nonneg.mpr hp.le)
  subst k
  have happ : ∀ᶠ t in atTop, t0 ≤ t := eventually_ge_atTop t0
  have hgapp : Tendsto (fun t => A t * G t ^ 2) atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun t => mul_nonneg (hA t) (sq_nonneg _))
      (Eventually.of_forall fun t => by
        have h := mul_nonneg (sq_nonneg (G t)) (sq_nonneg ‖v t‖)
        change A t * G t ^ 2 ≤ G t ^ 2 * ((1 / 2) * ‖v t‖ ^ 2 + 1 * A t)
        nlinarith only [h]) hk
  have hv_sq : Tendsto (fun t => (‖v t‖ * G t) ^ 2) atTop (nhds 0) := by
    apply squeeze_zero' (g := fun t => 2 * K t) (Eventually.of_forall fun t => sq_nonneg _)
    · apply Eventually.of_forall
      intro t
      have h := mul_nonneg (sq_nonneg (G t)) (hA t)
      change (‖v t‖ * G t) ^ 2 ≤ 2 * (G t ^ 2 * ((1 / 2) * ‖v t‖ ^ 2 + 1 * A t))
      nlinarith only [h]
    · simpa using hk.const_mul 2
  have hv_prod : Tendsto (fun t => ‖v t‖ * G t) atTop (nhds 0) := by
    have hs : Tendsto (fun t => Real.sqrt ((‖v t‖ * G t) ^ 2)) atTop (nhds 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).comp hv_sq
    apply hs.congr'
    filter_upwards [happ] with t ht
    exact Real.sqrt_sq (mul_nonneg (norm_nonneg _) (hG t ht).le)
  constructor
  · refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [happ] with t ht hzero
      exact ((pow_ne_zero 2 (hG t ht).ne') (inv_eq_zero.mp hzero)).elim
    · simpa only [A, G, div_inv_eq_mul] using hgapp
  · refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [happ] with t ht hzero
      exact ((hG t ht).ne' (inv_eq_zero.mp hzero)).elim
    · simpa only [G, div_inv_eq_mul] using hv_prod

end AttouchChbaniRiahi2019
