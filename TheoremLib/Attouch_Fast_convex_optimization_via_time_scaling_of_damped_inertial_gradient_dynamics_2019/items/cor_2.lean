import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_2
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

private theorem tendsto_antitone_mul_primitive_zero_thm2
    (a : ℝ) (w V q : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Set.Ici a))
    (hw_nonneg : ∀ t, a ≤ t → 0 ≤ w t)
    (hw_not_int : ¬ MeasureTheory.IntegrableOn w (Set.Ici a))
    (hV_nonneg : ∀ t, a ≤ t → 0 ≤ V t)
    (hV_anti : AntitoneOn V (Set.Ici a))
    (hfactor : ∀ t, a ≤ t → w t * V t = q t)
    (hq_int : MeasureTheory.IntegrableOn q (Set.Ici a)) :
    Tendsto (fun t => ∫ s in a..t, w s) atTop atTop ∧
      Tendsto (fun t => V t * (∫ s in a..t, w s)) atTop (nhds 0) := by
  let U : ℝ → ℝ := fun t => ∫ s in a..t, w s
  have hU_nonneg : ∀ t, a ≤ t → 0 ≤ U t := by
    intro t ht
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact hw_nonneg s hs.1
  have hU_mono : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → U s ≤ U t := by
    intro s t hs hst
    have hpref : IntervalIntegrable w MeasureTheory.volume a s := by
      apply ContinuousOn.intervalIntegrable_of_Icc hs
      exact hw_cont.mono fun _ hu => hu.1
    have htail : IntervalIntegrable w MeasureTheory.volume s t := by
      apply ContinuousOn.intervalIntegrable_of_Icc hst
      exact hw_cont.mono fun _ hu => hs.trans hu.1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hpref htail
    have hnonneg : 0 ≤ ∫ u in s..t, w u := by
      apply intervalIntegral.integral_nonneg hst
      intro u hu
      exact hw_nonneg u (hs.trans hu.1)
    dsimp [U]
    linarith
  have hU_atTop : Tendsto U atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro C
    by_contra hC
    push Not at hC
    have hbound : ∀ t ≥ a, U t < C := by
      intro t ht
      obtain ⟨u, htu, huC⟩ := hC t
      exact lt_of_le_of_lt (hU_mono ht htu) huC
    have hlocal : ∀ T : ℝ, MeasureTheory.IntegrableOn w (Set.Ioc a T) := by
      intro T
      by_cases hT : a ≤ T
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
        apply ContinuousOn.intervalIntegrable
        exact hw_cont.mono (by
          intro u hu
          simpa [min_eq_left hT] using hu.1)
      · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
        exact MeasureTheory.integrableOn_empty
    have hIoi : MeasureTheory.IntegrableOn w (Set.Ioi a) := by
      refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal
        Filter.tendsto_id ?_
      filter_upwards [Filter.eventually_ge_atTop a] with T hT
      calc
        (∫ t in a..T, ‖w t‖) = ∫ t in a..T, w t := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with t ht
          rw [Set.uIoc_of_le hT] at ht
          exact Real.norm_of_nonneg (hw_nonneg t ht.1.le)
        _ ≤ C := (hbound T hT).le
    exact hw_not_int ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi)
  constructor
  · exact hU_atTop
  · let Q : ℝ → ℝ := fun t => ∫ s in a..t, q s
    let I : ℝ := ∫ s in Set.Ioi a, q s
    have hQlim : Tendsto Q atTop (nhds I) := by
      simpa [Q, I] using
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
          (hq_int.mono_set Set.Ioi_subset_Ici_self) tendsto_id)
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨S0, hS0⟩ := (Metric.tendsto_atTop.1 hQlim) (ε / 8) (by linarith)
    let S : ℝ := max a S0
    have hAS : a ≤ S := le_max_left _ _
    have hS : ∀ t, S ≤ t → dist (Q t) I < ε / 8 := fun t ht =>
      hS0 t ((le_max_right _ _).trans ht)
    rcases Filter.eventually_atTop.mp ((Filter.tendsto_atTop.1 hU_atTop) (2 * U S)) with
      ⟨T, hT⟩
    refine ⟨max S T, ?_⟩
    intro t ht
    have hSt : S ≤ t := (le_max_left S T).trans ht
    have hat : a ≤ t := hAS.trans ((le_max_left S T).trans ht)
    have hUSle : U S ≤ U t / 2 := by
      have hUt : 2 * U S ≤ U t := hT t ((le_max_right S T).trans ht)
      linarith
    have hVS : 0 ≤ V t := hV_nonneg t hat
    have hUint : U t - U S = ∫ s in S..t, w s := by
      have hpref : IntervalIntegrable w MeasureTheory.volume a S := by
        apply ContinuousOn.intervalIntegrable_of_Icc hAS
        exact hw_cont.mono fun _ hu => hu.1
      have htail : IntervalIntegrable w MeasureTheory.volume S t := by
        apply ContinuousOn.intervalIntegrable_of_Icc hSt
        exact hw_cont.mono fun _ hu => hAS.trans hu.1
      have hadd := intervalIntegral.integral_add_adjacent_intervals hpref htail
      dsimp [U]
      linarith
    have hmain : V t * (U t - U S) ≤ ∫ s in S..t, q s := by
      have hwint : IntervalIntegrable (fun s => w s * V t) MeasureTheory.volume S t := by
        exact (hw_cont.mono fun _ hu => hAS.trans hu.1).mul continuousOn_const |>.intervalIntegrable_of_Icc hSt
      have hqint : IntervalIntegrable q MeasureTheory.volume S t := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hSt]
        exact hq_int.mono_set (by intro s hs; exact hAS.trans hs.1)
      have hpoint : ∀ s ∈ Set.Icc S t, w s * V t ≤ q s := by
        intro s hs
        rw [← hfactor s (hAS.trans hs.1)]
        exact mul_le_mul_of_nonneg_left
          (hV_anti (hAS.trans hs.1) (hat) hs.2) (hw_nonneg s (hAS.trans hs.1))
      have hle := intervalIntegral.integral_mono_on hSt hwint hqint hpoint
      calc
        V t * (U t - U S) = ∫ s in S..t, w s * V t := by
          rw [hUint, intervalIntegral.integral_mul_const]
          ring
        _ ≤ ∫ s in S..t, q s := hle
    have hprod_nonneg : 0 ≤ V t * U t := mul_nonneg hVS (hU_nonneg t hat)
    have hprod_le : V t * U t ≤ 2 * (Q t - Q S) := by
      rw [show U t = (U t - U S) + U S by ring]
      have htail_nonneg : 0 ≤ V t * (U t - U S) := by
        rw [hUint]
        exact mul_nonneg hVS (intervalIntegral.integral_nonneg hSt
          (fun s hs => hw_nonneg s (hAS.trans hs.1)))
      have hQsub : Q t - Q S = ∫ s in S..t, q s := by
        have hpref : IntervalIntegrable q MeasureTheory.volume a S := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAS]
          exact hq_int.mono_set (by intro s hs; exact hs.1)
        have htail : IntervalIntegrable q MeasureTheory.volume S t := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hSt]
          exact hq_int.mono_set (by intro s hs; exact hAS.trans hs.1)
        have hadd := intervalIntegral.integral_add_adjacent_intervals hpref htail
        dsimp [Q]
        linarith
      calc
        V t * (U t - U S + U S) ≤ 2 * (V t * (U t - U S)) := by
          nlinarith
        _ ≤ 2 * (∫ s in S..t, q s) := by nlinarith
        _ = 2 * (Q t - Q S) := by rw [← hQsub]
    have hQt : dist (Q t) I < ε / 8 := hS t ((le_max_left S T).trans ht)
    have hQS : dist (Q S) I < ε / 8 := hS S le_rfl
    change |V t * U t - 0| < ε
    simp only [sub_zero, abs_of_nonneg hprod_nonneg]
    have hdiff : Q t - Q S < ε / 4 := by
      change |Q t - I| < ε / 8 at hQt
      change |Q S - I| < ε / 8 at hQS
      rw [abs_lt] at hQt hQS
      linarith
    linarith [hprod_le]

/-- Corollary 2, the integral little-oh rate for a constant time scale. -/
theorem corollary_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z) (hγcont : ContinuousOn γ (Set.Ici t0))
    (hγnonneg : ∀ t ≥ t0, 0 ≤ γ t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-γ t • v t - (fun _ : ℝ => (1 : ℝ)) t • gradΦ (x t))
        (Set.Ici t0) t)
    (hH1 : ∀ t ≥ t0, γ t * Gamma t0 γ t ≤ 3 / 2)
    (hdiv : ¬ MeasureTheory.IntegrableOn (fun t => Gamma t0 γ t) (Set.Ici t0))
    (hH1Plus : Filter.limsup (fun t : ℝ => γ t * Gamma t0 γ t) atTop < 3 / 2) :
    (fun t => Φ (x t) - m) =o[atTop] (fun t => (∫ s in Set.Icc t0 t, Gamma t0 γ s)⁻¹) ∧
    (fun t => ‖v t‖ ^ 2) =o[atTop] (fun t => (∫ s in Set.Icc t0 t, Gamma t0 γ s)⁻¹) := by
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
  have hanti : AntitoneOn M (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0) hMc
    · intro t ht
      rw [interior_Ici] at ht
      exact (hMd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hMd t ht).deriv, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (hγnonneg t ht.le) (sq_nonneg _))
  obtain ⟨hU, hMU⟩ := tendsto_antitone_mul_primitive_zero_thm2 t0 G M q
    hGc (fun t ht => (hG t ht).le) hdiv (fun t _ => hM t) hanti (fun _ _ => rfl) hqint
  let U : ℝ → ℝ := fun t => ∫ s in t0..t, G s
  have hpos : ∀ᶠ t in atTop, 0 < U t := hU.eventually (eventually_gt_atTop 0)
  have hden : ∀ᶠ t in atTop, (∫ s in Set.Icc t0 t, G s) = U t := by
    filter_upwards [eventually_ge_atTop t0] with t ht
    rw [show U t = ∫ s in t0..t, G s from rfl, intervalIntegral.integral_of_le ht,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hvel (t : ℝ) : ‖v t‖ ^ 2 ≤ 2 * M t := by
    change ‖v t‖ ^ 2 ≤ 2 * ((1 / 2) * ‖v t‖ ^ 2 + 1 * A t)
    linarith [hA t]
  have hgap (t : ℝ) : A t ≤ M t := by
    change A t ≤ (1 / 2) * ‖v t‖ ^ 2 + 1 * A t
    linarith [sq_nonneg ‖v t‖]
  constructor
  · refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [hden, hpos] with t he hp he0
      exact ((ne_of_gt hp) (he ▸ inv_eq_zero.mp he0)).elim
    · have hprod : Tendsto (fun t => A t * U t) atTop (nhds 0) :=
        squeeze_zero' (by
          filter_upwards [hpos] with t ht
          exact mul_nonneg (hA t) ht.le) (by
          filter_upwards [hpos] with t ht
          exact mul_le_mul_of_nonneg_right (hgap t) ht.le) hMU
      apply hprod.congr'
      filter_upwards [hden] with t ht
      change A t * U t = A t / (∫ s in Set.Icc t0 t, G s)⁻¹
      rw [ht, div_inv_eq_mul]
  · refine (isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [hden, hpos] with t he hp he0
      exact ((ne_of_gt hp) (he ▸ inv_eq_zero.mp he0)).elim
    · have hprod : Tendsto (fun t => ‖v t‖ ^ 2 * U t) atTop (nhds 0) :=
        squeeze_zero' (by
          filter_upwards [hpos] with t ht
          exact mul_nonneg (sq_nonneg _) ht.le) (by
          filter_upwards [hpos] with t ht
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hvel t) ht.le)
          (by simpa using hMU.const_mul 2)
      apply hprod.congr'
      filter_upwards [hden] with t ht
      change ‖v t‖ ^ 2 * U t = ‖v t‖ ^ 2 / (∫ s in Set.Icc t0 t, G s)⁻¹
      rw [ht, div_inv_eq_mul]

end AttouchChbaniRiahi2019
