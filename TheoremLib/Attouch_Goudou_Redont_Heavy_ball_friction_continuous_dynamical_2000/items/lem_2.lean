import Mathlib

open Filter
open scoped Convolution

/-- The regularity facts about `deriv h` used by the integrating-factor argument. -/
theorem contDiff_two_deriv_facts {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (deriv h) ∧
      (∀ t : ℝ, HasDerivAt h (deriv h t) t) ∧
      ∀ t : ℝ, HasDerivAt (deriv h) (deriv (deriv h) t) t := by
  have hh' : ContDiff ℝ 1 (deriv h) := by
    simpa using hh.deriv'
  refine ⟨hh', ?_, ?_⟩
  · intro t
    exact hh.differentiable (by norm_num) t |>.hasDerivAt
  · intro t
    exact hh'.differentiable_one t |>.hasDerivAt

/-- The mass of a translated exponentially decaying kernel. -/
private theorem exp_tail_integral (lambda s : ℝ) (hlambda : 0 < lambda) :
    (∫ t in Set.Ioi s, Real.exp (-lambda * (t - s))) = 1 / lambda := by
  let F : ℝ → ℝ := fun t => -Real.exp (-lambda * (t - s)) / lambda
  have hderiv : ∀ t ∈ Set.Ici s, HasDerivAt F (Real.exp (-lambda * (t - s))) t := by
    intro t _
    dsimp [F]
    have hd := ((((hasDerivAt_id t).sub_const s).const_mul (-lambda)).exp.const_mul (-1 / lambda))
    convert hd using 1
    · ext x
      simp
      ring
    · have heq : Real.exp (-lambda * (t - s)) =
          Real.exp (-lambda * (id t - s)) := by
        congr 1
      rw [heq]
      field_simp [hlambda.ne']
  have htend : Tendsto F Filter.atTop (nhds 0) := by
    dsimp [F]
    have he : Tendsto (fun t : ℝ => Real.exp (-lambda * (t - s))) Filter.atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      have hshift : Tendsto (fun t : ℝ => t - s) Filter.atTop Filter.atTop := by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right Filter.atTop (-s) tendsto_id
      convert (tendsto_id.const_mul_atTop_of_neg (by linarith : -lambda < 0)).comp hshift using 1
    simpa using he.neg.div_const lambda
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht => (Real.exp_pos _).le) htend
  rw [show (1 / lambda : ℝ) = -(-1 / lambda) by ring]
  simpa [F] using hint

/-- Integrating-factor comparison on a tail which stays inside the source domain. -/
private theorem exp_comparison_from_one (f g : ℝ → ℝ) (lambda : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (hineq : ∀ t ∈ Set.Ioi 0, deriv f t + lambda * f t ≤ g t) :
    ∀ t ∈ Set.Ici (1 : ℝ),
      f t ≤ Real.exp (-lambda * (t - 1)) * f 1 +
        ∫ s in (1 : ℝ)..t, Real.exp (-lambda * (t - s)) * g s := by
  intro t ht
  let q : ℝ → ℝ := fun u => Real.exp (lambda * u) * f u
  have hq_deriv : ∀ u : ℝ, HasDerivAt q
      (Real.exp (lambda * u) * (deriv f u + lambda * f u)) u := by
    intro u
    have hu := ((hasDerivAt_id u).const_mul lambda).exp.mul
      (hf.differentiable_one u |>.hasDerivAt)
    dsimp [q]
    convert hu using 1
    all_goals simp [id]
    all_goals ring
  have hg_int : IntervalIntegrable (fun u => Real.exp (lambda * u) * g u) MeasureTheory.volume 1 t := by
    have hg' : IntervalIntegrable g MeasureTheory.volume 1 t := by
      apply (hg.mono_set (by
        intro u hu
        rw [Set.uIcc_of_le ht] at hu
        rcases hu with ⟨hu, _⟩
        exact lt_of_lt_of_le (by norm_num) hu)).intervalIntegrable
    simpa [Function.comp_def, mul_comm] using hg'.mul_continuousOn
      ((Real.continuous_exp.comp (continuous_id.const_mul lambda)).continuousOn)
  have hq_int : IntervalIntegrable (fun u =>
      Real.exp (lambda * u) * (deriv f u + lambda * f u)) MeasureTheory.volume 1 t :=
    ((Real.continuous_exp.comp (continuous_id.const_mul lambda)).mul
      ((hf.continuous_deriv (by norm_num)).add
        (continuous_const.mul hf.continuous))).intervalIntegrable _ _
  have hpoint : ∀ u ∈ Set.Icc (1 : ℝ) t,
      Real.exp (lambda * u) * (deriv f u + lambda * f u) ≤
        Real.exp (lambda * u) * g u := by
    intro u hu
    exact mul_le_mul_of_nonneg_left (hineq u
      (lt_of_lt_of_le (by norm_num) hu.1)) (Real.exp_pos _).le
  have hq_le : q t - q 1 ≤ ∫ u in (1 : ℝ)..t, Real.exp (lambda * u) * g u := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hq_deriv u) hq_int]
    apply intervalIntegral.integral_mono_on ht
    · exact hq_int
    · exact hg_int
    · exact hpoint
  have he : 0 < Real.exp (-lambda * t) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hq_le he.le
  rw [show Real.exp (-lambda * t) * (q t - q 1) =
      f t - Real.exp (-lambda * (t - 1)) * f 1 by
        dsimp [q]
        have e0 : Real.exp (-lambda * t) * Real.exp (lambda * t) = 1 := by
          rw [← Real.exp_add]
          convert Real.exp_zero using 1
          all_goals ring
        have e1 : Real.exp (-lambda * t) * Real.exp (lambda * 1) =
            Real.exp (-lambda * (t - 1)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [mul_sub]
        calc
          Real.exp (-lambda * t) * (Real.exp (lambda * t) * f t) -
              Real.exp (-lambda * t) * (Real.exp (lambda * 1) * f 1) =
              (Real.exp (-lambda * t) * Real.exp (lambda * t)) * f t -
                (Real.exp (-lambda * t) * Real.exp (lambda * 1)) * f 1 := by ring
          _ = _ := by rw [e0, e1]; ring,
    show Real.exp (-lambda * t) * (∫ u in (1 : ℝ)..t,
      Real.exp (lambda * u) * g u) =
      ∫ u in (1 : ℝ)..t, Real.exp (-lambda * (t - u)) * g u by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp
        calc
          Real.exp (-lambda * t) * (Real.exp (lambda * u) * g u) =
              (Real.exp (-lambda * t) * Real.exp (lambda * u)) * g u := by ring
          _ = Real.exp (-lambda * (t - u)) * g u := by
            rw [← Real.exp_add]
            congr 2
            ring] at hmul
  linarith

private theorem tail_convolution_integrable (g : ℝ → ℝ) (lambda : ℝ)
    (hlambda : 0 < lambda) (hg : MeasureTheory.IntegrableOn g (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun t =>
      MeasureTheory.convolution ((Set.Ioi 1).indicator g)
        ((Set.Ioi 0).indicator (fun u => Real.exp (-lambda * u)))
        (ContinuousLinearMap.mul ℝ ℝ) (μ := MeasureTheory.volume) t) (Set.Ioi 1) := by
  have hg_tail : MeasureTheory.IntegrableOn g (Set.Ioi 1) :=
    hg.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hG : MeasureTheory.Integrable ((Set.Ioi 1).indicator g) :=
    hg_tail.integrable_indicator measurableSet_Ioi
  have hK : MeasureTheory.Integrable
      ((Set.Ioi 0).indicator (fun u : ℝ => Real.exp (-lambda * u))) :=
    (exp_neg_integrableOn_Ioi 0 hlambda).integrable_indicator measurableSet_Ioi
  exact (hG.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hK).integrableOn

private theorem interval_kernel_le_tail_convolution (g : ℝ → ℝ) (lambda : ℝ)
    (hlambda : 0 < lambda) (hg : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (hg_nonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ g t) :
    ∀ t ∈ Set.Ioi (1 : ℝ),
      (∫ s in (1 : ℝ)..t, Real.exp (-lambda * (t - s)) * g s) ≤
        MeasureTheory.convolution ((Set.Ioi 1).indicator g)
          ((Set.Ioi 0).indicator (fun u => Real.exp (-lambda * u)))
          (ContinuousLinearMap.mul ℝ ℝ) (μ := MeasureTheory.volume) t := by
  intro t ht
  let G : ℝ → ℝ := (Set.Ioi 1).indicator g
  let K : ℝ → ℝ := (Set.Ioi 0).indicator (fun u => Real.exp (-lambda * u))
  have hg_tail : MeasureTheory.IntegrableOn g (Set.Ioi 1) :=
    hg.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hG : MeasureTheory.Integrable G :=
    hg_tail.integrable_indicator measurableSet_Ioi
  have hK_le_one : ∀ u : ℝ, |K u| ≤ 1 := by
    intro u
    by_cases hu : u ∈ Set.Ioi 0
    · simp only [K, Set.indicator_of_mem hu]
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ u := hu.le
        nlinarith)
    · simp only [K, Set.indicator_of_notMem hu]
      norm_num
  have hG_nonneg : ∀ s : ℝ, 0 ≤ G s := by
    intro s
    by_cases hs : s ∈ Set.Ioi 1
    · simp only [G, Set.indicator_of_mem hs]
      exact hg_nonneg s (lt_trans (by norm_num : (0 : ℝ) < 1) hs)
    · simp only [G, Set.indicator_of_notMem hs]
      norm_num
  have hInt : MeasureTheory.Integrable (fun s => G s * K (t - s)) := by
    refine hG.mono' (hG.aestronglyMeasurable.mul
      ((Measurable.indicator
        (Real.continuous_exp.comp (continuous_id.const_mul (-lambda))).measurable
        measurableSet_Ioi).aestronglyMeasurable.comp_measurable
          (measurable_const.sub measurable_id))) ?_
    filter_upwards with s
    calc
      ‖G s * K (t - s)‖ = ‖G s‖ * |K (t - s)| := by simp [Real.norm_eq_abs]
      _ ≤ ‖G s‖ * 1 := mul_le_mul_of_nonneg_left (hK_le_one _) (norm_nonneg _)
      _ = ‖G s‖ := mul_one _
      _ = G s := Real.norm_of_nonneg (hG_nonneg s)
  have hnonneg : ∀ s : ℝ, 0 ≤ G s * K (t - s) := by
    intro s
    by_cases hs : s ∈ Set.Ioi 1
    · rw [show G s = g s by simp [G, hs]]
      by_cases hts : t - s ∈ Set.Ioi 0
      · rw [show K (t - s) = Real.exp (-lambda * (t - s)) by simp [K, hts]]
        exact mul_nonneg (hg_nonneg s (lt_trans (by norm_num : (0 : ℝ) < 1) hs))
          (Real.exp_pos _).le
      · rw [show K (t - s) = 0 by simp [K, hts]]
        simp
    · rw [show G s = 0 by simp [G, hs]]
      simp
  have hset := MeasureTheory.setIntegral_le_integral hInt
    (Filter.Eventually.of_forall hnonneg) (s := Set.Ioo (1 : ℝ) t)
  rw [MeasureTheory.convolution_mul] 
  rw [intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  calc
    ∫ s in Set.Ioo (1 : ℝ) t, Real.exp (-lambda * (t - s)) * g s =
        ∫ s in Set.Ioo (1 : ℝ) t, G s * K (t - s) := by
          apply MeasureTheory.integral_congr_ae
          refine (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono ?_
          intro s hs
          change Real.exp (-lambda * (t - s)) * g s = G s * K (t - s)
          rw [show G s = g s by simp [G, hs.1]]
          rw [show K (t - s) = Real.exp (-lambda * (t - s)) by
            simp [K, sub_pos.mpr hs.2]]
          ring
    _ ≤ ∫ s, G s * K (t - s) := hset

/-- A nonnegative function whose positive derivative part is integrable on a tail converges. -/
theorem tendsto_of_nonneg_of_pos_deriv_integrable_from_one (h p : ℝ → ℝ)
    (hp_cont : Continuous p) (hderiv_cont : Continuous (deriv h))
    (hderiv : ∀ t, HasDerivAt h (deriv h t) t)
    (hp : MeasureTheory.IntegrableOn p (Set.Ioi 1))
    (hp_eq : ∀ t, p t = max (deriv h t) 0)
    (h_nonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ h t) :
    ∃ ell : ℝ, Tendsto h Filter.atTop (nhds ell) := by
  let P : ℝ → ℝ := fun t => ∫ u in (1 : ℝ)..t, p u
  let d : ℝ → ℝ := fun t => h t - P t
  have hd_tail : ∀ ⦃s t : ℝ⦄, 1 ≤ s → s ≤ t → d t ≤ d s := by
    intro s t hs hst
    have hh_int : IntervalIntegrable (fun u => deriv h u) MeasureTheory.volume s t :=
      hderiv_cont.intervalIntegrable _ _
    have hp_int_st : IntervalIntegrable p MeasureTheory.volume s t := hp_cont.intervalIntegrable _ _
    have hp_int_1s : IntervalIntegrable p MeasureTheory.volume 1 s := hp_cont.intervalIntegrable _ _
    have hp_int_1t : IntervalIntegrable p MeasureTheory.volume 1 t := hp_cont.intervalIntegrable _ _
    have hh_ftc : (∫ u in s..t, deriv h u) = h t - h s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hh_int]
    have hp_ftc : (∫ u in s..t, p u) = P t - P s := by
      dsimp [P]
      rw [← intervalIntegral.integral_interval_sub_left hp_int_1t hp_int_1s]
    have hint : (∫ u in s..t, deriv h u) ≤ ∫ u in s..t, p u := by
      apply intervalIntegral.integral_mono_on hst hh_int hp_int_st
      intro u _
      rw [hp_eq]
      exact le_max_left _ _
    dsimp [d]
    linarith
  let I : ℝ := ∫ u in Set.Ioi (1 : ℝ), p u
  have hP_le_I : ∀ t, 1 ≤ t → P t ≤ I := by
    intro t ht
    dsimp [P, I]
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set hp
    · filter_upwards with u
      rw [hp_eq]
      exact le_max_right _ _
    · exact Filter.Eventually.of_forall fun u (hu : u ∈ Set.Ioc (1 : ℝ) t) => hu.1
  have hd_lower : ∀ t, 1 ≤ t → -I ≤ d t := by
    intro t ht
    have hh : 0 ≤ h t := h_nonneg t (show 0 < t by linarith)
    have hP := hP_le_I t ht
    dsimp [d]
    linarith
  let D : ℝ → ℝ := fun t => d (max t 1)
  have hDanti : Antitone D := by
    intro a b hab
    dsimp [D]
    apply hd_tail (le_max_right _ _) (max_le_max_right _ hab)
  have hDbdd : BddBelow (Set.range D) := by
    refine ⟨-I, ?_⟩
    rintro y ⟨t, rfl⟩
    dsimp [D]
    exact hd_lower _ (le_max_right _ _)
  have hDlim : Tendsto D Filter.atTop (nhds (⨅ t, D t)) :=
    tendsto_atTop_ciInf hDanti hDbdd
  have hDeq : D =ᶠ[Filter.atTop] d := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    dsimp [D]
    rw [max_eq_left ht]
  have hdlim : Tendsto d Filter.atTop (nhds (⨅ t, D t)) := hDlim.congr' hDeq
  have hPlim : Tendsto P Filter.atTop (nhds I) := by
    simpa [P, I] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hp tendsto_id)
  refine ⟨(⨅ t, D t) + I, ?_⟩
  simpa [d] using hdlim.add hPlim

theorem positive_derivative_integrable_of_second_order_bound
    (h g : ℝ → ℝ) (lambda : ℝ) (hlambda : 0 < lambda)
    (hh : ContDiff ℝ 2 h) (h_nonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ h t)
    (hg : MeasureTheory.IntegrableOn g (Set.Ioi 0)) (hg_nonneg : ∀ t ∈ Set.Ioi 0, 0 ≤ g t)
    (hineq : ∀ t ∈ Set.Ioi 0, deriv (deriv h) t + lambda * deriv h t ≤ g t) :
    MeasureTheory.IntegrableOn (fun t => max (deriv h t) 0) (Set.Ioi 0) ∧
      ∃ ell : ℝ, Tendsto h Filter.atTop (nhds ell) := by
  obtain ⟨hderiv, h_hasDeriv, hderiv_hasDeriv⟩ := contDiff_two_deriv_facts hh
  let f : ℝ → ℝ := deriv h
  let p : ℝ → ℝ := fun t => max (f t) 0
  have hp_cont : Continuous p := by
    dsimp [p]
    exact hderiv.continuous.max continuous_const
  have hp_compact : MeasureTheory.IntegrableOn p (Set.Icc (0 : ℝ) 1) :=
    hp_cont.integrableOn_Icc
  have hineq_f : ∀ t ∈ Set.Ioi 0, deriv f t + lambda * f t ≤ g t := by
    intro t ht
    simpa [f] using hineq t ht
  have hcomparison := exp_comparison_from_one f g lambda hderiv hg hineq_f
  have hp_est : ∀ t ∈ Set.Ici (1 : ℝ),
      p t ≤ Real.exp (-lambda * (t - 1)) * p 1 +
        ∫ s in (1 : ℝ)..t, Real.exp (-lambda * (t - s)) * g s := by
    intro t ht
    have hkernel : 0 ≤ ∫ s in (1 : ℝ)..t, Real.exp (-lambda * (t - s)) * g s := by
      apply intervalIntegral.integral_nonneg ht
      intro s hs
      exact mul_nonneg (Real.exp_pos _).le
        (hg_nonneg s (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs.1))
    have hexp : 0 ≤ Real.exp (-lambda * (t - 1)) := (Real.exp_pos _).le
    have hmain : f t ≤ Real.exp (-lambda * (t - 1)) * p 1 +
        ∫ s in (1 : ℝ)..t, Real.exp (-lambda * (t - s)) * g s := by
      have hf1 : f 1 ≤ p 1 := le_max_left _ _
      have := hcomparison t ht
      nlinarith [mul_le_mul_of_nonneg_left hf1 hexp]
    apply max_le hmain
    exact add_nonneg (mul_nonneg hexp (le_max_right _ _)) hkernel
  let G : ℝ → ℝ := (Set.Ioi 1).indicator g
  let K : ℝ → ℝ := (Set.Ioi 0).indicator (fun u => Real.exp (-lambda * u))
  let H : ℝ → ℝ := fun t => Real.exp (-lambda * (t - 1)) * p 1
  have hconv : MeasureTheory.IntegrableOn (fun t =>
      MeasureTheory.convolution G K (ContinuousLinearMap.mul ℝ ℝ)
        (μ := MeasureTheory.volume) t) (Set.Ioi 1) := by
    simpa only [G, K] using tail_convolution_integrable g lambda hlambda hg
  have hH : MeasureTheory.IntegrableOn H (Set.Ioi 1) := by
    have hrewrite : H = fun t => (Real.exp lambda * p 1) * Real.exp (-lambda * t) := by
      funext t
      dsimp [H]
      have he : Real.exp (-lambda * (t - 1)) =
          Real.exp lambda * Real.exp (-lambda * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    rw [hrewrite]
    exact (exp_neg_integrableOn_Ioi 1 hlambda).const_mul _
  have hp_tail : MeasureTheory.IntegrableOn p (Set.Ioi 1) := by
    let A : ℝ → ℝ := fun t => H t +
      MeasureTheory.convolution G K (ContinuousLinearMap.mul ℝ ℝ)
        (μ := MeasureTheory.volume) t
    have hA : MeasureTheory.IntegrableOn A (Set.Ioi 1) := hH.add hconv
    apply hA.mono' hp_cont.aestronglyMeasurable
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    have hC := interval_kernel_le_tail_convolution g lambda hlambda hg hg_nonneg t ht
    have hP := hp_est t (le_of_lt ht)
    have hA_nonneg : 0 ≤ A t := by
      dsimp [A]
      have hkernel : 0 ≤ MeasureTheory.convolution G K (ContinuousLinearMap.mul ℝ ℝ)
          (μ := MeasureTheory.volume) t := by
        rw [MeasureTheory.convolution_mul]
        apply MeasureTheory.integral_nonneg
        intro s
        change 0 ≤ G s * K (t - s)
        by_cases hs : s ∈ Set.Ioi 1
        · rw [show G s = g s by simp [G, hs]]
          by_cases hts : t - s ∈ Set.Ioi 0
          · rw [show K (t - s) = Real.exp (-lambda * (t - s)) by simp [K, hts]]
            exact mul_nonneg (hg_nonneg s (lt_trans (by norm_num : (0 : ℝ) < 1) hs))
              (Real.exp_pos _).le
          · rw [show K (t - s) = 0 by simp [K, hts]]
            simp
        · rw [show G s = 0 by simp [G, hs]]
          simp
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)) hkernel
    have hle : p t ≤ A t := by
      dsimp [A, H]
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hle
  have hp_initial : MeasureTheory.IntegrableOn p (Set.Ioc (0 : ℝ) 1) :=
    hp_compact.mono_set (by
      intro x hx
      exact ⟨hx.1.le, hx.2⟩)
  have hp : MeasureTheory.IntegrableOn p (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    exact hp_initial.union hp_tail
  refine ⟨?_, ?_⟩
  · simpa [p, f] using hp
  exact tendsto_of_nonneg_of_pos_deriv_integrable_from_one h p hp_cont hderiv.continuous h_hasDeriv hp_tail
    (by intro t; simp [p, f]) h_nonneg
