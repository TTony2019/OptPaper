import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_3
import Mathlib
open Filter MeasureTheory

private theorem tendsto_of_lower_bound_of_pos_deriv_integrable_tail
    (a : ℝ) (w dw : ℝ → ℝ)
    (hw_cont : ContinuousOn w (Set.Ici a))
    (hdw : ∀ t, a < t → HasDerivAt w (dw t) t)
    (hdw_cont : ContinuousOn dw (Set.Ici a))
    (hlower : ∃ c, ∀ t, a ≤ t → c ≤ w t)
    (hp : IntegrableOn (fun t => max (dw t) 0) (Set.Ioi a)) :
    ∃ l : ℝ, Filter.Tendsto w Filter.atTop (nhds l) := by
  let p : ℝ → ℝ := fun t => max (dw t) 0
  let P : ℝ → ℝ := fun t => ∫ u in a..t, p u
  let q : ℝ → ℝ := fun t => w t - P t
  obtain ⟨c, hc⟩ := hlower
  have hp_cont : ContinuousOn p (Set.Ici a) := by
    intro t ht
    exact (hdw_cont t ht).max continuousWithinAt_const
  have hq_tail : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → q t ≤ q s := by
    intro s t hs hst
    have hdw_int : IntervalIntegrable dw volume s t :=
      hdw_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le hst] at hu
        exact le_trans hs hu.1) |>.intervalIntegrable
    have hp_int_st : IntervalIntegrable p volume s t :=
      hp_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le hst] at hu
        exact le_trans hs hu.1) |>.intervalIntegrable
    have hp_int_as : IntervalIntegrable p volume a s :=
      (hp_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le hs] at hu
        exact hu.1)).intervalIntegrable
    have hp_int_at : IntervalIntegrable p volume a t :=
      (hp_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le (le_trans hs hst)] at hu
        exact hu.1)).intervalIntegrable
    have hw_ftc : (∫ u in s..t, dw u) = w t - w s := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
        (hw_cont.mono fun _ hu => hs.trans hu.1)
        (fun u hu => hdw u (hs.trans_lt hu.1)) hdw_int
    have hp_ftc : (∫ u in s..t, p u) = P t - P s := by
      dsimp [P]
      rw [← intervalIntegral.integral_interval_sub_left hp_int_at hp_int_as]
    have hint : (∫ u in s..t, dw u) ≤ ∫ u in s..t, p u := by
      apply intervalIntegral.integral_mono_on hst hdw_int hp_int_st
      intro u _
      exact le_max_left _ _
    dsimp [q]
    linarith
  let I : ℝ := ∫ u in Set.Ioi a, p u
  have hP_le_I : ∀ t, a ≤ t → P t ≤ I := by
    intro t ht
    dsimp [P, I]
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set hp
    · filter_upwards with u
      exact le_max_right _ _
    · exact Filter.Eventually.of_forall fun u (hu : u ∈ Set.Ioc a t) => hu.1
  have hq_lower : ∀ t, a ≤ t → c - I ≤ q t := by
    intro t ht
    have hwt := hc t ht
    have hPt := hP_le_I t ht
    dsimp [q]
    linarith
  let Q : ℝ → ℝ := fun t => q (max t a)
  have hQanti : Antitone Q := by
    intro s t hst
    exact hq_tail (le_max_right _ _) (max_le_max_right _ hst)
  have hQbdd : BddBelow (Set.range Q) := by
    refine ⟨c - I, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hq_lower _ (le_max_right _ _)
  have hQlim : Filter.Tendsto Q Filter.atTop (nhds (⨅ t, Q t)) := tendsto_atTop_ciInf hQanti hQbdd
  have hQeq : Q =ᶠ[Filter.atTop] q := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simp [Q, max_eq_left ht]
  have hqlim : Filter.Tendsto q Filter.atTop (nhds (⨅ t, Q t)) := hQlim.congr' hQeq
  have hPlim : Filter.Tendsto P Filter.atTop (nhds I) := by
    simpa [P, I] using (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hp tendsto_id)
  refine ⟨(⨅ t, Q t) + I, ?_⟩
  simpa [q] using hqlim.add hPlim

/-! Lemma A.6: weighted differential inequality. -/
private theorem rpow_kernel_integral (t0 alpha s R : ℝ) (ht0 : 0 < t0) (ha : 1 < alpha)
    (hs : t0 ≤ s) (hR : s ≤ R) :
    ∫ T in s..R, s ^ (alpha - 1 : ℝ) / T ^ (alpha : ℝ) =
      (1 - (s / R) ^ (alpha - 1 : ℝ)) / (alpha - 1) := by
  have hs0 : 0 < s := lt_of_lt_of_le ht0 hs
  have hR0 : 0 < R := lt_of_lt_of_le hs0 hR
  calc
    ∫ T in s..R, s ^ (alpha - 1 : ℝ) / T ^ (alpha : ℝ) =
        ∫ T in s..R, s ^ (alpha - 1 : ℝ) * T ^ (-alpha : ℝ) := by
      apply intervalIntegral.integral_congr
      intro T hT
      have hTbounds : s ≤ T ∧ T ≤ R := by simpa [Set.uIcc_of_le hR] using hT
      have hT0 : 0 ≤ T := hs0.le.trans hTbounds.1
      change s ^ (alpha - 1 : ℝ) / T ^ (alpha : ℝ) =
        s ^ (alpha - 1 : ℝ) * T ^ (-alpha : ℝ)
      rw [div_eq_mul_inv, ← Real.rpow_neg hT0 alpha]
    _ = s ^ (alpha - 1 : ℝ) * ∫ T in s..R, T ^ (-alpha : ℝ) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (1 - (s / R) ^ (alpha - 1 : ℝ)) / (alpha - 1) := by
      rw [integral_rpow]
      · rw [show -alpha + 1 = -(alpha - 1) by ring,
          Real.rpow_neg hs0.le (alpha - 1), Real.rpow_neg hR0.le (alpha - 1),
          Real.div_rpow hs0.le hR0.le]
        field_simp
        ring
      · right
        constructor
        · linarith
        · intro hzero
          have hzero' : 0 ∈ Set.Icc s R := by simpa [Set.uIcc_of_le hR] using hzero
          exact (not_le_of_gt hs0) hzero'.1

/-- Product-rule identity underlying the weighted integration in Lemma A.6. -/
private theorem weighted_deriv_identity (dw : ℝ → ℝ) (alpha t : ℝ)
    (hd : DifferentiableAt ℝ dw t) (ht : 0 < t) :
    deriv (fun x : ℝ => x ^ alpha * dw x) t =
      t ^ (alpha - 1) * (t * deriv dw t + alpha * dw t) := by
  have hpow := Real.hasDerivAt_rpow_const (x := t) (p := alpha) (Or.inl ht.ne')
  have hmul := hpow.mul hd.hasDerivAt
  have hrpow : t ^ alpha = t ^ (alpha - 1) * t := by
    calc
      t ^ alpha = t ^ ((alpha - 1) + 1) := by congr 1; ring
      _ = t ^ (alpha - 1) * t ^ 1 := Real.rpow_add ht _ _
      _ = t ^ (alpha - 1) * t := by rw [Real.rpow_one]
  rw [show deriv (fun x : ℝ => x ^ alpha * dw x) t =
      (alpha * t ^ (alpha - 1)) * dw t + t ^ alpha * deriv dw t by
        exact hmul.deriv]
  rw [hrpow]
  ring

/-- The differential inequality makes the nonnegative error term locally integrable.
    This is kept separate because every later interval-integral argument needs precisely
    this fact before applying integral monotonicity. -/
private theorem theta_integrableOn_Icc_of_differential_bound
    (dw theta k : ℝ → ℝ) (t0 alpha T : ℝ) (hT : t0 ≤ T)
    (hdw : AbsolutelyContinuousOnInterval dw t0 T)
    (htheta_meas : AEStronglyMeasurable theta (volume.restrict (Set.Ici t0)))
    (htheta : ∀ t ≥ t0, 0 ≤ theta t)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ioi t0)),
      t * deriv dw t + alpha * dw t + theta t ≤ k t)
    (hki : IntegrableOn k (Set.Ici t0)) : IntegrableOn theta (Set.Icc t0 T) := by
  have hderivInt : IntervalIntegrable (fun t => t * deriv dw t) volume t0 T :=
    hdw.intervalIntegrable_deriv.continuousOn_mul continuousOn_id
  have hdwInt : IntervalIntegrable (fun t => alpha * dw t) volume t0 T :=
    hdw.continuousOn.intervalIntegrable.const_mul alpha
  have hkInt : IntervalIntegrable k volume t0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (hki.mono_set fun _ hx => hx.1.le)
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  have hmajor := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (hkInt.sub (hderivInt.add hdwInt))
  refine hmajor.mono' (htheta_meas.mono_set fun _ hx => hx.1.le) ?_
  have hineqI : ∀ᵐ t ∂(volume.restrict (Set.Ioc t0 T)),
      t * deriv dw t + alpha * dw t + theta t ≤ k t :=
    ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) hineq
  filter_upwards [hineqI, ae_restrict_mem measurableSet_Ioc] with t ht hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (htheta t hmem.1.le)]
  linarith

/-- Finite weighted form of the differential inequality. -/
private theorem weighted_interval_inequality
    (dw theta k : ℝ → ℝ) (t0 alpha T : ℝ) (ht0 : 0 < t0) (hT : t0 ≤ T)
    (hdw : AbsolutelyContinuousOnInterval dw t0 T)
    (htheta : IntegrableOn theta (Set.Icc t0 T))
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ioi t0)),
      t * deriv dw t + alpha * dw t + theta t ≤ k t)
    (hki : IntegrableOn k (Set.Ici t0)) :
    T ^ alpha * dw T - t0 ^ alpha * dw t0 +
        ∫ t in t0..T, t ^ (alpha - 1) * theta t ≤
      ∫ t in t0..T, t ^ (alpha - 1) * k t := by
  let F : ℝ → ℝ := fun t => t ^ alpha * dw t
  have hpow : ContDiffOn ℝ 1 (fun t : ℝ => t ^ alpha) (Set.Icc t0 T) := by
    exact contDiffOn_fun_id.rpow_const_of_ne fun t ht =>
      ne_of_gt (lt_of_lt_of_le ht0 ht.1)
  have hpow_ac : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ alpha) t0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa [Set.uIcc_of_le hT] using hpow
  have hFac : AbsolutelyContinuousOnInterval F t0 T := by
    simpa [F] using hpow_ac.mul hdw
  have hderivInt := hFac.intervalIntegrable_deriv
  have hthetaInt : IntervalIntegrable (fun t => t ^ (alpha - 1) * theta t) volume t0 T := by
    have hp : ContinuousOn (fun t : ℝ => t ^ (alpha - 1)) (Set.Icc t0 T) := by
      have hp' : ContDiffOn ℝ 1 (fun t : ℝ => t ^ (alpha - 1)) (Set.Icc t0 T) :=
        contDiffOn_fun_id.rpow_const_of_ne fun t ht => ne_of_gt (lt_of_lt_of_le ht0 ht.1)
      exact hp'.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa [mul_comm] using htheta.mul_continuousOn hp isCompact_Icc
  have hkInt : IntervalIntegrable (fun t => t ^ (alpha - 1) * k t) volume t0 T := by
    have hk : IntegrableOn k (Set.Icc t0 T) := hki.mono_set Set.Icc_subset_Ici_self
    have hp : ContinuousOn (fun t : ℝ => t ^ (alpha - 1)) (Set.Icc t0 T) := by
      have hp' : ContDiffOn ℝ 1 (fun t : ℝ => t ^ (alpha - 1)) (Set.Icc t0 T) :=
        contDiffOn_fun_id.rpow_const_of_ne fun t ht => ne_of_gt (lt_of_lt_of_le ht0 ht.1)
      exact hp'.continuousOn
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    simpa [mul_comm] using hk.mul_continuousOn hp isCompact_Icc
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc t0 T)),
      deriv F t + t ^ (alpha - 1) * theta t ≤ t ^ (alpha - 1) * k t := by
    have hrestrict : ∀ᵐ t ∂(volume.restrict (Set.Ioc t0 T)),
        t * deriv dw t + alpha * dw t + theta t ≤ k t :=
      ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) hineq
    rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hrestrict
    have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Icc t0 T)),
        t ∈ Set.uIcc t0 T → DifferentiableAt ℝ dw t :=
      ae_mono Measure.restrict_le_self hdw.ae_differentiableAt
    filter_upwards [hrestrict, ae_restrict_mem measurableSet_Icc, hdiff] with t ht hmem hdt
    have htpos : 0 < t := lt_of_lt_of_le ht0 hmem.1
    rw [show deriv F t = t ^ (alpha - 1) *
        (t * deriv dw t + alpha * dw t) by
      exact weighted_deriv_identity dw alpha t (hdt (by rwa [Set.uIcc_of_le hT])) htpos]
    have hpnonneg : 0 ≤ t ^ (alpha - 1) := Real.rpow_nonneg (le_of_lt htpos) _
    nlinarith [mul_le_mul_of_nonneg_left ht hpnonneg]
  have hmono := intervalIntegral.integral_mono_ae_restrict hT (hderivInt.add hthetaInt) hkInt hae
  have hftc : (∫ t in t0..T, deriv F t) = F T - F t0 := by
    exact hFac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_add hderivInt hthetaInt, hftc] at hmono
  simpa [F, add_assoc, add_left_comm, add_comm] using hmono

/-- The positive-part form of the finite weighted estimate (paper equation (89)). -/
private theorem positive_deriv_bound
    (dw theta k : ℝ → ℝ) (t0 alpha T : ℝ) (ht0 : 0 < t0) (hT : t0 ≤ T)
    (htheta_nonneg : ∀ t ≥ t0, 0 ≤ theta t) (hk_nonneg : ∀ t ≥ t0, 0 ≤ k t)
    (hdw : AbsolutelyContinuousOnInterval dw t0 T)
    (htheta : IntegrableOn theta (Set.Icc t0 T))
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ioi t0)),
      t * deriv dw t + alpha * dw t + theta t ≤ k t)
    (hki : IntegrableOn k (Set.Ici t0)) :
    positivePart (dw T) ≤
      (t0 ^ alpha * |dw t0|) / T ^ alpha +
        (∫ s in t0..T, s ^ (alpha - 1) * k s) / T ^ alpha := by
  have hTpos : 0 < T := lt_of_lt_of_le ht0 hT
  have hpowpos : 0 < T ^ alpha := Real.rpow_pos_of_pos hTpos _
  have hmain := weighted_interval_inequality dw theta k t0 alpha T ht0 hT hdw htheta hineq hki
  have hthetaInt : 0 ≤ ∫ s in t0..T, s ^ (alpha - 1) * theta s := by
    apply intervalIntegral.integral_nonneg hT
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ht0 hs.1)) _) (htheta_nonneg s hs.1)
  have hkInt : 0 ≤ ∫ s in t0..T, s ^ (alpha - 1) * k s := by
    apply intervalIntegral.integral_nonneg hT
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ht0 hs.1)) _) (hk_nonneg s hs.1)
  have ht0pow : 0 ≤ t0 ^ alpha := Real.rpow_nonneg ht0.le _
  have hinit : t0 ^ alpha * dw t0 ≤ t0 ^ alpha * |dw t0| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) ht0pow
  have hderiv : dw T ≤
      (t0 ^ alpha * |dw t0|) / T ^ alpha +
        (∫ s in t0..T, s ^ (alpha - 1) * k s) / T ^ alpha := by
    rw [← add_div]
    apply (le_div_iff₀ hpowpos).mpr
    nlinarith
  have hright : 0 ≤
      (t0 ^ alpha * |dw t0|) / T ^ alpha +
        (∫ s in t0..T, s ^ (alpha - 1) * k s) / T ^ alpha := by positivity
  simpa [positivePart] using (max_le hderiv hright)

/-- Finite integration-by-parts identity for a weighted Volterra primitive. -/
private theorem volterra_finite_identity
    (a α R : ℝ) (g : ℝ → ℝ) (ha : 0 < a) (hR : a ≤ R)
    (hg : IntegrableOn g (Set.Icc a R)) :
    (1 - α) * (∫ t in a..R, t ^ (-α) * (∫ s in a..t, s ^ (α - 1) * g s)) =
      R ^ (1 - α) * (∫ s in a..R, s ^ (α - 1) * g s) - ∫ s in a..R, g s := by
  let B : ℝ → ℝ := fun t => ∫ s in a..t, s ^ (α - 1) * g s
  let V : ℝ → ℝ := fun t => t ^ (-α) * B t
  have hBg : IntervalIntegrable (fun s => s ^ (α - 1) * g s) volume a R := by
    have hpcont : ContinuousOn (fun s : ℝ => s ^ (α - 1)) (Set.uIcc a R) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro s hs
      rw [Set.uIcc_of_le hR] at hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hs.1))
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    simpa [Set.uIcc_of_le hR, mul_comm] using
      hg.mul_continuousOn (by simpa [Set.uIcc_of_le hR] using hpcont) isCompact_Icc
  have hBac : AbsolutelyContinuousOnInterval B a R := by
    exact hBg.absolutelyContinuousOnInterval_intervalIntegral (by
      rw [Set.uIcc_of_le hR]
      exact ⟨le_rfl, hR⟩)
  have hrac : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ (1 - α)) a R := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    exact (Real.contDiffAt_rpow_const
      (Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1)))).contDiffWithinAt
  have hBderiv : ∀ᵐ t, t ∈ Set.uIcc a R → deriv B t = t ^ (α - 1) * g t := by
    filter_upwards [hBg.ae_hasDerivAt_integral] with t hder ht
    exact (hder ht a (by rw [Set.uIcc_of_le hR]; exact ⟨le_rfl, hR⟩)).deriv
  have hrderiv : ∀ t, t ∈ Set.uIcc a R →
      deriv (fun x : ℝ => x ^ (1 - α)) t = (1 - α) * t ^ (-α) := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have hd := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl htpos.ne'))
    rw [show (1 - α) - 1 = -α by ring] at hd
    exact hd.deriv
  have hleft : (∫ t in a..R, B t * deriv (fun x : ℝ => x ^ (1 - α)) t) =
      (1 - α) * ∫ t in a..R, V t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [hrderiv t (Set.uIoc_subset_uIcc ht)]
    dsimp [V]
    ring
  have hright : (∫ t in a..R, deriv B t * t ^ (1 - α)) = ∫ t in a..R, g t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hBderiv] with t hder ht
    rw [hder (Set.uIoc_subset_uIcc ht)]
    have htpos : 0 < t := lt_of_lt_of_le ha (by
      rw [Set.uIoc_of_le hR] at ht
      exact ht.1.le)
    have hexp : (α - 1) + (1 - α) = 0 := by ring
    calc
      t ^ (α - 1) * g t * t ^ (1 - α) =
          (t ^ (α - 1) * t ^ (1 - α)) * g t := by ring
      _ = t ^ ((α - 1) + (1 - α)) * g t := by rw [← Real.rpow_add htpos]
      _ = g t := by rw [hexp, Real.rpow_zero, one_mul]
  have hibp := hBac.integral_mul_deriv_eq_deriv_mul hrac
  rw [hleft, hright] at hibp
  have hBa : B a = 0 := by simp [B]
  rw [hBa, zero_mul, sub_zero] at hibp
  simpa [B, V, mul_comm] using hibp

/-! The elementary one-dimensional Volterra estimate.  This is deliberately
kept separate from the differential argument: it is also the certificate that
replaces the non-available triangular-product Fubini argument. -/
private theorem volterra_weighted_integrable
    (a α : ℝ) (g : ℝ → ℝ) (ha : 0 < a) (hα : 1 < α)
    (hg : IntegrableOn g (Set.Ioi a))
    (hg_nonneg : ∀ t, t ∈ Set.Ioi a → 0 ≤ g t) :
    IntegrableOn (fun t => t ^ (-α) * (∫ s in a..t, s ^ (α - 1) * g s))
      (Set.Ioi a) := by
  let B : ℝ → ℝ := fun t => ∫ s in a..t, s ^ (α - 1) * g s
  let V : ℝ → ℝ := fun t => t ^ (-α) * B t
  have hlocal : ∀ T, a ≤ T → IntervalIntegrable (fun s => s ^ (α - 1) * g s) volume a T := by
    intro T hT
    have hgIoc : IntegrableOn g (Set.Ioc a T) := hg.mono Set.Ioc_subset_Ioi_self le_rfl
    have hgint : IntervalIntegrable g volume a T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hgIoc
    have hpcont : ContinuousOn (fun s : ℝ => s ^ (α - 1)) (Set.uIcc a T) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro s hs
      rw [Set.uIcc_of_le hT] at hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hs.1))
    simpa [mul_comm] using hgint.mul_continuousOn hpcont
  have hB_nonneg : ∀ T, a ≤ T → 0 ≤ B T := by
    intro T hT
    dsimp [B]
    apply intervalIntegral.integral_nonneg_of_ae_restrict hT
    have hne : ∀ᵐ s ∂(volume.restrict (Set.Icc a T)), s ≠ a := by
      rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
      have hset : {s : ℝ | ¬ (s ∈ Set.Icc a T → s ≠ a)} = ({a} : Set ℝ) := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_Icc, Set.mem_singleton_iff]
        constructor
        · intro h
          by_contra hsa
          apply h
          intro _
          exact hsa
        · intro hsa
          subst s
          intro h
          exact h ⟨le_rfl, hT⟩ rfl
      rw [hset]
      exact measure_singleton a
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hsa
    have hslt : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans ha hslt)) _) (hg_nonneg s hslt)
  have hfinite : ∀ T, a ≤ T →
      (1 - α) * (∫ t in a..T, V t) = T ^ (1 - α) * B T - ∫ t in a..T, g t := by
    intro T hT
    have hBg := hlocal T hT
    have hBac : AbsolutelyContinuousOnInterval B a T := by
      exact hBg.absolutelyContinuousOnInterval_intervalIntegral (by
        rw [Set.uIcc_of_le hT]
        exact ⟨le_rfl, hT⟩)
    have hrac : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ (1 - α)) a T := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      exact (Real.contDiffAt_rpow_const
        (Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1)))).contDiffWithinAt
    have hBderiv : ∀ᵐ t, t ∈ Set.uIcc a T → deriv B t = t ^ (α - 1) * g t := by
      filter_upwards [hBg.ae_hasDerivAt_integral] with t hder ht
      exact (hder ht a (by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)).deriv
    have hrderiv : ∀ t, t ∈ Set.uIcc a T →
        deriv (fun x : ℝ => x ^ (1 - α)) t = (1 - α) * t ^ (-α) := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl htpos.ne'))
      rw [show (1 - α) - 1 = -α by ring] at hd
      exact hd.deriv
    have hleft : (∫ t in a..T, B t * deriv (fun x : ℝ => x ^ (1 - α)) t) =
        (1 - α) * ∫ t in a..T, V t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      have hd := hrderiv t (Set.uIoc_subset_uIcc ht)
      rw [hd]
      dsimp [V]
      ring
    have hright : (∫ t in a..T, deriv B t * t ^ (1 - α)) = ∫ t in a..T, g t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hBderiv] with t hder ht
      rw [hder (Set.uIoc_subset_uIcc ht)]
      have htpos : 0 < t := lt_of_lt_of_le ha (by
        rw [Set.uIoc_of_le hT] at ht
        exact ht.1.le)
      have hexp : (α - 1) + (1 - α) = 0 := by ring
      calc
        t ^ (α - 1) * g t * t ^ (1 - α) =
            (t ^ (α - 1) * t ^ (1 - α)) * g t := by ring
        _ = t ^ ((α - 1) + (1 - α)) * g t := by rw [← Real.rpow_add htpos]
        _ = g t := by rw [hexp, Real.rpow_zero, one_mul]
    have hibp := hBac.integral_mul_deriv_eq_deriv_mul hrac
    rw [hleft, hright] at hibp
    have hBa : B a = 0 := by simp [B]
    rw [hBa, zero_mul, sub_zero] at hibp
    simpa [mul_comm] using hibp
  have hVlocal : ∀ T, IntegrableOn V (Set.Ioc a T) := by
    intro T
    by_cases hT : a ≤ T
    · have hBac := (hlocal T hT).absolutelyContinuousOnInterval_intervalIntegral (c := a) (by
        rw [Set.uIcc_of_le hT]
        exact ⟨le_rfl, hT⟩)
      have hrcont : ContinuousOn (fun t : ℝ => t ^ (-α)) (Set.Icc a T) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro t ht
        exact Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1))
      have hcont : ContinuousOn V (Set.Icc a T) := by
        dsimp [V]
        exact hrcont.mul (hBac.continuousOn.mono (by simp [Set.uIcc_of_le hT]))
      rw [← integrableOn_Icc_iff_integrableOn_Ioc]
      exact hcont.integrableOn_Icc
    · have hempty : Set.Ioc a T = ∅ := Set.Ioc_eq_empty_of_le (le_of_not_ge hT)
      simp [hempty]
  have hbound : ∀ T, a ≤ T → (∫ t in a..T, ‖V t‖) ≤
      (α - 1)⁻¹ * ∫ s in Set.Ioi a, g s := by
    intro T hT
    have hVnonneg : ∀ t ∈ Set.Icc a T, 0 ≤ V t := by
      intro t ht
      dsimp [V]
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ha ht.1)) _)
        (hB_nonneg t ht.1)
    have hnorm : (∫ t in a..T, ‖V t‖) = ∫ t in a..T, V t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hVnonneg t (by
        rw [Set.uIoc_of_le hT] at ht
        exact ⟨ht.1.le, ht.2⟩))]
    rw [hnorm]
    have hterm : 0 ≤ T ^ (1 - α) * B T :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ha hT)) _) (hB_nonneg T hT)
    have hg_le : (∫ t in a..T, g t) ≤ ∫ s in Set.Ioi a, g s := by
      rw [intervalIntegral.integral_of_le hT]
      apply MeasureTheory.setIntegral_mono_set hg
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact hg_nonneg s hs
      · exact Filter.Eventually.of_forall fun s (hs : s ∈ Set.Ioc a T) => hs.1
    have hf := hfinite T hT
    have hpos : 0 < α - 1 := by linarith
    have hmul : (α - 1) * (∫ t in a..T, V t) ≤ ∫ t in a..T, g t := by nlinarith
    have hinv : 0 ≤ (α - 1)⁻¹ := inv_nonneg.mpr hpos.le
    calc
      (∫ t in a..T, V t) = (α - 1)⁻¹ * ((α - 1) * ∫ t in a..T, V t) := by field_simp
      _ ≤ (α - 1)⁻¹ * ∫ t in a..T, g t := mul_le_mul_of_nonneg_left hmul hinv
      _ ≤ (α - 1)⁻¹ * ∫ s in Set.Ioi a, g s := mul_le_mul_of_nonneg_left hg_le hinv
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((α - 1)⁻¹ * ∫ s in Set.Ioi a, g s) a hVlocal tendsto_id
  filter_upwards [eventually_ge_atTop a] with T hT
  exact hbound T hT

/-! The finite doubling estimate which removes the power weight from the
Volterra identity. -/
private theorem theta_doubling_kernel_lower_bound
    (t0 alpha T : ℝ) (theta : ℝ → ℝ) (ht0 : 0 < t0) (halpha : 1 < alpha)
    (hT : t0 ≤ T) (htheta : ∀ s ≥ t0, 0 ≤ theta s)
    (htheta_local : IntegrableOn theta (Set.Icc t0 (2 * T))) :
    (1 - 2 ^ (1 - alpha)) * (∫ s in t0..T, theta s) ≤
      (∫ s in t0..(2 * T), theta s) - (2 * T) ^ (1 - alpha) *
        (∫ s in t0..(2 * T), s ^ (alpha - 1) * theta s) := by
  have hTpos : 0 < T := lt_of_lt_of_le ht0 hT
  have hR : t0 ≤ 2 * T := by nlinarith
  have hRpos : 0 < 2 * T := by positivity
  have he : 0 < alpha - 1 := by linarith
  have hhalfpow : (1 / 2 : ℝ) ^ (alpha - 1) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) he
  have htwopow : (1 / 2 : ℝ) ^ (alpha - 1) = (2 : ℝ) ^ (1 - alpha) := by
    calc
      (1 / 2 : ℝ) ^ (alpha - 1) = ((2 : ℝ)⁻¹) ^ (alpha - 1) := by norm_num
      _ = ((2 : ℝ) ^ (alpha - 1))⁻¹ := Real.inv_rpow (by norm_num) _
      _ = (2 : ℝ) ^ (-(alpha - 1)) := (Real.rpow_neg (by norm_num) _).symm
      _ = (2 : ℝ) ^ (1 - alpha) := by congr 1; ring
  have hdpos : 0 < 1 - (2 : ℝ) ^ (1 - alpha) := by linarith [hhalfpow]
  have hweighted : IntervalIntegrable (fun s : ℝ => s ^ (alpha - 1) * theta s)
      volume t0 (2 * T) := by
    have hp : ContinuousOn (fun s : ℝ => s ^ (alpha - 1)) (Set.Icc t0 (2 * T)) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro s hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le ht0 hs.1))
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    simpa [mul_comm] using htheta_local.mul_continuousOn hp isCompact_Icc
  let q : ℝ → ℝ := fun s => theta s * (1 - (s / (2 * T)) ^ (alpha - 1))
  have hqint : IntervalIntegrable q volume t0 (2 * T) := by
    have hp : ContinuousOn (fun s : ℝ => 1 - (s / (2 * T)) ^ (alpha - 1))
        (Set.Icc t0 (2 * T)) := by
      apply continuousOn_const.sub
      apply ContinuousOn.rpow_const (continuousOn_id.div continuousOn_const (fun s hs =>
        ne_of_gt hRpos))
      intro s hs
      exact Or.inl (by
          have : 0 < s := lt_of_lt_of_le ht0 hs.1
          exact div_ne_zero (ne_of_gt this) (ne_of_gt hRpos))
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR]
    simpa [q] using htheta_local.mul_continuousOn hp isCompact_Icc
  have hkernel_eq : ∀ s ∈ Set.Icc t0 (2 * T),
      theta s - (2 * T) ^ (1 - alpha) * (s ^ (alpha - 1) * theta s) = q s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le ht0 hs.1
    have hdiv : (s / (2 * T)) ^ (alpha - 1) =
        s ^ (alpha - 1) * (2 * T) ^ (-(alpha - 1)) := by
      rw [Real.div_rpow hspos.le hRpos.le]
      rw [Real.rpow_neg hRpos.le]
      ring
    have hpows : (2 * T) ^ (1 - alpha) = (2 * T) ^ (-(alpha - 1)) := by congr 1; ring
    dsimp [q]
    rw [hdiv, ← hpows]
    ring
  have hqeq : (∫ s in t0..(2 * T), q s) =
      (∫ s in t0..(2 * T), theta s) - (2 * T) ^ (1 - alpha) *
        (∫ s in t0..(2 * T), s ^ (alpha - 1) * theta s) := by
    have htheta_int : IntervalIntegrable theta volume t0 (2 * T) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr htheta_local
    calc
      (∫ s in t0..(2 * T), q s) =
          ∫ s in t0..(2 * T),
            (theta s - (2 * T) ^ (1 - alpha) * (s ^ (alpha - 1) * theta s)) := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards with s hs
              exact (hkernel_eq s (by
                rw [Set.uIoc_of_le hR] at hs
                exact ⟨hs.1.le, hs.2⟩)).symm
      _ = (∫ s in t0..(2 * T), theta s) -
          ∫ s in t0..(2 * T), (2 * T) ^ (1 - alpha) *
            (s ^ (alpha - 1) * theta s) :=
          intervalIntegral.integral_sub htheta_int (hweighted.const_mul _)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hsmall : ∀ s ∈ Set.Icc t0 T,
      (1 - 2 ^ (1 - alpha)) * theta s ≤ q s := by
    intro s hs
    have hsnonneg : 0 ≤ s / (2 * T) := div_nonneg (le_trans ht0.le hs.1) hRpos.le
    have hsle : s / (2 * T) ≤ 1 / 2 := by
      apply (div_le_iff₀ hRpos).mpr
      nlinarith [hs.2]
    have hpow := Real.rpow_le_rpow hsnonneg hsle he.le
    rw [htwopow] at hpow
    dsimp [q]
    nlinarith [mul_le_mul_of_nonneg_left hpow (htheta s hs.1)]
  have hlarge : ∀ s ∈ Set.Icc t0 (2 * T), 0 ≤ q s := by
    intro s hs
    have hsnonneg : 0 ≤ s / (2 * T) := div_nonneg (le_trans ht0.le hs.1) hRpos.le
    have hsle : s / (2 * T) ≤ 1 := by
      apply (div_le_iff₀ hRpos).mpr
      linarith [hs.2]
    have hpow : (s / (2 * T)) ^ (alpha - 1) ≤ 1 := by
      simpa using (Real.rpow_le_rpow hsnonneg hsle he.le)
    dsimp [q]
    exact mul_nonneg (htheta s hs.1) (by linarith)
  have hq_local : IntervalIntegrable q volume t0 T := by
    apply hqint.mono
    rw [Set.uIcc_of_le hT, Set.uIcc_of_le hR]
    · intro s hs
      exact ⟨hs.1, le_trans hs.2 (by nlinarith)⟩
    · exact le_rfl
  have hq_tail : IntervalIntegrable q volume T (2 * T) := by
    apply hqint.mono
    rw [Set.uIcc_of_le (by nlinarith : T ≤ 2 * T), Set.uIcc_of_le hR]
    · intro s hs
      exact ⟨le_trans hT hs.1, hs.2⟩
    · exact le_rfl
  have hfirst : (1 - 2 ^ (1 - alpha)) * (∫ s in t0..T, theta s) ≤ ∫ s in t0..T, q s := by
    rw [← intervalIntegral.integral_const_mul]
    have htheta_T : IntervalIntegrable theta volume t0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (htheta_local.mono_set (fun s hs => ⟨hs.1, le_trans hs.2 (by nlinarith)⟩))
    apply intervalIntegral.integral_mono_on hT (htheta_T.const_mul _) hq_local
    intro s hs
    exact hsmall s (by simpa [Set.uIcc_of_le hT] using hs)
  have hrest : 0 ≤ ∫ s in T..(2 * T), q s := by
    apply intervalIntegral.integral_nonneg (by nlinarith)
    intro s hs
    apply hlarge s
    constructor
    · exact le_trans hT hs.1
    · exact hs.2
  have hsplit : (∫ s in t0..(2 * T), q s) = (∫ s in t0..T, q s) + ∫ s in T..(2 * T), q s := by
    exact (intervalIntegral.integral_add_adjacent_intervals hq_local hq_tail).symm
  calc
    (1 - 2 ^ (1 - alpha)) * (∫ s in t0..T, theta s) ≤ ∫ s in t0..(2 * T), q s := by
      rw [hsplit]
      linarith
    _ = _ := hqeq

theorem weighted_differential_inequality (w theta k : ℝ → ℝ)
    (t0 alpha : ℝ) (_ht0 : 0 < t0) (_halpha : 1 < alpha)
    (_htheta : ∀ t ≥ t0, 0 ≤ theta t) (_hk : ∀ t ≥ t0, 0 ≤ k t)
    (hw : ContDiffOn ℝ 1 w (Set.Ici t0))
    (hdw_ac : ∀ T ≥ t0, AbsolutelyContinuousOnInterval (derivWithin w (Set.Ici t0)) t0 T)
    (htheta_meas : AEStronglyMeasurable theta (MeasureTheory.volume.restrict (Set.Ici t0)))
    (hlower : ∃ c, ∀ t ≥ t0, c ≤ w t)
    (hineq : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t0)),
      t * deriv (derivWithin w (Set.Ici t0)) t + alpha * derivWithin w (Set.Ici t0) t +
        theta t ≤ k t)
    (hki : IntegrableOn k (Set.Ici t0)) :
    IntegrableOn (fun t => positivePart (derivWithin w (Set.Ici t0) t)) (Set.Ici t0) ∧
    (∃ l, Filter.Tendsto w Filter.atTop (nhds l)) ∧ IntegrableOn theta (Set.Ici t0) := by
  let dw := derivWithin w (Set.Ici t0)
  have hw_deriv : ∀ t > t0, HasDerivAt w (dw t) t := by
    intro t ht
    exact (hw.differentiableOn_one t ht.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht)
  have hdw_cont : ContinuousOn dw (Set.Ici t0) :=
    hw.continuousOn_derivWithin (uniqueDiffOn_Ici t0) le_rfl
  have htheta_local : ∀ T ≥ t0, IntegrableOn theta (Set.Icc t0 T) := by
    intro T hT
    exact theta_integrableOn_Icc_of_differential_bound dw theta k t0 alpha T hT (hdw_ac T hT)
      htheta_meas _htheta hineq hki
  have hpositive_bound : ∀ T ≥ t0, positivePart (dw T) ≤
      (t0 ^ alpha * |dw t0|) / T ^ alpha +
        (∫ s in t0..T, s ^ (alpha - 1) * k s) / T ^ alpha := by
    intro T hT
    exact positive_deriv_bound dw theta k t0 alpha T _ht0 hT _htheta _hk (hdw_ac T hT)
      (htheta_local T hT) hineq hki
  have hpositive_cont : ContinuousOn (fun t : ℝ => positivePart (dw t)) (Set.Ici t0) := by
    intro t ht
    exact (hdw_cont t ht).max continuousWithinAt_const
  have htheta_local_Ioc : ∀ T ≥ t0, IntegrableOn theta (Set.Ioc t0 T) := by
    intro T hT
    exact (htheta_local T hT).mono_set Set.Ioc_subset_Icc_self
  have hpower : IntegrableOn (fun t : ℝ => t ^ (-alpha)) (Set.Ioi t0) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) _ht0
  have hVk : IntegrableOn (fun t : ℝ =>
      t ^ (-alpha) * (∫ s in t0..t, s ^ (alpha - 1) * k s)) (Set.Ioi t0) :=
    volterra_weighted_integrable t0 alpha k _ht0 _halpha
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hki)
      (fun t ht => _hk t ht.le)
  let C : ℝ := t0 ^ alpha * |dw t0|
  let Vk : ℝ → ℝ := fun t =>
    t ^ (-alpha) * (∫ s in t0..t, s ^ (alpha - 1) * k s)
  have hmajor : IntegrableOn (fun t : ℝ => C * t ^ (-alpha) + Vk t) (Set.Ioi t0) := by
    exact (hpower.const_mul C).add hVk
  have hpositive_Ioi : IntegrableOn (fun t => positivePart (dw t)) (Set.Ioi t0) := by
    refine Integrable.mono' hmajor ?_ ?_
    · exact (hpositive_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0' : 0 < t := lt_trans _ht0 ht
      have hb := hpositive_bound t ht.le
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      dsimp [C, Vk]
      have hrhs :
          t0 ^ alpha * |dw t0| / t ^ alpha +
              (∫ s in t0..t, s ^ (alpha - 1) * k s) / t ^ alpha =
            t0 ^ alpha * |dw t0| * t ^ (-alpha) +
              t ^ (-alpha) * ∫ s in t0..t, s ^ (alpha - 1) * k s := by
        have hneg : (t ^ alpha)⁻¹ = t ^ (-alpha) := (Real.rpow_neg ht0'.le alpha).symm
        calc
          t0 ^ alpha * |dw t0| / t ^ alpha +
              (∫ s in t0..t, s ^ (alpha - 1) * k s) / t ^ alpha =
              t0 ^ alpha * |dw t0| * (t ^ alpha)⁻¹ +
                (t ^ alpha)⁻¹ * ∫ s in t0..t, s ^ (alpha - 1) * k s := by
                rw [div_eq_mul_inv, div_eq_mul_inv]
                ring
          _ = _ := by simp only [hneg]
      rw [hrhs] at hb
      exact hb
  have hpositive_Ici : IntegrableOn (fun t => positivePart (dw t)) (Set.Ici t0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hpositive_Ioi
  have hlimit : ∃ l, Filter.Tendsto w Filter.atTop (nhds l) := by
    exact tendsto_of_lower_bound_of_pos_deriv_integrable_tail t0 w dw
      hw.continuousOn hw_deriv hdw_cont hlower (by simpa [positivePart] using hpositive_Ioi)
  let Btheta : ℝ → ℝ := fun T => ∫ s in t0..T, s ^ (alpha - 1) * theta s
  let Vtheta : ℝ → ℝ := fun T => T ^ (-alpha) * Btheta T
  have hBtheta_nonneg : ∀ T, t0 ≤ T → 0 ≤ Btheta T := by
    intro T hT
    dsimp [Btheta]
    apply intervalIntegral.integral_nonneg hT
    intro s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le _ht0 hs.1)) _) (_htheta s hs.1)
  have hVtheta_bound : ∀ R, t0 ≤ R →
      Vtheta R ≤ C * R ^ (-alpha) + Vk R - dw R := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le _ht0 hR
    have hRpow : 0 < R ^ alpha := Real.rpow_pos_of_pos hRpos _
    have hmain := weighted_interval_inequality dw theta k t0 alpha R _ht0 hR (hdw_ac R hR)
      (htheta_local R hR) hineq hki
    have ht0pow : 0 ≤ t0 ^ alpha := Real.rpow_nonneg _ht0.le _
    have hinit : t0 ^ alpha * dw t0 ≤ C := by
      dsimp [C]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) ht0pow
    have hdiv : Btheta R / R ^ alpha ≤ C / R ^ alpha +
        (∫ s in t0..R, s ^ (alpha - 1) * k s) / R ^ alpha - dw R := by
      dsimp [Btheta] at *
      have hsum : R ^ alpha * dw R +
          ∫ s in t0..R, s ^ (alpha - 1) * theta s ≤
          C + ∫ s in t0..R, s ^ (alpha - 1) * k s := by
        nlinarith
      calc
        (∫ s in t0..R, s ^ (alpha - 1) * theta s) / R ^ alpha ≤
            (C + (∫ s in t0..R, s ^ (alpha - 1) * k s) - R ^ alpha * dw R) /
              R ^ alpha := (div_le_div_iff_of_pos_right hRpow).mpr (by
                calc
                  ∫ s in t0..R, s ^ (alpha - 1) * theta s =
                      (R ^ alpha * dw R +
                        ∫ s in t0..R, s ^ (alpha - 1) * theta s) - R ^ alpha * dw R := by ring
                  _ ≤ (C + (∫ s in t0..R, s ^ (alpha - 1) * k s)) - R ^ alpha * dw R :=
                    by convert sub_le_sub_right hsum _ using 1)
        _ = C / R ^ alpha + (∫ s in t0..R, s ^ (alpha - 1) * k s) / R ^ alpha - dw R := by
          field_simp [ne_of_gt hRpow]
    have hneg : (R ^ alpha)⁻¹ = R ^ (-alpha) := (Real.rpow_neg hRpos.le alpha).symm
    dsimp [Vtheta, Vk]
    simpa [C, div_eq_mul_inv, hneg, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have hVtheta_local : ∀ T ≥ t0, IntegrableOn Vtheta (Set.Ioc t0 T) := by
    intro T hT
    have hweighted : IntervalIntegrable (fun s : ℝ => s ^ (alpha - 1) * theta s) volume t0 T := by
      have hp : ContinuousOn (fun s : ℝ => s ^ (alpha - 1)) (Set.Icc t0 T) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro s hs
        exact Or.inl (ne_of_gt (lt_of_lt_of_le _ht0 hs.1))
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
      simpa [mul_comm] using (htheta_local T hT).mul_continuousOn hp isCompact_Icc
    have hBac : AbsolutelyContinuousOnInterval Btheta t0 T := by
      exact hweighted.absolutelyContinuousOnInterval_intervalIntegral (by
        rw [Set.uIcc_of_le hT]
        exact ⟨le_rfl, hT⟩)
    have hp : ContinuousOn (fun s : ℝ => s ^ (-alpha)) (Set.Icc t0 T) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro s hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le _ht0 hs.1))
    have hcont : ContinuousOn Vtheta (Set.Icc t0 T) := by
      dsimp [Vtheta]
      exact hp.mul (hBac.continuousOn.mono (by simp [Set.uIcc_of_le hT]))
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  obtain ⟨c, hc⟩ := hlower
  let K : ℝ := C * (∫ t in Set.Ioi t0, t ^ (-alpha)) + (∫ t in Set.Ioi t0, Vk t) + (w t0 - c)
  have hVk_nonneg : ∀ t, t0 ≤ t → 0 ≤ Vk t := by
    intro t ht
    dsimp [Vk]
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le _ht0 ht)) _)
      (by
        apply intervalIntegral.integral_nonneg ht
        intro s hs
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le _ht0 hs.1)) _) (_hk s hs.1))
  have hVtheta_bound_int : ∀ R ≥ t0, ∫ t in t0..R, Vtheta t ≤ K := by
    intro R hR
    have hVint : IntervalIntegrable Vtheta volume t0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hVtheta_local R hR)
    have hpowint : IntervalIntegrable (fun t : ℝ => t ^ (-alpha)) volume t0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact hpower.mono_set Set.Ioc_subset_Ioi_self
    have hVkint : IntervalIntegrable Vk volume t0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact hVk.mono_set Set.Ioc_subset_Ioi_self
    have hdint : IntervalIntegrable dw volume t0 R :=
      (hdw_ac R hR).continuousOn.intervalIntegrable
    have hrint : IntervalIntegrable (fun t : ℝ => C * t ^ (-alpha) + Vk t - dw t)
        volume t0 R := (hpowint.const_mul C).add hVkint |>.sub hdint
    have hmono := intervalIntegral.integral_mono_on hR hVint hrint (by
      intro t ht
      exact hVtheta_bound t ht.1)
    have hftc : (∫ t in t0..R, dw t) = w R - w t0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
        (hw.continuousOn.mono Set.Icc_subset_Ici_self) (fun t ht => hw_deriv t ht.1) hdint
    rw [intervalIntegral.integral_sub (hpowint.const_mul C |>.add hVkint) hdint,
      intervalIntegral.integral_add (hpowint.const_mul C) hVkint,
      intervalIntegral.integral_const_mul, hftc] at hmono
    have hpow_le : (∫ t in t0..R, t ^ (-alpha)) ≤ ∫ t in Set.Ioi t0, t ^ (-alpha) := by
      rw [intervalIntegral.integral_of_le hR]
      apply MeasureTheory.setIntegral_mono_set hpower
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (le_trans _ht0.le ht.le) _
      · exact Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc t0 R) => ht.1
    have hVk_le : (∫ t in t0..R, Vk t) ≤ ∫ t in Set.Ioi t0, Vk t := by
      rw [intervalIntegral.integral_of_le hR]
      apply MeasureTheory.setIntegral_mono_set hVk
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hVk_nonneg t ht.le
      · exact Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc t0 R) => ht.1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hwc : w t0 - w R ≤ w t0 - c := by linarith [hc R hR]
    calc
      ∫ t in t0..R, Vtheta t ≤ C * (∫ t in t0..R, t ^ (-alpha)) +
          (∫ t in t0..R, Vk t) + (w t0 - w R) := by
            convert hmono using 1; ring
      _ ≤ C * (∫ t in Set.Ioi t0, t ^ (-alpha)) + (∫ t in Set.Ioi t0, Vk t) + (w t0 - c) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hpow_le hC) hVk_le) hwc
      _ = K := rfl
  have htheta_volterra_identity : ∀ R ≥ t0,
      (alpha - 1) * (∫ t in t0..R, Vtheta t) =
        (∫ s in t0..R, theta s) - R ^ (1 - alpha) * Btheta R := by
    intro R hR
    have h := volterra_finite_identity t0 alpha R theta _ht0 hR (htheta_local R hR)
    dsimp [Vtheta, Btheta] at *
    linarith
  refine ⟨hpositive_Ici, hlimit, ?_⟩
  let d : ℝ := 1 - 2 ^ (1 - alpha)
  have hdpos : 0 < d := by
    dsimp [d]
    have he : 0 < alpha - 1 := by linarith
    have hh : (1 / 2 : ℝ) ^ (alpha - 1) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) he
    have htwo : (1 / 2 : ℝ) ^ (alpha - 1) = (2 : ℝ) ^ (1 - alpha) := by
      calc
        (1 / 2 : ℝ) ^ (alpha - 1) = ((2 : ℝ)⁻¹) ^ (alpha - 1) := by norm_num
        _ = ((2 : ℝ) ^ (alpha - 1))⁻¹ := Real.inv_rpow (by norm_num) _
        _ = (2 : ℝ) ^ (-(alpha - 1)) := (Real.rpow_neg (by norm_num) _).symm
        _ = (2 : ℝ) ^ (1 - alpha) := by congr 1; ring
    linarith
  have htheta_bound : ∀ T ≥ t0, (∫ s in t0..T, theta s) ≤
      ((alpha - 1) * K) / d := by
    intro T hT
    have hR : t0 ≤ 2 * T := by nlinarith
    have hlower := theta_doubling_kernel_lower_bound t0 alpha T theta _ht0 _halpha hT
      _htheta (htheta_local (2 * T) hR)
    have hid := htheta_volterra_identity (2 * T) hR
    have hbound := hVtheta_bound_int (2 * T) hR
    have hα : 0 ≤ alpha - 1 := by linarith
    have hmul : (alpha - 1) * (∫ t in t0..(2 * T), Vtheta t) ≤
        (alpha - 1) * K := mul_le_mul_of_nonneg_left hbound hα
    apply (le_div_iff₀ hdpos).mpr
    dsimp [d]
    rw [← hid] at hlower
    simpa [mul_comm] using hlower.trans hmul
  have htheta_Ioi : IntegrableOn theta (Set.Ioi t0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (((alpha - 1) * K) / d) t0
      (fun T => by
        by_cases hT : t0 ≤ T
        · exact htheta_local_Ioc T hT
        · change IntegrableOn theta (Set.Ioc t0 T)
          rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
          exact integrableOn_empty) tendsto_id
    filter_upwards [eventually_ge_atTop t0] with T hT
    calc
      (∫ s in t0..T, ‖theta s‖) = ∫ s in t0..T, theta s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le hT] at hs
        rw [Real.norm_eq_abs, abs_of_nonneg (_htheta s hs.1.le)]
      _ ≤ ((alpha - 1) * K) / d := htheta_bound T hT
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr htheta_Ioi
