import Mathlib

namespace AttouchFadiliKungurtsevHessianDamping2023

open Filter Topology MeasureTheory

private theorem tendsto_of_integrable_pos_deriv_of_regular (t₀ : ℝ) (w : ℝ → ℝ)
    (hw : ∀ t > t₀, HasDerivAt w (deriv w t) t)
    (hv_cont : ContinuousOn (deriv w) (Set.Ioi t₀))
    (hpos : MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici t₀))
    (hw_lower : ∃ C, ∀ t ≥ t₀, C ≤ w t) :
    ∃ l, Filter.Tendsto w Filter.atTop (nhds l) := by
  let v : ℝ → ℝ := fun t => deriv w t
  let vplus : ℝ → ℝ := fun t => max (v t) 0
  let F : ℝ → ℝ := fun t => ∫ s in t₀..t, vplus s
  let q : ℝ → ℝ := fun t => w t - F t
  obtain ⟨C, hC⟩ := hw_lower
  have hvplus_cont : ContinuousOn vplus (Set.Ioi t₀) := by
    intro t ht
    exact (hv_cont t ht).max continuousWithinAt_const
  have hvplus_int : MeasureTheory.IntegrableOn vplus (Set.Ioi t₀) := by
    dsimp [vplus, v]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mp hpos
  have hq_antitone : ∀ ⦃a b : ℝ⦄, t₀ < a → a ≤ b → q b ≤ q a := by
    intro a b ha hab
    have hv_int : IntervalIntegrable v volume a b :=
      (hv_cont.mono (by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        exact lt_of_lt_of_le ha hx.1)).intervalIntegrable
    have hvplus_int_ab : IntervalIntegrable vplus volume a b :=
      (hvplus_cont.mono (by
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        exact lt_of_lt_of_le ha hx.1)).intervalIntegrable
    have hvplus_int_left : IntervalIntegrable vplus volume t₀ a := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
      exact hvplus_int.mono Set.Ioc_subset_Ioi_self le_rfl
    have hvplus_int_right : IntervalIntegrable vplus volume t₀ b := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_trans ha.le hab)).mpr
      exact hvplus_int.mono Set.Ioc_subset_Ioi_self le_rfl
    have hw_ftc : (∫ x in a..b, v x) = w b - w a := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro x hx
        rw [Set.uIcc_of_le hab] at hx
        dsimp [v]
        exact hw x (ha.trans_le hx.1)
      · exact hv_int
    have hF_ftc : (∫ x in a..b, vplus x) = F b - F a := by
      dsimp [F]
      rw [← intervalIntegral.integral_interval_sub_left hvplus_int_right hvplus_int_left]
    have hle : (∫ x in a..b, v x) ≤ ∫ x in a..b, vplus x := by
      apply intervalIntegral.integral_mono_on hab hv_int hvplus_int_ab
      intro x _
      exact le_max_left _ _
    dsimp [q]
    linarith
  let I : ℝ := ∫ s in Set.Ioi t₀, vplus s
  have hF_le : ∀ t, t₀ < t → F t ≤ I := by
    intro t ht
    dsimp [F, I]
    rw [intervalIntegral.integral_of_le ht.le]
    apply MeasureTheory.setIntegral_mono_set hvplus_int
    · filter_upwards with x
      exact le_max_right _ _
    · exact Filter.Eventually.of_forall fun x (hx : x ∈ Set.Ioc t₀ t) => hx.1
  have hq_lower : ∀ t, t₀ < t → C - I ≤ q t := by
    intro t ht
    dsimp [q]
    linarith [hC t ht.le, hF_le t ht]
  let Q : ℝ → ℝ := fun t => q (max t (t₀ + 1))
  have hQanti : Antitone Q := by
    intro a b hab
    apply hq_antitone
    · linarith [le_max_right a (t₀ + 1)]
    · exact max_le_max_right _ hab
  have hQ_below : BddBelow (Set.range Q) := by
    refine ⟨C - I, ?_⟩
    rintro y ⟨t, rfl⟩
    apply hq_lower
    linarith [le_max_right t (t₀ + 1)]
  have hQlim : Filter.Tendsto Q Filter.atTop (nhds (⨅ t, Q t)) :=
    tendsto_atTop_ciInf hQanti hQ_below
  have hQ_eq : Q =ᶠ[Filter.atTop] q := by
    filter_upwards [eventually_ge_atTop (t₀ + 1)] with t ht
    simp [Q, max_eq_left ht]
  have hqlim : Filter.Tendsto q Filter.atTop (nhds (⨅ t, Q t)) := hQlim.congr' hQ_eq
  have hFlim : Filter.Tendsto F Filter.atTop (nhds I) := by
    simpa [F, I] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀ hvplus_int tendsto_id)
  refine ⟨(⨅ t, Q t) + I, ?_⟩
  simpa [q] using hqlim.add hFlim

/-- A lower-bounded `C²` scalar trajectory with integrable positive velocity
has a finite limit. -/
theorem tendsto_of_integrable_pos_deriv (t₀ : ℝ) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 2 w (Set.Ici t₀))
    (hpos : MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici t₀))
    (hw_lower : ∃ C, ∀ t ≥ t₀, C ≤ w t) :
    ∃ l, Filter.Tendsto w Filter.atTop (nhds l) := by
  apply tendsto_of_integrable_pos_deriv_of_regular t₀ w ?_ ?_ hpos hw_lower
  · intro t ht
    exact ((hw.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
  · exact (hw.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi
      (by norm_num)

/-- On the open tail, the two derivatives appearing in the differential
inequality are genuine derivatives of a `C²` trajectory. -/
theorem damped_scalar_deriv_regular {t₀ : ℝ} {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Ici t₀)) :
    ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt w (deriv w t) t ∧
        HasDerivAt (deriv w) (deriv (deriv w) t) t := by
  intro t ht
  have hw_open : ContDiffOn ℝ 2 w (Set.Ioi t₀) :=
    hw.mono Set.Ioi_subset_Ici_self
  have hw₁ : ContDiffOn ℝ 1 (deriv w) (Set.Ioi t₀) :=
    hw_open.deriv_of_isOpen isOpen_Ioi (by norm_num)
  constructor
  · exact (hw_open.contDiffAt (Ioi_mem_nhds ht)).differentiableAt
      (by norm_num) |>.hasDerivAt
  · exact (hw₁.contDiffAt (Ioi_mem_nhds ht)).differentiableAt
      (by norm_num) |>.hasDerivAt

/-- Finite-interval integrating-factor estimate.  The differential
inequality is only assumed almost everywhere, so the comparison is made at
the level of interval integrals. -/
private theorem damped_scalar_weighted_interval_le {t₀ a α : ℝ} {w g : ℝ → ℝ}
    (ha : t₀ < a) (ha0 : 0 < a)
    (hregular : ∀ ⦃t : ℝ⦄, a ≤ t →
      HasDerivAt w (deriv w t) t ∧
        HasDerivAt (deriv w) (deriv (deriv w) t) t)
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Ioi t₀),
      t * deriv (deriv w) t + α * deriv w t ≤ g t)
    (hlocal : ∀ ⦃t : ℝ⦄, a ≤ t →
      IntervalIntegrable (fun s => s ^ (α - 1) * g s) volume a t) :
    ∀ ⦃t : ℝ⦄, a ≤ t →
      t ^ α * deriv w t - a ^ α * deriv w a ≤
        ∫ s in a..t, s ^ (α - 1) * g s := by
  intro t ht
  let D : ℝ → ℝ := fun s => s ^ α * deriv w s
  have hD_deriv : ∀ s, a ≤ s →
      HasDerivAt D (s ^ (α - 1) *
        (s * deriv (deriv w) s + α * deriv w s)) s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le ha0 hs
    have hd := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hspos.ne')).mul
      (hregular hs).2
    dsimp [D]
    convert hd using 1
    have hpow : s ^ (α - 1) * s = s ^ α := by
      calc
        s ^ (α - 1) * s = s ^ (α - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((α - 1) + 1) := (Real.rpow_add hspos _ _).symm
        _ = s ^ α := by rw [sub_add_cancel]
    rw [mul_add, ← mul_assoc, hpow]
    ring
  have hineq_volume : ∀ᵐ s ∂volume,
      s ∈ Set.Ioi t₀ →
        s * deriv (deriv w) s + α * deriv w s ≤ g s :=
    (ae_restrict_iff' measurableSet_Ioi).mp hineq
  have hweighted_ae :
      (fun s => s ^ (α - 1) *
        (s * deriv (deriv w) s + α * deriv w s)) ≤ᵐ[
          volume.restrict (Set.Icc a t)]
        fun s => s ^ (α - 1) * g s := by
    change ∀ᵐ s ∂volume.restrict (Set.Icc a t),
      s ^ (α - 1) * (s * deriv (deriv w) s + α * deriv w s) ≤
        s ^ (α - 1) * g s
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hineq_volume] with s hs hst
    exact mul_le_mul_of_nonneg_left (hs (lt_of_lt_of_le ha hst.1))
      (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ha0 hst.1)) _)
  let upper : ℝ → ℝ := fun s => s ^ (α - 1) * g s
  let D' : ℝ → ℝ := fun s => s ^ (α - 1) *
    (s * deriv (deriv w) s + α * deriv w s)
  -- The maximum is a pointwise majorant and agrees with the integrable
  -- right-hand side almost everywhere.
  let major : ℝ → ℝ := fun s => max (D' s) (upper s)
  have hmajor_eq : upper =ᵐ[volume.restrict (Set.Icc a t)] major := by
    filter_upwards [hweighted_ae] with s hs
    exact (max_eq_right hs).symm
  have hupper : IntegrableOn upper (Set.Icc a t) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hlocal ht))
  have hbound : D t - D a ≤ ∫ s in a..t, major s :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
      (fun s hs => (hD_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hD_deriv s hs.1.le).hasDerivWithinAt)
      (hupper.congr_fun_ae hmajor_eq) (fun s _ => le_max_left _ _)
  have hint : (∫ s in a..t, upper s) = ∫ s in a..t, major s := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae hmajor_eq
  rw [← hint] at hbound
  exact hbound

private theorem damped_scalar_volterra_weighted_integrable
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
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans ha hslt)) _)
      (hg_nonneg s hslt)
  have hfinite : ∀ T, a ≤ T →
      (1 - α) * (∫ t in a..T, V t) =
        T ^ (1 - α) * B T - ∫ t in a..T, g t := by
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
    have hBderiv : ∀ᵐ t, t ∈ Set.uIcc a T →
        deriv B t = t ^ (α - 1) * g t := by
      filter_upwards [hBg.ae_hasDerivAt_integral] with t hder ht
      exact (hder ht a (by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)).deriv
    have hrderiv : ∀ t, t ∈ Set.uIcc a T →
        deriv (fun x : ℝ => x ^ (1 - α)) t = (1 - α) * t ^ (-α) := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      have hd := Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl htpos.ne')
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
    have hmul : (α - 1) * (∫ t in a..T, V t) ≤ ∫ t in a..T, g t := by
      nlinarith
    have hinv : 0 ≤ (α - 1)⁻¹ := inv_nonneg.mpr hpos.le
    calc
      (∫ t in a..T, V t) = (α - 1)⁻¹ * ((α - 1) * ∫ t in a..T, V t) := by
        field_simp
      _ ≤ (α - 1)⁻¹ * ∫ t in a..T, g t := mul_le_mul_of_nonneg_left hmul hinv
      _ ≤ (α - 1)⁻¹ * ∫ s in Set.Ioi a, g s := mul_le_mul_of_nonneg_left hg_le hinv
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((α - 1)⁻¹ * ∫ s in Set.Ioi a, g s) a hVlocal tendsto_id
  filter_upwards [eventually_ge_atTop a] with T hT
  exact hbound T hT

set_option maxHeartbeats 800000

/-- Lemma A.6: a lower-bounded scalar trajectory under a damped differential
inequality has a limit. -/
theorem damped_scalar_limit (t₀ α : ℝ) (w g : ℝ → ℝ)
    (_ht₀ : 0 < t₀) (hα : 1 < α)
    (hw : DifferentiableOn ℝ w (Set.Ici t₀))
    (hdw : DifferentiableOn ℝ (derivWithin w (Set.Ici t₀)) (Set.Ici t₀))
    (hg_nonneg : ∀ t, t₀ < t → 0 ≤ g t)
    (hg_integrable : MeasureTheory.IntegrableOn g (Set.Ioi t₀))
    (hbounded : ∃ L, ∀ t, t₀ ≤ t → L ≤ w t)
    (hineq : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi t₀),
      t * deriv (deriv w) t + α * deriv w t ≤ g t) :
    MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ioi t₀) ∧
      ∃ l, Filter.Tendsto w Filter.atTop (nhds l) := by
  have hvelocity (t : ℝ) (ht : t₀ < t) :
      derivWithin w (Set.Ici t₀) t = deriv w t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  have hw_deriv (t : ℝ) (ht : t₀ < t) : HasDerivAt w (deriv w t) t :=
    ((hw t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
  have hdw_deriv (t : ℝ) (ht : t₀ < t) :
      HasDerivAt (deriv w) (deriv (deriv w) t) t := by
    have heq : deriv w =ᶠ[nhds t] derivWithin w (Set.Ici t₀) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hvelocity s hs).symm
    rw [heq.deriv_eq]
    exact (((hdw t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt).congr_of_eventuallyEq heq
  let a : ℝ := max (t₀ + 1) 1
  have ha : t₀ < a := by
    dsimp [a]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha0 : 0 < a := by
    dsimp [a]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_pos : ∀ ⦃t : ℝ⦄, a ≤ t → 0 < t := by
    intro t ht
    exact lt_of_lt_of_le ha0 ht
  have hregular : ∀ ⦃t : ℝ⦄, a ≤ t →
      HasDerivAt w (deriv w t) t ∧
        HasDerivAt (deriv w) (deriv (deriv w) t) t := by
    intro t ht
    exact ⟨hw_deriv t (ha.trans_le ht), hdw_deriv t (ha.trans_le ht)⟩
  have hg_tail : MeasureTheory.IntegrableOn g (Set.Ici a) :=
    hg_integrable.mono_set (fun t ht => Set.mem_Ioi.mpr (ha.trans_le (Set.mem_Ici.mp ht)))
  have hg_tail_nonneg : ∀ ⦃t : ℝ⦄, a ≤ t → 0 ≤ g t := by
    intro t ht
    exact hg_nonneg t (ha.trans_le ht)
  have hweighted_local : ∀ ⦃t : ℝ⦄, a ≤ t →
      IntervalIntegrable (fun s => s ^ (α - 1) * g s) volume a t := by
    intro t ht
    have hgIoc : IntegrableOn g (Set.Ioc a t) :=
      hg_tail.mono (by
        intro s hs
        exact hs.1.le) le_rfl
    have hgint : IntervalIntegrable g volume a t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hgIoc
    have hpow_cont : ContinuousOn (fun s : ℝ => s ^ (α - 1)) (Set.uIcc a t) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      exact Or.inl (ne_of_gt (htail_pos hs.1))
    simpa [mul_comm] using hgint.mul_continuousOn hpow_cont
  have hweighted_interval : ∀ ⦃t : ℝ⦄, a ≤ t →
      t ^ α * deriv w t - a ^ α * deriv w a ≤
        ∫ s in a..t, s ^ (α - 1) * g s := by
    intro t ht
    exact damped_scalar_weighted_interval_le ha ha0 hregular hineq
      hweighted_local ht
  have hα_tail : -α < -1 := by linarith
  have hpower : IntegrableOn (fun t : ℝ => t ^ (-α)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hα_tail ha0
  have hpointwise : ∀ t, a ≤ t →
      max (deriv w t) 0 ≤ (a ^ α * max (deriv w a) 0) * t ^ (-α) +
        t ^ (-α) * ∫ s in a..t, s ^ (α - 1) * g s := by
    intro t ht
    have htpos : 0 < t := htail_pos ht
    have hB_nonneg : 0 ≤ ∫ s in a..t, s ^ (α - 1) * g s := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict ht
      have hne : ∀ᵐ s ∂(volume.restrict (Set.Icc a t)), s ≠ a := by
        rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
        have hset : {s : ℝ | ¬ (s ∈ Set.Icc a t → s ≠ a)} = ({a} : Set ℝ) := by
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
            exact h ⟨le_rfl, ht⟩ rfl
        rw [hset]
        exact measure_singleton a
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hsa
      have hslt : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
      exact mul_nonneg
        (Real.rpow_nonneg (le_of_lt (htail_pos hs.1)) _)
        (hg_tail_nonneg hslt.le)
    have hC_nonneg : 0 ≤ a ^ α * max (deriv w a) 0 :=
      mul_nonneg (Real.rpow_nonneg ha0.le _) (le_max_right _ _)
    have hmain : t ^ α * deriv w t ≤
        a ^ α * max (deriv w a) 0 + ∫ s in a..t, s ^ (α - 1) * g s := by
      have hda : a ^ α * deriv w a ≤ a ^ α * max (deriv w a) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg ha0.le _)
      have hint := hweighted_interval ht
      linarith
    have htpow : 0 < t ^ α := Real.rpow_pos_of_pos htpos _
    have hdw_le : deriv w t ≤
        (a ^ α * max (deriv w a) 0 + ∫ s in a..t, s ^ (α - 1) * g s) / t ^ α := by
      apply (le_div_iff₀ htpow).mpr
      simpa [mul_comm] using hmain
    have hnegpow : t ^ (-α) = (t ^ α)⁻¹ := by rw [Real.rpow_neg htpos.le]
    have hrhs :
        (a ^ α * max (deriv w a) 0 + ∫ s in a..t, s ^ (α - 1) * g s) / t ^ α =
          (a ^ α * max (deriv w a) 0) * t ^ (-α) +
            t ^ (-α) * ∫ s in a..t, s ^ (α - 1) * g s := by
      rw [div_eq_mul_inv, hnegpow]
      ring
    rw [hrhs] at hdw_le
    apply max_le hdw_le
    exact add_nonneg
      (mul_nonneg hC_nonneg (Real.rpow_nonneg htpos.le _))
      (mul_nonneg (Real.rpow_nonneg htpos.le _) hB_nonneg)
  have hV := damped_scalar_volterra_weighted_integrable a α g ha0 hα
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hg_tail)
    (fun t ht => hg_tail_nonneg ht.le)
  have hCpower : IntegrableOn
      (fun t : ℝ => (a ^ α * max (deriv w a) 0) * t ^ (-α)) (Set.Ioi a) :=
    hpower.const_mul _
  have hmajor : IntegrableOn
      (fun t : ℝ => (a ^ α * max (deriv w a) 0) * t ^ (-α) +
        t ^ (-α) * ∫ s in a..t, s ^ (α - 1) * g s) (Set.Ioi a) :=
    hCpower.add hV
  have hdw_cont : ContinuousOn (deriv w) (Set.Ici a) := by
    intro t ht
    exact (hregular ht).2.continuousAt.continuousWithinAt
  have hpos_tail : IntegrableOn (fun t => max (deriv w t) 0) (Set.Ioi a) := by
    refine Integrable.mono' hmajor ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable
        (fun t ht => ((hdw_cont t (Set.mem_Ici.mpr ht.le)).mono Set.Ioi_subset_Ici_self).max
          continuousWithinAt_const)
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact hpointwise t ht.le
  have hpos_compact : IntegrableOn (fun t => max (deriv w t) 0) (Set.Ioc t₀ a) := by
    have hcont : ContinuousOn (fun t => max (derivWithin w (Set.Ici t₀) t) 0)
        (Set.Icc t₀ a) := by
      intro t ht
      exact ((hdw.continuousOn t (Set.mem_Ici.mpr ht.1)).mono
        Set.Icc_subset_Ici_self).max continuousWithinAt_const
    apply (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hvelocity t ht.1]
  have hcover : Set.Ioi t₀ = Set.Ioc t₀ a ∪ Set.Ioi a := by
    ext t
    constructor
    · intro ht
      by_cases hta : t ≤ a
      · exact Or.inl ⟨ht, hta⟩
      · exact Or.inr (lt_of_not_ge hta)
    · rintro (ht | ht)
      · exact ht.1
      · exact lt_of_lt_of_le ha ht.le
  have hpos : IntegrableOn (fun t => max (deriv w t) 0) (Set.Ioi t₀) := by
    rw [hcover]
    exact hpos_compact.union hpos_tail
  have hv_cont : ContinuousOn (deriv w) (Set.Ioi t₀) :=
    fun t ht => (hdw_deriv t ht).continuousAt.continuousWithinAt
  exact ⟨hpos, tendsto_of_integrable_pos_deriv_of_regular t₀ w hw_deriv hv_cont
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hpos) hbounded⟩

set_option maxHeartbeats 200000

end AttouchFadiliKungurtsevHessianDamping2023
