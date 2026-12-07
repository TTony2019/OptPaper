import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.prop_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_1

/- Inlined from `TheoremLib.Attouch_Fast_convergence_of_inertial_dynamics_and_algorithms_with_asymptotic_vanishing_viscosity_2018.items.lem_5`. -/
section
/-! Lemma 5.9. -/
open Filter MeasureTheory
open scoped Topology

/-- A tail version of the standard positive-derivative convergence criterion.

The endpoint is included in the derivative hypothesis because the criterion is
used after moving to a strict interior point of the original domain. -/
theorem tendsto_of_lower_bound_of_pos_deriv_integrable_tail
    (a : ℝ) (w dw : ℝ → ℝ)
    (hdw : ∀ t, a ≤ t → HasDerivAt w (dw t) t)
    (hdw_cont : ContinuousOn dw (Set.Ici a))
    (hlower : ∃ c, ∀ t, a ≤ t → c ≤ w t)
    (hp : IntegrableOn (fun t => max (dw t) 0) (Set.Ioi a)) :
    ∃ l : ℝ, Tendsto w atTop (𝓝 l) := by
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
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro u hu
        rw [Set.uIcc_of_le hst] at hu
        exact hdw u (le_trans hs hu.1)
      · exact hdw_int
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
  have hQlim : Tendsto Q atTop (𝓝 (⨅ t, Q t)) := tendsto_atTop_ciInf hQanti hQbdd
  have hQeq : Q =ᶠ[atTop] q := by
    filter_upwards [eventually_ge_atTop a] with t ht
    simp [Q, max_eq_left ht]
  have hqlim : Tendsto q atTop (𝓝 (⨅ t, Q t)) := hQlim.congr' hQeq
  have hPlim : Tendsto P atTop (𝓝 I) := by
    simpa [P, I] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hp tendsto_id)
  refine ⟨(⨅ t, Q t) + I, ?_⟩
  simpa [q] using hqlim.add hPlim

/-! The elementary weighted Volterra estimate used below.  The proof is kept
local to this item because it is only needed for the scalar argument. -/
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
    have hgIoc : IntegrableOn g (Set.Ioc a T) :=
      hg.mono Set.Ioc_subset_Ioi_self le_rfl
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
        exact hrcont.mul (hBac.continuousOn.mono (by
          simpa [Set.uIcc_of_le hT]))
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
    have hinv : 0 ≤ (α - 1)⁻¹ := (inv_nonneg.mpr hpos.le)
    calc
      (∫ t in a..T, V t) = (α - 1)⁻¹ * ((α - 1) * ∫ t in a..T, V t) := by
        field_simp
      _ ≤ (α - 1)⁻¹ * ∫ t in a..T, g t := mul_le_mul_of_nonneg_left hmul hinv
      _ ≤ (α - 1)⁻¹ * ∫ s in Set.Ioi a, g s := mul_le_mul_of_nonneg_left hg_le hinv
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    ((α - 1)⁻¹ * ∫ s in Set.Ioi a, g s) a hVlocal tendsto_id
  filter_upwards [eventually_ge_atTop a] with T hT
  exact hbound T hT

/-- The integrating-factor estimate underlying Lemma 5.9.

The remaining measure-theoretic step is the Tonelli estimate for the Volterra
majorant obtained below.  Keeping the differential part here makes the exact
tail assumptions and the intended `t ^ α * dw t` calculation explicit. -/
private theorem power_weighted_positive_deriv_integrable
    (a α : ℝ) (w dw ddw g : ℝ → ℝ) (ha : 0 < a) (hα : 1 < α)
    (hdw : ∀ t, a ≤ t → HasDerivAt w (dw t) t)
    (hddw : ∀ t, a ≤ t → HasDerivAt dw (ddw t) t)
    (hddw_cont : ContinuousOn ddw (Set.Ici a))
    (hg : IntegrableOn g (Set.Ioi a))
    (hg_nonneg : ∀ t, t ∈ Set.Ioi a → 0 ≤ g t)
    (hineq : ∀ t, a ≤ t → t * ddw t + α * dw t ≤ g t) :
    IntegrableOn (fun t => max (dw t) 0) (Set.Ioi a) := by
  have hα_tail : -α < -1 := by linarith
  have hpower : IntegrableOn (fun t : ℝ => t ^ (-α)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hα_tail ha
  have hdw_cont : ContinuousOn dw (Set.Ici a) := by
    intro t ht
    exact (hddw t ht).continuousAt.continuousWithinAt
  let D : ℝ → ℝ := fun t => t ^ α * dw t
  have hD_deriv : ∀ t, a ≤ t →
      HasDerivAt D (t ^ (α - 1) * (t * ddw t + α * dw t)) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht
    have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl htpos.ne')).mul (hddw t ht)
    dsimp [D]
    convert h using 1
    have hpow : t ^ (α - 1) * t = t ^ α := by
      calc
        t ^ (α - 1) * t = t ^ (α - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t ^ ((α - 1) + 1) := (Real.rpow_add htpos _ _).symm
        _ = t ^ α := by congr 1 <;> ring
    rw [mul_add, ← mul_assoc, hpow]
    ring
  have hD_ineq : ∀ t, a ≤ t →
      t ^ (α - 1) * (t * ddw t + α * dw t) ≤ t ^ (α - 1) * g t := by
    intro t ht
    exact mul_le_mul_of_nonneg_left (hineq t ht)
      (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ha ht)) _)
  have hpointwise : ∀ t, a ≤ t →
      max (dw t) 0 ≤ (a ^ α * max (dw a) 0) * t ^ (-α) +
        t ^ (-α) * ∫ s in a..t, s ^ (α - 1) * g s := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht
    have hD_int : IntervalIntegrable
        (fun s => s ^ (α - 1) * (s * ddw s + α * dw s)) volume a t := by
      apply ContinuousOn.intervalIntegrable
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      apply ContinuousWithinAt.mul
      · have hpowcont : ContinuousOn (fun x : ℝ => x ^ (α - 1)) (Set.Icc a t) := by
          apply ContinuousOn.rpow_const continuousOn_id
          intro x hx
          exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hx.1))
        rw [Set.uIcc_of_le ht]
        exact hpowcont s hs
      · apply ContinuousWithinAt.add
        · exact continuousWithinAt_id.mul
            ((hddw_cont s hs.1).mono (by
              rw [Set.uIcc_of_le ht]
              intro x hx
              exact hx.1))
        · exact continuousWithinAt_const.mul
            ((hdw_cont s hs.1).mono (by
              rw [Set.uIcc_of_le ht]
              intro x hx
              exact hx.1))
    have hf_int : IntervalIntegrable (fun s => s ^ (α - 1) * g s) volume a t := by
      have hgIoc : IntegrableOn g (Set.Ioc a t) :=
        hg.mono Set.Ioc_subset_Ioi_self le_rfl
      have hgint : IntervalIntegrable g volume a t :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hgIoc
      have hpcont : ContinuousOn (fun s : ℝ => s ^ (α - 1)) (Set.uIcc a t) := by
        apply ContinuousOn.rpow_const continuousOn_id
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact Or.inl (ne_of_gt (lt_of_lt_of_le ha hs.1))
      have hprod := hgint.mul_continuousOn hpcont
      simpa [mul_comm] using hprod
    have hftc :
        (∫ s in a..t, s ^ (α - 1) * (s * ddw s + α * dw s)) = D t - D a := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact hD_deriv s hs.1
      · exact hD_int
    have hint : D t - D a ≤ ∫ s in a..t, s ^ (α - 1) * g s := by
      rw [← hftc]
      apply intervalIntegral.integral_mono_on ht hD_int hf_int
      intro s hs
      exact hD_ineq s hs.1
    -- Dividing this estimate by the positive power `t ^ α` yields the claimed
    -- positive-part bound.
    have hB_nonneg : 0 ≤ ∫ s in a..t, s ^ (α - 1) * g s := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict ht
      have hne : ∀ᵐ s ∂(volume.restrict (Set.Icc a t)), s ≠ a := by
        rw [ae_restrict_iff' measurableSet_Icc]
        rw [ae_iff]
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
        (Real.rpow_nonneg (le_of_lt (lt_trans ha hslt)) _)
        (hg_nonneg s hslt)
    have hC_nonneg : 0 ≤ a ^ α * max (dw a) 0 := by
      exact mul_nonneg (Real.rpow_nonneg ha.le _) (le_max_right _ _)
    have hmain : t ^ α * dw t ≤
        a ^ α * max (dw a) 0 + ∫ s in a..t, s ^ (α - 1) * g s := by
      have hda : a ^ α * dw a ≤ a ^ α * max (dw a) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg ha.le _)
      dsimp [D] at hint
      linarith
    have htpow : 0 < t ^ α := Real.rpow_pos_of_pos htpos _
    have hdw_le : dw t ≤
        (a ^ α * max (dw a) 0 + ∫ s in a..t, s ^ (α - 1) * g s) / t ^ α := by
      apply (le_div_iff₀ htpow).mpr
      simpa [mul_comm] using hmain
    have hnegpow : t ^ (-α) = (t ^ α)⁻¹ := by
      rw [Real.rpow_neg htpos.le]
    have hrhs :
        (a ^ α * max (dw a) 0 + ∫ s in a..t, s ^ (α - 1) * g s) / t ^ α =
          (a ^ α * max (dw a) 0) * t ^ (-α) +
            t ^ (-α) * ∫ s in a..t, s ^ (α - 1) * g s := by
      rw [div_eq_mul_inv, hnegpow]
      ring
    rw [hrhs] at hdw_le
    apply max_le hdw_le
    exact add_nonneg
      (mul_nonneg hC_nonneg (Real.rpow_nonneg htpos.le _))
      (mul_nonneg (Real.rpow_nonneg htpos.le _) hB_nonneg)
  have hV := volterra_weighted_integrable a α g ha hα hg hg_nonneg
  have hCpower : IntegrableOn
      (fun t : ℝ => (a ^ α * max (dw a) 0) * t ^ (-α)) (Set.Ioi a) :=
    hpower.const_mul _
  have hmajor : IntegrableOn
      (fun t : ℝ => (a ^ α * max (dw a) 0) * t ^ (-α) +
        t ^ (-α) * ∫ s in a..t, s ^ (α - 1) * g s) (Set.Ioi a) :=
    hCpower.add hV
  refine Integrable.mono' hmajor ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable
      (fun t ht => ((hdw_cont t (Set.mem_Ici.mpr ht.le)).mono Set.Ioi_subset_Ici_self).max
        continuousWithinAt_const)
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := hpointwise t ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hp

theorem formalized_lem_5 (δ α : ℝ) (w dw ddw g : ℝ → ℝ)
    (hδ : 0 < δ) (hα : 1 < α) (hcont : ContinuousOn w (Set.Ici δ))
    (hdw : ∀ t, δ < t → HasDerivAt w (dw t) t)
    (hddw : ∀ t, δ < t → HasDerivAt dw (ddw t) t)
    (hddw_cont : ContinuousOn ddw (Set.Ici δ))
    (hlower : ∃ c, ∀ t, δ ≤ t → c ≤ w t)
    (hg : IntegrableOn g (Set.Ici δ)) (hg_nonneg : ∀ t, δ ≤ t → 0 ≤ g t)
    (hineq : ∀ t, δ < t → t * ddw t + α * dw t ≤ g t) :
    ∃ l : ℝ, Tendsto w atTop (𝓝 l) := by
  let a : ℝ := δ + 1
  have ha : δ < a := by
    dsimp [a]
    linarith
  have hdw_tail : ∀ t, a ≤ t → HasDerivAt w (dw t) t := by
    intro t ht
    exact hdw t (lt_of_lt_of_le ha ht)
  have hdw_tail_cont : ContinuousOn dw (Set.Ici a) := by
    intro t ht
    exact (hddw t (lt_of_lt_of_le ha ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hc⟩ := hlower
  apply tendsto_of_lower_bound_of_pos_deriv_integrable_tail a w dw hdw_tail hdw_tail_cont
    ⟨c, fun t ht => hc t (le_trans ha.le ht)⟩
  apply power_weighted_positive_deriv_integrable a α w dw ddw g
  · exact lt_trans hδ ha
  · exact hα
  · intro t ht
    exact hdw t (lt_of_lt_of_le ha ht)
  · intro t ht
    exact hddw t (lt_of_lt_of_le ha ht)
  · exact hddw_cont.mono (Set.Ici_subset_Ici.mpr ha.le)
  · exact hg.mono_set (Set.Ioi_subset_Ici ha.le)
  · intro t ht
    exact hg_nonneg t (le_trans ha.le ht.le)
  · intro t ht
    exact hineq t (lt_of_lt_of_le ha ht)
end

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

private theorem gamma_hasDerivAt_on_tail_thm2 (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) t := by
  have hp_ne : ∀ u, t0 ≤ u → p t0 γ u ≠ 0 := by
    intro u hu
    simp [p]
  have hp_deriv : ∀ u, t0 ≤ u →
      HasDerivWithinAt (p t0 γ) (γ u * p t0 γ u) (Set.Ici t0) u := by
    intro u hu
    have hInt : IntervalIntegrable γ MeasureTheory.volume t0 u :=
      (hγ.mono (by
        intro s hs
        have hs' : s ∈ Set.Icc t0 u := by simpa [Set.uIcc_of_le hu] using hs
        exact hs'.1)).intervalIntegrable
    have hprim : HasDerivWithinAt (fun w => ∫ s in t0..w, γ s) (γ u)
        (Set.Ici t0) u := by
      rcases hu.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
          (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..u, γ s)).comp_hasDerivWithinAt u hprim
    have hpexp : HasDerivWithinAt (fun w => Real.exp (∫ s in t0..w, γ s))
        (Real.exp (∫ s in t0..u, γ s) * γ u) (Set.Ici t0) u := by
      simpa only [Function.comp_apply] using hexp
    convert hpexp using 1
    all_goals simp [p]
    all_goals ring
  have hp_cont : ContinuousOn (p t0 γ) (Set.Ici t0) := fun u hu =>
    (hp_deriv u hu).continuousWithinAt
  let f : ℝ → ℝ := fun s => (p t0 γ s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hf_cont : ContinuousOn f (Set.Ici t0) := fun u hu =>
    (hp_cont u hu).inv₀ (hp_ne u hu)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      hH0.mono_set (by intro x hx; exact le_trans ht.le (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      hH0.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
      (Set.Ici t0) t := by
    have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
        (Set.Ici t0) t :=
      (intervalIntegral.integral_hasDerivAt_right (by simp)
        ⟨Set.Ici t0, Ici_mem_nhds ht, hf_cont.aestronglyMeasurable measurableSet_Ici⟩
        (hf_cont.continuousAt (Ici_mem_nhds ht))).hasDerivWithinAt
    exact hderiv.const_sub (F t)
  have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t0) t := by
    apply hprim.congr_of_eventuallyEq hlocal
    simp [T, hTF]
  have hprod := (hp_deriv t ht.le).mul hT
  have hGamma_local : Gamma t0 γ =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => p t0 γ u * T u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change p t0 γ u * ∫ s in Set.Ici u, (p t0 γ s)⁻¹ = p t0 γ u * T u
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF u).symm
  have hGamma_t : Gamma t0 γ t = p t0 γ t * T t := by
    change p t0 γ t * ∫ s in Set.Ici t, (p t0 γ s)⁻¹ = p t0 γ t * T t
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF t).symm
  have hder := hprod.congr_of_eventuallyEq hGamma_local hGamma_t
  have hwithin : HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t := by
    convert hder using 1
    dsimp [f]
    field_simp [hp_ne t ht.le]
    rw [hGamma_t]
    ring
  exact hwithin.hasDerivAt (Ici_mem_nhds ht)

private theorem gamma_continuousOn_thm2 (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) :
    ContinuousOn (Gamma t0 γ) (Set.Ici t0) := by
  have hp_deriv : ∀ u, t0 ≤ u →
      HasDerivWithinAt (p t0 γ) (γ u * p t0 γ u) (Set.Ici t0) u := by
    intro u hu
    have hInt : IntervalIntegrable γ MeasureTheory.volume t0 u :=
      (hγ.mono (by
        intro s hs
        have hs' : s ∈ Set.Icc t0 u := by simpa [Set.uIcc_of_le hu] using hs
        exact hs'.1)).intervalIntegrable
    have hprim : HasDerivWithinAt (fun w => ∫ s in t0..w, γ s) (γ u)
        (Set.Ici t0) u := by
      rcases hu.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
          (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..u, γ s)).comp_hasDerivWithinAt u hprim
    have hpexp : HasDerivWithinAt (fun w => Real.exp (∫ s in t0..w, γ s))
        (Real.exp (∫ s in t0..u, γ s) * γ u) (Set.Ici t0) u := by
      simpa only [Function.comp_apply] using hexp
    convert hpexp using 1
    all_goals simp [p]
    all_goals ring
  have hp_cont : ContinuousOn (p t0 γ) (Set.Ici t0) := fun u hu =>
    (hp_deriv u hu).continuousWithinAt
  let f : ℝ → ℝ := fun s => (p t0 γ s)⁻¹
  have hf : MeasureTheory.IntegrableOn f (Set.Ioi t0) := by
    simpa [f] using ((integrableOn_Ici_iff_integrableOn_Ioi).mp hH0)
  have htail : ContinuousOn (fun u => ∫ s in Set.Ioi u, f s) (Set.Ici t0) :=
    hf.continuousOn_Ici_primitive_Ioi
  apply (hp_cont.mul htail).congr
  intro u hu
  dsimp [Gamma, f]
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]

/-/ A tail convergence criterion using a continuous integrable majorant for
the derivative.  Unlike the imported positive-part criterion, it does not
require continuity of `deriv f`. -/
set_option maxHeartbeats 800000 in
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

/-- The weighted half-primitive estimate used in the second alternative of
Theorem 2.2.  Its hypotheses isolate the measure-theoretic part of the
argument from the differential-equation calculation below. -/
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

/-- The two little-oh conclusions of Theorem 2.2. -/
theorem theorem_2_2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (t0 : ℝ) (γ β : ℝ → ℝ)
    (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (_hβcont : ContinuousOn β (Set.Ici t0)) (hγcont : ContinuousOn γ (Set.Ici t0))
    (_hβ : ∀ t ≥ t0, 0 < β t) (_hγ : ∀ t ≥ t0, 0 ≤ γ t)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-γ t • v t - β t • gradΦ (x t)) (Set.Ici t0) t)
    (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hplus : HGammaBetaPlus t0 γ β) :
    (¬ MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0) →
      ((fun t => Φ (x t) - m) =o[atTop] (fun t => (β t * Gamma t0 γ t ^ 2)⁻¹) ∧
        (fun t => ‖v t‖) =o[atTop] (fun t => (Gamma t0 γ t)⁻¹))) ∧
    ((¬ MeasureTheory.IntegrableOn (fun t => β t * Gamma t0 γ t) (Set.Ici t0)) ∧
      (∀ t ≥ t0, ∃ dβ : ℝ, HasDerivWithinAt β dβ (Set.Ici t0) t ∧
        0 ≤ 2 * γ t * β t + dβ) →
      ((fun t => Φ (x t) - m) =o[atTop] (fun t => (∫ s in Set.Icc t0 t, β s * Gamma t0 γ s)⁻¹) ∧
        (fun t => ‖v t‖ ^ 2) =o[atTop] (fun t => β t / (∫ s in Set.Icc t0 t, β s * Gamma t0 γ s)))) := by
  have hq_int := proposition_1 t0 γ β Φ gradΦ m x v
    hconvex hC1 hmin _hβcont hγcont hgrad hxdiff hvdiff hplus
  rcases hmin with ⟨z, hz, hm⟩
  have hgap : ∀ t, 0 ≤ Φ (x t) - m := by
    intro t
    exact objective_gap_nonneg Φ m z (x t) hz hm
  have hW_nonneg : ∀ t, t0 ≤ t → 0 ≤ W β Φ m x v t := by
    intro t ht
    unfold W
    exact add_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (_hβ t ht).le (hgap t))
  have hGamma_nonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t0 γ t := by
    intro t ht
    unfold Gamma
    exact mul_nonneg (Real.exp_pos _).le
      (MeasureTheory.setIntegral_nonneg_ae measurableSet_Ici
        (Filter.Eventually.of_forall fun s _ =>
          inv_nonneg.mpr (Real.exp_pos _).le))
  have hq_nonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t0 γ t * W β Φ m x v t := by
    intro t ht
    exact mul_nonneg (hGamma_nonneg t ht) (hW_nonneg t ht)
  rcases hplus with ⟨_, hγpos, hβpos, t1, ht1, ρ, hρ, hρineq⟩
  let T : ℝ := max (t0 + 1) (t1 + 1)
  have ht0T : t0 < T := by
    dsimp [T]
    linarith [le_max_left (t0 + 1) (t1 + 1)]
  have ht1T : t1 < T := by
    dsimp [T]
    linarith [le_max_right (t0 + 1) (t1 + 1)]
  have hW_deriv : ∀ t, t0 < t → HasDerivAt β (deriv β t) t →
      HasDerivAt (W β Φ m x v)
        (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) t := by
    intro t ht hβ
    exact W_hasDerivAt γ β Φ gradΦ m x v
      hβ ((hxdiff t ht.le).hasDerivAt (Ici_mem_nhds ht))
      ((hvdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)) (hgrad (x t))
  have hβ_tail {t : ℝ} (ht : T ≤ t) : HasDerivAt β (deriv β t) t := by
    obtain ⟨dβ, hdβ, _⟩ := hρineq t (ht1T.le.trans ht)
    have hd := hdβ.hasDerivAt (Ici_mem_nhds (ht0T.trans_le ht))
    rwa [hd.deriv]
  have hK_deriv_le : ∀ t, T ≤ t →
      deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) t ≤
        Gamma t0 γ t * W β Φ m x v t := by
    intro t ht
    have ht0 : t0 < t := lt_of_lt_of_le ht0T ht
    have ht1 : t1 ≤ t := le_trans ht1T.le ht
    have hG := gamma_hasDerivAt_on_tail_thm2 t0 γ hγcont hH0 ht0
    have hW := hW_deriv t ht0 (hβ_tail ht)
    have hd := ((hG.pow 2).mul hW).deriv
    have hGpos : 0 < Gamma t0 γ t := gamma_pos_on_tail_thm2 t0 γ hH0 ht0.le
    have hbpos : 0 < β t := hβpos t ht0.le
    obtain ⟨dβ, hdβ, hcoef⟩ := hρineq t ht1
    rw [← (hdβ.hasDerivAt (Ici_mem_nhds ht0)).deriv] at hcoef
    have hgap' := hgap t
    rw [show W β Φ m x v t = (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) from rfl] at hd ⊢
    norm_num at hd
    have hd' : deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) t =
        2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) *
            ((1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m)) +
          Gamma t0 γ t ^ 2 * (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) := by
      convert hd using 1; ring
    rw [hd']
    have hcoefmul := mul_le_mul_of_nonneg_left hcoef hGpos.le
    have hmech :
        2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) *
            ((1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m)) +
          Gamma t0 γ t ^ 2 * (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) +
          Gamma t0 γ t * ‖v t‖ ^ 2 =
        (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * β t +
          Gamma t0 γ t ^ 2 * deriv β t) * (Φ (x t) - m) := by
      ring
    have hgapcoef :
        (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * β t +
          Gamma t0 γ t ^ 2 * deriv β t) * (Φ (x t) - m) ≤
          Gamma t0 γ t * β t * (Φ (x t) - m) := by
      nlinarith [mul_nonneg hGpos.le (mul_nonneg hρ.le (mul_nonneg hbpos.le hgap'))]
    nlinarith [sq_nonneg ‖v t‖]
  let K : ℝ → ℝ := fun t => Gamma t0 γ t ^ 2 * W β Φ m x v t
  let q : ℝ → ℝ := fun t => Gamma t0 γ t * W β Φ m x v t
  let dK : ℝ → ℝ := fun t =>
    2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * W β Φ m x v t +
      Gamma t0 γ t ^ 2 * (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m))
  have hK_deriv : ∀ t, T ≤ t → HasDerivAt K (dK t) t := by
    intro t ht
    have ht0 : t0 < t := lt_of_lt_of_le ht0T ht
    have hraw := ((gamma_hasDerivAt_on_tail_thm2 t0 γ hγcont hH0 ht0).pow 2).mul
      (hW_deriv t ht0 (hβ_tail ht))
    simpa [K, dK] using hraw
  have hK_nonneg : ∀ t, T ≤ t → 0 ≤ K t := by
    intro t ht
    dsimp [K]
    exact mul_nonneg (sq_nonneg _) (hW_nonneg t (ht0T.le.trans ht))
  have hq_nonneg_tail : ∀ t, T ≤ t → 0 ≤ q t := by
    intro t ht
    dsimp [q]
    exact mul_nonneg (gamma_pos_on_tail_thm2 t0 γ hH0 (ht0T.le.trans ht)).le
      (hW_nonneg t (ht0T.le.trans ht))
  have hq_cont : ContinuousOn q (Set.Ici T) := by
    intro t ht
    have ht0 : t0 < t := lt_of_lt_of_le ht0T ht
    dsimp [q]
    exact ((gamma_hasDerivAt_on_tail_thm2 t0 γ hγcont hH0 ht0).continuousAt.mul
      (hW_deriv t ht0 (hβ_tail ht)).continuousAt).continuousWithinAt
  have hq_int_tail : MeasureTheory.IntegrableOn q (Set.Ici T) := by
    simpa [q] using hq_int.mono_set (Set.Ici_subset_Ici.mpr ht0T.le)
  have hK_deriv_le' : ∀ t, T ≤ t → dK t ≤ q t := by
    intro t ht
    rw [← (hK_deriv t ht).deriv]
    simpa [K, q] using hK_deriv_le t ht
  obtain ⟨L, hKlim⟩ :=
    tendsto_of_nonneg_of_hasDerivAt_le_continuous_integrable_tail_thm2 T K dK q hK_deriv hq_cont
      hK_deriv_le' hq_nonneg_tail hK_nonneg hq_int_tail
  constructor
  · intro hInv
    have hL_nonneg : 0 ≤ L := by
      apply ge_of_tendsto hKlim
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hK_nonneg t ht
    have hL : L = 0 := by
      by_contra hLzero
      have hLpos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hLzero)
      have hnear : ∀ᶠ t in atTop, L / 2 < K t :=
        hKlim.eventually (lt_mem_nhds (by linarith))
      rcases Filter.eventually_atTop.mp hnear with ⟨S0, hS0⟩
      let S : ℝ := max T S0
      have hTS : T ≤ S := le_max_left _ _
      have hS0S : S0 ≤ S := le_max_right _ _
      have hGamma_cont : ContinuousOn (Gamma t0 γ) (Set.Ici t0) :=
        gamma_continuousOn_thm2 t0 γ hγcont hH0
      have hinv_cont : ContinuousOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0) := by
        intro t ht
        exact (hGamma_cont t ht).inv₀
          (ne_of_gt (gamma_pos_on_tail_thm2 t0 γ hH0 ht))
      have htail : MeasureTheory.IntegrableOn q (Set.Ici S) :=
        hq_int.mono_set (Set.Ici_subset_Ici.mpr (ht0T.le.trans hTS))
      have hdom : ∀ t, S ≤ t → (L / 2) * (Gamma t0 γ t)⁻¹ ≤ q t := by
        intro t ht
        have htT : T ≤ t := hTS.trans ht
        have hGpos : 0 < Gamma t0 γ t :=
          gamma_pos_on_tail_thm2 t0 γ hH0 (ht0T.le.trans htT)
        have hKlower : L / 2 ≤ K t := (hS0 t (hS0S.trans ht)).le
        have hmul := mul_le_mul_of_nonneg_right hKlower (inv_nonneg.mpr hGpos.le)
        have hrewrite : (Gamma t0 γ t ^ 2 * W β Φ m x v t) * (Gamma t0 γ t)⁻¹ =
            Gamma t0 γ t * W β Φ m x v t := by
          field_simp [ne_of_gt hGpos]
        simpa [K, q, hrewrite] using hmul
      have hInt : MeasureTheory.IntegrableOn (fun t => (Gamma t0 γ t)⁻¹) (Set.Ici t0) :=
        integrableOn_Ici_of_tail_lower_bound_thm2
          (fun t => (Gamma t0 γ t)⁻¹) q (ht0T.le.trans hTS) (by linarith)
          (hinv_cont.mono (by intro t ht; exact ht.1))
          (hinv_cont.mono (Set.Ici_subset_Ici.mpr (ht0T.le.trans hTS)))
          (fun t ht => inv_nonneg.mpr
            (gamma_pos_on_tail_thm2 t0 γ hH0 ht).le)
          (fun t ht => hq_nonneg t ((ht0T.le.trans hTS).trans ht)) htail hdom
      exact hInv hInt
    have hKzero : Tendsto K atTop (nhds 0) := by simpa [hL] using hKlim
    have hgapprod : Tendsto (fun t => β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m))
        atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [eventually_ge_atTop t0] with t ht
        exact mul_nonneg (mul_nonneg (_hβ t ht).le (sq_nonneg _)) (hgap t)
      · filter_upwards [eventually_ge_atTop t0] with t ht
        have hmain : 0 ≤ (1 / 2) * ‖v t‖ ^ 2 :=
          mul_nonneg (by norm_num) (sq_nonneg _)
        have hterm : β t * (Φ (x t) - m) ≤
            (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) :=
          le_add_of_nonneg_left hmain
        have hmul := mul_le_mul_of_nonneg_left hterm (sq_nonneg (Gamma t0 γ t))
        convert hmul using 1; dsimp [K]; ring
      · exact hKzero
    have hvelsq : Tendsto (fun t => (Gamma t0 γ t * ‖v t‖) ^ 2) atTop (nhds 0) := by
      have hbound : ∀ᶠ t in atTop, (Gamma t0 γ t * ‖v t‖) ^ 2 ≤ 2 * K t := by
        filter_upwards [eventually_ge_atTop t0] with t ht
        have hbg : 0 ≤ β t * (Φ (x t) - m) :=
          mul_nonneg (_hβ t ht).le (hgap t)
        have hmul : 0 ≤ (2 * Gamma t0 γ t ^ 2) * (β t * (Φ (x t) - m)) :=
          mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hbg
        change (Gamma t0 γ t * ‖v t‖) ^ 2 ≤
          2 * (Gamma t0 γ t ^ 2 * ((1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m)))
        nlinarith
      apply squeeze_zero'
      · exact Filter.Eventually.of_forall fun t => sq_nonneg _
      · exact hbound
      · simpa using hKzero.const_mul 2
    have hvelprod : Tendsto (fun t => Gamma t0 γ t * ‖v t‖) atTop (nhds 0) := by
      have hsqrt : Tendsto (fun t => Real.sqrt ((Gamma t0 γ t * ‖v t‖) ^ 2)) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hvelsq)
      apply hsqrt.congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
      exact mul_nonneg (hGamma_nonneg t ht) (norm_nonneg _)
    constructor
    · have hden_ne : ∀ᶠ t in atTop, (β t * Gamma t0 γ t ^ 2)⁻¹ = 0 → Φ (x t) - m = 0 := by
        filter_upwards [eventually_ge_atTop t0] with t ht hzero
        have hne : β t * Gamma t0 γ t ^ 2 ≠ 0 := by
          exact mul_ne_zero (ne_of_gt (_hβ t ht)) (pow_ne_zero _
            (ne_of_gt (gamma_pos_on_tail_thm2 t0 γ hH0 ht)))
        exact False.elim (hne (inv_eq_zero.mp hzero))
      refine (Asymptotics.isLittleO_iff_tendsto' hden_ne).2 ?_
      apply hgapprod.congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      field_simp [ne_of_gt (_hβ t ht), ne_of_gt (gamma_pos_on_tail_thm2 t0 γ hH0 ht)]
    · have hden_ne : ∀ᶠ t in atTop, (Gamma t0 γ t)⁻¹ = 0 → ‖v t‖ = 0 := by
        filter_upwards [eventually_ge_atTop t0] with t ht hzero
        have hne : Gamma t0 γ t ≠ 0 := ne_of_gt (gamma_pos_on_tail_thm2 t0 γ hH0 ht)
        exact False.elim (hne (inv_eq_zero.mp hzero))
      refine (Asymptotics.isLittleO_iff_tendsto' hden_ne).2 ?_
      apply hvelprod.congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      field_simp [ne_of_gt (gamma_pos_on_tail_thm2 t0 γ hH0 ht)]
  · rintro ⟨hWeight, hcoef⟩
    let V : ℝ → ℝ := fun t => W β Φ m x v t / β t
    have hβAt {t : ℝ} (ht : t0 < t) : HasDerivAt β (deriv β t) t := by
      obtain ⟨dβ, hdβ, _⟩ := hcoef t ht.le
      have hd := hdβ.hasDerivAt (Ici_mem_nhds ht)
      rwa [hd.deriv]
    have hV_deriv : ∀ t, t0 < t →
        HasDerivAt V (-((2 * γ t * β t + deriv β t) / (2 * β t ^ 2)) * ‖v t‖ ^ 2) t := by
      intro t ht
      have hraw := (hW_deriv t ht (hβAt ht)).div (hβAt ht) (ne_of_gt (_hβ t ht.le))
      have heq : -((2 * γ t * β t + deriv β t) / (2 * β t ^ 2)) * ‖v t‖ ^ 2 =
          ((-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) * β t -
            W β Φ m x v t * deriv β t) / β t ^ 2 := by
        rw [show W β Φ m x v t = (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) by rfl]
        field_simp [ne_of_gt (_hβ t ht.le)]
        ring
      simpa [V, heq] using hraw
    have hV_anti : AntitoneOn V (Set.Ici t0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
      · intro t ht
        have hv := (hvdiff t ht).continuousWithinAt
        have hx := (hxdiff t ht).continuousWithinAt
        have hΦ := (hgrad (x t)).hasFDerivAt.continuousAt.comp_continuousWithinAt hx
        have hβ := _hβcont t ht
        exact ((continuousWithinAt_const.mul (hv.norm.pow 2)).add
          (hβ.mul (hΦ.sub continuousWithinAt_const))).div hβ (ne_of_gt (_hβ t ht))
      · intro t ht
        have ht' : t0 < t := by simpa only [interior_Ici] using ht
        exact (hV_deriv t ht').differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t0 < t := by simpa only [interior_Ici] using ht
        rw [(hV_deriv t ht').deriv]
        have hden : 0 < 2 * β t ^ 2 := by
          nlinarith [sq_pos_of_pos (_hβ t ht'.le)]
        obtain ⟨dβ, hdβ, hnum⟩ := hcoef t ht'.le
        rw [← (hdβ.hasDerivAt (Ici_mem_nhds ht')).deriv] at hnum
        have hfrac : 0 ≤ (2 * γ t * β t + deriv β t) / (2 * β t ^ 2) :=
          div_nonneg hnum hden.le
        have hmul : 0 ≤
            ((2 * γ t * β t + deriv β t) / (2 * β t ^ 2)) * ‖v t‖ ^ 2 :=
          mul_nonneg hfrac (sq_nonneg _)
        simpa [neg_mul] using neg_nonpos.mpr hmul
    let w : ℝ → ℝ := fun t => β t * Gamma t0 γ t
    have hw_cont : ContinuousOn w (Set.Ici t0) :=
      _hβcont.mul (gamma_continuousOn_thm2 t0 γ hγcont hH0)
    have hw_nonneg : ∀ t, t0 ≤ t → 0 ≤ w t := by
      intro t ht
      exact mul_nonneg (_hβ t ht).le
        (gamma_pos_on_tail_thm2 t0 γ hH0 ht).le
    have hV_nonneg : ∀ t, t0 ≤ t → 0 ≤ V t := by
      intro t ht
      exact div_nonneg (hW_nonneg t ht) (_hβ t ht).le
    have hfactor : ∀ t, t0 ≤ t →
        w t * V t = Gamma t0 γ t * W β Φ m x v t := by
      intro t ht
      dsimp [w, V]
      field_simp [ne_of_gt (_hβ t ht)]
    have hcore := tendsto_antitone_mul_primitive_zero_thm2 t0 w V
      (fun t => Gamma t0 γ t * W β Φ m x v t) hw_cont hw_nonneg hWeight
      hV_nonneg hV_anti hfactor hq_int
    have hU_atTop := hcore.1
    have hVU := hcore.2
    have hU_nonneg : ∀ t, t0 ≤ t → 0 ≤ ∫ s in t0..t, w s := by
      intro t ht
      apply intervalIntegral.integral_nonneg ht
      intro s hs
      exact hw_nonneg s hs.1
    have hgap_prod : Tendsto (fun t => (Φ (x t) - m) * (∫ s in t0..t, w s))
        atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [eventually_ge_atTop t0] with t ht
        exact mul_nonneg (hgap t) (hU_nonneg t ht)
      · filter_upwards [eventually_ge_atTop t0] with t ht
        have hVexpand : V t = ‖v t‖ ^ 2 / (2 * β t) + (Φ (x t) - m) := by
          dsimp [V, W]
          field_simp [ne_of_gt (_hβ t ht)]
        change (Φ (x t) - m) * (∫ s in t0..t, w s) ≤
          V t * (∫ s in t0..t, w s)
        rw [hVexpand]
        have hleft : 0 ≤ ‖v t‖ ^ 2 / (2 * β t) :=
          div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (_hβ t ht).le)
        nlinarith [hU_nonneg t ht]
      · exact hVU
    have hvel_prod : Tendsto (fun t => (‖v t‖ ^ 2 / β t) * (∫ s in t0..t, w s))
        atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [eventually_ge_atTop t0] with t ht
        exact mul_nonneg (div_nonneg (sq_nonneg _) (_hβ t ht).le) (hU_nonneg t ht)
      · filter_upwards [eventually_ge_atTop t0] with t ht
        have hVexpand : V t = ‖v t‖ ^ 2 / (2 * β t) + (Φ (x t) - m) := by
          dsimp [V, W]
          field_simp [ne_of_gt (_hβ t ht)]
        change (‖v t‖ ^ 2 / β t) * (∫ s in t0..t, w s) ≤
          2 * (V t * (∫ s in t0..t, w s))
        rw [hVexpand]
        have hpos : 0 < β t := _hβ t ht
        have hU : 0 ≤ ∫ s in t0..t, w s := hU_nonneg t ht
        have hG : 0 ≤ Φ (x t) - m := hgap t
        have hident : 2 * (V t * (∫ s in t0..t, w s)) -
            (‖v t‖ ^ 2 / β t) * (∫ s in t0..t, w s) =
            2 * (Φ (x t) - m) * (∫ s in t0..t, w s) := by
          rw [hVexpand]
          field_simp [ne_of_gt hpos]
          ring
        nlinarith [mul_nonneg hG hU]
      · simpa using hVU.const_mul 2
    have hU_eq : ∀ᶠ t in atTop,
        (∫ s in Set.Icc t0 t, β s * Gamma t0 γ s) = ∫ s in t0..t, w s := by
      filter_upwards [eventually_ge_atTop t0] with t ht
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    constructor
    · refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
      · filter_upwards [hU_atTop.eventually (eventually_gt_atTop (0 : ℝ)), hU_eq]
          with t hpos heq hzero
        exact False.elim (ne_of_gt hpos (by
          rw [← heq]
          exact inv_eq_zero.mp hzero))
      · apply hgap_prod.congr'
        filter_upwards [hU_eq,
          hU_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with t heq hpos
        rw [heq, div_inv_eq_mul]
    · refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
      · filter_upwards [hU_eq,
          hU_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          eventually_ge_atTop t0] with t heq hpos ht hzero
        have hne : β t / (∫ s in t0..t, w s) ≠ 0 :=
          div_ne_zero (ne_of_gt (_hβ t ht)) (ne_of_gt hpos)
        exact False.elim (hne (by simpa [heq] using hzero))
      · apply hvel_prod.congr'
        filter_upwards [hU_eq,
          hU_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          eventually_ge_atTop t0] with t heq hpos ht
        rw [heq]
        field_simp [ne_of_gt hpos, ne_of_gt (_hβ t ht)]

end AttouchChbaniRiahi2019
