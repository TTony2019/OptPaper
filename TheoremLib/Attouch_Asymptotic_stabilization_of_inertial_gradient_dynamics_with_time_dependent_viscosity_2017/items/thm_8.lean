import Mathlib
import Foundation.Optimization.Argmin
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_4

open Filter

/-- The minimum specified by a nonempty minimizer set is a global lower bound. -/
theorem thm_8_gap_nonneg {H : Type*} (Phi : H → ℝ) (S : Set H) (minimum : ℝ)
    (hmin : S = Optimization.argminSet Phi) (hS : S.Nonempty)
    (hminimum : ∀ z ∈ S, Phi z = minimum) :
    ∀ z : H, 0 ≤ Phi z - minimum := by
  intro z
  rcases hS with ⟨z₀, hz₀⟩
  have hz₀min : z₀ ∈ Optimization.argminSet Phi := by
    rw [← hmin]
    exact hz₀
  have hlower : Phi z₀ ≤ Phi z := hz₀min z
  rw [hminimum z₀ hz₀] at hlower
  linarith

/-- The kernel in Theorem 5.3 is nonnegative on the physical half-line. -/
theorem thm_8_lambda_nonneg (t₀ : ℝ) (p q r Λ : ℝ → ℝ)
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hΛ : ∀ t ≥ t₀, Λ t = r t / p t * Real.exp (∫ s in t₀..t, q s / p s) *
      ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) :
    ∀ t ≥ t₀, 0 ≤ Λ t := by
  intro t ht
  rw [hΛ t ht]
  apply mul_nonneg
  · exact mul_nonneg (div_nonneg (hpos t ht).2.le (hpos t ht).1.le) (Real.exp_pos _).le
  · apply MeasureTheory.integral_nonneg
    intro s
    by_cases hts : t ≤ s
    · simp [hts, (Real.exp_pos _).le]
    · simp [hts]

/-- The damping coefficient produced by the time change is nonnegative. -/
theorem thm_8_time_change_gamma_nonneg (t₀ : ℝ) (p q r τ : ℝ → ℝ)
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hK1 : ∀ t ≥ t₀,
      0 ≤ 2 * q t * r t - deriv p t * r t + p t * deriv r t) :
    ∀ s, t₀ ≤ τ s →
      0 ≤ (2 * q (τ s) * r (τ s) - deriv p (τ s) * r (τ s) +
        p (τ s) * deriv r (τ s)) /
        (2 * Real.sqrt (p (τ s)) * (r (τ s)) ^ (3 / 2 : ℝ)) := by
  intro s hs
  apply div_nonneg
  · exact hK1 (τ s) hs
  · have hp : 0 < p (τ s) := (hpos (τ s) hs).1
    have hr : 0 < r (τ s) := (hpos (τ s) hs).2
    positivity

/-- The clock speed is continuous on the physical half-line. -/
private theorem thm_8_clock_speed_continuousOn (t₀ : ℝ) (p r : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t) :
    ContinuousOn (fun t => Real.sqrt (r t / p t)) (Set.Ici t₀) := by
  exact ((hrC1.continuousOn.div hpC1.continuousOn
    (fun t ht => (hpos t ht).1.ne')).sqrt)

/-- Positivity of the clock speed, used when inverting the time change. -/
private theorem thm_8_clock_speed_pos (t₀ : ℝ) (p r : ℝ → ℝ)
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t) :
    ∀ t ≥ t₀, 0 < Real.sqrt (r t / p t) := by
  intro t ht
  exact Real.sqrt_pos.2 (div_pos (hpos t ht).2 (hpos t ht).1)

/-- Fundamental theorem of calculus for the clock on its open domain. -/
private theorem thm_8_clock_primitive_hasDerivAt (t₀ : ℝ) (p r : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun v => ∫ u in t₀..v, Real.sqrt (r u / p u))
      (Real.sqrt (r t / p t)) t := by
  let speed : ℝ → ℝ := fun u => Real.sqrt (r u / p u)
  have hspeed : ContinuousOn speed (Set.Ici t₀) :=
    thm_8_clock_speed_continuousOn t₀ p r hpC1 hrC1 hpos
  have hint : IntervalIntegrable speed MeasureTheory.volume t₀ t := by
    apply ContinuousOn.intervalIntegrable_of_Icc (le_of_lt ht)
    exact hspeed.mono (fun u hu => hu.1)
  have hmeas : StronglyMeasurableAtFilter speed (nhds t) MeasureTheory.volume := by
    exact (hspeed.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter
      isOpen_Ioi t ht
  have hcont : ContinuousAt speed t := hspeed.continuousAt (Ici_mem_nhds ht)
  simpa [speed] using intervalIntegral.integral_hasDerivAt_right hint hmeas hcont

/-- Positivity of the clock speed makes its primitive strictly increasing. -/
private theorem thm_8_clock_primitive_strictMonoOn (t₀ : ℝ) (p r : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t) :
    StrictMonoOn (fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)) (Set.Ici t₀) := by
  let speed : ℝ → ℝ := fun u => Real.sqrt (r u / p u)
  have hspeed : ContinuousOn speed (Set.Ici t₀) :=
    thm_8_clock_speed_continuousOn t₀ p r hpC1 hrC1 hpos
  have hspeed_pos : ∀ t ≥ t₀, 0 < speed t := by
    intro t ht
    exact thm_8_clock_speed_pos t₀ p r hpos t ht
  intro a ha b hb hab
  have hab_int : IntervalIntegrable speed MeasureTheory.volume t₀ a := by
    apply ContinuousOn.intervalIntegrable_of_Icc ha
    exact hspeed.mono (fun u hu => hu.1)
  have hab_int' : IntervalIntegrable speed MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hab)
    exact hspeed.mono (fun u hu => ha.trans hu.1)
  have hpos_int : 0 < ∫ u in a..b, speed u := by
    apply intervalIntegral.integral_pos hab
    · exact hspeed.mono (fun u hu => ha.trans hu.1)
    · intro u hu
      exact (hspeed_pos u (ha.trans (le_of_lt hu.1))).le
    · exact ⟨a, ⟨le_rfl, (le_of_lt hab)⟩, hspeed_pos a ha⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals hab_int hab_int'
  dsimp [speed] at hadd hpos_int ⊢
  linarith

/-- The clock is cofinal precisely because its positive speed is not
integrable on the physical half-line. -/
private theorem thm_8_clock_primitive_tendsto_atTop (t₀ : ℝ) (p r : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hK2 : ¬ MeasureTheory.IntegrableOn (fun t => Real.sqrt (r t / p t)) (Set.Ici t₀)) :
    Filter.Tendsto (fun t => ∫ u in t₀..t, Real.sqrt (r u / p u))
      Filter.atTop Filter.atTop := by
  let speed : ℝ → ℝ := fun t => Real.sqrt (r t / p t)
  have hspeed : ContinuousOn speed (Set.Ici t₀) :=
    thm_8_clock_speed_continuousOn t₀ p r hpC1 hrC1 hpos
  have hspeed_nonneg : ∀ t ≥ t₀, 0 ≤ speed t := fun t ht =>
    (thm_8_clock_speed_pos t₀ p r hpos t ht).le
  have hmono : ∀ ⦃a b : ℝ⦄, t₀ ≤ a → a ≤ b →
      (∫ u in t₀..a, speed u) ≤ ∫ u in t₀..b, speed u := by
    intro a b ha hab
    have hprefix : IntervalIntegrable speed MeasureTheory.volume t₀ a := by
      apply ContinuousOn.intervalIntegrable_of_Icc ha
      exact hspeed.mono (fun u hu => hu.1)
    have htail : IntervalIntegrable speed MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      exact hspeed.mono (fun u hu => ha.trans hu.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hprefix htail
    have htail_nonneg : 0 ≤ ∫ u in a..b, speed u := by
      apply intervalIntegral.integral_nonneg hab
      intro u hu
      exact hspeed_nonneg u (ha.trans hu.1)
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro C
  by_contra hC
  push Not at hC
  have hbound : ∀ t ≥ t₀, (∫ u in t₀..t, speed u) < C := by
    intro t ht
    obtain ⟨u, htu, huC⟩ := hC t
    exact lt_of_le_of_lt (hmono ht htu) huC
  have hlocal : ∀ T : ℝ, MeasureTheory.IntegrableOn speed (Set.Ioc t₀ T) := by
    intro T
    by_cases hT : t₀ ≤ T
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      apply ContinuousOn.intervalIntegrable
      exact hspeed.mono (by
        intro u hu
        simpa [min_eq_left hT] using hu.1)
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
      exact MeasureTheory.integrableOn_empty
  have hIoi : MeasureTheory.IntegrableOn speed (Set.Ioi t₀) := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C t₀ hlocal
      Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with T hT
    calc
      (∫ t in t₀..T, ‖speed t‖) = ∫ t in t₀..T, speed t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        have ht₀ : t₀ ≤ t := by
          rw [Set.uIoc_of_le hT] at ht
          exact ht.1.le
        exact Real.norm_of_nonneg (hspeed_nonneg t ht₀)
      _ ≤ C := (hbound T hT).le
  exact hK2 ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi)

/-- The cofinal strictly increasing clock has a right inverse on its physical
half-line.  This isolates the order-theoretic part of the time rescaling. -/
private theorem thm_8_clock_inverse_spec (t₀ : ℝ) (p r : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hK2 : ¬ MeasureTheory.IntegrableOn (fun t => Real.sqrt (r t / p t)) (Set.Ici t₀)) :
    ∃ τ : ℝ → ℝ,
      (∀ s ≥ 0, t₀ ≤ τ s ∧ (∫ u in t₀..τ s, Real.sqrt (r u / p u)) = s) ∧
      (∀ t ≥ t₀, τ (∫ u in t₀..t, Real.sqrt (r u / p u)) = t) := by
  let clock : ℝ → ℝ := fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)
  let speed : ℝ → ℝ := fun t => Real.sqrt (r t / p t)
  have hspeed : ContinuousOn speed (Set.Ici t₀) :=
    thm_8_clock_speed_continuousOn t₀ p r hpC1 hrC1 hpos
  have hstrict : StrictMonoOn clock (Set.Ici t₀) :=
    thm_8_clock_primitive_strictMonoOn t₀ p r hpC1 hrC1 hpos
  have htend : Filter.Tendsto clock Filter.atTop Filter.atTop :=
    thm_8_clock_primitive_tendsto_atTop t₀ p r hpC1 hrC1 hpos hK2
  have hzero : clock t₀ = 0 := by simp [clock]
  have hsurj : ∀ s ≥ 0, ∃ t ≥ t₀, clock t = s := by
    intro s hs
    obtain ⟨B, hB₀, hBs⟩ :=
      ((Filter.eventually_ge_atTop t₀).and (htend.eventually_gt_atTop s)).exists
    have hspeedInt : MeasureTheory.IntegrableOn speed (Set.Icc t₀ B) :=
      (hspeed.mono (fun _ hu => hu.1)).integrableOn_Icc
    have hspeedInt' : MeasureTheory.IntegrableOn speed (Set.uIcc t₀ B) := by
      rwa [Set.uIcc_of_le hB₀]
    have hcontIcc : ContinuousOn clock (Set.Icc t₀ B) := by
      change ContinuousOn (fun t => ∫ u in t₀..t, speed u) (Set.Icc t₀ B)
      rw [← Set.uIcc_of_le hB₀]
      exact intervalIntegral.continuousOn_primitive_interval hspeedInt'
    obtain ⟨t, ht, hclock⟩ := intermediate_value_Icc hB₀ hcontIcc ⟨by simpa [hzero] using hs, hBs.le⟩
    exact ⟨t, ht.1, hclock⟩
  let τ : ℝ → ℝ := fun s => if hs : 0 ≤ s then Classical.choose (hsurj s hs) else t₀
  have hτ : ∀ s ≥ 0, t₀ ≤ τ s ∧ clock (τ s) = s := by
    intro s hs
    simp only [τ, dif_pos hs]
    exact Classical.choose_spec (hsurj s hs)
  refine ⟨τ, hτ, ?_⟩
  intro t ht
  have hclock_nonneg : 0 ≤ clock t := by
    apply intervalIntegral.integral_nonneg ht
    intro u hu
    exact (thm_8_clock_speed_pos t₀ p r hpos u hu.1).le
  obtain ⟨hτlower, hτclock⟩ := hτ (clock t) hclock_nonneg
  apply hstrict.injOn hτlower ht
  exact hτclock

/-- The selected inverse sends the origin of the rescaled clock back to the
physical initial time. -/
private theorem thm_8_clock_inverse_zero (t₀ : ℝ) (p r τ : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hτ : ∀ s ≥ 0, t₀ ≤ τ s ∧
      (∫ u in t₀..τ s, Real.sqrt (r u / p u)) = s) :
    τ 0 = t₀ := by
  obtain ⟨hτge, hτclock⟩ := hτ 0 le_rfl
  have hstrict : StrictMonoOn
      (fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)) (Set.Ici t₀) :=
    thm_8_clock_primitive_strictMonoOn t₀ p r hpC1 hrC1 hpos
  apply hstrict.injOn hτge (by simp)
  simpa using hτclock

/-- On nonnegative clock times, the selected inverse is strictly increasing. -/
private theorem thm_8_clock_inverse_strictMonoOn (t₀ : ℝ) (p r τ : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hτ : ∀ s ≥ 0, t₀ ≤ τ s ∧
      (∫ u in t₀..τ s, Real.sqrt (r u / p u)) = s) :
    StrictMonoOn τ (Set.Ici 0) := by
  have hstrict : StrictMonoOn
      (fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)) (Set.Ici t₀) :=
    thm_8_clock_primitive_strictMonoOn t₀ p r hpC1 hrC1 hpos
  intro a ha b hb hab
  obtain ⟨hτa, hτa_clock⟩ := hτ a ha
  obtain ⟨hτb, hτb_clock⟩ := hτ b hb
  by_contra hnot
  have hba : τ b ≤ τ a := le_of_not_gt hnot
  have hclock_ba :
      (∫ u in t₀..τ b, Real.sqrt (r u / p u)) ≤
        ∫ u in t₀..τ a, Real.sqrt (r u / p u) :=
    hstrict.monotoneOn hτb hτa hba
  linarith

/-- Differentiability of the selected clock inverse on the strict rescaled
tail.  The proof first recovers continuity from strict monotonicity and the
surjectivity encoded by the right-inverse specification. -/
private theorem thm_8_clock_inverse_deriv (t₀ : ℝ) (p r τ : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hτ : ∀ s ≥ 0, t₀ ≤ τ s ∧
      (∫ u in t₀..τ s, Real.sqrt (r u / p u)) = s)
    (hleft : ∀ t ≥ t₀,
      τ (∫ u in t₀..t, Real.sqrt (r u / p u)) = t)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt τ (Real.sqrt (p (τ s) / r (τ s))) s := by
  let clock : ℝ → ℝ := fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)
  have hclock_strict : StrictMonoOn clock (Set.Ici t₀) :=
    thm_8_clock_primitive_strictMonoOn t₀ p r hpC1 hrC1 hpos
  obtain ⟨hτge, hτclock⟩ := hτ s hs.le
  have hτgt : t₀ < τ s := by
    by_contra hnot
    have hle : τ s ≤ t₀ := le_of_not_gt hnot
    have heq : τ s = t₀ := le_antisymm hle hτge
    rw [heq] at hτclock
    exact (ne_of_gt hs) (by simpa [clock] using hτclock.symm)
  have hτstrict : StrictMonoOn τ (Set.Ici 0) :=
    thm_8_clock_inverse_strictMonoOn t₀ p r τ hpC1 hrC1 hpos hτ
  have himage : Set.Ioi t₀ ⊆ τ '' Set.Ioi 0 := by
    intro t ht
    change t₀ < t at ht
    have hclock_pos : 0 < clock t := by
      have hlt := hclock_strict (by simp) (by exact le_of_lt ht) ht
      simpa [clock] using hlt
    refine ⟨clock t, hclock_pos, ?_⟩
    simpa [clock] using hleft t (le_of_lt ht)
  have hτcont : ContinuousAt τ s := by
    apply (hτstrict.mono Set.Ioi_subset_Ici_self).continuousAt_of_image_mem_nhds
      (Ioi_mem_nhds hs)
    exact Filter.mem_of_superset (Ioi_mem_nhds hτgt) himage
  have hclock_deriv : HasDerivAt clock (Real.sqrt (r (τ s) / p (τ s))) (τ s) := by
    simpa [clock] using thm_8_clock_primitive_hasDerivAt t₀ p r hpC1 hrC1 hpos hτgt
  have hspeed_ne : Real.sqrt (r (τ s) / p (τ s)) ≠ 0 := by
    exact ne_of_gt (thm_8_clock_speed_pos t₀ p r hpos (τ s) hτge)
  have hlocal : ∀ᶠ u in nhds s, clock (τ u) = u := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    simpa [clock] using (hτ u hu.le).2
  have hderiv := hclock_deriv.of_local_left_inverse hτcont hspeed_ne hlocal
  have hp : 0 < p (τ s) := (hpos (τ s) hτge).1
  have hr : 0 < r (τ s) := (hpos (τ s) hτge).2
  have hleft_pos : 0 < (Real.sqrt (r (τ s) / p (τ s)))⁻¹ := by positivity
  have hright_pos : 0 < Real.sqrt (p (τ s) / r (τ s)) := by positivity
  have hleft_sq : (Real.sqrt (r (τ s) / p (τ s)))⁻¹ ^ 2 = p (τ s) / r (τ s) := by
    rw [inv_pow, Real.sq_sqrt (div_nonneg hr.le hp.le)]
    field_simp
  have hright_sq : Real.sqrt (p (τ s) / r (τ s)) ^ 2 = p (τ s) / r (τ s) :=
    Real.sq_sqrt (div_nonneg hp.le hr.le)
  have hinv : (Real.sqrt (r (τ s) / p (τ s)))⁻¹ =
      Real.sqrt (p (τ s) / r (τ s)) := by
    nlinarith
  simpa [hinv] using hderiv

/-- On the strict clock tail the derivative of the inverse clock is itself
continuously differentiable.  This is deliberately a local statement: the
selected inverse need not have a two-sided derivative at the initial clock
time. -/
private theorem thm_8_clock_inverse_deriv_deriv (t₀ : ℝ) (p r τ : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hτ : ∀ s ≥ 0, t₀ ≤ τ s ∧
      (∫ u in t₀..τ s, Real.sqrt (r u / p u)) = s)
    (hleft : ∀ t ≥ t₀,
      τ (∫ u in t₀..t, Real.sqrt (r u / p u)) = t)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv τ)
      ((deriv p (τ s) * r (τ s) - p (τ s) * deriv r (τ s)) /
        (2 * (r (τ s)) ^ 2)) s := by
  have hτs : t₀ ≤ τ s := (hτ s hs.le).1
  have hτgt : t₀ < τ s := by
    by_contra hnot
    have heq : τ s = t₀ := le_antisymm (le_of_not_gt hnot) hτs
    have hclock := (hτ s hs.le).2
    rw [heq] at hclock
    exact (ne_of_gt hs) (by simpa using hclock.symm)
  have hτ' := thm_8_clock_inverse_deriv t₀ p r τ hpC1 hrC1 hpos hτ hleft hs
  have hp' : HasDerivAt p (deriv p (τ s)) (τ s) :=
    ((hpC1.contDiffAt (Ici_mem_nhds hτgt)).differentiableAt (by norm_num)).hasDerivAt
  have hr' : HasDerivAt r (deriv r (τ s)) (τ s) :=
    ((hrC1.contDiffAt (Ici_mem_nhds hτgt)).differentiableAt (by norm_num)).hasDerivAt
  have hp_pos : 0 < p (τ s) := (hpos (τ s) hτs).1
  have hr_pos : 0 < r (τ s) := (hpos (τ s) hτs).2
  have hquot : HasDerivAt (fun u => p (τ u) / r (τ u))
      (((deriv p (τ s) * Real.sqrt (p (τ s) / r (τ s))) * r (τ s) -
        p (τ s) * (deriv r (τ s) * Real.sqrt (p (τ s) / r (τ s)))) /
        r (τ s) ^ 2) s := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      (hp'.scomp s hτ').div (hr'.scomp s hτ') hr_pos.ne'
  have hroot := hquot.sqrt (ne_of_gt (div_pos hp_pos hr_pos))
  have hroot' : HasDerivAt (fun u => Real.sqrt (p (τ u) / r (τ u)))
      ((deriv p (τ s) * r (τ s) - p (τ s) * deriv r (τ s)) /
        (2 * (r (τ s)) ^ 2)) s := by
    convert hroot using 1
    field_simp [hp_pos.ne', hr_pos.ne']
  apply hroot'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with u hu
  exact (thm_8_clock_inverse_deriv t₀ p r τ hpC1 hrC1 hpos hτ hleft hu).deriv

/-- The second order chain rule needed after the clock change.  The statement
is deliberately local, since neither factor is assumed differentiable on the
other side of the initial time. -/
private theorem thm_8_deriv_deriv_comp_clock {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (t₀ : ℝ) (x : ℝ → H) (τ : ℝ → ℝ)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hτ : ∀ s > 0, HasDerivAt τ (deriv τ s) s)
    (hτ₂ : ∀ s > 0, HasDerivAt (deriv τ) (deriv (deriv τ) s) s)
    (hτrange : ∀ s > 0, t₀ < τ s)
    {s : ℝ} (hs : 0 < s) (hτs : t₀ < τ s) :
    deriv (deriv (x ∘ τ)) s =
      (deriv τ s)^2 • deriv (deriv x) (τ s) +
        deriv (deriv τ) s • deriv x (τ s) := by
  have hx' : HasDerivAt x (deriv x (τ s)) (τ s) :=
    ((hx.contDiffAt (Ici_mem_nhds hτs)).differentiableAt (by norm_num)).hasDerivAt
  have hx'' : HasDerivAt (deriv x) (deriv (deriv x) (τ s)) (τ s) :=
    ((((hx.contDiffAt (Ici_mem_nhds hτs)).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasDerivAt)
  have hτ' := hτ s hs
  have hfirst : ∀ᶠ u in nhds s, deriv (x ∘ τ) u =
      deriv τ u • deriv x (τ u) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have huτ : t₀ < τ u := hτrange u hu
    have hxu : HasDerivAt x (deriv x (τ u)) (τ u) :=
      ((hx.contDiffAt (Ici_mem_nhds huτ)).differentiableAt (by norm_num)).hasDerivAt
    exact (hxu.scomp u (hτ u hu)).deriv
  have hprod := (hτ₂ s hs).smul (hx''.scomp s hτ')
  have hfirst' : deriv (x ∘ τ) =ᶠ[nhds s]
      fun u => deriv τ u • deriv x (τ u) := hfirst
  have hcomp : HasDerivAt (deriv (x ∘ τ))
      (deriv τ s • deriv τ s • deriv (deriv x) (τ s) +
        deriv (deriv τ) s • deriv x (τ s)) s := by
    apply hfirst'.hasDerivAt_iff.mpr
    simpa only [Function.comp_apply] using hprod
  simpa only [smul_smul, pow_two] using hcomp.deriv

/-- The equation obtained from the general second order equation by the local
clock change. -/
private theorem thm_8_transformed_ode_tail {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (t₀ : ℝ) (p q r τ γ : ℝ → ℝ) (x : ℝ → H)
    (gradPhi : H → H) (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hgeneral : ∀ t > t₀,
      p t • deriv (deriv x) t + q t • deriv x t + r t • gradPhi (x t) = 0)
    (hτ : ∀ s > 0, HasDerivAt τ (Real.sqrt (p (τ s) / r (τ s))) s)
    (hτ₂ : ∀ s > 0, HasDerivAt (deriv τ)
      ((deriv p (τ s) * r (τ s) - p (τ s) * deriv r (τ s)) /
        (2 * r (τ s)^2)) s)
    (hτrange : ∀ s > 0, t₀ < τ s)
    (hγ : ∀ s > 0, γ s =
      (2 * q (τ s) * r (τ s) - deriv p (τ s) * r (τ s) + p (τ s) * deriv r (τ s)) /
        (2 * Real.sqrt (p (τ s)) * r (τ s) ^ (3 / 2 : ℝ))) :
    ∀ s > 0, deriv (deriv (x ∘ τ)) s + γ s • deriv (x ∘ τ) s +
      gradPhi ((x ∘ τ) s) = 0 := by
  intro s hs
  have hT : t₀ ≤ τ s := (hτrange s hs).le
  rcases hpos (τ s) hT with ⟨hp, hr⟩
  have hchain := thm_8_deriv_deriv_comp_clock t₀ x τ hx
    (fun u hu => by
      have hu' := hτ u hu
      rw [← hu'.deriv] at hu'
      exact hu')
    (fun u hu => by
      have hu' := hτ₂ u hu
      rw [← hu'.deriv] at hu'
      exact hu') hτrange hs (hτrange s hs)
  have hfirst : deriv (x ∘ τ) s = deriv τ s • deriv x (τ s) := by
    have hx' : HasDerivAt x (deriv x (τ s)) (τ s) :=
      ((hx.contDiffAt (Ici_mem_nhds (hτrange s hs))).differentiableAt (by norm_num)).hasDerivAt
    simpa [(hτ s hs).deriv] using (hx'.scomp s (hτ s hs)).deriv
  have hsq : (deriv τ s)^2 = p (τ s) / r (τ s) := by
    rw [(hτ s hs).deriv]
    exact Real.sq_sqrt (div_nonneg hp.le hr.le)
  have hrpow : r (τ s) ^ (3 / 2 : ℝ) = r (τ s) * Real.sqrt (r (τ s)) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hcoef : deriv (deriv τ) s + γ s * deriv τ s = q (τ s) / r (τ s) := by
    rw [(hτ₂ s hs).deriv, hγ s hs, (hτ s hs).deriv, Real.sqrt_div hp.le, hrpow]
    have hsp : 0 < Real.sqrt (p (τ s)) := Real.sqrt_pos.2 hp
    have hsr : 0 < Real.sqrt (r (τ s)) := Real.sqrt_pos.2 hr
    field_simp
    rw [Real.sq_sqrt hr.le]
    ring
  have hnorm : (p (τ s) / r (τ s)) • deriv (deriv x) (τ s) +
      (q (τ s) / r (τ s)) • deriv x (τ s) + gradPhi (x (τ s)) = 0 := by
    have hg := congrArg (fun z : H => (r (τ s))⁻¹ • z) (hgeneral (τ s) (hτrange s hs))
    simpa [smul_add, smul_smul, div_eq_mul_inv, mul_comm, hr.ne'] using hg
  rw [hchain, hfirst, hsq]
  simp only [Function.comp_apply, smul_smul]
  calc
    (p (τ s) / r (τ s)) • deriv (deriv x) (τ s) + deriv (deriv τ) s • deriv x (τ s) +
        (γ s * deriv τ s) • deriv x (τ s) + gradPhi (x (τ s)) =
      (p (τ s) / r (τ s)) • deriv (deriv x) (τ s) +
        (deriv (deriv τ) s + γ s * deriv τ s) • deriv x (τ s) +
          gradPhi (x (τ s)) := by module
    _ = 0 := by rw [hcoef]; exact hnorm

/-- Finite change of variables along a strictly positive portion of the
inverse clock.  The continuity assumption on `deriv τ` is deliberately kept
explicit: differentiability pointwise alone is not enough for the FTC step. -/
private theorem thm_8_intervalIntegral_comp_clock (t₀ : ℝ) (τ F : ℝ → ℝ) {a b : ℝ}
    (hF : ContinuousOn F (Set.Ioi t₀))
    (hτderiv : ∀ s > 0, HasDerivAt τ (deriv τ s) s)
    (hτderiv_cont : ContinuousOn (deriv τ) (Set.Icc a b))
    (hτmono : MonotoneOn τ (Set.Icc a b))
    (hτrange : ∀ s > 0, t₀ < τ s)
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ s in a..b, F (τ s) * deriv τ s) = ∫ t in τ a..τ b, F t := by
  let G : ℝ → ℝ := fun s => ∫ t in τ a..τ s, F t
  have hGderiv : ∀ s ∈ Set.Icc a b,
      HasDerivAt G (F (τ s) * deriv τ s) s := by
    intro s hs
    have hspos : 0 < s := ha.trans_le hs.1
    have hτs : t₀ < τ s := hτrange s hspos
    have hFcont : ContinuousAt F (τ s) := hF.continuousAt (Ioi_mem_nhds hτs)
    have hFint : IntervalIntegrable F MeasureTheory.volume (τ a) (τ s) := by
      apply ContinuousOn.intervalIntegrable_of_Icc
      · exact hτmono ⟨le_rfl, hab⟩ hs hs.1
      · exact hF.mono (fun _ hu => (hτrange a ha).trans_le hu.1)
    have hFmeas : StronglyMeasurableAtFilter F (nhds (τ s)) MeasureTheory.volume := by
      exact hF.stronglyMeasurableAtFilter isOpen_Ioi (τ s) hτs
    have hprim : HasDerivAt (fun z => ∫ t in τ a..z, F t) (F (τ s)) (τ s) :=
      intervalIntegral.integral_hasDerivAt_right hFint hFmeas hFcont
    simpa [G, mul_comm] using hprim.scomp s (hτderiv s hspos)
  have hGcont : ContinuousOn G (Set.Icc a b) := by
    intro s hs
    exact (hGderiv s hs).continuousAt.continuousWithinAt
  have hintegrable : IntervalIntegrable (fun s => F (τ s) * deriv τ s)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply ContinuousOn.mul
    · apply hF.comp'
        (fun s hs => (hτderiv s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
      intro s hs
      exact hτrange s (ha.trans_le hs.1)
    · exact hτderiv_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hGcont
    (fun s hs => (hGderiv s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt) hintegrable
  simpa [G] using hftc

/-- The integrating-factor weighted improper tail has the usual scalar ODE
on every strict physical tail.  This is Proposition 2.1 specialized to the
coefficient `q / p`; exposing the strict derivative is useful for the clock
change in Theorem 5.3. -/
theorem thm_8_exp_tail_hasDerivAt (t₀ : ℝ) (p q : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hqcont : ContinuousOn q (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t)
    (hqnonneg : ∀ t ≥ t₀, 0 ≤ q t)
    (hL0 : MeasureTheory.IntegrableOn
      (fun t => Real.exp (-(∫ u in t₀..t, q u / p u))) (Set.Ici t₀)) :
    ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt
        (fun v => Real.exp (∫ u in t₀..v, q u / p u) *
          ∫ s, if v ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0)
        ((q t / p t) *
          (Real.exp (∫ u in t₀..t, q u / p u) *
            ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) - 1) t := by
  intro t ht
  let b : ℝ → ℝ := fun u => q u / p u
  let A : ℝ → ℝ := fun u => ∫ s in t₀..u, b s
  let f : ℝ → ℝ := fun u => Real.exp (-A u)
  let T : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hb : ContinuousOn b (Set.Ici t₀) :=
    hqcont.div hpC1.continuousOn (fun u hu => (hpos u hu).ne')
  have hA (u : ℝ) (hu : t₀ < u) : HasDerivAt A (b u) u :=
    intervalIntegral.integral_hasDerivAt_right
      ((hb.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hu.le)
      ⟨Set.Ici t₀, Ici_mem_nhds hu, hb.aestronglyMeasurable measurableSet_Ici⟩
      (hb.continuousAt (Ici_mem_nhds hu))
  have hf : ContinuousOn f (Set.Ioi t₀) := by
    intro u hu
    have hd : HasDerivAt f (Real.exp (-A u) * -(b u)) u := by
      change HasDerivAt (Real.exp ∘ (-A)) (Real.exp ((-A) u) * -(b u)) u
      exact (Real.hasDerivAt_exp ((-A) u)).comp u (hA u hu).neg
    exact hd.continuousAt.continuousWithinAt
  have hlocal : T =ᶠ[nhds t] fun u => T t - ∫ s in t..u, f s := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' (a := t) (b := u)
      (hL0.mono_set (fun s hs => Set.mem_Ici.mpr (ht.le.trans (Set.mem_Ioi.mp hs).le)))
      (hL0.mono_set (fun s hs => Set.mem_Ici.mpr ((Set.mem_Ioi.mp hu).le.trans (Set.mem_Ioi.mp hs).le)))
    change T t - T u = ∫ s in t..u, f s at hsub
    linarith
  have hTf : HasDerivAt T (-f t) t := by
    have hd : HasDerivAt (fun u => ∫ s in t..u, f s) (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (by simp)
        ⟨Set.Ioi t₀, Ioi_mem_nhds ht, hf.aestronglyMeasurable measurableSet_Ioi⟩
        (hf.continuousAt (Ioi_mem_nhds ht))
    exact (hd.const_sub (T t)).congr_of_eventuallyEq hlocal
  have htail (u : ℝ) : (∫ s, if u ≤ s then f s else 0) = T u := by
    change (∫ s, (Set.Ici u).indicator f s) = _
    rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi]
  change HasDerivAt (fun v => Real.exp (A v) * ∫ s, if v ≤ s then f s else 0)
    (b t * (Real.exp (A t) * ∫ s, if t ≤ s then f s else 0) - 1) t
  simp only [htail]
  have hd := ((Real.hasDerivAt_exp (A t)).comp t (hA t ht)).mul hTf
  convert hd using 1
  have hprod : Real.exp (A t) * f t = 1 := by simp [f, ← Real.exp_add]
  change _ = Real.exp (A t) * b t * T t + Real.exp (A t) * (-f t)
  linear_combination hprod



/-- Product-rule form of the physical kernel derivative.  Keeping the
improper-tail factor intact makes this suitable for the clock change. -/
private theorem thm_8_lambda_hasDerivAt (t₀ : ℝ) (p q r Λ : ℝ → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hΛ : ∀ t ≥ t₀, Λ t = r t / p t *
      (Real.exp (∫ u in t₀..t, q u / p u) *
        ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0))
    (htail : ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt
        (fun v => Real.exp (∫ u in t₀..v, q u / p u) *
          ∫ s, if v ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0)
        ((q t / p t) *
          (Real.exp (∫ u in t₀..t, q u / p u) *
            ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) - 1) t) :
    ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt Λ
        (((deriv r t * p t - r t * deriv p t) / p t ^ 2) *
          (Real.exp (∫ u in t₀..t, q u / p u) *
            ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) +
          (r t / p t) *
            ((q t / p t) *
              (Real.exp (∫ u in t₀..t, q u / p u) *
                ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) - 1)) t := by
  intro t ht
  have hpderiv : HasDerivAt p (deriv p t) t :=
    (hpC1.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
  have hrderiv : HasDerivAt r (deriv r t) t :=
    (hrC1.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
  have hpne : p t ≠ 0 := (hpos t ht.le).1.ne'
  have hquot := hrderiv.div hpderiv hpne
  have hprod := hquot.mul (htail ht)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [eventually_ge_nhds ht] with v hv
  simpa using hΛ v hv

/-- The weighted energy is nonnegative when the cross-term coefficient is
between zero and one. -/
private theorem thm_8_weighted_energy_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v w : H) (G k gap : ℝ) (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1)
    (hgap : 0 ≤ gap) :
    0 ≤ G ^ 2 * (‖v‖ ^ 2 / 2 + gap) +
      k * G * inner ℝ v w + k * (‖w‖ ^ 2 / 2) := by
  have hid : ‖G • v + k • w‖ ^ 2 =
      G ^ 2 * ‖v‖ ^ 2 + 2 * G * k * inner ℝ v w + k ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hsq := sq_nonneg ‖G • v + k • w‖
  have hrest : 0 ≤ k * (1 - k) * ‖w‖ ^ 2 :=
    mul_nonneg (mul_nonneg hk₀ (sub_nonneg.mpr hk₁)) (sq_nonneg _)
  have hpot : 0 ≤ G ^ 2 * gap := mul_nonneg (sq_nonneg _) hgap
  rw [hid] at hsq
  linarith only [hsq, hrest, hpot]

private theorem thm_8_convex_first_order {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ)
    (hPhi : Differentiable ℝ Phi) (hc : ConvexOn ℝ Set.univ Phi) (u z : H) :
    Phi u - Phi z ≤ inner ℝ (gradient Phi u) (u - z) := by
  let L : ℝ →ₗ[ℝ] H := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (z - u)
  let A : ℝ →ᵃ[ℝ] H := ⟨fun t => t • (z - u) + u, L, by
    intro a b
    change (b + a) • (z - u) + u = b • (z - u) + (a • (z - u) + u)
    rw [add_smul]
    abel⟩
  have hline : ConvexOn ℝ Set.univ (fun t : ℝ => Phi (t • (z - u) + u)) := by
    simpa [Function.comp_def, A] using hc.comp_affineMap A
  have hd : HasDerivAt (fun t : ℝ => Phi (t • (z - u) + u))
      (inner ℝ (gradient Phi u) (z - u)) 0 := by
    have ha : HasDerivAt (fun t : ℝ => t • (z - u) + u) (z - u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - u)).add_const u
    have houter : HasFDerivAt Phi (fderiv ℝ Phi u) ((fun t : ℝ => t • (z - u) + u) 0) := by
      simpa using (hPhi u).hasFDerivAt
    have h := houter.comp_hasDerivAt 0 ha
    simpa [Function.comp_def, (hPhi u).hasGradientAt.fderiv_apply] using h
  have h := hline.le_slope_of_hasDerivAt (x := 0) (y := 1)
    (Set.mem_univ _) (Set.mem_univ _) zero_lt_one hd
  simp [slope_def_field] at h
  rw [inner_sub_right] at h ⊢
  linarith

private theorem thm_8_antitone_tail {a : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ t ≥ a, HasDerivAt f (f' t) t) (hn : ∀ t ≥ a, f' t ≤ 0) :
    AntitoneOn f (Set.Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun t ht => (hd t (Set.mem_Ioi.mp ht).le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(hd t (Set.mem_Ioi.mp ht).le).deriv]
    exact hn t (Set.mem_Ioi.mp ht).le

private theorem thm_8_integrable_tail {a : ℝ} {f : ℝ → ℝ} (C : ℝ)
    (hc : ContinuousOn f (Set.Ici a)) (hn : ∀ t ≥ a, 0 ≤ f t)
    (hb : ∀ b ≥ a, (∫ t in a..b, f t) ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a ?_
    Filter.tendsto_id ?_
  · intro b
    change MeasureTheory.IntegrableOn f (Set.Ioc a b)
    by_cases hab : a ≤ b
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (hc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hab
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hab)]
      exact MeasureTheory.integrableOn_empty
  · filter_upwards [eventually_ge_atTop a] with b hab
    change (∫ t in a..b, ‖f t‖) ≤ C
    refine (le_of_eq ?_).trans (hb b hab)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact Real.norm_of_nonneg (hn t ht.1)

private theorem thm_8_weighted_primitive_top {d : ℝ} {L : ℝ → ℝ}
    (hL : ContinuousOn L (Set.Ici d)) (hLn : ∀ t ≥ d, 0 ≤ L t)
    (hInf : ¬ MeasureTheory.IntegrableOn L (Set.Ici d)) :
    Tendsto (fun t => ∫ u in d..t, L u) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro C
  by_contra! hbound
  have hb (b : ℝ) (hb : d ≤ b) : (∫ u in d..b, L u) ≤ C := by
    obtain ⟨c, hbc, hc⟩ := hbound b
    have hnon : 0 ≤ ∫ u in b..c, L u :=
      intervalIntegral.integral_nonneg hbc (fun t ht => hLn t (hb.trans ht.1))
    have hI (u v : ℝ) (hu : d ≤ u) (hv : u ≤ v) :
        IntervalIntegrable L MeasureTheory.volume u v :=
      (hL.mono (fun _ ht => hu.trans ht.1)).intervalIntegrable_of_Icc hv
    linarith only [intervalIntegral.integral_add_adjacent_intervals (hI d b le_rfl hb)
      (hI b c hb hbc), hnon, hc]
  exact hInf (thm_8_integrable_tail C hL hLn hb)

/-- An integrable, nonnegative weighted energy that decreases on a tail
decays faster than the reciprocal of the accumulated weight. -/
private theorem thm_8_weighted_decay {d a : ℝ} {L E : ℝ → ℝ} (hda : d ≤ a)
    (hL : ContinuousOn L (Set.Ici d)) (hLn : ∀ t ≥ d, 0 ≤ L t)
    (hEn : ∀ t ≥ a, 0 ≤ E t) (hE : AntitoneOn E (Set.Ici a))
    (hInt : MeasureTheory.IntegrableOn (fun t => L t * E t) (Set.Ici a))
    (hInf : ¬ MeasureTheory.IntegrableOn L (Set.Ici d)) :
    Tendsto (fun t => E t * ∫ u in d..t, L u) atTop (nhds 0) := by
  let F : ℝ → ℝ := fun t => ∫ u in d..t, L u
  let I : ℝ → ℝ := fun t => ∫ u in Set.Ioi t, L u * E u
  have hLI (b c : ℝ) (hb : d ≤ b) (hc : b ≤ c) :
      IntervalIntegrable L MeasureTheory.volume b c :=
    (hL.mono (fun _ ht => hb.trans ht.1)).intervalIntegrable_of_Icc hc
  have hFstep (b c : ℝ) (hb : d ≤ b) (hc : b ≤ c) :
      F b + (∫ u in b..c, L u) = F c :=
    intervalIntegral.integral_add_adjacent_intervals (hLI d b le_rfl hb) (hLI b c hb hc)
  have hFtop : Tendsto F atTop atTop := thm_8_weighted_primitive_top hL hLn hInf
  have htail (b : ℝ) (hb : a ≤ b) :
      MeasureTheory.IntegrableOn (fun t => L t * E t) (Set.Ioi b) :=
    hInt.mono_set (fun _ ht => hb.trans (Set.mem_Ioi.mp ht).le)
  have hdiff (b c : ℝ) (hb : a ≤ b) (hc : a ≤ c) :
      I b - I c = ∫ u in b..c, L u * E u :=
    intervalIntegral.integral_Ioi_sub_Ioi' (htail b hb) (htail c hc)
  have hItop : Tendsto I atTop (nhds 0) := by
    have h := tendsto_const_nhds (x := I a) |>.sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a (htail a le_rfl) tendsto_id)
    rw [show I a - (∫ t in Set.Ioi a, L t * E t) = 0 from sub_self _] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop a] with t ht
    change I a - (∫ u in a..t, L u * E u) = I t
    linarith only [hdiff a t le_rfl ht]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, hab, hIb⟩ :=
    ((eventually_ge_atTop a).and (hItop.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2))).exists
  obtain ⟨c, hbc, hFc⟩ :=
    ((eventually_ge_atTop b).and (hFtop.eventually_ge_atTop (2 * F b))).exists
  refine ⟨c, fun t ht => ?_⟩
  have hbt := hbc.trans ht
  have hat := hab.trans hbt
  have hdt := hda.trans hat
  have hFt : 0 ≤ F t := intervalIntegral.integral_nonneg hdt (fun u hu => hLn u hu.1)
  have hFbt : 2 * F b ≤ F t := by
    have hint : 0 ≤ ∫ u in c..t, L u :=
      intervalIntegral.integral_nonneg ht (fun u hu => hLn u ((hda.trans (hab.trans hbc)).trans hu.1))
    linarith only [hFc, hint, hFstep c t (hda.trans (hab.trans hbc)) ht]
  have hIt : 0 ≤ I t := by
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro u hu
    have h := hat.trans (Set.mem_Ioi.mp hu).le
    exact mul_nonneg (hLn u (hda.trans h)) (hEn u h)
  have hI : IntervalIntegrable (fun u => L u * E u) MeasureTheory.volume b t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt]
    exact hInt.mono_set (fun _ hu => hab.trans hu.1.le)
  have hbnd := intervalIntegral.integral_mono_on hbt ((hLI b t (hda.trans hab) hbt).const_mul (E t)) hI
    (fun u hu => by
      rw [mul_comm (L u)]
      exact mul_le_mul_of_nonneg_right (hE (hab.trans hu.1) hat hu.2)
        (hLn u ((hda.trans hab).trans hu.1)))
  rw [intervalIntegral.integral_const_mul, ← hdiff b t hab hat] at hbnd
  have hhalf : F t / 2 ≤ ∫ u in b..t, L u := by
    linarith only [hFbt, hFstep b t (hda.trans hab) hbt]
  have hmul := mul_le_mul_of_nonneg_left hhalf (hEn t hat)
  change dist (E t * F t) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hEn t hat) hFt)]
  linarith only [hmul, hbnd, hIb, hIt]

set_option maxHeartbeats 1000000 in
/-- Theorem 5.3 transfers asymptotic stabilization through time rescaling. -/
theorem thm_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (p q r Λ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ)
    (hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀)) (hqcont : ContinuousOn q (Set.Ici t₀))
    (hrC1 : ContDiffOn ℝ 1 r (Set.Ici t₀))
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hqnonneg : ∀ t ≥ t₀, 0 ≤ q t)
    (hK1 : MonotoneOn
      (fun t => Real.exp (2 * ∫ u in t₀..t, q u / p u) * (r t / p t)) (Set.Ici t₀))
    (hK2 : (∫⁻ t in Set.Ici t₀, ENNReal.ofReal (Real.sqrt (r t / p t))) = ⊤)
    (hL0 : MeasureTheory.IntegrableOn
      (fun t => Real.exp (-(∫ u in t₀..t, q u / p u))) (Set.Ici t₀))
    (hL1plus : ∃ t₁ ≥ t₀, ∃ (m : ℝ), m < 3 ∧
      AntitoneOn
        (fun t => Real.exp (2 * ∫ u in t₀..t, q u / p u) * (r t / p t) *
          (∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) ^ m)
        (Set.Ici t₁))
    (hx : IsGeneralSecondOrderGradientTrajectory t₀ p q r Phi x)
    (hPhi : ContDiff ℝ 1 Phi)
    (hgradPhi : ∀ B : Set H, Bornology.IsBounded B →
      ∃ C : NNReal, LipschitzOnWith C (gradient Phi) B)
    (hconvex : ConvexOn ℝ Set.univ Phi) (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hΛ : ∀ t ≥ t₀, Λ t = r t / p t * Real.exp (∫ s in t₀..t, q s / p s) *
      ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) :
    let gap := fun t => Phi (x t) - Phi xbar
    let speed := fun t => ‖derivWithin x (Set.Ici t₀) t‖
    MeasureTheory.IntegrableOn (fun t => Λ t * gap t) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => p t / r t * Λ t * speed t ^ 2) (Set.Ici t₀) ∧
    (((∫⁻ t in Set.Ici t₀, ENNReal.ofReal (Λ t)) = ⊤) →
      Filter.Tendsto (fun t => gap t * ∫ s in t₀..t, Λ s) atTop (nhds 0) ∧
      Filter.Tendsto (fun t => speed t * Real.sqrt ((p t / r t) * (∫ s in t₀..t, Λ s))) atTop (nhds 0) ∧
      ∃ z ∈ Optimization.argminSet Phi,
        (∀ f : H →L[ℝ] ℝ, Filter.Tendsto (fun t => f (x t)) atTop (nhds (f z))) ∧
        (((interior (Optimization.argminSet Phi)).Nonempty ∨ (∀ w, Phi (-w) = Phi w)) →
          Filter.Tendsto x atTop (nhds z))) := by
  have hxC2 := hx.2.2.2.1
  have hgeneral (t : ℝ) (ht : t₀ < t) :
      p t • deriv (deriv x) t + q t • deriv x t + r t • gradient Phi (x t) = 0 := by
    have heq := (hx.2.2.2.2.2 t ht.le).2
    have hv : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hv.deriv_eq, hv.eq_of_nhds] at heq
    exact heq
  have hK2not : ¬ MeasureTheory.IntegrableOn (fun t => Real.sqrt (r t / p t)) (Set.Ici t₀) := by
    intro hi
    have hfinite := hi.hasFiniteIntegral
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm] at hfinite
    have hle := MeasureTheory.lintegral_mono (μ := MeasureTheory.volume.restrict (Set.Ici t₀))
      (fun t => Real.ofReal_le_enorm (Real.sqrt (r t / p t)))
    rw [hK2] at hle
    exact (not_lt_of_ge hle) hfinite
  have hΛ_nonneg : ∀ t ≥ t₀, 0 ≤ Λ t :=
    thm_8_lambda_nonneg t₀ p q r Λ hpos hΛ

  have hclock_pos : ∀ t ≥ t₀, 0 < Real.sqrt (r t / p t) :=
    thm_8_clock_speed_pos t₀ p r hpos
  have hclock_deriv : ∀ t > t₀,
      HasDerivAt (fun v => ∫ u in t₀..v, Real.sqrt (r u / p u))
        (Real.sqrt (r t / p t)) t := by
    intro t ht
    exact thm_8_clock_primitive_hasDerivAt t₀ p r hpC1 hrC1 hpos ht
  have hclock_strict : StrictMonoOn
      (fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)) (Set.Ici t₀) :=
    thm_8_clock_primitive_strictMonoOn t₀ p r hpC1 hrC1 hpos
  have hclock_tendsto : Filter.Tendsto
      (fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)) Filter.atTop Filter.atTop :=
    thm_8_clock_primitive_tendsto_atTop t₀ p r hpC1 hrC1 hpos hK2not
  obtain ⟨τ, hτright, hτleft⟩ :=
    thm_8_clock_inverse_spec t₀ p r hpC1 hrC1 hpos hK2not
  have hτzero : τ 0 = t₀ :=
    thm_8_clock_inverse_zero t₀ p r τ hpC1 hrC1 hpos hτright
  have hτstrict : StrictMonoOn τ (Set.Ici 0) :=
    thm_8_clock_inverse_strictMonoOn t₀ p r τ hpC1 hrC1 hpos hτright
  have hτderiv : ∀ s > 0,
      HasDerivAt τ (Real.sqrt (p (τ s) / r (τ s))) s := by
    intro s hs
    exact thm_8_clock_inverse_deriv t₀ p r τ hpC1 hrC1 hpos hτright hτleft hs
  have hτderiv₂ : ∀ s > 0, HasDerivAt (deriv τ)
      ((deriv p (τ s) * r (τ s) - p (τ s) * deriv r (τ s)) /
        (2 * (r (τ s)) ^ 2)) s := by
    intro s hs
    exact thm_8_clock_inverse_deriv_deriv t₀ p r τ hpC1 hrC1 hpos
      hτright hτleft hs
  let y : ℝ → H := x ∘ τ
  let γ : ℝ → ℝ := fun s =>
    (2 * q (τ s) * r (τ s) - deriv p (τ s) * r (τ s) + p (τ s) * deriv r (τ s)) /
      (2 * Real.sqrt (p (τ s)) * r (τ s) ^ (3 / 2 : ℝ))
  have hτrange : ∀ s > 0, t₀ < τ s := by
    intro s hs
    have hle : t₀ ≤ τ s := (hτright s hs.le).1
    by_contra hnot
    have heq : τ s = t₀ := le_antisymm (le_of_not_gt hnot) hle
    have hclock := (hτright s hs.le).2
    rw [heq] at hclock
    exact (ne_of_gt hs) (by simpa using hclock.symm)
  have htransformed : ∀ s > 0,
      deriv (deriv y) s + γ s • deriv y s + gradient Phi (y s) = 0 := by
    simpa [y, γ] using thm_8_transformed_ode_tail t₀ p q r τ γ x (gradient Phi) hxC2 hpos
      hgeneral hτderiv hτderiv₂ hτrange (by intro s hs; rfl)
  have htailKernel : ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt
        (fun v => Real.exp (∫ u in t₀..v, q u / p u) *
          ∫ s, if v ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0)
        ((q t / p t) *
          (Real.exp (∫ u in t₀..t, q u / p u) *
            ∫ s, if t ≤ s then Real.exp (-(∫ u in t₀..s, q u / p u)) else 0) - 1) t := by
    intro t ht
    exact thm_8_exp_tail_hasDerivAt t₀ p q hpC1 hqcont
      (fun u hu => (hpos u hu).1) hqnonneg hL0 ht
  have hΛderiv : ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt Λ
        (((deriv r t * p t - r t * deriv p t) / p t ^ 2) *
          (Real.exp (∫ u in t₀..t, q u / p u) *
            ∫ z, if t ≤ z then Real.exp (-(∫ u in t₀..z, q u / p u)) else 0) +
          (r t / p t) *
            ((q t / p t) *
              (Real.exp (∫ u in t₀..t, q u / p u) *
                ∫ z, if t ≤ z then Real.exp (-(∫ u in t₀..z, q u / p u)) else 0) - 1)) t := by
    intro t ht
    apply thm_8_lambda_hasDerivAt t₀ p q r Λ hpC1 hrC1 hpos
      (fun u hu => by rw [hΛ u hu]; ring) htailKernel ht
  have hK1deriv (t : ℝ) (ht : t₀ < t) :
      0 ≤ 2 * q t * r t - deriv p t * r t + p t * deriv r t := by
    let b := fun u => q u / p u
    let A := fun u => ∫ s in t₀..u, b s
    have hb : ContinuousOn b (Set.Ici t₀) :=
      hqcont.div hpC1.continuousOn (fun u hu => (hpos u hu).1.ne')
    have ha : HasDerivAt A (b t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hb.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
        ⟨Set.Ici t₀, Ici_mem_nhds ht, hb.aestronglyMeasurable measurableSet_Ici⟩
        (hb.continuousAt (Ici_mem_nhds ht))
    have hp := ((hpC1.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hr := ((hrC1.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hq := hr.div hp (hpos t ht.le).1.ne'
    have he := (Real.hasDerivAt_exp (2 * A t)).comp t (ha.const_mul 2)
    have hd : HasDerivAt (fun u => Real.exp (2 * A u) * (r u / p u))
        ((Real.exp (2 * A t) * (2 * b t)) * (r t / p t) +
        Real.exp (2 * A t) * ((deriv r t * p t - r t * deriv p t) / p t ^ 2)) t := he.mul hq
    have hnon := hK1.derivWithin_nonneg (x := t)
    have hnon' : 0 ≤ deriv (fun u => Real.exp (2 * A u) * (r u / p u)) t := by
      rwa [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hnon
    rw [hd.deriv] at hnon'
    have heq : (Real.exp (2 * A t) * (2 * b t)) * (r t / p t) +
        Real.exp (2 * A t) * ((deriv r t * p t - r t * deriv p t) / p t ^ 2) =
        Real.exp (2 * A t) / p t ^ 2 *
          (2 * q t * r t - deriv p t * r t + p t * deriv r t) := by
      dsimp [b]
      field_simp [(hpos t ht.le).1.ne']
      <;> ring
    change 0 ≤ _ at hnon'
    rw [heq] at hnon'
    exact nonneg_of_mul_nonneg_right hnon'
      (div_pos (Real.exp_pos _) (pow_pos (hpos t ht.le).1 _))
  have hγ_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ γ s := by
    dsimp [γ]
    have hps := hpos (τ s) (hτrange s hs).le
    exact div_nonneg (hK1deriv _ (hτrange s hs))
      (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hps.2.le _))
  let Γclock := fun s => Λ (τ s) * deriv τ s
  have hτdiff : ∀ s > 0, HasDerivAt τ (deriv τ s) s := fun s hs => by
    rw [(hτderiv s hs).deriv]
    exact hτderiv s hs
  have hΛcont : ContinuousOn Λ (Set.Ioi t₀) := fun t ht =>
    (hΛderiv ht).continuousAt.continuousWithinAt
  have hgapcont : ContinuousOn (fun t => Phi (x t) - Phi xbar) (Set.Ioi t₀) :=
    (hPhi.continuous.comp_continuousOn hxC2.continuousOn).sub continuousOn_const
      |>.mono Set.Ioi_subset_Ici_self
  have htranslate (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Ioi t₀))
      {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      (∫ s in a..b, F (τ s) * deriv τ s) = ∫ t in τ a..τ b, F t := by
    apply thm_8_intervalIntegral_comp_clock t₀ τ F hF hτdiff ?_ ?_ hτrange ha hab
    · intro s hs
      exact (hτderiv₂ s (ha.trans_le hs.1)).continuousAt.continuousWithinAt
    · exact hτstrict.monotoneOn.mono (fun s hs => (ha.trans_le hs.1).le)
  have hprimitive {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      (∫ s in a..b, Γclock s) = ∫ t in τ a..τ b, Λ t :=
    htranslate Λ hΛcont ha hab
  have hgap_weight {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      (∫ s in a..b, Γclock s * (Phi (y s) - Phi xbar)) =
        ∫ t in τ a..τ b, Λ t * (Phi (x t) - Phi xbar) := by
    rw [← htranslate (fun t => Λ t * (Phi (x t) - Phi xbar)) (hΛcont.mul hgapcont) ha hab]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [Γclock, y]
    ring
  have hspeed (s : ℝ) (hs : 0 < s) :
      ‖deriv y s‖ ^ 2 =
        (p (τ s) / r (τ s)) * ‖derivWithin x (Set.Ici t₀) (τ s)‖ ^ 2 := by
    have ht := hτrange s hs
    have hxAt := ((hxC2.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hy := hxAt.scomp s (hτderiv s hs)
    have hy' : HasDerivAt y (Real.sqrt (p (τ s) / r (τ s)) • deriv x (τ s)) s := hy
    rw [hy'.deriv, derivWithin_of_mem_nhds (Ici_mem_nhds ht), norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (div_nonneg (hpos (τ s) ht.le).1.le (hpos (τ s) ht.le).2.le)]
  let Fv := fun t => p t / r t * Λ t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2
  have hFv : ContinuousOn Fv (Set.Ioi t₀) := by
    have hp := hpC1.continuousOn.mono (Set.Ioi_subset_Ici_self : Set.Ioi t₀ ⊆ Set.Ici t₀)
    have hr := hrC1.continuousOn.mono (Set.Ioi_subset_Ici_self : Set.Ioi t₀ ⊆ Set.Ici t₀)
    have hv := hxC2.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
    exact ((hp.div hr (fun t ht => (hpos t (Set.mem_Ioi.mp ht).le).2.ne')).mul hΛcont).mul
      ((hv.mono Set.Ioi_subset_Ici_self).norm.pow 2)
  have hspeed_weight {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      (∫ s in a..b, Γclock s * ‖deriv y s‖ ^ 2) = ∫ t in τ a..τ b, Fv t := by
    rw [← htranslate Fv hFv ha hab]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    change Γclock s * ‖deriv y s‖ ^ 2 = Fv (τ s) * deriv τ s
    rw [hspeed s (ha.trans_le hs.1)]
    dsimp [Γclock, Fv]
    ring
  let A : ℝ → ℝ := fun t => ∫ u in t₀..t, q u / p u
  let T : ℝ → ℝ := fun t =>
    ∫ u, if t ≤ u then Real.exp (-A u) else 0
  let P : ℝ → ℝ := fun s => Real.exp (A (τ s)) / deriv τ s
  have hA (t : ℝ) (ht : t₀ < t) : HasDerivAt A (q t / p t) t := by
    have hb : ContinuousOn (fun u => q u / p u) (Set.Ici t₀) :=
      hqcont.div hpC1.continuousOn (fun u hu => (hpos u hu).1.ne')
    exact intervalIntegral.integral_hasDerivAt_right
      ((hb.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
      ⟨Set.Ici t₀, Ici_mem_nhds ht, hb.aestronglyMeasurable measurableSet_Ici⟩
      (hb.continuousAt (Ici_mem_nhds ht))
  have hT (t : ℝ) (ht : t₀ < t) : HasDerivAt T (-Real.exp (-A t)) t := by
    have he := (hA t ht).exp
    have hd := (htailKernel ht).div he (Real.exp_pos (A t)).ne'
    change HasDerivAt ((fun u => Real.exp (A u) * T u) / fun u => Real.exp (A u))
      (((q t / p t * (Real.exp (A t) * T t) - 1) * Real.exp (A t) -
        (Real.exp (A t) * T t) * (Real.exp (A t) * (q t / p t))) / Real.exp (A t) ^ 2) t at hd
    have hquot : (((q t / p t * (Real.exp (A t) * T t) - 1) * Real.exp (A t) -
        (Real.exp (A t) * T t) * (Real.exp (A t) * (q t / p t))) / Real.exp (A t) ^ 2) =
        -Real.exp (-A t) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos (A t)).ne']
      <;> ring
    rw [hquot] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards with u
    change T u = Real.exp (A u) * T u / Real.exp (A u)
    exact (mul_div_cancel_left₀ (T u) (Real.exp_pos (A u)).ne').symm
  have hDpos (s : ℝ) (hs : 0 < s) : 0 < deriv τ s := by
    rw [(hτderiv s hs).deriv]
    exact Real.sqrt_pos.2 (div_pos (hpos _ (hτrange s hs).le).1 (hpos _ (hτrange s hs).le).2)
  have hDsq (s : ℝ) (hs : 0 < s) : (deriv τ s) ^ 2 = p (τ s) / r (τ s) := by
    rw [(hτderiv s hs).deriv]
    exact Real.sq_sqrt
      (div_nonneg (hpos _ (hτrange s hs).le).1.le (hpos _ (hτrange s hs).le).2.le)
  have hPpos (s : ℝ) (hs : 0 < s) : 0 < P s :=
    div_pos (Real.exp_pos _) (hDpos s hs)
  have hΓeq (s : ℝ) (hs : 0 < s) : Γclock s = P s * T (τ s) := by
    have ht := (hτrange s hs).le
    have hcoeff : r (τ s) / p (τ s) * deriv τ s = 1 / deriv τ s := by
      apply (eq_div_iff (hDpos s hs).ne').mpr
      rw [mul_assoc, ← sq, hDsq s hs]
      field_simp [(hpos _ ht).1.ne', (hpos _ ht).2.ne']
    dsimp [Γclock, P]
    calc
      Λ (τ s) * deriv τ s =
          (r (τ s) / p (τ s) * deriv τ s) * (Real.exp (A (τ s)) * T (τ s)) := by
        rw [hΛ _ ht]
        dsimp [A, T]
        ring
      _ = Real.exp (A (τ s)) / deriv τ s * T (τ s) := by rw [hcoeff]; ring
  have hPderiv (s : ℝ) (hs : 0 < s) : HasDerivAt P (γ s * P s) s := by
    let t := τ s
    let d := deriv τ s
    have ht : t₀ < t := hτrange s hs
    have hp := (hpos t ht.le).1
    have hr := (hpos t ht.le).2
    have hd : 0 < d := hDpos s hs
    have hdsq : d ^ 2 = p t / r t := hDsq s hs
    let d₂ := (deriv p t * r t - p t * deriv r t) / (2 * r t ^ 2)
    have hγd : d₂ + γ s * d = q t / r t := by
      dsimp [d₂, γ, d, t]
      rw [(hτderiv s hs).deriv]
      rw [show r (τ s) ^ (3 / 2 : ℝ) = r (τ s) * Real.sqrt (r (τ s)) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr,
          Real.rpow_one, ← Real.sqrt_eq_rpow], Real.sqrt_div hp.le]
      have hsp : 0 < Real.sqrt (p (τ s)) := Real.sqrt_pos.2 hp
      have hsr : 0 < Real.sqrt (r (τ s)) := Real.sqrt_pos.2 hr
      field_simp [show r (τ s) ≠ 0 from hr.ne', hsp.ne', hsr.ne']
      rw [Real.sq_sqrt hr.le]
      ring
    have he := ((hA t ht).comp s (hτdiff s hs)).exp
    have hτ'' : HasDerivAt (deriv τ) d₂ s := hτderiv₂ s hs
    have hquot := he.div hτ'' hd.ne'
    have hq : q t / p t * d ^ 2 = q t / r t := by rw [hdsq]; field_simp
    convert hquot using 1
    change γ s * (Real.exp (A t) / d) =
      (Real.exp (A t) * (q t / p t * d) * d - Real.exp (A t) * d₂) / d ^ 2
    rw [show Real.exp (A t) * (q t / p t * d) * d - Real.exp (A t) * d₂ =
      Real.exp (A t) * (q t / p t * d ^ 2 - d₂) by ring, hq, ← hγd]
    field_simp
    <;> ring
  have hΓderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt Γclock (γ s * Γclock s - 1) s := by
    have hd := (hPderiv s hs).mul ((hT (τ s) (hτrange s hs)).comp s (hτdiff s hs))
    have heq : γ s * P s * T (τ s) + P s * (-Real.exp (-A (τ s)) * deriv τ s) =
        γ s * Γclock s - 1 := by
      rw [hΓeq s hs, Real.exp_neg]
      dsimp [P]
      field_simp [(Real.exp_pos (A (τ s))).ne', (hDpos s hs).ne']
      <;> ring
    simp only [Function.comp_apply] at hd
    rw [heq] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hΓeq u hu
  have hΓnonneg (s : ℝ) (hs : 0 < s) : 0 ≤ Γclock s :=
    mul_nonneg (hΛ_nonneg _ (hτrange s hs).le) (hDpos s hs).le
  have hTclock (s : ℝ) (hs : 0 < s) :
      HasDerivAt (T ∘ τ) (-(P s)⁻¹) s := by
    convert (hT (τ s) (hτrange s hs)).comp s (hτdiff s hs) using 1
    rw [show P s = Real.exp (A (τ s)) / deriv τ s from rfl, inv_div, Real.exp_neg]
    ring
  have hPsp (s : ℝ) (hs : 0 < s) :
      P s ^ 2 = Real.exp (2 * A (τ s)) * (r (τ s) / p (τ s)) := by
    dsimp [P]
    rw [div_pow, hDsq s hs, pow_two, ← Real.exp_add, ← two_mul]
    rw [div_div_eq_mul_div, mul_div_assoc]
  obtain ⟨t₁, ht₁, m, hm, hanti⟩ := hL1plus
  let s₁ : ℝ := ∫ u in t₀..t₁ + 1, Real.sqrt (r u / p u)
  have ht₁' : t₀ < t₁ + 1 := by linarith
  have hs₁ : 0 < s₁ := by
    have h := hclock_strict (a := t₀) (b := t₁ + 1) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr ht₁'.le) ht₁'
    simpa [s₁] using h
  have hτs₁ : τ s₁ = t₁ + 1 := hτleft _ ht₁'.le
  have hantiClock : AntitoneOn (fun s => P s ^ 2 * (T (τ s)) ^ m) (Set.Ici s₁) := by
    intro a ha b hb hab
    have ha' : 0 < a := hs₁.trans_le ha
    have hb' : 0 < b := hs₁.trans_le hb
    have hτa : t₁ ≤ τ a := by
      have h := hτstrict.monotoneOn hs₁.le ha'.le ha
      rw [hτs₁] at h
      linarith
    have hab' := hτstrict.monotoneOn ha'.le hb'.le hab
    change P b ^ 2 * T (τ b) ^ m ≤ P a ^ 2 * T (τ a) ^ m
    rw [hPsp b hb', hPsp a ha']
    exact hanti hτa (hτa.trans hab') hab'
  have hγΓbound (s : ℝ) (hs : s₁ < s) : γ s * Γclock s ≤ max 0 m / 2 := by
    have hs' := hs₁.trans hs
    have hP₀ := hPpos s hs'
    have hT₀ : 0 ≤ T (τ s) := by
      have h := hΓnonneg s hs'
      rw [hΓeq s hs'] at h
      exact nonneg_of_mul_nonneg_right h hP₀
    by_cases hz : T (τ s) = 0
    · rw [hΓeq s hs', hz, mul_zero, mul_zero]
      exact div_nonneg (le_max_left _ _) (by norm_num)
    have hTpos := lt_of_le_of_ne hT₀ (Ne.symm hz)
    have hd : HasDerivAt (fun u => P u ^ 2 * T (τ u) ^ m)
        ((2 : ℝ) * P s * (γ s * P s) * T (τ s) ^ m +
          P s ^ 2 * (-(P s)⁻¹ * m * T (τ s) ^ (m - 1))) s := by
      simpa only [Pi.pow_apply, Function.comp_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one] using
        ((hPderiv s hs').pow 2).mul ((hTclock s hs').rpow_const (p := m) (Or.inl hz))
    have hnon := hantiClock.derivWithin_nonpos (x := s)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)] at hnon
    rw [hd.deriv] at hnon
    rw [Real.rpow_sub_one hz] at hnon
    have hfactor : (2 : ℝ) * P s * (γ s * P s) * T (τ s) ^ m +
        P s ^ 2 * (-(P s)⁻¹ * m * (T (τ s) ^ m / T (τ s))) =
        (P s * (T (τ s) ^ m / T (τ s))) * (2 * (γ s * Γclock s) - m) := by
      rw [hΓeq s hs']
      field_simp [hP₀.ne', hz]
      <;> ring
    rw [hfactor] at hnon
    have hle := nonpos_of_mul_nonpos_right hnon
      (mul_pos hP₀ (div_pos (Real.rpow_pos_of_pos hTpos _) hTpos))
    linarith [le_max_right 0 m]
  let a := s₁ + 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hsa : s₁ < a := by dsimp [a]; linarith
  let v : ℝ → H := deriv y
  let g : ℝ → ℝ := fun s => Phi (y s) - Phi xbar
  let E : ℝ → ℝ := fun s => ‖v s‖ ^ 2 / 2 + g s
  let w : ℝ → H := fun s => y s - xbar
  let J : ℝ → ℝ := fun s => inner ℝ (v s) (w s)
  let D : ℝ → ℝ := fun s => ‖w s‖ ^ 2 / 2
  let k : ℝ := (1 + max 0 (max 0 m - 2)) / 2
  have hkl : 0 < k := by dsimp [k]; linarith [le_max_left 0 (max 0 m - 2)]
  have hmu : max 0 m < 3 := max_lt (by norm_num) hm
  have hku : k < 1 := by
    have h : max 0 (max 0 m - 2) < 1 := max_lt (by norm_num) (by linarith)
    dsimp [k]
    linarith
  have hkg : max 0 m < 2 + k := by
    have h := le_max_right 0 (max 0 m - 2)
    dsimp [k]
    linarith
  let W : ℝ → ℝ := fun s => Γclock s ^ 2 * E s + k * Γclock s * J s + k * D s
  have hgn (s : ℝ) : 0 ≤ g s := sub_nonneg.mpr (hxbar (y s))
  have hWn (s : ℝ) : 0 ≤ W s :=
    thm_8_weighted_energy_nonneg (v s) (w s) (Γclock s) k (g s) hkl.le hku.le (hgn s)
  have hy (s : ℝ) (hs : 0 < s) : HasDerivAt y (v s) s := by
    have hxAt := ((hxC2.contDiffAt (Ici_mem_nhds (hτrange s hs))).differentiableAt
      (by norm_num)).hasDerivAt
    have h : HasDerivAt y _ s := hxAt.scomp s (hτderiv s hs)
    rw [← h.deriv] at h
    exact h
  have hv (s : ℝ) (hs : 0 < s) :
      HasDerivAt v (-(γ s • v s + gradient Phi (y s))) s := by
    let V : ℝ → H := fun u => deriv τ u • deriv x (τ u)
    have hxAt := ((hxC2.contDiffAt (Ici_mem_nhds (hτrange s hs))).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hd : HasDerivAt V _ s :=
      (hτderiv₂ s hs).smul (hxAt.hasDerivAt.scomp s (hτdiff s hs))
    have h' : HasDerivAt v _ s := hd.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      have hxAt' := ((hxC2.contDiffAt (Ici_mem_nhds (hτrange u hu))).differentiableAt
        (by norm_num)).hasDerivAt
      exact (hxAt'.scomp u (hτdiff u hu)).deriv)
    have heq := htransformed s hs
    change deriv v s + γ s • v s + gradient Phi (y s) = 0 at heq
    have heq' : deriv v s = -(γ s • v s + gradient Phi (y s)) := by
      exact eq_neg_iff_add_eq_zero.mpr (by rwa [← add_assoc])
    rw [← heq', h'.deriv]
    exact h'
  have hE (s : ℝ) (hs : 0 < s) : HasDerivAt E (-γ s * ‖v s‖ ^ 2) s := by
    have hPdiff := (hPhi.differentiable (by norm_num)) (y s)
    have hgap : HasDerivAt g (inner ℝ (gradient Phi (y s)) (v s)) s := by
      simpa [g, Function.comp_def, hPdiff.hasGradientAt.fderiv_apply] using
        (hPdiff.hasFDerivAt.comp_hasDerivAt s (hy s hs)).sub_const (Phi xbar)
    have hV : HasDerivAt (fun u => ‖v u‖ ^ 2 / 2)
        ((inner ℝ (v s) (-(γ s • v s + gradient Phi (y s))) +
          inner ℝ (-(γ s • v s + gradient Phi (y s))) (v s)) / 2) s := by
      simpa only [real_inner_self_eq_norm_sq] using ((hv s hs).inner ℝ (hv s hs)).div_const 2
    convert hV.add hgap using 1
    change -γ s * ‖v s‖ ^ 2 =
      (inner ℝ (v s) (-(γ s • v s + gradient Phi (y s))) +
        inner ℝ (-(γ s • v s + gradient Phi (y s))) (v s)) / 2 +
          inner ℝ (gradient Phi (y s)) (v s)
    simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (v s) (gradient Phi (y s))]
    ring
  have hD (s : ℝ) (hs : 0 < s) : HasDerivAt D (J s) s := by
    have hw := (hy s hs).sub_const xbar
    have hd := (hw.inner ℝ hw).div_const 2
    simp only [real_inner_self_eq_norm_sq] at hd
    convert hd using 1
    dsimp [J, w]
    rw [real_inner_comm (y s - xbar) (v s)]
    ring
  let G : ℝ → ℝ := fun s => inner ℝ (gradient Phi (y s)) (w s)
  have hG (s : ℝ) : g s ≤ G s :=
    thm_8_convex_first_order Phi (hPhi.differentiable (by norm_num)) hconvex (y s) xbar
  have hJ (s : ℝ) (hs : 0 < s) :
      HasDerivAt J (‖v s‖ ^ 2 - γ s * J s - G s) s := by
    have hd := (hv s hs).inner ℝ ((hy s hs).sub_const xbar)
    simp only [real_inner_self_eq_norm_sq, inner_neg_left, inner_add_left,
      real_inner_smul_left] at hd
    convert hd using 1
    dsimp [J, G, w]
    ring
  let R : ℝ → ℝ := fun s => (2 * (γ s * Γclock s) - 2) * Γclock s * g s -
    (1 - k) * (Γclock s * ‖v s‖ ^ 2) - k * (Γclock s * G s)
  have hW (s : ℝ) (hs : 0 < s) : HasDerivAt W (R s) s := by
    have hd' := (((hΓderiv s hs).pow 2).mul (hE s hs)).add
      (((hΓderiv s hs).const_mul k).mul (hJ s hs)) |>.add ((hD s hs).const_mul k)
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat] at hd'
    convert hd' using 1
    dsimp [R, E]
    ring
  let c := min (1 - k) (2 + k - max 0 m)
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  let U : ℝ → ℝ := fun s => Γclock s * g s + Γclock s * ‖v s‖ ^ 2
  have hUn (s : ℝ) (hs : 0 < s) : 0 ≤ U s :=
    add_nonneg (mul_nonneg (hΓnonneg s hs) (hgn s))
      (mul_nonneg (hΓnonneg s hs) (sq_nonneg _))
  have hUc : ContinuousOn U (Set.Ioi 0) := by
    have hΓc : ContinuousOn Γclock (Set.Ioi 0) :=
      fun s hs => (hΓderiv s hs).continuousAt.continuousWithinAt
    have hgc : ContinuousOn g (Set.Ioi 0) :=
      (hPhi.continuous.comp_continuousOn (fun s hs => (hy s hs).continuousAt.continuousWithinAt)).sub
        continuousOn_const
    have hvc : ContinuousOn v (Set.Ioi 0) :=
      fun s hs => (hv s hs).continuousAt.continuousWithinAt
    exact (hΓc.mul hgc).add (hΓc.mul (hvc.norm.pow 2))
  have hWineq (s : ℝ) (hs : a ≤ s) : R s + c * U s ≤ 0 := by
    have hs' := ha.trans_le hs
    have hG₀ := hΓnonneg s hs'
    have hv₀ := mul_nonneg hG₀ (sq_nonneg ‖v s‖)
    have hg₀ := mul_nonneg hG₀ (hgn s)
    have h1 := mul_le_mul_of_nonneg_right (hγΓbound s (hsa.trans_le hs)) hg₀
    have h2 := mul_le_mul_of_nonneg_left (hG s) (mul_nonneg hkl.le hG₀)
    have h3 := mul_le_mul_of_nonneg_right (min_le_left (1 - k) (2 + k - max 0 m)) hv₀
    have h4 := mul_le_mul_of_nonneg_right (min_le_right (1 - k) (2 + k - max 0 m)) hg₀
    dsimp [R, U, c]
    linarith only [h1, h2, h3, h4]
  let Q : ℝ → ℝ := fun b => W b + c * ∫ s in a..b, U s
  have hQ (b : ℝ) (hb : a ≤ b) : HasDerivAt Q (R b + c * U b) b := by
    have hb' := ha.trans_le hb
    have hI : IntervalIntegrable U MeasureTheory.volume a b :=
      (hUc.mono (fun _ ht => ha.trans_le ht.1)).intervalIntegrable_of_Icc hb
    exact (hW b hb').add ((intervalIntegral.integral_hasDerivAt_right hI
      (hUc.stronglyMeasurableAtFilter isOpen_Ioi b hb')
      (hUc.continuousAt (Ioi_mem_nhds hb'))).const_mul c)
  have hQanti := thm_8_antitone_tail hQ hWineq
  have hUbound (b : ℝ) (hb : a ≤ b) : (∫ s in a..b, U s) ≤ W a / c := by
    have h := hQanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb) hb
    have h' : W b + c * (∫ s in a..b, U s) ≤ W a := by simpa [Q] using h
    exact (le_div_iff₀ hc).2 (by linarith [hWn b])
  have hτtop : Tendsto τ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let t := max B (t₀ + 1)
    have ht : t₀ < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let s := ∫ u in t₀..t, Real.sqrt (r u / p u)
    have hs : 0 < s := by
      have h := hclock_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
      simpa [s] using h
    have heq : τ s = t := hτleft t ht.le
    refine ⟨s, fun u hu => (le_max_left B (t₀ + 1)).trans ?_⟩
    change t ≤ τ u
    rw [← heq]
    exact hτstrict.monotoneOn hs.le (hs.le.trans hu) hu
  let Fg : ℝ → ℝ := fun t => Λ t * (Phi (x t) - Phi xbar)
  have hFgc : ContinuousOn Fg (Set.Ioi t₀) := hΛcont.mul hgapcont
  have hFgn (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Fg t :=
    mul_nonneg (hΛ_nonneg t ht) (sub_nonneg.mpr (hxbar (x t)))
  have hFvn (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Fv t :=
    mul_nonneg (mul_nonneg (div_nonneg (hpos t ht).1.le (hpos t ht).2.le)
      (hΛ_nonneg t ht)) (sq_nonneg _)
  have hboth (b : ℝ) (hb : τ a ≤ b) :
      (∫ t in τ a..b, Fg t + Fv t) ≤ W a / c := by
    have hbt := (hτrange a ha).le.trans hb
    let s := ∫ u in t₀..b, Real.sqrt (r u / p u)
    have hs : a ≤ s := by
      have h := hclock_strict.monotoneOn (hτrange a ha).le hbt hb
      rw [(hτright a ha.le).2] at h
      exact h
    have hsb : τ s = b := hτleft b hbt
    have hinterval {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi t₀)) :
        IntervalIntegrable F MeasureTheory.volume (τ a) b :=
      (hF.mono (fun _ ht => (hτrange a ha).trans_le ht.1)).intervalIntegrable_of_Icc hb
    rw [intervalIntegral.integral_add (hinterval hFgc) (hinterval hFv)]
    rw [← hsb, ← hgap_weight ha hs, ← hspeed_weight ha hs]
    have hΓc : ContinuousOn Γclock (Set.Ioi 0) :=
      fun t ht => (hΓderiv t ht).continuousAt.continuousWithinAt
    have hgc : ContinuousOn g (Set.Ioi 0) :=
      (hPhi.continuous.comp_continuousOn (fun t ht => (hy t ht).continuousAt.continuousWithinAt)).sub
        continuousOn_const
    have hvc : ContinuousOn v (Set.Ioi 0) :=
      fun t ht => (hv t ht).continuousAt.continuousWithinAt
    have hint {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ioi 0)) :
        IntervalIntegrable F MeasureTheory.volume a s :=
      (hF.mono (fun _ ht => ha.trans_le ht.1)).intervalIntegrable_of_Icc hs
    change (∫ t in a..s, (Γclock * g) t) +
      (∫ t in a..s, (Γclock * fun u => ‖v u‖ ^ 2) t) ≤ W a / c
    rw [← intervalIntegral.integral_add (hint (hΓc.mul hgc)) (hint (hΓc.mul (hvc.norm.pow 2)))]
    exact hUbound s hs
  have hFgTail : MeasureTheory.IntegrableOn Fg (Set.Ici (τ a)) := by
    apply thm_8_integrable_tail (W a / c) (hFgc.mono (fun _ ht => (hτrange a ha).trans_le ht))
      (fun t ht => hFgn t ((hτrange a ha).le.trans ht))
    intro b hb
    refine le_trans (intervalIntegral.integral_mono_on hb ?_ ?_ ?_) (hboth b hb)
    · exact (hFgc.mono (fun _ ht => (hτrange a ha).trans_le ht.1)).intervalIntegrable_of_Icc hb
    · exact ((hFgc.add hFv).mono (fun _ ht => (hτrange a ha).trans_le ht.1)).intervalIntegrable_of_Icc hb
    · exact fun t ht => le_add_of_nonneg_right (hFvn t ((hτrange a ha).le.trans ht.1))
  have hFvTail : MeasureTheory.IntegrableOn Fv (Set.Ici (τ a)) := by
    apply thm_8_integrable_tail (W a / c) (hFv.mono (fun _ ht => (hτrange a ha).trans_le ht))
      (fun t ht => hFvn t ((hτrange a ha).le.trans ht))
    intro b hb
    refine le_trans (intervalIntegral.integral_mono_on hb ?_ ?_ ?_) (hboth b hb)
    · exact (hFv.mono (fun _ ht => (hτrange a ha).trans_le ht.1)).intervalIntegrable_of_Icc hb
    · exact ((hFgc.add hFv).mono (fun _ ht => (hτrange a ha).trans_le ht.1)).intervalIntegrable_of_Icc hb
    · exact fun t ht => le_add_of_nonneg_left (hFgn t ((hτrange a ha).le.trans ht.1))
  have hΛclosed (b : ℝ) (hab : t₀ ≤ b) : ContinuousOn Λ (Set.Icc t₀ b) := by
    have hb : ContinuousOn (fun u => q u / p u) (Set.Ici t₀) :=
      hqcont.div hpC1.continuousOn (fun u hu => (hpos u hu).1.ne')
    have hprimitiveOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc t₀ b)) :
        ContinuousOn (fun t => ∫ u in t₀..t, f u) (Set.Icc t₀ b) := by
      rw [← Set.uIcc_of_le hab]
      apply intervalIntegral.continuousOn_primitive_interval
      rw [Set.uIcc_of_le hab]
      exact hf.integrableOn_Icc
    have hAc : ContinuousOn A (Set.Icc t₀ b) := hprimitiveOn (hb.mono Set.Icc_subset_Ici_self)
    have hTc : ContinuousOn T (Set.Icc t₀ b) := by
      apply ((continuousOn_const (c := T t₀)).sub
        (hprimitiveOn (Real.continuous_exp.comp_continuousOn hAc.neg))).congr
      intro t ht
      have hrep (b : ℝ) : T b = ∫ u in Set.Ioi b, Real.exp (-A u) := by
        change (∫ u, (Set.Ici b).indicator (fun s => Real.exp (-A s)) u) = _
        rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi]
      have hsub := intervalIntegral.integral_Ioi_sub_Ioi' (a := t₀) (b := t)
        (hL0.mono_set Set.Ioi_subset_Ici_self)
        (hL0.mono_set (fun u hu => ht.1.trans (Set.mem_Ioi.mp hu).le))
      rw [← hrep, ← hrep] at hsub
      change T t = T t₀ - ∫ u in t₀..t, Real.exp (-A u)
      exact eq_sub_of_add_eq (by linarith only [hsub])
    apply ((((hrC1.continuousOn.div hpC1.continuousOn (fun t ht => (hpos t ht).1.ne')).mono
      Set.Icc_subset_Ici_self).mul (Real.continuous_exp.comp_continuousOn hAc)).mul hTc).congr
    intro t ht
    exact hΛ t ht.1
  have hfinish_integrable {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc t₀ (τ a)))
      (hTail : MeasureTheory.IntegrableOn F (Set.Ici (τ a))) :
      MeasureTheory.IntegrableOn F (Set.Ici t₀) := by
    apply (hF.integrableOn_Icc.union hTail).mono_set
    intro t ht
    by_cases h : t ≤ τ a
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (le_of_not_ge h)
  have hΛprefix := hΛclosed (τ a) (hτrange a ha).le
  have hFgc' : ContinuousOn Fg (Set.Icc t₀ (τ a)) :=
    hΛprefix.mul ((hPhi.continuous.comp_continuousOn hxC2.continuousOn).sub
      continuousOn_const |>.mono Set.Icc_subset_Ici_self)
  have hFvc' : ContinuousOn Fv (Set.Icc t₀ (τ a)) := by
    have hquot := hpC1.continuousOn.div hrC1.continuousOn (fun t ht => (hpos t ht).2.ne')
    have hv := hxC2.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
    exact ((hquot.mono Set.Icc_subset_Ici_self).mul hΛprefix).mul
      ((hv.mono Set.Icc_subset_Ici_self).norm.pow 2)
  refine ⟨hfinish_integrable hFgc' hFgTail, hfinish_integrable hFvc' hFvTail, ?_⟩
  intro hL2
  let clock : ℝ → ℝ := fun t => ∫ u in t₀..t, Real.sqrt (r u / p u)
  let e : ℝ → ℝ := E ∘ clock
  let F : ℝ → ℝ := fun t => ∫ u in t₀..t, Λ u
  let V : ℝ → ℝ := fun t => ‖derivWithin x (Set.Ici t₀) t‖
  let gap : ℝ → ℝ := fun t => Phi (x t) - Phi xbar
  have hΛc : ContinuousOn Λ (Set.Ici t₀) := by
    intro t ht
    have ht' : t < t + 1 := by linarith
    apply (hΛclosed (t + 1) (ht.trans ht'.le) t ⟨ht, ht'.le⟩).mono_of_mem_nhdsWithin
    have hnear : Set.Iic (t + 1) ∈ nhdsWithin t (Set.Ici t₀) :=
      nhdsWithin_le_nhds (Iic_mem_nhds ht')
    filter_upwards [self_mem_nhdsWithin, hnear] with u hu hu'
    exact ⟨hu, hu'⟩
  have hΛnot : ¬ MeasureTheory.IntegrableOn Λ (Set.Ici t₀) := by
    intro hi
    have hf := hi.hasFiniteIntegral
    rw [MeasureTheory.hasFiniteIntegral_iff_enorm] at hf
    have hle := MeasureTheory.lintegral_mono (μ := MeasureTheory.volume.restrict (Set.Ici t₀))
      (fun t => Real.ofReal_le_enorm (Λ t))
    rw [hL2] at hle
    exact (not_lt_of_ge hle) hf
  have hEa : AntitoneOn E (Set.Ici a) :=
    thm_8_antitone_tail (fun s hs => hE s (ha.trans_le hs))
      (fun s hs => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ_nonneg s (ha.trans_le hs)))
        (sq_nonneg _))
  have hclocka (t : ℝ) (ht : τ a ≤ t) : a ≤ clock t := by
    have h := hclock_strict.monotoneOn (hτrange a ha).le ((hτrange a ha).le.trans ht) ht
    rwa [(hτright a ha.le).2] at h
  have heanti : AntitoneOn e (Set.Ici (τ a)) := by
    intro t ht u hu htu
    exact hEa (hclocka t ht) (hclocka u hu) (hclock_strict.monotoneOn
      ((hτrange a ha).le.trans ht) ((hτrange a ha).le.trans hu) htu)
  have heq (t : ℝ) (ht : τ a ≤ t) : e t = (p t / r t) * V t ^ 2 / 2 + gap t := by
    have hta := (hτrange a ha).le.trans ht
    have h := hspeed (clock t) (ha.trans_le (hclocka t ht))
    rw [hτleft t hta] at h
    change ‖v (clock t)‖ ^ 2 = p t / r t * V t ^ 2 at h
    change ‖v (clock t)‖ ^ 2 / 2 + (Phi (x (τ (clock t))) - Phi xbar) = _
    rw [h, hτleft t hta]
  have heint : MeasureTheory.IntegrableOn (fun t => Λ t * e t) (Set.Ici (τ a)) := by
    apply (hFgTail.add (hFvTail.div_const 2)).congr_fun _ measurableSet_Ici
    intro t ht
    change Fg t + Fv t / 2 = Λ t * e t
    rw [heq t ht]
    dsimp [Fg, Fv, V, gap]
    ring
  have heF : Tendsto (fun t => e t * F t) atTop (nhds 0) :=
    thm_8_weighted_decay (hτrange a ha).le hΛc hΛ_nonneg
      (fun t _ => add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hgn (clock t)))
      heanti heint hΛnot
  have hFn (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ F t :=
    intervalIntegral.integral_nonneg ht (fun u hu => hΛ_nonneg u hu.1)
  have hcases : ∀ᶠ t in atTop, 0 ≤ gap t * F t ∧ gap t * F t ≤ e t * F t ∧
      0 ≤ V t * Real.sqrt (p t / r t * F t) ∧
        (V t * Real.sqrt (p t / r t * F t)) ^ 2 ≤ 2 * (e t * F t) := by
    filter_upwards [eventually_ge_atTop (τ a)] with t ht
    have ht₀ := (hτrange a ha).le.trans ht
    have hFn' := hFn t ht₀
    have hratio := div_nonneg (hpos t ht₀).1.le (hpos t ht₀).2.le
    have hg : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
    refine ⟨mul_nonneg hg hFn', mul_le_mul_of_nonneg_right ?_ hFn', by positivity, ?_⟩
    · rw [heq t ht]
      exact le_add_of_nonneg_left (by positivity)
    · rw [mul_pow, Real.sq_sqrt (mul_nonneg hratio hFn'), heq t ht]
      nlinarith only [mul_nonneg hg hFn']
  have hgaprate : Tendsto (fun t => gap t * F t) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heF
      (hcases.mono fun _ h => h.1) (hcases.mono fun _ h => h.2.1)
  have hsqrate : Tendsto (fun t => (V t * Real.sqrt (p t / r t * F t)) ^ 2) atTop (nhds 0) := by
    have hu := heF.const_mul 2
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => sq_nonneg _) (hcases.mono fun _ h => h.2.2.2)
  have hvelrate : Tendsto (fun t => V t * Real.sqrt (p t / r t * F t)) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsqrate
    rw [Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards [hcases] with t ht
    change Real.sqrt ((V t * Real.sqrt (p t / r t * F t)) ^ 2) = _
    exact Real.sqrt_sq ht.2.2.1
  refine ⟨hgaprate, hvelrate, ?_⟩
  have hFtop : Tendsto F atTop atTop :=
    thm_8_weighted_primitive_top hΛc hΛ_nonneg hΛnot
  have hetop : Tendsto e atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heF
    · filter_upwards [eventually_ge_atTop (τ a)] with t ht
      rw [heq t ht]
      have h := hpos t ((hτrange a ha).le.trans ht)
      exact add_nonneg (div_nonneg (mul_nonneg (div_nonneg h.1.le h.2.le)
        (sq_nonneg _)) (by norm_num)) (sub_nonneg.mpr (hxbar (x t)))
    · filter_upwards [eventually_ge_atTop (τ a), hFtop.eventually_ge_atTop 1] with t ht hFt
      have hen : 0 ≤ e t := by
        rw [heq t ht]
        have h := hpos t ((hτrange a ha).le.trans ht)
        exact add_nonneg (div_nonneg (mul_nonneg (div_nonneg h.1.le h.2.le)
          (sq_nonneg _)) (by norm_num)) (sub_nonneg.mpr (hxbar (x t)))
      simpa using mul_le_mul_of_nonneg_left hFt hen
  have hEtop : Tendsto E atTop (nhds 0) := by
    apply (hetop.comp hτtop).congr'
    filter_upwards [eventually_ge_atTop a] with s hs
    change E (clock (τ s)) = E s
    exact congrArg E (hτright s (ha.trans_le hs).le).2
  have hEFtop : Tendsto (fun s => E s * F (τ s)) atTop (nhds 0) := by
    apply (heF.comp hτtop).congr'
    filter_upwards [eventually_ge_atTop a] with s hs
    change E (clock (τ s)) * F (τ s) = E s * F (τ s)
    exact congrArg (fun u => E u * F (τ s)) (hτright s (ha.trans_le hs).le).2
  have hΓc : ContinuousOn Γclock (Set.Ioi 0) :=
    fun s hs => (hΓderiv s hs).continuousAt.continuousWithinAt
  have hΓI (u b : ℝ) (hu : 0 < u) (hb : u ≤ b) :
      IntervalIntegrable Γclock MeasureTheory.volume u b :=
    (hΓc.mono (fun _ ht => hu.trans_le ht.1)).intervalIntegrable_of_Icc hb
  have hΓbound (s : ℝ) (hs : a ≤ s) : Γclock s ^ 2 ≤ Γclock a ^ 2 + F (τ s) := by
    let B : ℝ → ℝ := fun b => Γclock b ^ 2 - ∫ u in a..b, Γclock u
    have hb (b : ℝ) (hb : a ≤ b) :
        HasDerivAt B (2 * Γclock b * (γ b * Γclock b - 1) - Γclock b) b := by
      have hb' := ha.trans_le hb
      have h := ((hΓderiv b hb').pow 2).sub (intervalIntegral.integral_hasDerivAt_right
        (hΓI a b ha hb) (hΓc.stronglyMeasurableAtFilter isOpen_Ioi b hb')
        (hΓc.continuousAt (Ioi_mem_nhds hb')))
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h
    have hanti := thm_8_antitone_tail hb (fun b hb => by
      have hn := mul_nonneg (hΓnonneg b (ha.trans_le hb))
        (show 0 ≤ 3 - 2 * (γ b * Γclock b) by
          linarith only [hγΓbound b (hsa.trans_le hb), hmu])
      linarith only [hn])
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have h' : Γclock s ^ 2 - (∫ u in a..s, Γclock u) ≤ Γclock a ^ 2 := by simpa [B] using h
    rw [hprimitive ha hs] at h'
    have haa := (hτrange a ha).le
    have hτas := hτstrict.monotoneOn ha.le (ha.le.trans hs) hs
    have hint (u b : ℝ) (hu : t₀ ≤ u) (hb : u ≤ b) :
        IntervalIntegrable Λ MeasureTheory.volume u b :=
      (hΛc.mono (fun _ ht => hu.trans ht.1)).intervalIntegrable_of_Icc hb
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint t₀ (τ a) le_rfl haa)
      (hint (τ a) (τ s) haa hτas)
    change F (τ a) + (∫ u in τ a..τ s, Λ u) = F (τ s) at hadd
    linarith only [h', hadd, hFn _ haa]
  let M : ℝ → ℝ := fun s => Γclock s * ‖v s‖
  have hMtop : Tendsto M atTop (nhds 0) := by
    have hu := ((hEtop.const_mul (2 * Γclock a ^ 2)).add (hEFtop.const_mul 2))
    simp only [mul_zero, add_zero] at hu
    have hsq : Tendsto (fun s => M s ^ 2) atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (Eventually.of_forall fun _ => sq_nonneg _)
      filter_upwards [eventually_ge_atTop a] with s hs
      have hV := mul_le_mul_of_nonneg_left (hΓbound s hs) (sq_nonneg ‖v s‖)
      have hG := mul_nonneg (add_nonneg (sq_nonneg (Γclock a)) (hFn _ (hτrange s (ha.trans_le hs)).le))
        (hgn s)
      dsimp [M, E]
      rw [mul_pow]
      nlinarith only [hV, hG]
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop a] with s hs
    exact Real.sqrt_sq (mul_nonneg (hΓnonneg s (ha.trans_le hs)) (norm_nonneg _))
  have hWbound (s : ℝ) (hs : a ≤ s) : W s ≤ W a := by
    have h := hQanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    have h' : W s + c * (∫ u in a..s, U u) ≤ W a := by simpa [Q] using h
    have hn : 0 ≤ ∫ u in a..s, U u :=
      intervalIntegral.integral_nonneg hs (fun u hu => hUn u (ha.trans_le hu.1))
    linarith only [h', mul_nonneg hc.le hn]
  have hbounded : ∃ C : ℝ, ∀ s ≥ a, ‖y s - xbar‖ ≤ C := by
    let d := k * (1 - k) / 2
    have hd : 0 < d := div_pos (mul_pos hkl (sub_pos.mpr hku)) (by norm_num)
    refine ⟨Real.sqrt (W a / d), fun s hs => ?_⟩
    have hnorm : ‖Γclock s • v s + k • w s‖ ^ 2 =
        Γclock s ^ 2 * ‖v s‖ ^ 2 + 2 * Γclock s * k * J s + k ^ 2 * ‖w s‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right]
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      dsimp [J]
      ring
    have hw : d * ‖w s‖ ^ 2 ≤ W s := by
      have hsq := sq_nonneg ‖Γclock s • v s + k • w s‖
      rw [hnorm] at hsq
      dsimp [d, W, E, D]
      linarith only [hsq, mul_nonneg (sq_nonneg (Γclock s)) (hgn s)]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (div_nonneg (hWn a) hd.le)]
    exact (le_div_iff₀ hd).2 (by linarith only [hw, hWbound s hs])
  obtain ⟨bound, hbound⟩ := hbounded
  let distSq : H → ℝ → ℝ := fun z s => ‖y s - z‖ ^ 2 / 2
  let cross : H → ℝ → ℝ := fun z s => Γclock s * inner ℝ (v s) (y s - z)
  let L : ℝ → ℝ := fun s => ∫ u in a..s, U u
  let corrected : H → ℝ → ℝ := fun z s => distSq z s + cross z s - 2 * L s
  have hLI (s : ℝ) (hs : a ≤ s) : IntervalIntegrable U MeasureTheory.volume a s :=
    (hUc.mono (fun _ ht => ha.trans_le ht.1)).intervalIntegrable_of_Icc hs
  have hUintegrable : MeasureTheory.IntegrableOn U (Set.Ici a) :=
    thm_8_integrable_tail (W a / c) (hUc.mono (fun _ hs => ha.trans_le hs))
      (fun s hs => hUn s (ha.trans_le hs)) hUbound
  have hLlimit : Tendsto L atTop (nhds (∫ s in Set.Ioi a, U s)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
      (hUintegrable.mono_set Set.Ioi_subset_Ici_self) tendsto_id
  have hcompare (z : H) {u b : ℝ} (hu : a ≤ u) (hub : u ≤ b)
      (hz : ∀ s ∈ Set.Icc u b, Phi z - Phi (y s) ≤ ‖v s‖ ^ 2 / 2) :
      corrected z b ≤ corrected z u := by
    let Z : ℝ → ℝ := fun s => inner ℝ (v s) (y s - z)
    let Gz : ℝ → ℝ := fun s => inner ℝ (gradient Phi (y s)) (y s - z)
    let derivCorr : ℝ → ℝ := fun s =>
      Γclock s * (‖v s‖ ^ 2 - Gz s) - 2 * U s
    have hd (s : ℝ) (hs : a ≤ s) : HasDerivAt (corrected z) (derivCorr s) s := by
      have hs' := ha.trans_le hs
      have hw := (hy s hs').sub_const z
      have hdist : HasDerivAt (distSq z) (Z s) s := by
        have h := (hw.inner ℝ hw).div_const 2
        simp only [real_inner_self_eq_norm_sq] at h
        convert h using 1
        dsimp [Z]
        rw [real_inner_comm (y s - z) (v s)]
        ring
      have hZ : HasDerivAt Z (‖v s‖ ^ 2 - γ s * Z s - Gz s) s := by
        have h := (hv s hs').inner ℝ hw
        simp only [real_inner_self_eq_norm_sq, inner_neg_left, inner_add_left, real_inner_smul_left] at h
        convert h using 1
        dsimp [Z, Gz]
        ring
      have hL := intervalIntegral.integral_hasDerivAt_right (hLI s hs)
        (hUc.stronglyMeasurableAtFilter isOpen_Ioi s hs')
        (hUc.continuousAt (Ioi_mem_nhds hs'))
      convert (hdist.add ((hΓderiv s hs').mul hZ)).sub (hL.const_mul 2) using 1
      dsimp [derivCorr]
      ring
    have hn (s : ℝ) (hs : s ∈ Set.Icc u b) : derivCorr s ≤ 0 := by
      have hs' := ha.trans_le (hu.trans hs.1)
      have hΓ := hΓnonneg s hs'
      have hg := thm_8_convex_first_order Phi (hPhi.differentiable (by norm_num)) hconvex (y s) z
      have hZ : -Gz s ≤ ‖v s‖ ^ 2 / 2 := by dsimp [Gz]; linarith only [hg, hz s hs]
      have h1 := mul_le_mul_of_nonneg_left hZ hΓ
      have h2 := mul_nonneg hΓ (sq_nonneg ‖v s‖)
      have h3 := mul_nonneg hΓ (hgn s)
      dsimp [derivCorr, U]
      linarith only [h1, h2, h3]
    have hanti : AntitoneOn (corrected z) (Set.Icc u b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u b)
      · exact fun s hs => (hd s (hu.trans hs.1)).continuousAt.continuousWithinAt
      · intro s hs
        exact (hd s (hu.trans (interior_subset hs).1)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hd s (hu.trans (interior_subset hs).1)).deriv]
        exact hn s (interior_subset hs)
    exact hanti ⟨le_rfl, hub⟩ ⟨hub, le_rfl⟩ hub
  have hcrossBound (z : H) (s : ℝ) (hs : a ≤ s) (B : ℝ)
      (hB : ‖y s - z‖ ≤ B) : |cross z s| ≤ M s * B := by
    have hΓ := hΓnonneg s (ha.trans_le hs)
    change |Γclock s * inner ℝ (v s) (y s - z)| ≤ (Γclock s * ‖v s‖) * B
    rw [abs_mul, abs_of_nonneg hΓ]
    calc
      Γclock s * |inner ℝ (v s) (y s - z)| ≤ Γclock s * (‖v s‖ * B) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hB (norm_nonneg _))) hΓ
      _ = (Γclock s * ‖v s‖) * B := (mul_assoc _ _ _).symm
  have hotherBound (z : H) (s : ℝ) (hs : a ≤ s) : ‖y s - z‖ ≤ bound + ‖xbar - z‖ := by
    rw [show y s - z = (y s - xbar) + (xbar - z) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hbound s hs) le_rfl)
  have hcrossLimit (z : H) : Tendsto (cross z) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := hMtop.mul_const (bound + ‖xbar - z‖)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) (by
        filter_upwards [eventually_ge_atTop a] with s hs
        exact hcrossBound z s hs _ (hotherBound z s hs))
  have hdistSqLimit (z : H) (hz : z ∈ Optimization.argminSet Phi) :
      ∃ l : ℝ, Tendsto (distSq z) atTop (nhds l) := by
    have hanti : AntitoneOn (corrected z) (Set.Ici a) := by
      intro u hu b _ hub
      exact hcompare z hu hub (fun s _ =>
        (sub_nonpos.mpr (hz (y s))).trans (div_nonneg (sq_nonneg _) (by norm_num)))
    let A := a
    have hAa : a ≤ A := le_rfl
    let D : ℝ → ℝ := fun s => corrected z (max s A)
    have hDanti : Antitone D := by
      intro u t hut
      exact hanti (hAa.trans (le_max_right _ _)) (hAa.trans (le_max_right _ _))
        (max_le_max_right A hut)
    have hDbdd : BddBelow (Set.range D) := by
      obtain ⟨d, hd⟩ := eventually_atTop.mp ((hcrossLimit z).eventually
        (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
      refine ⟨min (corrected z (max d A)) (-1 - 2 * (W a / c)), ?_⟩
      rintro _ ⟨s, rfl⟩
      by_cases hs : s ≤ d
      · exact (min_le_left _ _).trans (hDanti hs)
      · apply (min_le_right _ _).trans
        change -1 - 2 * (W a / c) ≤ corrected z (max s A)
        have hsa : a ≤ max s A := hAa.trans (le_max_right _ _)
        have he : -1 < cross z (max s A) :=
          hd (max s A) ((le_of_lt (lt_of_not_ge hs)).trans (le_max_left s A))
        have hn : 0 ≤ distSq z (max s A) := div_nonneg (sq_nonneg _) (by norm_num)
        dsimp [corrected]
        linarith only [he, hn, hUbound _ hsa]
    have hD := tendsto_atTop_isGLB hDanti (isGLB_csInf (Set.range_nonempty D) hDbdd)
    have hC : Tendsto (corrected z) atTop (nhds (sInf (Set.range D))) := by
      apply hD.congr'
      filter_upwards [eventually_ge_atTop A] with t ht
      exact congrArg (corrected z) (max_eq_left ht)
    refine ⟨_, ((hC.sub (hcrossLimit z)).add (hLlimit.const_mul 2)).congr' ?_⟩
    exact Eventually.of_forall fun t => by dsimp [corrected]; ring
  have hdistLimit (z : H) (hz : z ∈ Optimization.argminSet Phi) :
      ∃ l : ℝ, Tendsto (fun s => ‖y s - z‖) atTop (nhds l) := by
    obtain ⟨l, hl⟩ := hdistSqLimit z hz
    refine ⟨_, ((Real.continuous_sqrt.tendsto _).comp (hl.const_mul 2)).congr' ?_⟩
    exact Eventually.of_forall fun s => by
      change Real.sqrt (2 * (‖y s - z‖ ^ 2 / 2)) = ‖y s - z‖
      rw [show 2 * (‖y s - z‖ ^ 2 / 2) = ‖y s - z‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
  have hgtop : Tendsto g atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEtop
    · exact Eventually.of_forall hgn
    · exact Eventually.of_forall fun s => le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by norm_num))
  have hclusters (z : H)
      (hz : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
        ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (y (t n))) atTop (nhds (f z))) :
      z ∈ Optimization.argminSet Phi := by
    obtain ⟨t, ht, hf⟩ := hz
    let f : H →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ H) (gradient Phi z)
    have hG : Tendsto (fun n => f z - f (y (t n))) atTop (nhds 0) := by
      simpa using (hf f).const_sub (f z)
    have hle : ∀ᶠ n in atTop, Phi z - Phi xbar ≤ g (t n) + (f z - f (y (t n))) := by
      filter_upwards with n
      have h := thm_8_convex_first_order Phi (hPhi.differentiable (by norm_num)) hconvex z (y (t n))
      have hg : f z - f (y (t n)) = inner ℝ (gradient Phi z) (z - y (t n)) := by
        change inner ℝ (gradient Phi z) z - inner ℝ (gradient Phi z) (y (t n)) = _
        rw [inner_sub_right]
      rw [hg]
      dsimp [g]
      linarith only [h]
    have htop := (hgtop.comp ht).add hG
    rw [add_zero] at htop
    have h := ge_of_tendsto htop hle
    exact fun w => (sub_nonpos.mp h).trans (hxbar w)
  obtain ⟨z, hz, hweak⟩ := opial_lemma_continuous_weak y (Optimization.argminSet Phi)
    ⟨xbar, hxbar⟩ hdistLimit hclusters
  have hclockEq : ∀ᶠ t in atTop, y (clock t) = x t := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact congrArg x (hτleft t ht)
  refine ⟨z, hz, fun f => ((hweak f).comp hclock_tendsto).congr'
    (hclockEq.mono fun _ h => congrArg f h), ?_⟩
  intro hstrong
  have hAlmost (B ε : ℝ) (hε : 0 < ε) :
      ∃ b₀ ≥ a, ∀ u b, b₀ ≤ u → u ≤ b → ∀ z' : H,
        ‖y u - z'‖ ≤ B → ‖y b - z'‖ ≤ B →
        (∀ s ∈ Set.Icc u b, Phi z' - Phi (y s) ≤ ‖v s‖ ^ 2 / 2) →
        distSq z' b - distSq z' u < ε := by
    let l : ℝ := ∫ s in Set.Ioi a, U s
    have hMB : Tendsto (fun s => M s * B) atTop (nhds 0) := by
      simpa only [zero_mul] using hMtop.mul_const B
    have hsmallM := hMB.eventually (Iio_mem_nhds (show 0 < ε / 8 by linarith))
    have hsmallL : ∀ᶠ s in atTop, |L s - l| < ε / 8 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hLlimit (ε / 8) (by linarith)
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp
      ((eventually_ge_atTop a).and (hsmallM.and hsmallL))
    refine ⟨b₀, (hb₀ b₀ le_rfl).1, ?_⟩
    intro u b hu hub z' hBu hBb hz'
    obtain ⟨hau, hMu, hLu⟩ := hb₀ u hu
    obtain ⟨hab, hMb, hLb⟩ := hb₀ b (hu.trans hub)
    have hru := ((hcrossBound z' u hau B hBu).trans_lt hMu)
    have hrb := ((hcrossBound z' b hab B hBb).trans_lt hMb)
    have h := hcompare z' hau hub hz'
    change distSq z' b + cross z' b - 2 * L b ≤
      distSq z' u + cross z' u - 2 * L u at h
    linarith only [h, hε, (abs_lt.mp hru).2, (abs_lt.mp hrb).1,
      (abs_lt.mp hLu).1, (abs_lt.mp hLb).2]
  have hdistPair (z' : H) (hz' : z' ∈ Optimization.argminSet Phi) (ε : ℝ) (hε : 0 < ε) :
      ∃ b₀, ∀ u b, b₀ ≤ u → b₀ ≤ b → |distSq z' b - distSq z' u| < ε := by
    obtain ⟨l, hl⟩ := hdistSqLimit z' hz'
    have hsmall : ∀ᶠ s in atTop, |distSq z' s - l| < ε / 2 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hl (ε / 2) (by linarith)
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp hsmall
    refine ⟨b₀, fun u b hu hb => abs_lt.mpr ?_⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (hb₀ u hu)
    obtain ⟨h₃, h₄⟩ := abs_lt.mp (hb₀ b hb)
    constructor <;> linarith
  have hordered (ε : ℝ) (hε : 0 < ε) :
      ∃ b₀, ∀ u b, b₀ ≤ u → u ≤ b → ‖y b - y u‖ < ε := by
    rcases hstrong with ⟨center, hcenter⟩ | heven
    · have hcentermin := interior_subset hcenter
      obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hcenter)
      let ρ := r₀ / 2
      have hρ : 0 < ρ := by dsimp [ρ]; linarith
      have hρr : ρ < r₀ := by dsimp [ρ]; linarith
      let B := bound + ‖xbar - center‖ + ρ
      let δ := ρ * ε / 2
      have hδ : 0 < δ := div_pos (mul_pos hρ hε) (by norm_num)
      obtain ⟨b₁, hb₁, hsmall⟩ := hAlmost B δ hδ
      obtain ⟨b₂, hpair⟩ := hdistPair center hcentermin δ hδ
      refine ⟨max b₁ b₂, fun u b hu hub => ?_⟩
      have hu₁ := (le_max_left b₁ b₂).trans hu
      have hu₂ := (le_max_right b₁ b₂).trans hu
      let d := y b - y u
      by_cases hd : d = 0
      · change ‖d‖ < ε
        simpa [hd] using hε
      have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
      let shift : H := (ρ / ‖d‖) • d
      let z' := center - shift
      have hsNorm : ‖shift‖ = ρ := by
        dsimp [shift]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hdn.le), div_mul_cancel₀ _ hdn.ne']
      have hshift : center - z' = shift := by dsimp [z']; abel
      have hmem : z' ∈ Optimization.argminSet Phi := by
        apply hball
        rw [Metric.mem_ball, dist_comm, dist_eq_norm, hshift, hsNorm]
        exact hρr
      have hbig (s : ℝ) (hs : a ≤ s) : ‖y s - z'‖ ≤ B := by
        rw [show y s - z' = (y s - center) + shift by dsimp [z']; abel]
        exact (norm_add_le _ _).trans (add_le_add (hotherBound center s hs) hsNorm.le)
      have hdu := hsmall u b hu₁ hub z' (hbig u (hb₁.trans hu₁))
        (hbig b (hb₁.trans (hu₁.trans hub))) (fun s _ =>
          (sub_nonpos.mpr (hmem (y s))).trans (div_nonneg (sq_nonneg _) (by norm_num)))
      have hdelta : distSq z' b - distSq z' u =
          distSq center b - distSq center u + ρ * ‖d‖ := by
        have hEq (s : ℝ) : distSq z' s = distSq center s +
            inner ℝ (y s - center) shift + ‖shift‖ ^ 2 / 2 := by
          dsimp [distSq]
          rw [show y s - z' = (y s - center) + shift by dsimp [z']; abel, norm_add_sq_real]
          ring
        rw [hEq b, hEq u]
        have hsub : inner ℝ (y b - center) shift - inner ℝ (y u - center) shift =
            ρ * ‖d‖ := by
          rw [← inner_sub_left, show (y b - center) - (y u - center) = d by dsimp [d]; abel]
          dsimp only [shift]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_eq_mul_div]
          field_simp
          <;> ring
        linarith only [hsub]
      have hdiff := (abs_lt.mp (hpair u b hu₂ (hu₂.trans hub))).1
      have hmul : ρ * ‖d‖ < ρ * ε := by
        rw [hdelta] at hdu
        dsimp [δ] at hdu hdiff
        linarith only [hdu, hdiff]
      exact lt_of_mul_lt_mul_left hmul hρ.le
    · have hzero : (0 : H) ∈ Optimization.argminSet Phi := by
        intro w
        have h := hconvex.2 (Set.mem_univ w) (Set.mem_univ (-w))
          (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
          (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
        rw [smul_neg, add_neg_cancel, heven w] at h
        simp only [smul_eq_mul] at h
        linarith only [h]
      let B := 2 * (bound + ‖xbar‖)
      let δ := ε ^ 2 / 4
      have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) (by norm_num)
      obtain ⟨b₁, hb₁, hsmall⟩ := hAlmost B δ hδ
      obtain ⟨b₂, hpair⟩ := hdistPair 0 hzero (δ / 2) (by positivity)
      refine ⟨max b₁ b₂, fun u b hu hub => ?_⟩
      have hu₁ := (le_max_left b₁ b₂).trans hu
      have hu₂ := (le_max_right b₁ b₂).trans hu
      have hau := hb₁.trans hu₁
      have hab := hau.trans hub
      have hbig (s : ℝ) (hs : a ≤ s) : ‖y s - (-y b)‖ ≤ B := by
        have hs' := hotherBound 0 s hs
        have hb' := hotherBound 0 b hab
        simp only [sub_zero] at hs' hb'
        rw [sub_neg_eq_add]
        exact (norm_add_le _ _).trans (by dsimp [B]; linarith only [hs', hb'])
      have hD := hsmall u b hu₁ hub (-y b) (hbig u hau) (hbig b hab) (by
        intro s hs
        have hEs := hEa (hau.trans hs.1) hab hs.2
        change ‖v b‖ ^ 2 / 2 + (Phi (y b) - Phi xbar) ≤
          ‖v s‖ ^ 2 / 2 + (Phi (y s) - Phi xbar) at hEs
        rw [heven]
        linarith only [hEs, sq_nonneg ‖v b‖])
      have hid : distSq (-y b) b - distSq (-y b) u =
          2 * (distSq 0 b - distSq 0 u) + ‖y b - y u‖ ^ 2 / 2 := by
        simp only [distSq, sub_zero, sub_neg_eq_add]
        rw [norm_add_sq_real, norm_add_sq_real, norm_sub_sq_real,
          real_inner_self_eq_norm_sq, real_inner_comm (y u) (y b)]
        ring
      rw [hid] at hD
      have hdiff := (abs_lt.mp (hpair u b hu₂ (hu₂.trans hub))).1
      dsimp [δ] at hD hdiff
      apply lt_of_not_ge
      intro hge
      have hsq := pow_le_pow_left₀ hε.le hge 2
      linarith only [hD, hdiff, hsq]
  have hCauchy : Cauchy (map y atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨b₀, hb₀⟩ := hordered ε hε
    refine ⟨y '' Set.Ici b₀, mem_map.2 ((eventually_ge_atTop b₀).mono
      (fun s hs => ⟨s, hs, rfl⟩)), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total u b with hub | hbu
    · rw [dist_comm, dist_eq_norm]
      exact hb₀ u b hu hub
    · rw [dist_eq_norm]
      exact hb₀ b u hb hbu
  obtain ⟨z', hz'⟩ := cauchy_map_iff_exists_tendsto.mp hCauchy
  have hzz : z' = z := by
    let f : H →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ H) (z' - z)
    have heq := tendsto_nhds_unique ((f.continuous.tendsto z').comp hz') (hweak f)
    have hn : ‖z' - z‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right]
      exact sub_eq_zero.mpr heq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hn]))
  rw [hzz] at hz'
  exact (hz'.comp hclock_tendsto).congr' hclockEq
