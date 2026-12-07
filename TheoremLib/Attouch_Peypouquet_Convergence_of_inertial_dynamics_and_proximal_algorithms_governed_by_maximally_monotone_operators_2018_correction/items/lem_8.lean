import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_3
import Mathlib
open MeasureTheory

/-! Lemma A.5: a nonnegative function with controlled variation tends to zero. -/
theorem vanishing_of_weighted_integrable
    (w eta : ℝ → ℝ) (t0 : ℝ)
    (_hw : ∀ t ≥ t0, 0 ≤ w t) (_heta : ∀ t ≥ t0, 0 ≤ eta t)
    (hnot : ¬ IntegrableOn eta (Set.Ici t0))
    (hweighted : IntegrableOn (fun t => w t * eta t) (Set.Ici t0))
    (hwac : ∀ a b, t0 ≤ a → a < b → AbsolutelyContinuousOnInterval w a b)
    (hetaac : ∀ a b, t0 ≤ a → a < b → AbsolutelyContinuousOnInterval eta a b)
    (hderiv : ∀ᵐ t ∂(MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi t0)),
      HasDerivAt w (deriv w t) t ∧ |deriv w t| ≤ eta t) :
    Filter.Tendsto w Filter.atTop (nhds 0) := by
  let q : ℝ → ℝ := fun t => w t * w t
  have hprodIoi : IntegrableOn (fun t => w t * eta t) (Set.Ioi t0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hweighted
  have hqderiv_bound : ∀ᵐ t ∂volume.restrict (Set.Ioi t0),
      ‖deriv q t‖ ≤ 2 * ‖w t * eta t‖ := by
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioi] with t ht hmem
    have hw0 : 0 ≤ w t := _hw t hmem.le
    have he0 : 0 ≤ eta t := _heta t hmem.le
    have hq_eq : deriv q t = 2 * w t * deriv w t := by
      calc
        deriv q t = deriv w t * w t + w t * deriv w t := by
          simpa [q, Pi.mul_apply] using (ht.1.mul ht.1).deriv
        _ = 2 * w t * deriv w t := by ring
    rw [hq_eq, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hw0,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 he0)]
    nlinarith [ht.2]
  have hqderiv_int : IntegrableOn (deriv q) (Set.Ioi t0) := by
    apply Integrable.mono' (hprodIoi.norm.const_mul 2)
      (aestronglyMeasurable_deriv q _)
    exact hqderiv_bound
  have hqac : ∀ t > t0, AbsolutelyContinuousOnInterval q t0 t := by
    intro t ht
    have h := hwac t0 t le_rfl ht
    simpa [q] using h.mul h
  have heta_cont : ContinuousOn eta (Set.Ioi t0) := by
    intro t ht
    have htr : t < t + 1 := by linarith
    have h := (hetaac t0 (t + 1) le_rfl (ht.trans htr)).continuousOn
    rw [Set.uIcc_of_le (ht.trans htr).le] at h
    exact (h.continuousAt (Icc_mem_nhds ht htr)).continuousWithinAt
  have hqintlim : Filter.Tendsto (fun t => ∫ s in t0..t, deriv q s)
      Filter.atTop (nhds (∫ s in Set.Ioi t0, deriv q s)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi t0 hqderiv_int Filter.tendsto_id
  have hqlim : ∃ Q, Filter.Tendsto q Filter.atTop (nhds Q) := by
    refine ⟨q t0 + ∫ s in Set.Ioi t0, deriv q s, ?_⟩
    have heq : (fun t => ∫ s in t0..t, deriv q s) =ᶠ[Filter.atTop]
        fun t => q t - q t0 := by
      filter_upwards [Filter.eventually_gt_atTop t0] with t ht
      exact (hqac t ht).integral_deriv_eq_sub
    have hsub : Filter.Tendsto (fun t => q t - q t0) Filter.atTop
        (nhds ((∫ s in Set.Ioi t0, deriv q s))) := by
      exact hqintlim.congr' heq
    simpa [add_comm] using hsub.add_const (q t0)
  obtain ⟨Q, hQ⟩ := hqlim
  have hwlim : Filter.Tendsto w Filter.atTop (nhds (Real.sqrt Q)) := by
    apply ((Real.continuous_sqrt.tendsto Q).comp hQ).congr'
    filter_upwards [Filter.eventually_ge_atTop t0] with t ht
    dsimp [Function.comp, q]
    rw [← sq]
    simpa [abs_of_nonneg (_hw t ht)] using (Real.sqrt_sq_eq_abs (w t))
  have hL0 : Real.sqrt Q = 0 := by
    by_contra hLzero
    have hLpos : 0 < Real.sqrt Q := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hLzero)
    have hlower_event : ∀ᶠ t in Filter.atTop, Real.sqrt Q / 2 ≤ w t := by
      have hlt : ∀ᶠ t in Filter.atTop, Real.sqrt Q / 2 < w t :=
        (tendsto_order.mp hwlim).1 _ (by linarith)
      exact hlt.mono fun _ h => h.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlower_event
    let T : ℝ := max t0 N + 1
    have hT0 : t0 < T := by dsimp [T]; linarith [le_max_left t0 N]
    have hTN : N ≤ T := by dsimp [T]; linarith [le_max_right t0 N]
    have heta_tail : IntegrableOn eta (Set.Ioi T) := by
      have hprod_tail := hweighted.mono_set (show Set.Ioi T ⊆ Set.Ici t0 from
        fun t ht => le_trans hT0.le ht.le)
      apply Integrable.mono' (hprod_tail.const_mul (2 / Real.sqrt Q))
        ((heta_cont.mono (Set.Ioi_subset_Ioi hT0.le)).aestronglyMeasurable measurableSet_Ioi)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hwt : Real.sqrt Q / 2 ≤ w t := hN t (le_trans hTN ht.le)
      have het : 0 ≤ eta t := _heta t (le_trans hT0.le ht.le)
      have hfac : 0 ≤ 2 / Real.sqrt Q := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hwt het) hfac
      rw [Real.norm_eq_abs, abs_of_nonneg het]
      calc
        eta t = (2 / Real.sqrt Q) * ((Real.sqrt Q / 2) * eta t) := by
          field_simp [ne_of_gt hLpos]
        _ ≤ (2 / Real.sqrt Q) * (w t * eta t) := by
          exact hmul
    have heta_prefix : IntegrableOn eta (Set.Ioc t0 T) := by
      have hcont : ContinuousOn eta (Set.Icc t0 T) := by
        simpa only [Set.uIcc_of_le hT0.le] using (hetaac t0 T le_rfl hT0).continuousOn
      apply hcont.integrableOn_Icc.mono_set
      exact Set.Ioc_subset_Icc_self
    have hetaIoi : IntegrableOn eta (Set.Ioi t0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hT0.le]
      exact heta_prefix.union heta_tail
    exact hnot ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hetaIoi)
  simpa [hL0] using hwlim
