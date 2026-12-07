import Mathlib
namespace AttouchFadiliKungurtsevHessianDamping2023
open Filter MeasureTheory
/-- Lemma A.5: a weighted primitive of a continuous integrable function vanishes after normalization. -/
theorem normalized_weighted_integral_tendsto_zero (t₀ : ℝ) (f φ : ℝ → ℝ) (h₀ : 0 < t₀)
    (_hf_continuous : ContinuousOn f (Set.Ioi t₀))
    (hf_integrable : MeasureTheory.IntegrableOn f (Set.Ioi t₀))
    (hφ_nonneg : ∀ t, t₀ ≤ t → 0 ≤ φ t)
    (hmono : MonotoneOn φ (Set.Ici t₀)) (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t => (∫ s in t₀..t, φ s * f s) / φ t) Filter.atTop (nhds 0) := by
  have h_interval_weighted : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun s => φ s * f s) volume a b := by
    intro a b ha hab
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    have hsubset : Set.Ioc a b ⊆ Set.Ioi t₀ := fun _ hx => ha.trans_lt hx.1
    have hf' : MeasureTheory.IntegrableOn f (Set.Ioc a b) := hf_integrable.mono_set hsubset
    have hmono' : MonotoneOn φ (Set.Ioc a b) :=
      hmono.mono (fun x hx => Set.mem_Ici.mpr (Set.mem_Ioi.mp (hsubset hx)).le)
    have hbound : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), ‖φ x‖ ≤ |φ b| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg x (hsubset hx).le)]
      simpa [abs_of_nonneg (hφ_nonneg b (ha.trans hab))] using
        hmono (Set.mem_Ici.mpr (Set.mem_Ioi.mp (hsubset hx)).le)
          (Set.mem_Ici.mpr (ha.trans hab)) hx.2
    exact hf'.bdd_mul
      (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc hmono').aestronglyMeasurable hbound
  have h_interval_abs : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun s => |f s|) volume a b := by
    intro a b ha hab
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    have hsubset : Set.Ioc a b ⊆ Set.Ioi t₀ := fun _ hx => ha.trans_lt hx.1
    simpa only [Real.norm_eq_abs] using IntegrableOn.mono_set hf_integrable.norm hsubset
  have htail_small : ∀ ε : ℝ, 0 < ε → ∃ T, t₀ ≤ T ∧
      ∀ t, T ≤ t → ∫ s in T..t, |f s| < ε := by
    intro ε hε
    have hgIoi : MeasureTheory.IntegrableOn (fun s => |f s|) (Set.Ioi t₀) := by
      simpa [Real.norm_eq_abs] using hf_integrable.norm
    let L : ℝ := ∫ s in Set.Ioi t₀, |f s|
    have hlim : Filter.Tendsto (fun t => ∫ s in t₀..t, |f s|) Filter.atTop (nhds L) := by
      simpa [L] using
        (MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀ hgIoi Filter.tendsto_id)
    have hball : ∀ᶠ t in Filter.atTop, |(∫ s in t₀..t, |f s|) - L| < ε / 2 := by
      have := hlim.eventually (Metric.ball_mem_nhds L (half_pos hε))
      simpa [Real.dist_eq] using this
    rcases (eventually_atTop.1 hball) with ⟨T, hT⟩
    refine ⟨max t₀ T, le_max_left _ _, ?_⟩
    intro t ht
    have hT' : T ≤ t := le_trans (le_max_right _ _) ht
    have hmaxT : T ≤ max t₀ T := le_max_right _ _
    have hFt := hT t hT'
    have hFmax := hT (max t₀ T) hmaxT
    have hintT : IntervalIntegrable (fun s => |f s|) volume t₀ (max t₀ T) :=
      h_interval_abs (le_rfl) (le_max_left _ _)
    have hintt : IntervalIntegrable (fun s => |f s|) volume (max t₀ T) t :=
      h_interval_abs (le_max_left _ _) ht
    have heq : (∫ s in t₀..t, |f s|) =
        (∫ s in t₀..max t₀ T, |f s|) + ∫ s in max t₀ T..t, |f s| :=
      (intervalIntegral.integral_add_adjacent_intervals hintT hintt).symm
    have htail_eq : (∫ s in max t₀ T..t, |f s|) =
        (∫ s in t₀..t, |f s|) - ∫ s in t₀..max t₀ T, |f s| := by
      linarith [heq]
    rw [htail_eq]
    calc
      (∫ s in t₀..t, |f s|) - ∫ s in t₀..max t₀ T, |f s| =
          ((∫ s in t₀..t, |f s|) - L) - ((∫ s in t₀..max t₀ T, |f s|) - L) := by ring
      _ ≤ |(∫ s in t₀..t, |f s|) - L| + |(∫ s in t₀..max t₀ T, |f s|) - L| := by
        linarith [le_abs_self ((∫ s in t₀..t, |f s|) - L),
          neg_le_abs ((∫ s in t₀..max t₀ T, |f s|) - L)]
      _ < ε := by linarith
  have hφ_pos : ∀ᶠ t in Filter.atTop, 0 < φ t :=
    hφ.eventually (eventually_gt_atTop 0)
  apply Metric.tendsto_atTop.2
  intro ε hε
  rcases htail_small (ε / 2) (half_pos hε) with ⟨T, hT₀, htail⟩
  let C : ℝ := ∫ s in t₀..T, φ s * f s
  have hC : Filter.Tendsto (fun t => C / φ t) Filter.atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hφ C
  have hCsmall : ∀ᶠ t in Filter.atTop, |C / φ t| < ε / 2 := by
    have := hC.eventually (Metric.ball_mem_nhds 0 (half_pos hε))
    simpa only [Real.dist_eq, sub_zero, abs_div] using this
  rcases eventually_atTop.1 ((eventually_ge_atTop T).and (hφ_pos.and hCsmall)) with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro t htN
  rcases hN t htN with ⟨ht, hφt, hCt⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (h_interval_weighted (a := t₀) (b := T) le_rfl hT₀)
    (h_interval_weighted (a := T) (b := t) hT₀ ht)
  have htail_bound : |(∫ s in T..t, φ s * f s) / φ t| ≤ ∫ s in T..t, |f s| := by
    rw [abs_div, abs_of_pos hφt]
    apply (div_le_iff₀ hφt).mpr
    calc
      |∫ s in T..t, φ s * f s| ≤ ∫ s in T..t, |φ s * f s| :=
        intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ s in T..t, φ t * |f s| := by
        apply intervalIntegral.integral_mono_on ht
          (h_interval_weighted hT₀ ht).abs
          ((h_interval_abs hT₀ ht).const_mul _)
        intro s hs
        rw [abs_mul, abs_of_nonneg (hφ_nonneg s (le_trans hT₀ hs.1))]
        exact mul_le_mul_of_nonneg_right
          (hmono (Set.mem_Ici.mpr (hT₀.trans hs.1)) (Set.mem_Ici.mpr (hT₀.trans ht)) hs.2)
          (abs_nonneg _)
      _ = (∫ s in T..t, |f s|) * φ t := by
        rw [intervalIntegral.integral_const_mul, mul_comm]
  have hfinal : |(∫ s in t₀..t, φ s * f s) / φ t| < ε := by
   rw [show (∫ s in t₀..t, φ s * f s) / φ t = C / φ t +
      (∫ s in T..t, φ s * f s) / φ t by
    dsimp [C]
    rw [← hsplit, add_div]]
   calc
     |C / φ t + (∫ s in T..t, φ s * f s) / φ t| ≤
         |C / φ t| + |(∫ s in T..t, φ s * f s) / φ t| := abs_add_le _ _
     _ ≤ |C / φ t| + ∫ s in T..t, |f s| := by gcongr
     _ < ε := by linarith [htail t ht]
  simpa [Real.dist_eq, abs_div] using hfinal
end AttouchFadiliKungurtsevHessianDamping2023
