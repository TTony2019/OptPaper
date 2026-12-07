import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_2
import Mathlib

open Filter Topology

private theorem tail_integral_tendsto_zero {t₀ : ℝ} (f : ℝ → ℝ)
    (hf : MeasureTheory.IntegrableOn f (Set.Ici t₀)) :
    Tendsto (fun T : ℝ => ∫ s in Set.Ioi T, f s) atTop (𝓝 0) := by
  have h := MeasureTheory.tendsto_setIntegral_of_antitone
    (f := f) (μ := MeasureTheory.volume) (s := fun T : ℝ => Set.Ioi T)
    (fun T => measurableSet_Ioi)
    (fun x y hxy => Set.Ioi_subset_Ioi hxy)
    ⟨t₀, hf.mono_set Set.Ioi_subset_Ici_self⟩
  have hinter : (⋂ T : ℝ, Set.Ioi T) = ∅ := by
    ext x
    constructor
    · intro hx
      exact (lt_irrefl x) (Set.mem_iInter.mp hx x)
    · simp
  simpa [hinter] using h

private theorem weighted_interval_le_tail {t₀ T t : ℝ} {a h : ℝ → ℝ}
    (ha_nonneg : ∀ s, t₀ ≤ s → 0 ≤ a s)
    (ha_local : ∀ u v, t₀ ≤ u → u ≤ v → IntervalIntegrable a MeasureTheory.volume u v)
    (hh_nonneg : ∀ s, t₀ ≤ s → 0 ≤ h s)
    (hh_mono : AntitoneOn h (Set.Ici t₀))
    (hint : MeasureTheory.IntegrableOn (fun s => a s * h s) (Set.Ici t₀))
    (ht₀ : t₀ ≤ T) (hTt : T ≤ t) :
    h t * (∫ s in T..t, a s) ≤ ∫ s in Set.Ioi T, a s * h s := by
  have hf_interval : IntervalIntegrable (fun s => a s * h s) MeasureTheory.volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTt]
    exact hint.mono_set (show Set.Ioc T t ⊆ Set.Ici t₀ from fun s hs =>
      ht₀.trans (le_of_lt hs.1))
  have hpoint : ∀ s ∈ Set.Icc T t, h t * a s ≤ a s * h s := by
    intro s hs
    have hhs : h t ≤ h s :=
      hh_mono (ht₀.trans hs.1) (ht₀.trans hTt) hs.2
    nlinarith [mul_le_mul_of_nonneg_left hhs (ha_nonneg s (ht₀.trans hs.1))]
  have hinterval : (∫ s in T..t, h t * a s) ≤ ∫ s in T..t, a s * h s :=
    intervalIntegral.integral_mono_on hTt ((ha_local T t ht₀ hTt).const_mul (h t)) hf_interval hpoint
  have htail : (∫ s in T..t, a s * h s) ≤ ∫ s in Set.Ioi T, a s * h s := by
    rw [intervalIntegral.integral_of_le hTt]
    apply MeasureTheory.setIntegral_mono_set
    · exact hint.mono_set (show Set.Ioi T ⊆ Set.Ici t₀ from fun s hs =>
        ht₀.trans (le_of_lt hs))
    · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
        mul_nonneg (ha_nonneg s (ht₀.trans (le_of_lt hs)))
          (hh_nonneg s (ht₀.trans (le_of_lt hs)))
    · exact Set.Ioc_subset_Ioi_self.eventuallyLE
  rw [intervalIntegral.integral_const_mul] at hinterval
  exact hinterval.trans htail

/-- The weighted monotone decay lemma of Attouch--Cabot. -/
theorem weighted_monotone_decay {t₀ : ℝ} (a h : ℝ → ℝ)
    (ha_nonneg : ∀ t, t₀ ≤ t → 0 ≤ a t)
    (ha_local : ∀ u v, t₀ ≤ u → u ≤ v → IntervalIntegrable a MeasureTheory.volume u v)
    (hh_nonneg : ∀ t, t₀ ≤ t → 0 ≤ h t)
    (hh_mono : AntitoneOn h (Set.Ici t₀))
    (hA : Tendsto (fun t => ∫ s in t₀..t, a s) atTop atTop)
    (hint : MeasureTheory.IntegrableOn (fun t => a t * h t) (Set.Ici t₀)) :
    IsLittleOAtTop h (fun t => (∫ s in t₀..t, a s)⁻¹) := by
  let A : ℝ → ℝ := fun t => ∫ s in t₀..t, a s
  let f : ℝ → ℝ := fun s => a s * h s
  have htail : Tendsto (fun T : ℝ => ∫ s in Set.Ioi T, f s) atTop (𝓝 0) :=
    tail_integral_tendsto_zero f hint
  have hinterval (T t : ℝ) (ht₀ : t₀ ≤ T) (hTt : T ≤ t) :
      h t * (A t - A T) ≤ ∫ s in Set.Ioi T, f s := by
    have hdifference : (∫ s in T..t, a s) = A t - A T := by
      rw [show A t = ∫ s in t₀..t, a s by rfl,
        show A T = ∫ s in t₀..T, a s by rfl]
      symm
      exact intervalIntegral.integral_interval_sub_left
        (ha_local t₀ t le_rfl (ht₀.trans hTt)) (ha_local t₀ T le_rfl ht₀)
    rw [← hdifference]
    exact weighted_interval_le_tail ha_nonneg ha_local hh_nonneg hh_mono hint ht₀ hTt
  have hfactor (T : ℝ) (hT : t₀ ≤ T) :
      ∀ᶠ t in atTop, A t * h t ≤ 2 * ∫ s in Set.Ioi T, f s := by
    filter_upwards [tendsto_atTop.1 hA (2 * A T), eventually_ge_atTop T] with t htlarge htT
    have hhalf : A t / 2 ≤ A t - A T := by
      dsimp [A] at htlarge ⊢
      linarith
    have hnonneg : 0 ≤ h t := hh_nonneg t (hT.trans htT)
    have hmul := mul_le_mul_of_nonneg_left hhalf hnonneg
    have hcore := hinterval T t hT htT
    calc
      A t * h t = 2 * (h t * (A t / 2)) := by ring
      _ ≤ 2 * (h t * (A t - A T)) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ ≤ 2 * ∫ s in Set.Ioi T, f s := mul_le_mul_of_nonneg_left hcore (by norm_num)
  have hprod : Tendsto (fun t => A t * h t) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    rcases Metric.tendsto_atTop.1 htail (ε / 2) (by linarith) with ⟨N, hN⟩
    let T := max t₀ N
    have hT : t₀ ≤ T := le_max_left _ _
    have htail_small : ∫ s in Set.Ioi T, f s < ε / 2 := by
      have hdist := hN T (le_max_right _ _)
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    rcases eventually_atTop.1 (hfactor T hT) with ⟨N₁, hN₁⟩
    rcases eventually_atTop.1 (tendsto_atTop.1 hA 0) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ (max N₂ t₀), fun t ht => ?_⟩
    have hbound := hN₁ t ((le_max_left N₁ (max N₂ t₀)).trans ht)
    have hApos := hN₂ t ((le_max_left N₂ t₀).trans
      ((le_max_right N₁ (max N₂ t₀)).trans ht))
    have htt₀ : t₀ ≤ t := (le_max_right N₂ t₀).trans
      ((le_max_right N₁ (max N₂ t₀)).trans ht)
    have hnonneg : 0 ≤ A t * h t :=
      mul_nonneg (by simpa [A] using hApos) (hh_nonneg t htt₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  unfold IsLittleOAtTop
  have hApos : ∀ᶠ t in atTop, 0 < A t := by
    filter_upwards [tendsto_atTop.1 hA 1] with t ht
    exact lt_of_lt_of_le zero_lt_one (by simpa [A] using ht)
  refine ⟨?_, ?_⟩
  · rcases eventually_atTop.1 hApos with ⟨N, hN⟩
    refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro t ht
    exact inv_pos.mpr (hN t ((le_max_left _ _).trans ht))
  · apply hprod.congr'
    filter_upwards [hApos] with t ht
    dsimp [A]
    field_simp
