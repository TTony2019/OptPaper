import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_4
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_9

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace

private theorem cor_8_kernel_cont {a : ℝ} {γ p Γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Ici a))
    (hp : ∀ t ≥ a, p t = Real.exp (∫ s in a..t, γ s))
    (h₀ : IntegrableOn (fun s => (p s)⁻¹) (Set.Ici a))
    (hΓ : ∀ t ≥ a, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ContinuousOn Γ (Set.Ici a) := by
  let f : ℝ → ℝ := fun t => (p t)⁻¹
  have hlocal (g : ℝ → ℝ) (hg : ∀ b > a, IntervalIntegrable g volume a b) :
      ContinuousOn (fun t => ∫ s in a..t, g s) (Set.Ici a) := by
    intro t ht
    let b := t + 1
    have hab : a < b := by dsimp [b]; exact lt_of_le_of_lt ht (by linarith)
    have hh := intervalIntegral.continuousOn_primitive_interval' (hg b hab) (Set.left_mem_uIcc : a ∈ Set.uIcc a b)
    rw [Set.uIcc_of_le hab.le] at hh
    apply (hh t ⟨ht, by dsimp [b]; linarith⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (show t < b by dsimp [b]; linarith))] with z hz₁ hz₂
    exact ⟨hz₁, hz₂.le⟩
  have hg := hlocal γ (fun b hb =>
    (hγ.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb.le)
  have hpcont := (Real.continuous_exp.comp_continuousOn hg).congr hp
  have hf := hlocal f (fun b hb => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    exact h₀.mono_set (fun t ht => ht.1.le))
  have htail (t : ℝ) (ht : a ≤ t) :
      (∫ s, if t ≤ s then f s else 0) = (∫ s in Set.Ioi a, f s) - ∫ s in a..t, f s := by
    change (∫ s, (Set.Ici t).indicator f s) = _
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    have h := intervalIntegral.integral_Ioi_sub_Ioi (h₀.mono_set Set.Ioi_subset_Ici_self) ht
    linarith
  have hcont : ContinuousOn (fun t => p t * ((∫ s in Set.Ioi a, f s) - ∫ s in a..t, f s)) (Set.Ici a) :=
    hpcont.mul (continuousOn_const.sub hf)
  exact hcont.congr (fun t ht => by rw [← htail t ht]; exact hΓ t ht)



private theorem cor_8_tail_bounds_of_gamma_asymptotic {r : ℝ} {Γ : ℝ → ℝ}
    (hr : 0 < r)
    (hΓ : Filter.Tendsto (fun t => Γ t / (1 / (r * t))) Filter.atTop (nhds 1)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ T, 1 < T ∧ ∀ t ≥ T,
      (1 - ε) / (r * t) ≤ Γ t ∧ Γ t ≤ (1 + ε) / (r * t) := by
  intro ε hε hεone
  have htail : ∀ᶠ t in Filter.atTop,
      1 - ε < Γ t / (1 / (r * t)) ∧ Γ t / (1 / (r * t)) < 1 + ε := by
    filter_upwards [hΓ.eventually (eventually_gt_nhds (by linarith : 1 - ε < 1)),
      hΓ.eventually (eventually_lt_nhds (by linarith : 1 < 1 + ε))] with t ht₁ ht₂
    exact ⟨ht₁, ht₂⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp htail
  refine ⟨max B 2, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
    (le_trans (le_max_right B 2) ht)
  have hrt : 0 < r * t := mul_pos hr htpos
  have hd : 0 < 1 / (r * t) := one_div_pos.mpr hrt
  have hq := hB t (le_trans (le_max_left B 2) ht)
  have heq : Γ t / (1 / (r * t)) * (1 / (r * t)) = Γ t := by
    field_simp [ne_of_gt hrt]
  constructor
  · calc
      (1 - ε) / (r * t) = (1 - ε) * (1 / (r * t)) := by ring
      _ ≤ (Γ t / (1 / (r * t))) * (1 / (r * t)) :=
        mul_le_mul_of_nonneg_right hq.1.le hd.le
      _ = Γ t := heq
  · calc
      Γ t = (Γ t / (1 / (r * t))) * (1 / (r * t)) := heq.symm
      _ ≤ (1 + ε) * (1 / (r * t)) :=
        mul_le_mul_of_nonneg_right hq.2.le hd.le
      _ = (1 + ε) / (r * t) := by ring

private theorem cor_8_primitive_div_log_tendsto {t₀ r : ℝ} {Γ : ℝ → ℝ}
    (hr : 0 < r) (hΓcont : ContinuousOn Γ (Set.Ici t₀))
    (hΓasymp : Filter.Tendsto (fun t => Γ t / (1 / (r * t))) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun t => (∫ s in t₀..t, Γ s) / Real.log t) Filter.atTop (nhds (1 / r)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (1 / 2) (r * δ / 8)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεone : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨T, hTone, htail⟩ := cor_8_tail_bounds_of_gamma_asymptotic hr hΓasymp ε hε hεone
  let U : ℝ := max T t₀
  let C : ℝ := ∫ s in t₀..U, Γ s
  have hUT : T ≤ U := le_max_left _ _
  have htU : t₀ ≤ U := le_max_right _ _
  have hUpos : 0 < U := lt_of_lt_of_le (lt_trans zero_lt_one hTone) hUT
  have hlogTop : Filter.Tendsto (fun t : ℝ => Real.log t) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop
  have hCdiv : Filter.Tendsto (fun t : ℝ => C / Real.log t) Filter.atTop (nhds 0) :=
    hlogTop.const_div_atTop C
  have hUdiv : Filter.Tendsto (fun t : ℝ => Real.log U / Real.log t) Filter.atTop (nhds 0) :=
    hlogTop.const_div_atTop (Real.log U)
  let lo : ℝ := (1 - ε) / r
  let hi : ℝ := (1 + ε) / r
  have hlo : Filter.Tendsto (fun t : ℝ => C / Real.log t + lo * (1 - Real.log U / Real.log t))
      Filter.atTop (nhds lo) := by
    convert hCdiv.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hUdiv)) using 1 <;>
      simp [lo]
  have hhi : Filter.Tendsto (fun t : ℝ => C / Real.log t + hi * (1 - Real.log U / Real.log t))
      Filter.atTop (nhds hi) := by
    convert hCdiv.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hUdiv)) using 1 <;>
      simp [hi]
  have hcloseLo : |lo - 1 / r| < δ / 4 := by
    have hbound : ε ≤ r * δ / 8 := min_le_right _ _
    have hrne : r ≠ 0 := ne_of_gt hr
    rw [show lo - 1 / r = - ε / r by simp [lo]; field_simp; ring, abs_div,
      abs_neg, abs_of_pos hε, abs_of_pos hr]
    calc
      ε / r ≤ (r * δ / 8) / r := div_le_div_of_nonneg_right hbound hr.le
      _ = δ / 8 := by field_simp
      _ < δ / 4 := by linarith
  have hcloseHi : |hi - 1 / r| < δ / 4 := by
    have hbound : ε ≤ r * δ / 8 := min_le_right _ _
    have hrne : r ≠ 0 := ne_of_gt hr
    rw [show hi - 1 / r = ε / r by simp [hi]; field_simp; ring, abs_div,
      abs_of_pos hε, abs_of_pos hr]
    calc
      ε / r ≤ (r * δ / 8) / r := div_le_div_of_nonneg_right hbound hr.le
      _ = δ / 8 := by field_simp
      _ < δ / 4 := by linarith
  have htailbounds : ∀ t ≥ U,
      C + lo * (Real.log t - Real.log U) ≤ ∫ s in t₀..t, Γ s ∧
      (∫ s in t₀..t, Γ s) ≤ C + hi * (Real.log t - Real.log U) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hUpos ht
    have hΓint : IntervalIntegrable Γ MeasureTheory.volume U t :=
      (hΓcont.mono (fun s hs => le_trans htU hs.1)).intervalIntegrable_of_Icc ht
    have hrecCont (a : ℝ) : ContinuousOn (fun s : ℝ => a / (r * s)) (Set.Icc U t) := by
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_const.mul continuousOn_id
      · intro s hs
        exact ne_of_gt (mul_pos hr (lt_of_lt_of_le hUpos hs.1))
    have hrecInt (a : ℝ) : IntervalIntegrable (fun s : ℝ => a / (r * s))
        MeasureTheory.volume U t := (hrecCont a).intervalIntegrable_of_Icc ht
    have hlowInt : (∫ s in U..t, (1 - ε) / (r * s)) ≤ ∫ s in U..t, Γ s := by
      apply intervalIntegral.integral_mono_on ht (hrecInt _) hΓint
      intro s hs
      exact (htail s (le_trans hUT hs.1)).1
    have huppInt : (∫ s in U..t, Γ s) ≤ ∫ s in U..t, (1 + ε) / (r * s) := by
      apply intervalIntegral.integral_mono_on ht hΓint (hrecInt _)
      intro s hs
      exact (htail s (le_trans hUT hs.1)).2
    have heval (a : ℝ) : (∫ s in U..t, a / (r * s)) = (a / r) * (Real.log t - Real.log U) := by
      rw [show (fun s : ℝ => a / (r * s)) = fun s => (a / r) * (1 / s) by
        funext s
        field_simp [ne_of_gt hr], intervalIntegral.integral_const_mul, integral_one_div_of_pos hUpos htpos,
        Real.log_div (ne_of_gt htpos) (ne_of_gt hUpos)]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hΓcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc htU) hΓint
    constructor
    · rw [← hsplit]
      dsimp [C, lo]
      linarith [hlowInt, heval (1 - ε)]
    · rw [← hsplit]
      dsimp [C, hi]
      linarith [huppInt, heval (1 + ε)]
  obtain ⟨Nlo, hNlo⟩ := (Metric.tendsto_atTop.mp hlo) (δ / 4) (by linarith)
  obtain ⟨Nhi, hNhi⟩ := (Metric.tendsto_atTop.mp hhi) (δ / 4) (by linarith)
  refine ⟨max (max U Nlo) (max Nhi 2), ?_⟩
  intro t ht
  have htU' : U ≤ t := by linarith [le_max_left U Nlo, le_max_left (max U Nlo) (max Nhi 2)]
  have htlo : Nlo ≤ t := by linarith [le_max_right U Nlo, le_max_left (max U Nlo) (max Nhi 2)]
  have hthi : Nhi ≤ t := by linarith [le_max_left Nhi 2, le_max_right (max U Nlo) (max Nhi 2)]
  have ht2 : 2 ≤ t := by linarith [le_max_right Nhi 2, le_max_right (max U Nlo) (max Nhi 2)]
  have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
  have hb := htailbounds t htU'
  have hdivlo := (div_le_div_iff_of_pos_right hlogpos).mpr hb.1
  have hdivhi := (div_le_div_iff_of_pos_right hlogpos).mpr hb.2
  have hnormlo := hNlo t htlo
  have hnormhi := hNhi t hthi
  have hloeq : (C + lo * (Real.log t - Real.log U)) / Real.log t =
      C / Real.log t + lo * (1 - Real.log U / Real.log t) := by
    field_simp [ne_of_gt hlogpos]
  have hhieq : (C + hi * (Real.log t - Real.log U)) / Real.log t =
      C / Real.log t + hi * (1 - Real.log U / Real.log t) := by
    field_simp [ne_of_gt hlogpos]
  rw [hloeq] at hdivlo
  rw [hhieq] at hdivhi
  rw [Real.dist_eq] at hnormlo hnormhi ⊢
  have hlower : 1 / r - δ / 2 < (∫ s in t₀..t, Γ s) / Real.log t := by
    rw [abs_lt] at hnormlo
    rw [abs_lt] at hcloseLo
    linarith [hdivlo]
  have hupper : (∫ s in t₀..t, Γ s) / Real.log t < 1 / r + δ / 2 := by
    rw [abs_lt] at hnormhi
    rw [abs_lt] at hcloseHi
    linarith [hdivhi]
  rw [abs_lt]
  constructor <;> linarith

private theorem cor_8_integrable_of_eventual_dominance {f g : ℝ → ℝ} {a T C : ℝ}
    (hT : a ≤ T) (hprefix : MeasureTheory.IntegrableOn f (Set.Icc a T))
    (hg : MeasureTheory.IntegrableOn g (Set.Ici T))
    (hfmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ici T)))
    (hdom : ∀ t ≥ T, 0 ≤ f t ∧ f t ≤ C * g t) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  have hmajor : MeasureTheory.IntegrableOn (fun t => C * g t) (Set.Ici T) := by
    exact hg.const_mul C
  have htail : MeasureTheory.IntegrableOn f (Set.Ici T) := by
    change MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ici T))
    change MeasureTheory.Integrable (fun t => C * g t)
      (MeasureTheory.volume.restrict (Set.Ici T)) at hmajor
    apply hmajor.mono' hfmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have hd := hdom t ht
    rw [Real.norm_eq_abs, abs_of_nonneg hd.1]
    exact hd.2
  have hset : Set.Icc a T ∪ Set.Ici T = Set.Ici a := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (ht | ht) <;> linarith
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_ge h)
  rw [← hset]
  exact hprefix.union htail

private theorem cor_8_log_over_primitive {r : ℝ} {F : ℝ → ℝ} (hr : 0 < r)
    (hFlog : Filter.Tendsto (fun t => F t / Real.log t) Filter.atTop (nhds (1 / r))) :
    Filter.Tendsto (fun t => Real.log t / F t) Filter.atTop (nhds r) := by
  have hinv := hFlog.inv₀ (one_div_ne_zero (ne_of_gt hr))
  have hinv' : Filter.Tendsto (fun t => (F t / Real.log t)⁻¹) Filter.atTop (nhds r) := by
    convert hinv using 1
    field_simp [ne_of_gt hr]
  apply hinv'.congr'
  have hlogne : ∀ᶠ t in Filter.atTop, Real.log t ≠ 0 := by
    filter_upwards [Real.tendsto_log_atTop.eventually
      (Filter.eventually_gt_atTop (0 : ℝ))] with t ht
    linarith
  have hquotne : ∀ᶠ t in Filter.atTop, F t / Real.log t ≠ 0 := by
    filter_upwards [hFlog.eventually
      (eventually_gt_nhds (show (0 : ℝ) < 1 / r by positivity))] with t ht
    linarith
  filter_upwards [hlogne, hquotne] with t htlog hF
  have hFne : F t ≠ 0 := by
    intro hz
    apply hF
    simp [hz, htlog]
  field_simp

private theorem cor_8_linear_kernel {t₀ r : ℝ} {γ p Γ : ℝ → ℝ}
    (hr : 0 < r) (hγ : ∀ t ≥ t₀, γ t = r * t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ContinuousOn Γ (Set.Ici t₀) ∧ IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) ∧
    Tendsto (fun t => Γ t / (1 / (r * t))) atTop (nhds 1) := by
  let δ : ℝ → ℝ := fun t => r * t
  have hi (b t : ℝ) : (∫ s in b..t, δ s) = (r / 2) * (t ^ 2 - b ^ 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hformula (t : ℝ) (ht : t₀ ≤ t) :
      p t = Real.exp ((r / 2) * (t ^ 2 - t₀ ^ 2)) := by
    rw [hp t ht]
    congr 1
    rw [← hi t₀ t]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact hγ s hs.1
  have h0 : IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) := by
    have hGauss := (integrable_exp_neg_mul_sq (b := r / 2) (by positivity)).const_mul
      (Real.exp ((r / 2) * t₀ ^ 2))
    apply hGauss.integrableOn.congr_fun _ measurableSet_Ici
    intro t ht
    change Real.exp ((r / 2) * t₀ ^ 2) * Real.exp (-(r / 2) * t ^ 2) = (p t)⁻¹
    rw [hformula t ht, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hγc : ContinuousOn γ (Set.Ici t₀) :=
    (continuousOn_const.mul continuousOn_id).congr hγ
  refine ⟨cor_8_kernel_cont hγc hp h0 hΓ, h0, ?_⟩
  let a := max t₀ 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let P := fun t => Real.exp (∫ s in a..t, δ s)
  let K := fun t => P t * ∫ s, if t ≤ s then (P s)⁻¹ else 0
  let C := Real.exp ((r / 2) * (a ^ 2 - t₀ ^ 2))
  have hP (t : ℝ) (ht : a ≤ t) : p t = C * P t := by
    rw [hformula t ((le_max_left _ _).trans ht)]
    dsimp [P, C]
    rw [hi, ← Real.exp_add]
    congr 1
    ring
  have hratiot : Tendsto (fun t : ℝ => deriv δ t / δ t ^ 2) atTop (nhds 0) := by
    have hlarge := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop
      (show 0 < r ^ 2 by positivity)
    refine (hlarge.const_div_atTop r).congr' ?_
    filter_upwards with t
    have hd : deriv δ t = r := by
      simpa [δ] using ((hasDerivAt_id t).const_mul r).deriv
    rw [hd]
    simp [δ, mul_pow]
  have hraw := prop_4 a δ P K 0 (by norm_num)
    (fun t ht => ⟨mul_pos hr (ha.trans_le ht), Real.exp_pos _⟩)
    ((Differentiable.mul (differentiable_const r) differentiable_id).differentiableOn)
    (fun _ => rfl) (fun _ _ => rfl) (by simpa using hratiot)
  refine (show Tendsto (fun t => K t / (1 / (r * t))) atTop (nhds 1) by
    simpa [δ] using hraw).congr' ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  have htail : (fun s => if t ≤ s then (p s)⁻¹ else 0) =
      fun s => C⁻¹ * (if t ≤ s then (P s)⁻¹ else 0) := by
    funext s
    by_cases hs : t ≤ s
    · simp [hs, hP s (ht.trans hs), mul_comm]
    · simp [hs]
  have hC : C ≠ 0 := (Real.exp_pos _).ne'
  have heq : Γ t = K t := by
    rw [hΓ t ((le_max_left _ _).trans ht), hP t ht, htail, integral_const_mul]
    simp only [K]
    rw [mul_comm C (P t), mul_assoc, ← mul_assoc C, mul_inv_cancel₀ hC, one_mul]
  rw [heq]

private theorem cor_8_kernel_deriv {a t : ℝ} {γ p Γ : ℝ → ℝ}
    (ht : a < t) (hγ : ContinuousOn γ (Set.Ici a))
    (hp : ∀ s ≥ a, p s = Real.exp (∫ u in a..s, γ u))
    (h₀ : IntegrableOn (fun s => (p s)⁻¹) (Set.Ici a))
    (hΓ : ∀ s ≥ a, Γ s = p s * ∫ u, if s ≤ u then (p u)⁻¹ else 0) :
    HasDerivAt Γ (γ t * Γ t - 1) t := by
  let q : ℝ → ℝ := fun s => (p s)⁻¹
  have hneigh := Ici_mem_nhds ht
  have hInt : IntervalIntegrable γ volume a t :=
    (hγ.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
  have hγmeas : StronglyMeasurableAtFilter γ (nhds t) volume := by
    refine ⟨Set.Ici a, hneigh, ?_⟩
    exact hγ.aestronglyMeasurable measurableSet_Ici
  have hA := intervalIntegral.integral_hasDerivAt_right hInt hγmeas (hγ.continuousAt hneigh)
  have hpD : HasDerivAt p (p t * γ t) t := by
    rw [hp t ht.le]
    apply hA.exp.congr_of_eventuallyEq
    filter_upwards [hneigh] with s hs
    exact hp s hs
  have hqInt : IntervalIntegrable q volume a t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact h₀.mono_set (fun s hs => hs.1.le)
  have hqmeas : StronglyMeasurableAtFilter q (nhds t) volume :=
    ⟨Set.Ici a, hneigh, h₀.aestronglyMeasurable⟩
  have hpt : 0 < p t := hp t ht.le ▸ Real.exp_pos _
  have hqD := intervalIntegral.integral_hasDerivAt_right hqInt hqmeas
    (hpD.continuousAt.inv₀ hpt.ne')
  let Q : ℝ → ℝ := fun s => (∫ u in Set.Ioi a, q u) - ∫ u in a..s, q u
  have hQD : HasDerivAt Q (-q t) t := by
    simpa [Q] using (hasDerivAt_const t (∫ u in Set.Ioi a, q u)).sub hqD
  have hEq (s : ℝ) (hs : a ≤ s) : Γ s = p s * Q s := by
    rw [hΓ s hs]
    change p s * (∫ u, (Set.Ici s).indicator q u) = _
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    congr 1
    dsimp [Q]
    linarith [intervalIntegral.integral_Ioi_sub_Ioi (h₀.mono_set Set.Ioi_subset_Ici_self) hs]
  have hEq' : Γ =ᶠ[nhds t] fun s => p s * Q s := by
    filter_upwards [hneigh] with s hs
    exact hEq s hs
  have hprod := (hpD.mul hQD).congr_of_eventuallyEq hEq'
  convert hprod using 1
  rw [hEq t ht.le]
  dsimp [q]
  field_simp [hpt.ne']
  ring

private theorem cor_8_integrable_of_bounded_primitive {f : ℝ → ℝ} {a C : ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hn : ∀ t ≥ a, 0 ≤ f t)
    (hC : ∀ t ≥ a, (∫ s in a..t, f s) ≤ C) : IntegrableOn f (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded C a (b := id) (l := atTop)
  · intro t
    exact ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact tendsto_id
  · filter_upwards [eventually_ge_atTop a] with t ht
    refine le_trans (le_of_eq ?_) (hC t ht)
    apply intervalIntegral.integral_congr
    change Set.EqOn (fun s => ‖f s‖) f (Set.uIcc a t)
    rw [Set.uIcc_of_le ht]
    exact fun s hs => Real.norm_of_nonneg (hn s hs.1)

private theorem cor_8_integral_le_of_deriv {B f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (d : ℝ → ℝ)
    (hB : ∀ t ≥ a, HasDerivAt B (d t) t)
    (hd : ContinuousOn d (Set.Ici a)) (hf : ContinuousOn f (Set.Ici a))
    (h : ∀ t ≥ a, f t ≤ d t) :
    (∫ t in a..b, f t) ≤ B b - B a := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hB t (by rw [Set.uIcc_of_le hab] at ht; exact ht.1))
    ((hd.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_mono_on hab
    ((hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hab)
    ((hd.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hab) (fun t ht => h t ht.1)

private theorem cor_8_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → ℝ}
    (hc : ConvexOn ℝ Set.univ Φ) {z y : H} (hz : DifferentiableAt ℝ Φ z) :
    inner ℝ (gradient Φ z) (y - z) ≤ Φ y - Φ z := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
  have hline : ∀ r : ℝ, line r = z + r • (y - z) := by
    intro r
    simp [line, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hd : HasDerivAt line (y - z) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall hline)
  have hzero : line 0 = z := by simp [line]
  have hone : line 1 = y := by simp [line]
  have hc' : ConvexOn ℝ Set.univ (Φ ∘ line) := by simpa using hc.comp_affineMap line
  have hz' : HasFDerivAt Φ (fderiv ℝ Φ z) (line 0) := hzero.symm ▸ hz.hasFDerivAt
  have h := hc'.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) (by simpa [hzero] using hz'.comp_hasDerivAt 0 hd)
  simpa [slope, Function.comp_def, hzero, hone, inner_gradient_left hz] using h

/-- Corollary 4.6 for linear damping. The gap integral uses a positive initial
time because its weight has a singularity at zero. -/
theorem cor_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hx : IsInertialGradientTrajectory t₀ γ Phi x)
    (ht₀ : 0 ≤ t₀) (hr : 0 < r) (hγ : ∀ t ≥ t₀, γ t = r * t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    let gap := fun t => Phi (x t) - Phi xbar
    let speed := fun t => ‖derivWithin x (Set.Ici t₀) t‖
    (0 < t₀ → IntegrableOn (fun t => gap t / t) (Set.Ici t₀)) ∧
    IntegrableOn (fun t => t * Real.log t * speed t ^ 2) (Set.Ici t₀) ∧
    Tendsto (fun t => gap t * Real.log t) atTop (nhds 0) ∧
    Tendsto (fun t => speed t * Real.sqrt (Real.log t)) atTop (nhds 0) ∧
    ∃ z ∈ Optimization.argminSet Phi,
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun t => f (x t)) atTop (nhds (f z))) ∧
      (((interior (Optimization.argminSet Phi)).Nonempty ∨ (∀ w, Phi (-w) = Phi w)) →
        Tendsto x atTop (nhds z)) := by
  obtain ⟨hΓcont, h₀, hΓasymp⟩ := cor_8_linear_kernel hr hγ hp hΓ
  have hFlog := cor_8_primitive_div_log_tendsto hr hΓcont hΓasymp
  have hFdiv : Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop atTop := by
    have hhalf : (1 / (2 * r)) < 1 / r := by
      have hx : 0 < 1 / r := by positivity
      rw [show 1 / (2 * r) = (1 / r) / 2 by ring]
      linarith
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_log_atTop.const_mul_atTop (show 0 < 1 / (2 * r) by positivity))
    filter_upwards [hFlog.eventually (eventually_gt_nhds hhalf), eventually_gt_atTop 1] with t hl ht
    have hp := Real.log_pos ht
    exact ((lt_div_iff₀ hp).mp hl).le
  intro gap speed
  let I := Set.Ici t₀
  let v := derivWithin x I
  let u : ℝ → H := fun t => gradient Phi (x t)
  let E : ℝ → ℝ := fun t => gap t + (1 / 2 : ℝ) * speed t ^ 2
  rcases hx with ⟨hx, hode⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Ici _
  have hv := hx.derivWithin hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hγc : ContinuousOn γ I := (continuousOn_const.mul continuousOn_id).congr hγ
  have hug : Continuous (gradient Phi) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hPhi.continuous_fderiv (by norm_num))
  have huc : ContinuousOn u I := hug.comp_continuousOn hx.continuousOn
  have hgc : ContinuousOn gap I :=
    (hPhi.continuous.comp_continuousOn hx.continuousOn).sub continuousOn_const
  have hsc : ContinuousOn speed I := hv.continuousOn.norm
  have hgap (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
  have hEpos (t : ℝ) : 0 ≤ E t := add_nonneg (hgap t) (by positivity)
  have hΓpos (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Γ t := by
    have hp_pos (s : ℝ) (hs : t₀ ≤ s) : 0 < p s := hp s hs ▸ Real.exp_pos _
    rw [hΓ t ht]
    apply mul_nonneg (hp_pos t ht).le (integral_nonneg _)
    intro s
    change 0 ≤ (if t ≤ s then (p s)⁻¹ else 0)
    split_ifs with hs
    · exact inv_nonneg.mpr (hp_pos s (ht.trans hs)).le
    · exact le_rfl
  have hΓlim : Tendsto (fun t => γ t * Γ t - 1) atTop (nhds 0) := by
    have hlim := hΓasymp.sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [sub_self] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop t₀] with t ht
    change Γ t / (1 / (r * t)) - 1 = γ t * Γ t - 1
    rw [one_div, div_inv_eq_mul, hγ t ht, mul_comm (Γ t) (r * t)]
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hΓlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let a := max (max T (t₀ + 1)) 2
  have ha : t₀ < a := lt_of_lt_of_le (by linarith) ((le_max_right T (t₀ + 1)).trans (le_max_left _ _))
  have ha2 : 2 ≤ a := le_max_right _ _
  have hTa : T ≤ a := (le_max_left T (t₀ + 1)).trans (le_max_left _ _)
  have hsub : Set.Ici a ⊆ I := fun _ ht => ha.le.trans ht
  have hxD (t : ℝ) (ht : a ≤ t) : HasDerivAt x (v t) t :=
    ((hx.differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds (ha.trans_le ht))
  have hvD (t : ℝ) (ht : a ≤ t) : HasDerivAt v (-γ t • v t - u t) t := by
    have hd := ((hv.differentiableOn (by norm_num) t (hsub ht)).hasDerivWithinAt).hasDerivAt
      (Ici_mem_nhds (ha.trans_le ht))
    change HasDerivAt v (derivWithin v I t) t at hd
    convert hd using 1
    have he := (hode t (hsub ht)).2
    change derivWithin v I t + γ t • v t + u t = 0 at he
    have h := congrArg (fun w : H => w - u t - γ t • v t) he
    rw [neg_smul]
    calc
      -(γ t • v t) - u t = (0 : H) - u t - γ t • v t := by abel
      _ = derivWithin v I t := by simpa using h.symm
  have hgD (t : ℝ) (ht : a ≤ t) : HasDerivAt gap (inner ℝ (u t) (v t)) t := by
    have hd := (hode t (hsub ht)).1
    simpa only [gap, u, inner_gradient_left hd, Function.comp_def] using
      (hd.hasFDerivAt.comp_hasDerivAt t (hxD t ht)).sub_const (Phi xbar)
  have hED (t : ℝ) (ht : a ≤ t) : HasDerivAt E (-γ t * speed t ^ 2) t := by
    have h := (hgD t ht).add ((hasDerivAt_const t (1 / 2 : ℝ)).mul (hvD t ht).norm_sq)
    convert h using 1
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, zero_mul]
    rw [real_inner_comm (v t) (u t)]
    change -γ t * ‖v t‖ ^ 2 = _
    ring
  have hΓD (t : ℝ) (ht : a ≤ t) : HasDerivAt Γ (γ t * Γ t - 1) t :=
    cor_8_kernel_deriv (ha.trans_le ht) hγc hp h₀ hΓ
  let y : ℝ → H := fun t => x t + Γ t • v t
  have hyD (t : ℝ) (ht : a ≤ t) : HasDerivAt y (-(Γ t) • u t) t := by
    have h := (hxD t ht).add ((hΓD t ht).smul (hvD t ht))
    convert h using 1
    simp only [smul_sub, smul_neg, smul_smul, sub_smul, one_smul, neg_smul]
    rw [mul_comm (Γ t) (γ t)]
    abel
  let B (z : H) (t : ℝ) := Γ t ^ 2 * gap t + (1 / 2 : ℝ) * ‖y t - z‖ ^ 2
  let dB (z : H) (t : ℝ) := 2 * Γ t * (γ t * Γ t - 1) * gap t -
    Γ t * inner ℝ (u t) (x t - z)
  have hBD (z : H) (t : ℝ) (ht : a ≤ t) : HasDerivAt (B z) (dB z t) t := by
    have h := (((hΓD t ht).pow 2).mul (hgD t ht)).add
      ((hasDerivAt_const t (1 / 2 : ℝ)).mul ((hyD t ht).sub_const z).norm_sq)
    convert h using 1
    simp only [dB, y, inner_sub_left, inner_add_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, Nat.cast_ofNat, Pi.pow_apply,
      show (2 : ℕ) - 1 = 1 by decide, pow_one, zero_mul, zero_add,
      real_inner_comm (u t) (x t), real_inner_comm (u t) (v t), real_inner_comm (u t) z]
    ring
  have hdBc (z : H) : ContinuousOn (dB z) (Set.Ici a) := by
    apply ContinuousOn.mono _ hsub
    exact (((continuousOn_const.mul hΓcont).mul
      ((hγc.mul hΓcont).sub continuousOn_const)).mul hgc).sub
      (hΓcont.mul (huc.inner (hx.continuousOn.sub continuousOn_const)))
  have hineq (z : H) (hz : z ∈ Optimization.argminSet Phi) (t : ℝ) (ht : a ≤ t) :
      (1 / 2 : ℝ) * Γ t * gap t ≤ -(dB z t) := by
    have hs := cor_8_gradient_support hconvex (y := z) (hode t (hsub ht)).1
    have heq : Phi z = Phi xbar := le_antisymm (hz xbar) (hxbar z)
    rw [heq, ← neg_sub, inner_neg_right] at hs
    change -inner ℝ (u t) (x t - z) ≤ Phi xbar - Phi (x t) at hs
    have hsupport : gap t ≤ inner ℝ (u t) (x t - z) := by
      change Phi (x t) - Phi xbar ≤ _
      linarith only [hs]
    have hcoef := hT t (hTa.trans ht)
    have hpos := hΓpos t (hsub ht)
    have h₁ := mul_le_mul_of_nonneg_left hsupport hpos
    have h₂ := mul_le_mul_of_nonneg_left (show 2 * (γ t * Γ t - 1) ≤ 1 / 2 by
      linarith) (mul_nonneg hpos (hgap t))
    dsimp [dB]
    nlinarith only [h₁, h₂]
  have hΓgap : IntegrableOn (fun t => (1 / 2 : ℝ) * Γ t * gap t) (Set.Ici a) := by
    have hf : ContinuousOn (fun t => (1 / 2 : ℝ) * Γ t * gap t) (Set.Ici a) :=
      ((continuousOn_const.mul hΓcont).mul hgc).mono hsub
    apply cor_8_integrable_of_bounded_primitive hf
      (fun t ht => mul_nonneg (mul_nonneg (by norm_num) (hΓpos t (hsub ht))) (hgap t))
      (C := B xbar a)
    intro t ht
    have hle := cor_8_integral_le_of_deriv (B := fun s => -B xbar s) ht (fun s => -dB xbar s)
      (fun s hs => (hBD xbar s hs).neg) (hdBc xbar).neg hf (hineq xbar hxbar)
    have hBt : 0 ≤ B xbar t :=
      add_nonneg (mul_nonneg (sq_nonneg _) (hgap t)) (by positivity)
    exact hle.trans (by dsimp only; linarith only [hBt])
  have hgapInt : 0 < t₀ → IntegrableOn (fun t => gap t / t) I := by
    intro hpos
    obtain ⟨A, _, hA⟩ := cor_8_tail_bounds_of_gamma_asymptotic hr hΓasymp (1 / 2)
      (by norm_num) (by norm_num)
    let b := max a A
    have hab : a ≤ b := le_max_left _ _
    have htb : t₀ ≤ b := ha.le.trans hab
    have hf : ContinuousOn (fun t => gap t / t) I :=
      hgc.div continuousOn_id (fun t ht => (hpos.trans_le ht).ne')
    apply cor_8_integrable_of_eventual_dominance htb
      ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc)
      (g := fun t => (1 / 2 : ℝ) * Γ t * gap t)
      (C := 4 * r)
    · exact hΓgap.mono_set (fun _ ht => hab.trans ht)
    · exact (hf.mono (fun _ ht => htb.trans ht)).aestronglyMeasurable measurableSet_Ici
    · intro t ht
      have htpos := hpos.trans_le (htb.trans ht)
      refine ⟨div_nonneg (hgap t) htpos.le, ?_⟩
      have hl := (hA t ((le_max_right a A).trans ht)).1
      have hp := mul_pos hr htpos
      have hle := (div_le_iff₀ hp).mp hl
      apply (div_le_iff₀ htpos).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hle (hgap t)]
  have hdc : ContinuousOn (fun t => γ t * speed t ^ 2) (Set.Ici a) :=
    (hγc.mul (hsc.pow 2)).mono hsub
  have hγpos (t : ℝ) (ht : a ≤ t) : 0 < γ t := by
    rw [hγ t (hsub ht)]
    exact mul_pos hr (by linarith [ha2.trans ht])
  have hdiss : IntegrableOn (fun t => γ t * speed t ^ 2) (Set.Ici a) := by
    apply cor_8_integrable_of_bounded_primitive hdc
      (fun t ht => mul_nonneg (hγpos t ht).le (sq_nonneg _)) (C := E a)
    intro t ht
    have hh := cor_8_integral_le_of_deriv (B := fun s => -E s) ht
      (fun s => γ s * speed s ^ 2) (fun s hs => by simpa using (hED s hs).neg)
      hdc hdc (fun _ _ => le_rfl)
    linarith only [hh, hEpos t]
  have hEmono : AntitoneOn E (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact (hgc.add (continuousOn_const.mul (hsc.pow 2))).mono hsub
    · exact fun t ht => (hED t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hED t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγpos t (interior_subset ht)).le)
        (sq_nonneg _)
  have hΓspeed : IntegrableOn (fun t => Γ t * speed t ^ 2) I := by
    obtain ⟨A, _, hA⟩ := cor_8_tail_bounds_of_gamma_asymptotic hr hΓasymp (1 / 2)
      (by norm_num) (by norm_num)
    let b := max a A
    have hb : a ≤ b := le_max_left _ _
    have htb : t₀ ≤ b := ha.le.trans hb
    have hf := hΓcont.mul (hsc.pow 2)
    apply cor_8_integrable_of_eventual_dominance htb
      ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc)
      (hdiss.mono_set (fun _ ht => hb.trans ht))
      ((hf.mono (fun _ ht => htb.trans ht)).aestronglyMeasurable measurableSet_Ici)
      (C := (1 + 1 / 2) / r ^ 2)
    intro t ht
    have hat := hb.trans ht
    have ht1 : 1 ≤ t := (by norm_num : (1 : ℝ) ≤ 2).trans (ha2.trans hat)
    have hΓle := (hA t ((le_max_right a A).trans ht)).2
    rw [hγ t (hsub hat)]
    refine ⟨mul_nonneg (hΓpos t (hsub hat)) (sq_nonneg _), ?_⟩
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    calc
      Γ t ≤ (1 + 1 / 2) / (r * t) := hΓle
      _ ≤ (1 + 1 / 2) / r :=
        div_le_div_of_nonneg_left (by norm_num) hr (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr ht1)])
      _ = (1 + 1 / 2) / r ^ 2 * (r * 1) := by field_simp
      _ ≤ (1 + 1 / 2) / r ^ 2 * (r * t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht1 hr.le) (by positivity)
  let F : ℝ → ℝ := fun t => ∫ s in t₀..t, Γ s
  have hFc (t : ℝ) (ht : a ≤ t) : HasDerivAt F (Γ t) t := by
    have hn := Ici_mem_nhds (ha.trans_le ht)
    exact intervalIntegral.integral_hasDerivAt_right
      ((hΓcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (hsub ht))
      ⟨I, hn, hΓcont.aestronglyMeasurable measurableSet_Ici⟩ (hΓcont.continuousAt hn)
  have hFcont : ContinuousOn F (Set.Ici a) :=
    fun t ht => (hFc t ht).continuousAt.continuousWithinAt
  have hFnonneg (t : ℝ) (ht : a ≤ t) : 0 ≤ F t :=
    intervalIntegral.integral_nonneg (hsub ht) (fun s hs => hΓpos s hs.1)
  have hΓE : IntegrableOn (fun t => Γ t * E t) (Set.Ici a) := by
    have hh : IntegrableOn (fun t => 2 * ((1 / 2 : ℝ) * Γ t * gap t) +
        (1 / 2 : ℝ) * (Γ t * speed t ^ 2)) (Set.Ici a) := (hΓgap.const_mul (2 : ℝ)).add
      ((hΓspeed.mono_set hsub).const_mul (1 / 2 : ℝ))
    apply hh.congr_fun _ measurableSet_Ici
    intro t _
    dsimp [E]
    ring
  have hΓEc : ContinuousOn (fun t => Γ t * E t) (Set.Ici a) :=
    (hΓcont.mul (hgc.add (continuousOn_const.mul (hsc.pow 2)))).mono hsub
  -- Integrating the derivative of F E gives the weighted dissipation bound.
  have hweighted : IntegrableOn (fun t => F t * (γ t * speed t ^ 2)) (Set.Ici a) := by
    have hf : ContinuousOn (fun t => F t * (γ t * speed t ^ 2)) (Set.Ici a) :=
      hFcont.mul hdc
    apply cor_8_integrable_of_bounded_primitive hf
      (fun t ht => mul_nonneg (hFnonneg t ht) (mul_nonneg (hγpos t ht).le (sq_nonneg _)))
      (C := (∫ t in Set.Ici a, Γ t * E t) + F a * E a)
    intro t ht
    have hD (s : ℝ) (hs : a ≤ s) : HasDerivAt (fun z => F z * E z)
        (Γ s * E s - F s * (γ s * speed s ^ 2)) s := by
      convert (hFc s hs).mul (hED s hs) using 1
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hD s (by rw [Set.uIcc_of_le ht] at hs; exact hs.1))
      (((hΓEc.sub hf).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_sub
      ((hΓEc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
      ((hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)] at heq
    have hi : (∫ s in a..t, Γ s * E s) ≤ ∫ s in Set.Ici a, Γ s * E s := by
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_mono_set hΓE (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
        exact mul_nonneg (hΓpos s (hsub hs)) (hEpos s))
        (Filter.Eventually.of_forall (fun s hs => hs.1.le))
    linarith only [heq, hi, mul_nonneg (hFnonneg t ht) (hEpos t)]
  have hspeedInt : IntegrableOn (fun t => t * Real.log t * speed t ^ 2) I := by
    obtain ⟨A, hA⟩ := eventually_atTop.mp
      (hFlog.eventually (eventually_gt_nhds (show 1 / (2 * r) < 1 / r by
        have hh : 0 < 1 / r := by positivity
        rw [show 1 / (2 * r) = (1 / r) / 2 by ring]
        linarith)))
    let b := max a A
    have hb : a ≤ b := le_max_left _ _
    have htb : t₀ ≤ b := ha.le.trans hb
    have hf : ContinuousOn (fun t => t * Real.log t * speed t ^ 2) I :=
      Real.continuous_mul_log.continuousOn.mul (hsc.pow 2)
    apply cor_8_integrable_of_eventual_dominance htb
      ((hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc)
      (hweighted.mono_set (fun _ ht => hb.trans ht))
      ((hf.mono (fun _ ht => htb.trans ht)).aestronglyMeasurable measurableSet_Ici)
      (C := 2)
    intro t ht
    have hat := hb.trans ht
    have htpos : 1 < t := by linarith [ha2.trans hat]
    have hl := Real.log_pos htpos
    have hFle := (lt_div_iff₀ hl).mp (hA t ((le_max_right a A).trans ht))
    have hrlt := (div_lt_iff₀ (by positivity : 0 < 2 * r)).mp
      (show Real.log t / (2 * r) < F t from by simpa [div_eq_mul_inv, mul_comm] using hFle)
    rw [hγ t (hsub hat)]
    refine ⟨by positivity, ?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right hrlt.le
      (show 0 ≤ t * speed t ^ 2 by positivity)]
  -- Monotonicity of E bounds F(t) E(t) by the tail integral of Γ E.
  have hFE : Tendsto (fun t => F t * E t) atTop (nhds 0) := by
    let P : ℝ → ℝ := fun t => ∫ s in a..t, Γ s * E s
    let L : ℝ := ∫ s in Set.Ioi a, Γ s * E s
    have hP : Tendsto P atTop (nhds L) :=
      intervalIntegral_tendsto_integral_Ioi a (hΓE.mono_set Set.Ioi_subset_Ici_self) tendsto_id
    rw [Metric.tendsto_atTop] at hP ⊢
    intro ε hε
    obtain ⟨A, hA⟩ := hP (ε / 4) (by positivity)
    let b := max a A
    have hb : a ≤ b := le_max_left _ _
    have hbA : A ≤ b := le_max_right _ _
    have hFtop : Tendsto F atTop atTop := hFdiv
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hFtop.eventually_ge_atTop (2 * F b))
    refine ⟨max b N, ?_⟩
    intro t ht
    have hbt : b ≤ t := (le_max_left _ _).trans ht
    have hat := hb.trans hbt
    have hFt := hN t ((le_max_right _ _).trans ht)
    have hΓInt (c d : ℝ) (hc : a ≤ c) (hcd : c ≤ d) : IntervalIntegrable Γ volume c d :=
      (hΓcont.mono (fun _ hs => hsub (hc.trans hs.1))).intervalIntegrable_of_Icc hcd
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hΓEc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb)
      ((hΓEc.mono (fun _ hs => hb.trans hs.1)).intervalIntegrable_of_Icc hbt)
    have hle : (F t - F b) * E t ≤ P t - P b := by
      have hΓsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hΓcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (hsub hb))
        (hΓInt b t hb hbt)
      change F b + (∫ s in b..t, Γ s) = F t at hΓsplit
      change P b + (∫ s in b..t, Γ s * E s) = P t at hsplit
      rw [← eq_sub_of_add_eq' hΓsplit, ← eq_sub_of_add_eq' hsplit,
        ← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_mono_on hbt ((hΓInt b t hb hbt).mul_const _)
        ((hΓEc.mono (fun _ hs => hb.trans hs.1)).intervalIntegrable_of_Icc hbt)
        (fun s hs => mul_le_mul_of_nonneg_left (hEmono (hb.trans hs.1) hat hs.2)
          (hΓpos s (hsub (hb.trans hs.1))))
    have h₁ := hA b hbA
    have h₂ := hA t (hbA.trans hbt)
    rw [Real.dist_eq, abs_lt] at h₁ h₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (hFnonneg t hat) (hEpos t))]
    nlinarith only [hle, h₁.1, h₂.2, mul_le_mul_of_nonneg_right hFt (hEpos t)]
  have hlogE : Tendsto (fun t => Real.log t * E t) atTop (nhds 0) := by
    have hh := (cor_8_log_over_primitive hr hFlog).mul hFE
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hFdiv.eventually_gt_atTop (0 : ℝ)] with t ht
    change Real.log t / F t * (F t * E t) = Real.log t * E t
    rw [← mul_assoc, div_mul_cancel₀ _ ht.ne']
  have hgapRate : Tendsto (fun t => gap t * Real.log t) atTop (nhds 0) := by
    refine tendsto_const_nhds.squeeze' hlogE ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact mul_nonneg (hgap t) (Real.log_pos ht).le
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      rw [mul_comm (gap t)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity : 0 ≤ (1 / 2 : ℝ) * speed t ^ 2))
        (Real.log_pos ht).le
  have hspeedRate : Tendsto (fun t => speed t * Real.sqrt (Real.log t)) atTop (nhds 0) := by
    have hs : Tendsto (fun t => Real.sqrt (2 * (Real.log t * E t))) atTop (nhds 0) := by
      have hh := (tendsto_const_nhds (x := (2 : ℝ))).mul hlogE
      simpa using hh.sqrt
    refine tendsto_const_nhds.squeeze' hs (Filter.Eventually.of_forall (fun t => by dsimp [speed]; positivity)) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have hsn : 0 ≤ speed t := norm_nonneg _
    conv_lhs => rw [← Real.sqrt_sq hsn, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hle : speed t ^ 2 ≤ 2 * E t := by dsimp [E]; linarith only [hgap t]
    nlinarith only [mul_le_mul_of_nonneg_right hle (Real.log_pos ht).le]
  have hΓzero : Tendsto Γ atTop (nhds 0) := by
    have hd : Tendsto (fun t : ℝ => 1 / (r * t)) atTop (nhds 0) :=
      (tendsto_id.const_mul_atTop hr).const_div_atTop 1
    have hl := hΓasymp.mul hd
    rw [mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact div_mul_cancel₀ _ (one_div_ne_zero (mul_pos hr ht).ne')
  have hEzero : Tendsto E atTop (nhds 0) := by
    have hl := (Real.tendsto_log_atTop.const_div_atTop 1).mul hlogE
    rw [zero_mul] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    change 1 / Real.log t * (Real.log t * E t) = E t
    rw [← mul_assoc, one_div_mul_cancel (Real.log_pos ht).ne', one_mul]
  have hgapZero : Tendsto gap atTop (nhds 0) :=
    tendsto_const_nhds.squeeze' hEzero (Eventually.of_forall hgap)
      (Eventually.of_forall (fun t => le_add_of_nonneg_right (by dsimp [speed]; positivity)))
  have hvZero : Tendsto v atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hg := ((tendsto_const_nhds (x := (2 : ℝ))).mul hEzero).sqrt
    simp only [mul_zero, Real.sqrt_zero] at hg
    refine tendsto_const_nhds.squeeze' hg (Eventually.of_forall (fun t => norm_nonneg _)) ?_
    apply Eventually.of_forall
    intro t
    calc
      ‖v t‖ = Real.sqrt (speed t ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * E t) := Real.sqrt_le_sqrt (by dsimp [E]; linarith only [hgap t])
  have hyxZero : Tendsto (fun t => y t - x t) atTop (nhds 0) := by
    simpa only [y, add_sub_cancel_left, smul_zero] using hΓzero.smul hvZero
  have hBnonneg (z : H) (t : ℝ) : 0 ≤ B z t :=
    add_nonneg (mul_nonneg (sq_nonneg _) (hgap t)) (by positivity)
  have hBanti (z : H) (hz : z ∈ Optimization.argminSet Phi) : AntitoneOn (B z) (Set.Ici a) := by
    have hb (t : ℝ) (ht : a ≤ t) := hBD z t ht
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun t ht => (hb t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hb t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hat := interior_subset ht
      rw [(hb t hat).deriv]
      linarith only [hineq z hz t hat,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hΓpos t (hsub hat))) (hgap t)]
  have hBlim (z : H) (hz : z ∈ Optimization.argminSet Phi) :
      ∃ l, Tendsto (B z) atTop (nhds l) := by
    let b : ℝ → ℝ := fun t => B z (max t a)
    have hb : Antitone b := fun s t hst =>
      hBanti z hz (show a ≤ max s a from le_max_right _ _)
        (show a ≤ max t a from le_max_right _ _) (max_le_max_right _ hst)
    have hl := tendsto_atTop_ciInf hb
      (show BddBelow (Set.range b) from ⟨0, by rintro _ ⟨t, rfl⟩; exact hBnonneg z _⟩)
    refine ⟨_, hl.congr' ?_⟩
    filter_upwards [eventually_ge_atTop a] with t ht
    simp [b, max_eq_left ht]
  have hnormy (z : H) (hz : z ∈ Optimization.argminSet Phi) :
      ∃ l, Tendsto (fun t => ‖y t - z‖) atTop (nhds l) := by
    obtain ⟨l, hl'⟩ := hBlim z hz
    have hterm := (hΓzero.pow 2).mul hgapZero
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at hterm
    have hsq : Tendsto (fun t => ‖y t - z‖ ^ 2) atTop (nhds (2 * l)) := by
      have hlim := (hl'.sub hterm).const_mul 2
      rw [sub_zero] at hlim
      refine hlim.congr (fun t => ?_)
      dsimp [B]
      ring
    exact ⟨_, hsq.sqrt.congr (fun t => Real.sqrt_sq (norm_nonneg _))⟩
  have hnormx (z : H) (hz : z ∈ Optimization.argminSet Phi) :
      ∃ l, Tendsto (fun t => ‖x t - z‖ ^ 2) atTop (nhds l) := by
    obtain ⟨l, hl⟩ := hnormy z hz
    have hd := hyxZero.norm
    rw [norm_zero] at hd
    have hup := hl.add hd
    have hlo := hl.sub hd
    rw [add_zero] at hup
    rw [sub_zero] at hlo
    have hlim : Tendsto (fun t => ‖x t - z‖) atTop (nhds l) := by
      apply hlo.squeeze' hup
      · apply Eventually.of_forall
        intro t
        have hh := norm_sub_norm_le (y t - z) (x t - z)
        rw [show y t - z - (x t - z) = y t - x t by abel] at hh
        linarith only [hh]
      · apply Eventually.of_forall
        intro t
        have hh := norm_sub_norm_le (x t - z) (y t - z)
        rw [show x t - z - (y t - z) = -(y t - x t) by abel, norm_neg] at hh
        linarith only [hh]
    exact ⟨l ^ 2, hlim.pow 2⟩
  have hbounded : ∃ R, ∀ᶠ t in atTop, ‖x t‖ ≤ R := by
    obtain ⟨l, hl⟩ := hnormy xbar hxbar
    have hd := hyxZero.norm
    rw [norm_zero] at hd
    refine ⟨l + 2 + ‖xbar‖, ?_⟩
    filter_upwards [hl.eventually (eventually_lt_nhds (show l < l + 1 by linarith)),
      hd.eventually (eventually_lt_nhds zero_lt_one)] with t ht hs
    have heq : x t = (y t - xbar) + (-(y t - x t)) + xbar := by abel
    calc
      ‖x t‖ ≤ ‖y t - xbar‖ + ‖y t - x t‖ + ‖xbar‖ := by
        conv_lhs => rw [heq]
        have hh : ‖(y t - xbar) + (-(y t - x t))‖ ≤ ‖y t - xbar‖ + ‖y t - x t‖ := by
          simpa only [norm_neg] using norm_add_le (y t - xbar) (-(y t - x t))
        exact (norm_add_le _ _).trans (add_le_add_left hh _)
      _ ≤ _ := by linarith
  -- Use weak-star compactness of the dual ball through the Riesz isometry.
  let J := InnerProductSpace.toDual ℝ H
  let W : H → WeakDual ℝ H := fun z => StrongDual.toWeakDual (J z)
  let X := W ∘ x
  have hval (z w : H) : (W z) w = inner ℝ z w := rfl
  have hWsurj : Function.Surjective W := StrongDual.toWeakDual.surjective.comp J.surjective
  obtain ⟨R, hR⟩ := hbounded
  let K := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 R
  have hmem : ∀ᶠ t in atTop, X t ∈ K := by
    filter_upwards [hR] with t ht
    change J (x t) ∈ Metric.closedBall 0 R
    simpa [Metric.mem_closedBall, dist_zero_right, J] using ht
  obtain ⟨q, _, hq⟩ := hK.exists_clusterPt (le_principal_iff.mpr (mem_map.mpr hmem))
  change MapClusterPt q atTop X at hq
  have hsubnet (q : WeakDual ℝ H) (hq : MapClusterPt q atTop X) :
      ∃ l : Filter ℝ, l.NeBot ∧ l ≤ atTop ∧ Tendsto X l (nhds q) := by
    refine ⟨atTop ⊓ comap X (nhds q), ?_, inf_le_left, tendsto_iff_comap.mpr inf_le_right⟩
    exact neBot_inf_comap_iff_map.mpr (show (map X atTop ⊓ nhds q).NeBot from by
      rw [inf_comm]
      exact hq)
  have hpair (q : H) {l : Filter ℝ} (hl : Tendsto X l (nhds (W q))) (w : H) :
      Tendsto (fun t => inner ℝ (x t) w) l (nhds (inner ℝ q w)) := by
    exact (WeakDual.eval_continuous w).continuousAt.tendsto.comp hl
  have hmin (q : H) (hq : MapClusterPt (W q) atTop X) : q ∈ Optimization.argminSet Phi := by
    obtain ⟨l, hl, hlt, hlX⟩ := hsubnet _ hq
    letI : l.NeBot := hl
    have hpair' := hpair q hlX (gradient Phi q)
    have he := hpair'.sub (tendsto_const_nhds (x := inner ℝ q (gradient Phi q)))
    rw [sub_self] at he
    have hdiff : DifferentiableAt ℝ Phi q := (hPhi.differentiable (by norm_num)) q
    have hminval := le_of_tendsto_of_tendsto
      (he.const_add (Phi q - Phi xbar)) (hgapZero.mono_left hlt)
      (Eventually.of_forall (fun t => by
        have hs := cor_8_gradient_support hconvex (y := x t) hdiff
        rw [inner_sub_right, real_inner_comm (x t) (gradient Phi q),
          real_inner_comm q (gradient Phi q)] at hs
        change Phi q - Phi xbar + (inner ℝ (x t) (gradient Phi q) -
          inner ℝ q (gradient Phi q)) ≤ Phi (x t) - Phi xbar
        linarith only [hs]))
    have hle : Phi q ≤ Phi xbar := by linarith only [hminval]
    exact fun w => hle.trans (hxbar w)
  obtain ⟨z, rfl⟩ := hWsurj q
  have hz := hmin z hq
  have hunique (q : WeakDual ℝ H) (hq' : MapClusterPt q atTop X) : q = W z := by
    obtain ⟨w, rfl⟩ := hWsurj q
    have hw := hmin w hq'
    obtain ⟨Lz, hLz⟩ := hnormx z hz
    obtain ⟨Lw, hLw⟩ := hnormx w hw
    have hpw : ∃ L, Tendsto (fun t => inner ℝ (x t) (w - z)) atTop (nhds L) := by
      have hlim := ((hLz.sub hLw).sub
        (tendsto_const_nhds (x := ‖z‖ ^ 2 - ‖w‖ ^ 2))).div_const 2
      refine ⟨_, hlim.congr (fun t => ?_)⟩
      dsimp
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
      ring
    obtain ⟨L, hL⟩ := hpw
    have hid (q : H) (hc : MapClusterPt (W q) atTop X) : inner ℝ q (w - z) = L := by
      obtain ⟨l, hl, hlt, hlX⟩ := hsubnet _ hc
      letI : l.NeBot := hl
      exact tendsto_nhds_unique (hpair q hlX _) (hL.mono_left hlt)
    have heq : inner ℝ (w - z) (w - z) = 0 := by
      rw [inner_sub_left, hid w hq', hid z hq, sub_self]
    have hwz : w = z := sub_eq_zero.mp (inner_self_eq_zero.mp heq)
    rw [hwz]
  have hweakX := hK.tendsto_nhds_of_unique_mapClusterPt hmem (fun q _ => hunique q)
  have hweak (f : H →L[ℝ] ℝ) : Tendsto (fun t => f (x t)) atTop (nhds (f z)) := by
    let w := J.symm f
    have he : J w = f := J.apply_symm_apply f
    have he' (v : H) : inner ℝ v w = f v := by
      calc
        inner ℝ v w = inner ℝ w v := real_inner_comm _ _
        _ = J w v := rfl
        _ = f v := by rw [he]
    simpa only [he'] using hpair z hweakX w
  refine ⟨hgapInt, hspeedInt, hgapRate, hspeedRate, z, hz, hweak, ?_⟩
  intro hstrong
  have hidentify (w : H) (hw : Tendsto x atTop (nhds w)) : w = z := by
    have he := tendsto_nhds_unique ((J (w - z)).continuous.continuousAt.tendsto.comp hw)
      (hweak (J (w - z)))
    change inner ℝ (w - z) w = inner ℝ (w - z) z at he
    have hh : inner ℝ (w - z) (w - z) = 0 := by rw [inner_sub_right, he, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)
  rcases hstrong with hinside | heven
  · obtain ⟨c, hc⟩ := hinside
    have hcm : c ∈ Optimization.argminSet Phi := interior_subset hc
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    let δ := ρ / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hsupport (t : ℝ) (ht : a ≤ t) :
        δ * ‖u t‖ + gap t ≤ inner ℝ (u t) (x t - c) := by
      have hbase (w : H) (hw : w ∈ Optimization.argminSet Phi) :
          gap t ≤ inner ℝ (u t) (x t - w) := by
        have heq : Phi w = Phi xbar := le_antisymm (hw xbar) (hxbar w)
        have hs := cor_8_gradient_support hconvex (y := w) (hode t (hsub ht)).1
        rw [heq, ← neg_sub, inner_neg_right] at hs
        change -inner ℝ (u t) (x t - w) ≤ Phi xbar - Phi (x t) at hs
        dsimp [gap]
        linarith only [hs]
      by_cases hu : u t = 0
      · simpa [hu] using hbase c hcm
      let w := c + (δ / ‖u t‖) • u t
      have hn : 0 < ‖u t‖ := norm_pos_iff.mpr hu
      have hw : w ∈ Optimization.argminSet Phi := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        change ‖c + (δ / ‖u t‖) • u t - c‖ < ρ
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hδ.le hn.le), div_mul_cancel₀ _ hn.ne']
        dsimp [δ]
        linarith
      have hs := hbase w hw
      change gap t ≤ inner ℝ (u t) (x t - (c + (δ / ‖u t‖) • u t)) at hs
      rw [sub_add_eq_sub_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show δ / ‖u t‖ * ‖u t‖ ^ 2 = δ * ‖u t‖ by field_simp] at hs
      linarith only [hs]
    have hderivbound (t : ℝ) (ht : a ≤ t) : δ * ‖(-Γ t) • u t‖ ≤ -dB c t := by
      have hn := hΓpos t (hsub ht)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hn]
      have hs := mul_le_mul_of_nonneg_left (hsupport t ht) hn
      have hc' := mul_le_mul_of_nonneg_right
        (show 2 * (γ t * Γ t - 1) ≤ 1 by linarith [hT t (hTa.trans ht)])
        (mul_nonneg hn (hgap t))
      dsimp [dB]
      nlinarith only [hs, hc']
    have hgcont : ContinuousOn (fun t => (-Γ t) • u t) (Set.Ici a) :=
      (hΓcont.neg.smul huc).mono hsub
    have hdist (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) :
        δ * dist (y t) (y s) ≤ B c s - B c t := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun b hb => hyD b (by rw [Set.uIcc_of_le hst] at hb; exact hs.trans hb.1))
        ((hgcont.mono (fun _ hb => hs.trans hb.1)).intervalIntegrable_of_Icc hst)
      have hle := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun b => (-Γ b) • u b) hst
      rw [hi] at hle
      have he := cor_8_integral_le_of_deriv (B := fun b => -B c b)
        (f := fun b => δ * ‖(-Γ b) • u b‖) hst (fun b => -dB c b)
        (fun b hb => (hBD c b (hs.trans hb)).neg)
        ((hdBc c).neg.mono (fun _ hb => hs.trans hb))
        ((continuousOn_const.mul hgcont.norm).mono (fun _ hb => hs.trans hb))
        (fun b hb => hderivbound b (hs.trans hb))
      rw [intervalIntegral.integral_const_mul] at he
      rw [dist_eq_norm]
      linarith only [mul_le_mul_of_nonneg_left hle hδ.le, he]
    obtain ⟨L, hL⟩ := hBlim c hcm
    have hyCauchy : Cauchy (map y atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨map_neBot, ?_⟩
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (δ * ε / 3) (by positivity)
      refine ⟨y '' Set.Ici (max N a), mem_map.mpr ?_, ?_⟩
      · filter_upwards [eventually_ge_atTop (max N a)] with t ht
        exact ⟨t, ht, rfl⟩
      · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        have hNs := hN s ((le_max_left _ _).trans hs)
        have hNt := hN t ((le_max_left _ _).trans ht)
        rw [Real.dist_eq, abs_lt] at hNs hNt
        rcases le_total s t with hst | hts
        · rw [dist_comm]
          by_contra! hge
          linarith only [hdist s t ((le_max_right _ _).trans hs) hst, hNs.2, hNt.1,
            mul_pos hδ hε, mul_le_mul_of_nonneg_left hge hδ.le]
        · by_contra! hge
          linarith only [hdist t s ((le_max_right _ _).trans ht) hts, hNt.2, hNs.1,
            mul_pos hδ hε, mul_le_mul_of_nonneg_left hge hδ.le]
    obtain ⟨w, hw⟩ := cauchy_map_iff_exists_tendsto.mp hyCauchy
    have hlim : Tendsto x atTop (nhds w) := by
      simpa only [sub_sub_cancel, sub_zero] using hw.sub hyxZero
    simpa only [hidentify w hlim] using hlim
  · have hzero : (0 : H) ∈ Optimization.argminSet Phi := by
      intro w
      have hc := hconvex.2 (Set.mem_univ w) (Set.mem_univ (-w))
        (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      norm_num [smul_neg, heven, smul_eq_mul, ← add_mul] at hc
      exact hc
    obtain ⟨L, hL⟩ := hBlim 0 hzero
    obtain ⟨M, hM⟩ := hnormx 0 hzero
    have hMx : Tendsto (fun t => ‖x t‖ ^ 2) atTop (nhds M) := by
      simpa only [sub_zero] using hM
    have hFgap : Tendsto (fun t => F t * gap t) atTop (nhds 0) := by
      refine tendsto_const_nhds.squeeze' hFE ?_ ?_
      · filter_upwards [eventually_ge_atTop a] with t ht
        exact mul_nonneg (hFnonneg t ht) (hgap t)
      · filter_upwards [eventually_ge_atTop a] with t ht
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (by dsimp [speed]; positivity)) (hFnonneg t ht)
    have hself : Tendsto (fun t => inner ℝ (y t) (x t)) atTop (nhds M) := by
      have hd := hyxZero.norm
      rw [norm_zero] at hd
      have he : Tendsto (fun t => inner ℝ (y t - x t) (x t)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hh := hd.mul_const R
        rw [zero_mul] at hh
        refine tendsto_const_nhds.squeeze' hh (Eventually.of_forall (fun t => norm_nonneg _)) ?_
        filter_upwards [hR] with t ht
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
      have h := he.add hMx
      rw [zero_add] at h
      exact h.congr (fun t => by rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring)
    -- The support inequality at -x(t) controls the pairing over [s, t].
    have hpairbound (s t : ℝ) (hs : a ≤ s) (hst : s ≤ t) :
        inner ℝ (y t) (x t) - inner ℝ (y s) (x t) ≤
          B 0 s - B 0 t + gap t * (F t - F s) := by
      let C : ℝ → ℝ := fun b => inner ℝ (y b) (x t) + B 0 b - gap t * F b
      let D : ℝ → ℝ := fun b => inner ℝ ((-Γ b) • u b) (x t) + dB 0 b - gap t * Γ b
      have hD (b : ℝ) (hb : s ≤ b) : HasDerivAt C (D b) b :=
        (((hyD b (hs.trans hb)).inner ℝ (hasDerivAt_const b (x t))).add (hBD 0 b (hs.trans hb))).sub
          ((hFc b (hs.trans hb)).const_mul (gap t)) |>.congr_deriv (by simp [D])
      have hd : ContinuousOn D (Set.Ici s) :=
        ((((hΓcont.neg.smul huc).mono hsub).inner continuousOn_const).add (hdBc 0)).sub
          (continuousOn_const.mul (hΓcont.mono hsub)) |>.mono (fun _ hb => hs.trans hb)
      have hnonpos (b : ℝ) (hb : s ≤ b) : D b ≤ 0 := by
        have hb' := hs.trans hb
        have hc := cor_8_gradient_support hconvex (y := -x t) (hode b (hsub hb')).1
        rw [heven, show -x t - x b = -(x t + x b) by abel, inner_neg_right, inner_add_right] at hc
        change -(inner ℝ (u b) (x t) + inner ℝ (u b) (x b)) ≤ Phi (x t) - Phi (x b) at hc
        have hle : -inner ℝ (u b) (x t) ≤ inner ℝ (u b) (x b) - gap b + gap t := by
          dsimp [gap]
          linarith only [hc]
        have hn := hΓpos b (hsub hb')
        have h₁ := mul_le_mul_of_nonneg_left hle hn
        have h₂ := mul_le_mul_of_nonneg_right
          (show 2 * (γ b * Γ b - 1) ≤ 1 by linarith [hT b (hTa.trans hb')])
          (mul_nonneg hn (hgap b))
        simp only [D, dB, sub_zero, real_inner_smul_left]
        nlinarith only [h₁, h₂]
      have hle := cor_8_integral_le_of_deriv (B := fun b => -C b) (f := fun _ => 0)
        hst (fun b => -D b) (fun b hb => (hD b hb).neg) hd.neg continuousOn_const
        (fun b hb => neg_nonneg.mpr (hnonpos b hb))
      rw [intervalIntegral.integral_zero] at hle
      dsimp [C] at hle
      linarith only [hle]
    have hnormLe (s : ℝ) (hs : a ≤ s) :
        M - inner ℝ (y s) z ≤ B 0 s - L := by
      have hpair' := hpair z hweakX (y s)
      have hp' : Tendsto (fun t => inner ℝ (y s) (x t)) atTop (nhds (inner ℝ (y s) z)) := by
        simpa only [real_inner_comm] using hpair'
      have hb := (tendsto_const_nhds (x := B 0 s)).sub hL
      have hz' := hFgap.sub (hgapZero.mul_const (F s))
      simp only [zero_mul, sub_zero] at hz'
      have hright := hb.add hz'
      rw [add_zero] at hright
      apply le_of_tendsto_of_tendsto (hself.sub hp') hright
      filter_upwards [eventually_ge_atTop s] with t ht
      have hineq := hpairbound s t hs ht
      linarith only [hineq]
    have hyz : Tendsto (fun t => inner ℝ (y t) z) atTop (nhds (‖z‖ ^ 2)) := by
      have h1 := (J z).continuous.continuousAt.tendsto.comp hyxZero
      have h2 := hweak (J z)
      change Tendsto (fun t => inner ℝ z (y t - x t)) atTop (nhds (inner ℝ z 0)) at h1
      change Tendsto (fun t => inner ℝ z (x t)) atTop (nhds (inner ℝ z z)) at h2
      rw [inner_zero_right] at h1
      rw [real_inner_self_eq_norm_sq] at h2
      have hh := h1.add h2
      rw [zero_add] at hh
      exact hh.congr (fun t => by rw [inner_sub_right, sub_add_cancel, real_inner_comm])
    have hMle : M - ‖z‖ ^ 2 ≤ 0 := by
      have hh := (tendsto_const_nhds (x := M)).sub hyz
      have hh' := hL.sub (tendsto_const_nhds (x := L))
      rw [sub_self] at hh'
      apply le_of_tendsto_of_tendsto hh hh'
      filter_upwards [eventually_ge_atTop a] with s hs
      exact hnormLe s hs
    have hsq : Tendsto (fun t => ‖x t - z‖ ^ 2) atTop (nhds (M - ‖z‖ ^ 2)) := by
      have hp := (hpair z hweakX z).const_mul 2
      rw [real_inner_self_eq_norm_sq] at hp
      have hh := (hMx.sub hp).add (tendsto_const_nhds (x := ‖z‖ ^ 2))
      rw [show M - 2 * ‖z‖ ^ 2 + ‖z‖ ^ 2 = M - ‖z‖ ^ 2 by ring] at hh
      exact hh.congr (fun t => (norm_sub_sq_real _ _).symm)
    have hMeq : M - ‖z‖ ^ 2 = 0 := le_antisymm hMle
      (le_of_tendsto_of_tendsto tendsto_const_nhds hsq (Eventually.of_forall (fun t => sq_nonneg _)))
    rw [hMeq] at hsq
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt


/-- The superlinear damping case in §4.5 has an integrable tail kernel. -/
theorem cor_8_superlinear_kernel {t₀ r θ : ℝ} {γ p Γ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hr : 0 < r) (hθ : 1 < θ)
    (hγ : ∀ t ≥ t₀, γ t = r * t ^ θ)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    IntegrableOn Γ (Set.Ici t₀) := by
  let a := max t₀ 1
  have ha : t₀ ≤ a := le_max_left _ _
  have ha' : 0 < a := zero_lt_one.trans_le (le_max_right _ _)
  have hγc : ContinuousOn γ (Set.Ici t₀) := by
    apply ContinuousOn.congr (f := fun t => r * t ^ θ) _ hγ
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith)))
  have hγm (t s : ℝ) (ht : t₀ ≤ t) (hs : t ≤ s) : γ t ≤ γ s := by
    rw [hγ t ht, hγ s (ht.trans hs)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (ht₀.trans ht) hs (by linarith)) hr.le
  have hγpos (t : ℝ) (ht : a ≤ t) : 0 < γ t := by
    rw [hγ t (ha.trans ht)]
    exact mul_pos hr (Real.rpow_pos_of_pos (ha'.trans_le ht) _)
  let A := fun t => ∫ s in t₀..t, γ s
  have hAc : ContinuousOn A (Set.Ici t₀) := by
    intro t ht
    let b := t + 1
    have hb : t < b := by dsimp [b]; linarith
    have hab := ht.trans hb.le
    have hi : IntervalIntegrable γ volume t₀ b :=
      (hγc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hab
    have hh := intervalIntegral.continuousOn_primitive_interval' hi (Set.left_mem_uIcc)
    rw [Set.uIcc_of_le hab] at hh
    apply (hh t ⟨ht, hb.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with z hz₁ hz₂
    exact ⟨hz₁, hz₂.le⟩
  have hpinv (t : ℝ) (ht : t₀ ≤ t) : (p t)⁻¹ = Real.exp (-A t) := by
    rw [hp t ht, Real.exp_neg]
  have hpc : ContinuousOn (fun t => (p t)⁻¹) (Set.Ici t₀) :=
    (Real.continuous_exp.comp_continuousOn hAc.neg).congr hpinv
  have hInc (t s : ℝ) (ht : t₀ ≤ t) (hs : t ≤ s) : γ t * (s - t) ≤ A s - A t := by
    have hInt (b c : ℝ) (hb : t₀ ≤ b) (hbc : b ≤ c) : IntervalIntegrable γ volume b c :=
      (hγc.mono (fun _ hz => hb.trans hz.1)).intervalIntegrable_of_Icc hbc
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hInt _ _ le_rfl ht) (hInt _ _ ht hs)
    have hle := intervalIntegral.integral_mono_on hs (intervalIntegrable_const (c := γ t))
      (hInt _ _ ht hs) (fun z hz => hγm t z ht hz.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    change A t + (∫ u in t..s, γ u) = A s at hsplit
    nlinarith only [hsplit, hle]
  have hdom (t s : ℝ) (ht : a ≤ t) (hs : t ≤ s) :
      (p s)⁻¹ ≤ Real.exp (γ t * t - A t) * Real.exp (-(γ t) * s) := by
    rw [hpinv s ((ha.trans ht).trans hs), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hInc t s (ha.trans ht) hs]
  have hInt (t : ℝ) (ht : a ≤ t) : IntegrableOn (fun s => (p s)⁻¹) (Set.Ioi t) := by
    apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hγpos t ht)) t).const_mul
      (Real.exp (γ t * t - A t))).mono'
      ((hpc.mono (fun s hs => ha.trans (ht.trans (Set.mem_Ioi.mp hs).le))).aestronglyMeasurable
        measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [hpinv s (ha.trans (ht.trans (Set.mem_Ioi.mp hs).le))]; positivity)]
    exact hdom t s ht (Set.mem_Ioi.mp hs).le
  have h0 : IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) := by
    have hprefix : IntegrableOn (fun t => (p t)⁻¹) (Set.Icc t₀ a) :=
      (hpc.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    apply (hprefix.union (hInt a le_rfl)).mono_set
    intro t ht
    exact if h : t ≤ a then Or.inl ⟨ht, h⟩ else Or.inr (lt_of_not_ge h)
  have hΓc := cor_8_kernel_cont hγc hp h0 hΓ
  have hΓle (t : ℝ) (ht : a ≤ t) : Γ t ≤ 1 / γ t := by
    rw [hΓ t (ha.trans ht)]
    change p t * (∫ s, (Set.Ici t).indicator (fun s => (p s)⁻¹) s) ≤ _
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    let M := Real.exp (γ t * t - A t)
    have hM := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hγpos t ht)) t).const_mul M
    have hle := integral_mono_ae (hInt t ht) hM (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact hdom t s ht (Set.mem_Ioi.mp hs).le)
    have hpt : 0 < p t := hp t (ha.trans ht) ▸ Real.exp_pos _
    calc
      _ ≤ p t * (∫ s in Set.Ioi t, M * Real.exp (-(γ t) * s)) :=
        mul_le_mul_of_nonneg_left hle hpt.le
      _ = 1 / γ t := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (hγpos t ht)), hp t (ha.trans ht)]
        change Real.exp (A t) * (M * (-Real.exp (-(γ t) * t) / -(γ t))) = _
        rw [neg_div_neg_eq, ← mul_div_assoc, ← mul_div_assoc]
        dsimp [M]
        rw [← Real.exp_add, ← Real.exp_add]
        rw [show A t + (γ t * t - A t + -γ t * t) = 0 by ring, Real.exp_zero]
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-θ)) (Set.Ici a) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
      (integrableOn_Ioi_rpow_of_lt (by linarith : -θ < -1) ha')
  have hprefix : IntegrableOn Γ (Set.Icc t₀ a) :=
    (hΓc.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have htail : IntegrableOn Γ (Set.Ici a) := by
    apply (hpow.const_mul (1 / r)).mono'
      ((hΓc.mono (fun t ht => ha.trans ht)).aestronglyMeasurable measurableSet_Ici)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hΓnonneg : 0 ≤ Γ t := by
      rw [hΓ t (ha.trans ht)]
      apply mul_nonneg (hp t (ha.trans ht) ▸ (Real.exp_pos _).le)
      apply integral_nonneg
      intro s
      change 0 ≤ (if t ≤ s then (p s)⁻¹ else 0)
      split_ifs with hs
      · rw [hpinv s (ha.trans (ht.trans hs))]
        positivity
      · exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hΓnonneg]
    refine (hΓle t ht).trans_eq ?_
    rw [hγ t (ha.trans ht), Real.rpow_neg (ha'.trans_le ht).le]
    ring
  apply (hprefix.union htail).mono_set
  intro t ht
  exact if h : t ≤ a then Or.inl ⟨ht, h⟩ else Or.inr (le_of_not_ge h)

/-- The derivative ratio and tail-kernel equivalent for the superlinear damping in §4.5. -/
theorem cor_8_superlinear_asymptotics {t₀ r θ : ℝ} {γ p Γ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hr : 0 < r) (hθ : 1 < θ)
    (hγ : ∀ t ≥ t₀, γ t = r * t ^ θ)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    Tendsto (fun t => deriv γ t / γ t ^ 2) atTop (nhds 0) ∧
    Tendsto (fun t => Γ t / ((1 / r) * t ^ (-θ))) atTop (nhds 1) := by
  let δ : ℝ → ℝ := fun t => r * t ^ θ
  have hδderiv (t : ℝ) : HasDerivAt δ (r * (θ * t ^ (θ - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inr hθ.le)).const_mul r
  have hδratio : Tendsto (fun t => deriv δ t / δ t ^ 2) atTop (nhds 0) := by
    have hpow := tendsto_rpow_atTop (show 0 < θ + 1 by linarith)
    refine (hpow.const_div_atTop (θ / r)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [(hδderiv t).deriv]
    change (θ / r) / t ^ (θ + 1) = (r * (θ * t ^ (θ - 1))) / (r * t ^ θ) ^ 2
    rw [show θ - 1 = θ + θ - (θ + 1) by ring, Real.rpow_sub ht, Real.rpow_add ht θ θ]
    field_simp [(Real.rpow_pos_of_pos ht θ).ne', (Real.rpow_pos_of_pos ht (θ + 1)).ne',
      hr.ne']
  refine ⟨hδratio.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop t₀] with t ht
    have heq : γ =ᶠ[𝓝 t] δ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hγ s hs.le
    rw [((hδderiv t).congr_of_eventuallyEq heq).deriv, (hδderiv t).deriv, hγ t ht.le]
  · let a := t₀ + 1
    have ha : t₀ ≤ a := le_add_of_nonneg_right zero_le_one
    have ha' : 0 < a := by dsimp [a]; linarith
    let P := fun t => Real.exp (∫ s in a..t, δ s)
    let K := fun t => P t * ∫ s, if t ≤ s then (P s)⁻¹ else 0
    let C := Real.exp (∫ s in t₀..a, δ s)
    have hδdiff : Differentiable ℝ δ := fun t => (hδderiv t).differentiableAt
    have hP (t : ℝ) (ht : a ≤ t) : p t = C * P t := by
      rw [hp t (ha.trans ht)]
      dsimp [C, P]
      rw [← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals
        (hδdiff.continuous.intervalIntegrable t₀ a) (hδdiff.continuous.intervalIntegrable a t)]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (ha.trans ht)] at hs
      exact hγ s hs.1
    have hraw := prop_4 a δ P K 0 (by norm_num)
      (fun t ht => ⟨mul_pos hr (Real.rpow_pos_of_pos (ha'.trans_le ht) θ), Real.exp_pos _⟩)
      hδdiff.differentiableOn (fun _ => rfl) (fun _ _ => rfl) (by simpa using hδratio)
    refine (show Tendsto (fun t => K t / (1 / (r * t ^ θ))) atTop (nhds 1) by
      simpa [δ] using hraw).congr' ?_
    filter_upwards [eventually_ge_atTop a] with t ht
    have htail : (fun s => if t ≤ s then (p s)⁻¹ else 0) =
        fun s => C⁻¹ * (if t ≤ s then (P s)⁻¹ else 0) := by
      funext s
      by_cases hs : t ≤ s
      · simp [hs, hP s (ht.trans hs), mul_comm]
      · simp [hs]
    have hC : C ≠ 0 := (Real.exp_pos _).ne'
    have heq : Γ t = K t := by
      rw [hΓ t (ha.trans ht), hP t ht, htail, integral_const_mul]
      simp only [K]
      rw [mul_comm C (P t), mul_assoc, ← mul_assoc C, mul_inv_cancel₀ hC, one_mul]
    rw [heq, Real.rpow_neg ((ha'.trans_le ht).le)]
    simp [one_div, mul_comm]

