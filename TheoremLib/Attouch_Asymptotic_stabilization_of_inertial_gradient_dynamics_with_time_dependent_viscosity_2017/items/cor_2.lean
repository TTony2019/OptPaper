import Mathlib

open MeasureTheory

private theorem cor_2_compare (t₀ m t : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hm : 0 < m) (ht : t₀ ≤ t) :
    ((∀ s ≥ t, γ s ≤ m) → 1 / m ≤ Γ t) ∧
    ((∀ s ≥ t, m ≤ γ s) → Γ t ≤ 1 / m) := by
  let k : ℝ → ℝ := fun s => Real.exp (-m * (s - t))
  have hkDeriv (s : ℝ) : HasDerivAt k (-m * k s) s := by
    simpa [k, mul_comm] using (((hasDerivAt_id s).sub_const t).const_mul (-m)).exp
  have hkLim : Filter.Tendsto k Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun s : ℝ => s - t) Filter.atTop Filter.atTop :=
      by simpa only [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-t) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp (hshift.const_mul_atTop_of_neg (neg_neg_of_pos hm))
  have hneg (s : ℝ) (_ : s ∈ Set.Ioi t) : -m * k s ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (Real.exp_pos _).le
  have hcont : ContinuousWithinAt k (Set.Ici t) t := (hkDeriv t).continuousAt.continuousWithinAt
  have hd := MeasureTheory.integrableOn_Ioi_deriv_of_nonpos hcont
    (fun s _ => hkDeriv s) hneg hkLim
  have hki := hd.const_mul (-m)⁻¹
  have heq : (fun s => (-m)⁻¹ * (-m * k s)) = k := by
    funext s
    field_simp [ne_of_gt hm]
  rw [heq] at hki
  have hk : IntegrableOn k (Set.Ici t) := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hki
  have hkInt : ∫ s in Set.Ici t, k s = 1 / m := by
    have hf := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
      (fun s _ => hkDeriv s) hd hkLim
    rw [MeasureTheory.integral_const_mul] at hf
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hkt : k t = 1 := by simp [k]
    rw [hkt] at hf
    apply (eq_div_iff (ne_of_gt hm)).mpr
    linarith

  let f : ℝ → ℝ := fun s => p t * (p s)⁻¹
  have hf : IntegrableOn f (Set.Ici t) :=
    (h₀.mono_set (Set.Ici_subset_Ici.mpr ht)).const_mul (p t)
  have hΓInt : Γ t = ∫ s in Set.Ici t, f s := by
    rw [hΓ t ht]
    have hi : (fun s => if t ≤ s then (p s)⁻¹ else 0) =
        (Set.Ici t).indicator (fun s => (p s)⁻¹) := by
      ext s
      simp [Set.indicator, Set.mem_Ici]
    rw [hi, MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_const_mul]

  have hformula (s : ℝ) (hs : t ≤ s) : f s = Real.exp (-(∫ u in t..s, γ u)) := by
    have hlocal (a b : ℝ) (ha : t₀ ≤ a) (hab : a ≤ b) :
        IntervalIntegrable γ volume a b :=
      (hγ.mono fun _ hx => ha.trans hx.1).intervalIntegrable_of_Icc hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hlocal t₀ t le_rfl ht) (hlocal t s ht hs)
    dsimp [f]
    rw [hp t, hp s, ← hadd, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hmono (s : ℝ) (hs : t ≤ s) :
      IntervalIntegrable γ volume t s :=
    (hγ.mono fun _ hx => ht.trans hx.1).intervalIntegrable_of_Icc hs
  constructor
  · intro h
    rw [← hkInt, hΓInt]
    apply setIntegral_mono_on hk hf measurableSet_Ici
    intro s hs
    rw [hformula s hs]
    apply Real.exp_le_exp.mpr
    have hi := intervalIntegral.integral_mono_on hs (hmono s hs) intervalIntegrable_const
      (fun u hu => h u hu.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
    change _ ≤ _
    nlinarith
  · intro h
    rw [← hkInt, hΓInt]
    apply setIntegral_mono_on hf hk measurableSet_Ici
    intro s hs
    rw [hformula s hs]
    apply Real.exp_le_exp.mpr
    have hi := intervalIntegral.integral_mono_on hs intervalIntegrable_const (hmono s hs)
      (fun u hu => h u hu.1)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
    change _ ≤ _
    nlinarith

/-- Corollary 2.4, upper-bounded damping case: `Γ ≥ 1 / m`. -/
theorem cor_2_upper_bound (t₀ m : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hm : 0 < m) (hbound : ∀ t ≥ t₀, γ t ≤ m) :
    ∀ t ≥ t₀, 1 / m ≤ Γ t := by
  intro t ht
  exact (cor_2_compare t₀ m t γ p Γ hγ hp h₀ hΓ hm ht).1 (fun s hs => hbound s (ht.trans hs))

/-- Corollary 2.4, lower-bounded damping case: `Γ ≤ 1 / m`. -/
theorem cor_2_lower_bound (t₀ m : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hm : 0 < m) (hbound : ∀ t ≥ t₀, m ≤ γ t) :
    ∀ t ≥ t₀, Γ t ≤ 1 / m := by
  intro t ht
  exact (cor_2_compare t₀ m t γ p Γ hγ hp h₀ hΓ hm ht).2 (fun s hs => hbound s (ht.trans hs))