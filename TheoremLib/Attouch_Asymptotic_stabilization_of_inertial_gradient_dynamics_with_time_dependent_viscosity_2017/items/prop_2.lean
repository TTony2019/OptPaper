import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2

/-- Proposition 2.2 compares `Γ` with a monotone bound for the damping. -/
private theorem prop_2_p_pos (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) : ∀ t, 0 < p t := by
  intro t
  rw [hp t]
  exact Real.exp_pos _

/-- On the interior of the half-line, the reciprocal integrating factor has
the derivative used in the improper-integral calculation. -/
private theorem prop_2_inv_deriv (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) :
    ∀ s > t₀, HasDerivAt (fun u : ℝ => (p u)⁻¹) (-γ s * (p s)⁻¹) s := by
  intro s hs
  have hγIoi : ContinuousOn γ (Set.Ioi t₀) := hγ.mono Set.Ioi_subset_Ici_self
  have hint : IntervalIntegrable γ MeasureTheory.volume t₀ s := by
    exact ContinuousOn.intervalIntegrable_of_Icc hs.le
      (hγ.mono Set.Icc_subset_Ici_self)
  have hsnhds : Set.Ioi t₀ ∈ nhds s := isOpen_Ioi.mem_nhds hs
  have hdint : HasDerivAt (fun u : ℝ => ∫ v in t₀..u, γ v) (γ s) s :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hγIoi.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hγIoi.continuousAt hsnhds)
  have hexp := hdint.exp
  have hne : Real.exp (∫ v in t₀..s, γ v) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hfun : (fun u : ℝ => (p u)⁻¹) =
      (fun u : ℝ => (Real.exp (∫ v in t₀..u, γ v))⁻¹) := by
    funext u
    rw [hp u]
  rw [hfun]
  rw [hp s]
  convert hexp.inv hne using 1 <;> field_simp [hne]

/-- The reciprocal integrating factor is continuous from the right at the
initial endpoint and continuous on the whole tail. -/
private theorem prop_2_inv_continuousOn (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) :
    ContinuousOn (fun s : ℝ => (p s)⁻¹) (Set.Ici t₀) := by
  intro s hs
  change t₀ ≤ s at hs
  rcases hs.eq_or_lt with rfl | hs
  · have hint : IntervalIntegrable γ MeasureTheory.volume t₀ t₀ := by
      rw [intervalIntegrable_iff]
      simp
    have hγIoi : ContinuousOn γ (Set.Ioi t₀) := hγ.mono Set.Ioi_subset_Ici_self
    have hd : HasDerivWithinAt (fun u : ℝ => ∫ v in t₀..u, γ v) (γ t₀) (Set.Ici t₀) t₀ :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        (hγIoi.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀)
        ((hγ.continuousWithinAt Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)
    have hfun : (fun u : ℝ => (p u)⁻¹) =
        (fun u : ℝ => (Real.exp (∫ v in t₀..u, γ v))⁻¹) := by
      funext u
      rw [hp u]
    rw [hfun]
    exact hd.exp.continuousWithinAt.inv₀ (ne_of_gt (Real.exp_pos _))
  · exact (prop_2_inv_deriv t₀ γ p hγ hp s hs).continuousAt.continuousWithinAt

/-- Integrability of the reciprocal integrating factor forces its tail limit
to vanish. -/
private theorem prop_2_inv_tendsto_zero (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀)) :
    Filter.Tendsto (fun s : ℝ => (p s)⁻¹) Filter.atTop (nhds 0) := by
  let q : ℝ → ℝ := fun s => (p s)⁻¹
  have hqpos : ∀ s, 0 < q s := fun s =>
    inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)
  have hqcont : ContinuousOn q (Set.Ici t₀) :=
    prop_2_inv_continuousOn t₀ γ p hγ hp
  have hqanti : AntitoneOn q (Set.Ici t₀) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hqcont
    · intro s hs
      have hs' : t₀ < s := by simpa [interior_Ici] using hs
      exact (prop_2_inv_deriv t₀ γ p hγ hp s hs').hasDerivWithinAt
    · intro s hs
      have hs' : t₀ < s := by simpa [interior_Ici] using hs
      simpa [q, neg_mul] using
        neg_nonpos.mpr (mul_nonneg (hγnonneg s hs'.le) (hqpos s).le)
  let Q : ℝ → ℝ := fun u => q (max u t₀)
  have hQanti : Antitone Q := by
    intro a b hab
    exact hqanti (le_max_right a t₀) (le_max_right b t₀) (max_le_max_right _ hab)
  have hQbdd : BddBelow (Set.range Q) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hqpos _).le
  have hQlim : Filter.Tendsto Q Filter.atTop (nhds (⨅ u, Q u)) :=
    tendsto_atTop_ciInf hQanti hQbdd
  have hqlim : Filter.Tendsto q Filter.atTop (nhds (⨅ u, Q u)) := by
    apply Filter.Tendsto.congr' _ hQlim
    filter_upwards [Filter.eventually_ge_atTop t₀] with u hu
    simp only [Q, max_eq_left hu]
  have hqfilter : MeasureTheory.IntegrableAtFilter q Filter.atTop := by
    refine ⟨Set.Ici t₀, ?_, h₀⟩
    filter_upwards [Filter.eventually_ge_atTop t₀] with u hu
    exact hu
  have hmeasure : ∀ S : Set ℝ, S ∈ Filter.atTop → MeasureTheory.volume S = (⊤ : ENNReal) := by
    intro S hS
    rcases Filter.mem_atTop_sets.1 hS with ⟨b : ℝ, hb⟩
    rw [← top_le_iff, ← Real.volume_Ici (a := b)]
    exact MeasureTheory.measure_mono hb
  have hLzero : (⨅ u, Q u) = 0 := hqfilter.eq_zero_of_tendsto hmeasure hqlim
  simpa [q, hLzero] using hqlim

/-- The improper fundamental-theorem calculation underlying Proposition 2.2. -/
private theorem prop_2_tail_gamma_over_p (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀)) :
    ∀ t ≥ t₀, MeasureTheory.IntegrableOn (fun s => γ s * (p s)⁻¹) (Set.Ici t) ∧
      ∫ s in Set.Ici t, γ s * (p s)⁻¹ = (p t)⁻¹ := by
  intro t ht
  let q : ℝ → ℝ := fun s => (p s)⁻¹
  have hqpos : ∀ s, 0 < q s := fun s => inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)
  have hqcont : ContinuousWithinAt q (Set.Ici t) t :=
    (prop_2_inv_continuousOn t₀ γ p hγ hp t ht).mono (fun s hs => le_trans ht hs)
  have hqderiv : ∀ s ∈ Set.Ioi t, HasDerivAt q (-γ s * q s) s := by
    intro s hs
    exact prop_2_inv_deriv t₀ γ p hγ hp s (lt_of_le_of_lt ht hs)
  have hqnonpos : ∀ s ∈ Set.Ioi t, -γ s * q s ≤ 0 := by
    intro s hs
    simpa [q, neg_mul] using
      neg_nonpos.mpr (mul_nonneg (hγnonneg s (le_trans ht hs.le)) (hqpos s).le)
  have htend : Filter.Tendsto q Filter.atTop (nhds 0) :=
    prop_2_inv_tendsto_zero t₀ γ p hγ hγnonneg hp h₀
  have hderivInt : MeasureTheory.IntegrableOn (fun s => -γ s * q s) (Set.Ioi t) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonpos hqcont hqderiv hqnonpos htend
  have hftc : ∫ s in Set.Ioi t, -γ s * q s = 0 - q t :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hqcont hqderiv hderivInt htend
  have hgammaIoi : MeasureTheory.IntegrableOn (fun s => γ s * q s) (Set.Ioi t) := by
    rw [show (fun s => γ s * q s) = (fun s => -(-γ s * q s)) by funext s; ring]
    exact hderivInt.neg
  have hgammaIci : MeasureTheory.IntegrableOn (fun s => γ s * q s) (Set.Ici t) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hgammaIoi
  refine ⟨?_, ?_⟩
  · simpa [q] using hgammaIci
  · rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    calc
      ∫ s in Set.Ioi t, γ s * (p s)⁻¹ = - ∫ s in Set.Ioi t, -γ s * q s := by
        rw [← MeasureTheory.integral_neg]
        congr 1
        funext s
        simp only [q]
        ring
      _ = -(0 - q t) := by rw [hftc]
      _ = (p t)⁻¹ := by simp [q]

private theorem prop_2_of_global_factor (t₀ : ℝ) (γ δ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hpos : ∀ t ≥ t₀, 0 < δ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ((AntitoneOn δ (Set.Ici t₀) ∧ ∀ t ≥ t₀, γ t ≤ δ t) →
      ∀ t ≥ t₀, Γ t ≥ 1 / δ t) ∧
    ((MonotoneOn δ (Set.Ici t₀) ∧ ∀ t ≥ t₀, δ t ≤ γ t) →
      ∀ t ≥ t₀, Γ t ≤ 1 / δ t) := by
  constructor
  · rintro ⟨hmonoLower, hcmp⟩ t ht
    rcases prop_2_tail_gamma_over_p t₀ γ p hγ hγnonneg hp h₀ t ht with ⟨hgammaTailInt, htail⟩
    have hΓtail : Γ t = p t * ∫ s in Set.Ici t, (p s)⁻¹ := by
      rw [hΓ t ht, ← MeasureTheory.integral_indicator measurableSet_Ici]
      simp only [Set.indicator, Set.mem_Ici]
    have hpt : 0 < p t := prop_2_p_pos t₀ γ p hp t
    have hδt : 0 < δ t := hpos t ht
    have hratio_le : ∀ s ∈ Set.Ici t,
        (γ s / δ s) * (p s)⁻¹ ≤ (p s)⁻¹ := by
      intro s hs
      have hs₀ : t₀ ≤ s := le_trans ht hs
      have hδs : 0 < δ s := hpos s hs₀
      have hq : 0 ≤ (p s)⁻¹ := (inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)).le
      have hdiv : γ s / δ s ≤ 1 := (div_le_iff₀ hδs).2 (by simpa using hcmp s hs₀)
      simpa using mul_le_mul_of_nonneg_right hdiv hq
    have hratio_ge : ∀ s ∈ Set.Ici t,
        (1 / δ t) * (γ s * (p s)⁻¹) ≤ (γ s / δ s) * (p s)⁻¹ := by
      intro s hs
      have hs₀ : t₀ ≤ s := le_trans ht hs
      have hδs : 0 < δ s := hpos s hs₀
      have hmono : δ s ≤ δ t := hmonoLower ht hs₀ hs
      have hrec : 1 / δ t ≤ 1 / δ s := one_div_le_one_div_of_le hδs hmono
      have hγq : 0 ≤ γ s * (p s)⁻¹ :=
        mul_nonneg (hγnonneg s hs₀) (inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)).le
      calc
        (1 / δ t) * (γ s * (p s)⁻¹) = (γ s * (p s)⁻¹) * (1 / δ t) := by ring
        _ ≤ (γ s * (p s)⁻¹) * (1 / δ s) := mul_le_mul_of_nonneg_left hrec hγq
        _ = (γ s / δ s) * (p s)⁻¹ := by field_simp [ne_of_gt hδs]
    have hscaled_le_q : ∀ s ∈ Set.Ici t,
        (1 / δ t) * (γ s * (p s)⁻¹) ≤ (p s)⁻¹ := by
      intro s hs
      exact (hratio_ge s hs).trans (hratio_le s hs)
    have hqTailInt : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t) :=
      h₀.mono_set (fun s hs => le_trans ht hs)
    have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici t)]
        fun s => (1 / δ t) * (γ s * (p s)⁻¹) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact mul_nonneg (one_div_nonneg.mpr hδt.le)
        (mul_nonneg (hγnonneg s (le_trans ht hs)) (inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)).le)
    have hint := MeasureTheory.integral_mono_of_nonneg hnonneg hqTailInt
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        exact hscaled_le_q s hs)
    have hint' : (1 / δ t) * (p t)⁻¹ ≤ ∫ s in Set.Ici t, (p s)⁻¹ := by
      rw [MeasureTheory.integral_const_mul, htail] at hint
      exact hint
    calc
      1 / δ t = p t * ((1 / δ t) * (p t)⁻¹) := by field_simp [ne_of_gt hpt]
      _ ≤ p t * ∫ s in Set.Ici t, (p s)⁻¹ := mul_le_mul_of_nonneg_left hint' hpt.le
      _ = Γ t := hΓtail.symm
  · rintro ⟨hmonoUpper, hcmp⟩ t ht
    rcases prop_2_tail_gamma_over_p t₀ γ p hγ hγnonneg hp h₀ t ht with ⟨hgammaTailInt, htail⟩
    have hΓtail : Γ t = p t * ∫ s in Set.Ici t, (p s)⁻¹ := by
      rw [hΓ t ht, ← MeasureTheory.integral_indicator measurableSet_Ici]
      simp only [Set.indicator, Set.mem_Ici]
    have hpt : 0 < p t := prop_2_p_pos t₀ γ p hp t
    have hδt : 0 < δ t := hpos t ht
    have hratio_ge : ∀ s ∈ Set.Ici t,
        (p s)⁻¹ ≤ (γ s / δ s) * (p s)⁻¹ := by
      intro s hs
      have hs₀ : t₀ ≤ s := le_trans ht hs
      have hδs : 0 < δ s := hpos s hs₀
      have hq : 0 ≤ (p s)⁻¹ := (inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)).le
      have hdiv : 1 ≤ γ s / δ s := (le_div_iff₀ hδs).2 (by simpa using hcmp s hs₀)
      simpa using mul_le_mul_of_nonneg_right hdiv hq
    have hratio_le : ∀ s ∈ Set.Ici t,
        (γ s / δ s) * (p s)⁻¹ ≤ (1 / δ t) * (γ s * (p s)⁻¹) := by
      intro s hs
      have hs₀ : t₀ ≤ s := le_trans ht hs
      have hδs : 0 < δ s := hpos s hs₀
      have hmono : δ t ≤ δ s := hmonoUpper ht hs₀ hs
      have hrec : 1 / δ s ≤ 1 / δ t := one_div_le_one_div_of_le hδt hmono
      have hγq : 0 ≤ γ s * (p s)⁻¹ :=
        mul_nonneg (hγnonneg s hs₀) (inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)).le
      calc
        (γ s / δ s) * (p s)⁻¹ = (γ s * (p s)⁻¹) * (1 / δ s) := by field_simp [ne_of_gt hδs]
        _ ≤ (γ s * (p s)⁻¹) * (1 / δ t) := mul_le_mul_of_nonneg_left hrec hγq
        _ = (1 / δ t) * (γ s * (p s)⁻¹) := by ring
    have hq_le_scaled : ∀ s ∈ Set.Ici t,
        (p s)⁻¹ ≤ (1 / δ t) * (γ s * (p s)⁻¹) := by
      intro s hs
      exact (hratio_ge s hs).trans (hratio_le s hs)
    have hscaledInt : MeasureTheory.IntegrableOn
        (fun s => (1 / δ t) * (γ s * (p s)⁻¹)) (Set.Ici t) := by
      change MeasureTheory.Integrable (fun s => (1 / δ t) * (γ s * (p s)⁻¹))
        (MeasureTheory.volume.restrict (Set.Ici t))
      exact hgammaTailInt.const_mul (1 / δ t)
    have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici t)] fun s => (p s)⁻¹ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact (inv_pos.mpr (prop_2_p_pos t₀ γ p hp s)).le
    have hint := MeasureTheory.integral_mono_of_nonneg hnonneg hscaledInt
      (by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        exact hq_le_scaled s hs)
    have hint' : ∫ s in Set.Ici t, (p s)⁻¹ ≤ (1 / δ t) * (p t)⁻¹ := by
      rw [MeasureTheory.integral_const_mul, htail] at hint
      exact hint
    calc
      Γ t = p t * ∫ s in Set.Ici t, (p s)⁻¹ := hΓtail
      _ ≤ p t * ((1 / δ t) * (p t)⁻¹) := mul_le_mul_of_nonneg_left hint' hpt.le
      _ = 1 / δ t := by field_simp [ne_of_gt hpt]


/-- A positive decreasing majorant gives a lower bound, and a positive increasing
minorant gives an upper bound, for the tail kernel. -/
theorem prop_2 (t₀ : ℝ) (γ δ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hpos : ∀ t ≥ t₀, 0 < δ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ((AntitoneOn δ (Set.Ici t₀) ∧ ∀ t ≥ t₀, γ t ≤ δ t) →
      ∀ t ≥ t₀, Γ t ≥ 1 / δ t) ∧
    ((MonotoneOn δ (Set.Ici t₀) ∧ ∀ t ≥ t₀, δ t ≤ γ t) →
      ∀ t ≥ t₀, Γ t ≤ 1 / δ t) := by
  let P : ℝ → ℝ := fun t => Real.exp (∫ s in t₀..t, γ s)
  have hP : MeasureTheory.IntegrableOn (fun s => (P s)⁻¹) (Set.Ici t₀) := by
    apply h₀.congr_fun (fun s hs => ?_) measurableSet_Ici
    rw [hp s hs]
  apply prop_2_of_global_factor t₀ γ δ P Γ hγ hγnonneg hpos (fun _ => rfl) hP
  intro t ht
  rw [hΓ t ht, hp t ht]
  congr 1
  apply congrArg (MeasureTheory.integral MeasureTheory.volume)
  funext s
  split_ifs with hs
  · rw [hp s (ht.trans hs)]
  · rfl
