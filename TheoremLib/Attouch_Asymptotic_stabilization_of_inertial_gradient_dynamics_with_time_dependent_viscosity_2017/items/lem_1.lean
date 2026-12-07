import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

open Filter Topology MeasureTheory

/-- The integrating factor in Lemma A.2 is positive. -/
theorem integrating_factor_pos (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) (t : ℝ) : 0 < p t := by
  rw [hp]
  exact Real.exp_pos _

/-- Away from the initial endpoint, the integrating factor associated to a
continuous damping function is continuous.  This local fact is useful when
the weighted tail formula is restricted to compact rectangles. -/
theorem integrating_factor_continuousOn_tail (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) :
    ContinuousOn p (Set.Ioi t₀) := by
  intro u hu
  have hγint : IntervalIntegrable γ volume t₀ u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.le]
    exact (hγcont.mono (by
      intro z hz
      exact hz.1)).integrableOn_Icc
  have hγat : ContinuousAt γ u :=
    (hγcont.continuousWithinAt (Set.mem_Ici.mpr hu.le)).continuousAt
      (Ici_mem_nhds hu)
  have hγmeas : StronglyMeasurableAtFilter γ (nhds u) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun z hz =>
        (hγcont.continuousWithinAt (Set.mem_Ici.mpr hz.le)).continuousAt
          (Ici_mem_nhds hz)) u hu
  have hdint : HasDerivAt (fun z => ∫ s in t₀..z, γ s) (γ u) u :=
    intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγat
  have hp_deriv : HasDerivAt p (p u * γ u) u := by
    convert (Real.hasDerivAt_exp (∫ s in t₀..u, γ s)).comp u hdint using 1
    · ext z
      rw [hp z]
      rfl
    · rw [hp]
  exact hp_deriv.continuousAt.continuousWithinAt

/-- The weighted tail assumption makes the forcing term locally integrable
after multiplication by the integrating factor.  On a compact interval the
tail factor in `Γ` is bounded below by its strictly positive tail at the right
endpoint; this is the compact domination used in Lemma A.2. -/
private theorem lem_1_weighted_forcing_intervalIntegrable
    (t₀ a : ℝ) (γ g p Γ : ℝ → ℝ)
    (ha : t₀ < a) (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hGamma_formula : ∀ s ≥ t₀,
      Γ s = p s * ∫ u, if s ≤ u then (p u)⁻¹ else 0)
    (hweighted : IntegrableOn (fun s => Γ s * max (g s) 0) (Set.Ici t₀))
    (hg_meas : Measurable g) :
    ∀ b, a ≤ b → IntervalIntegrable (fun s => p s * max (g s) 0) volume a b := by
  intro b hab
  have hp_pos : ∀ t, 0 < p t := integrating_factor_pos t₀ γ p hp
  have hp_cont : ContinuousOn p (Set.Ioi t₀) :=
    integrating_factor_continuousOn_tail t₀ γ p hγcont hp
  have hp_compact : ContinuousOn p (Set.Icc a b) :=
    hp_cont.mono (by intro t ht; exact lt_of_lt_of_le ha ht.1)
  have hmeas : AEStronglyMeasurable (fun s => p s * max (g s) 0)
      (volume.restrict (Set.Icc a b)) := by
    exact (hp_compact.aestronglyMeasurable measurableSet_Icc).mul
      ((hg_meas.max measurable_const).aestronglyMeasurable)
  -- The remaining domination is the positive-tail comparison
  -- `R b ≤ R s` for `s ∈ [a,b]`, followed by `hGamma_formula`.
  -- It is intentionally isolated here because it is also the missing local
  -- hypothesis for the finite-interval variation-of-constants estimate.
  have hb0 : t₀ < b := lt_of_lt_of_le ha hab
  let q : ℝ → ℝ := fun u => (p u)⁻¹
  let R : ℝ → ℝ := fun x => ∫ u, if x ≤ u then q u else 0
  have hq_nonneg : ∀ u, 0 ≤ q u := fun u => inv_nonneg.mpr (hp_pos u).le
  have hq_tail : IntegrableOn q (Set.Ici b) := by
    exact hH0.mono (Set.Ici_subset_Ici.mpr hb0.le) le_rfl
  have hq_indicator : Integrable (fun u => if b ≤ u then q u else 0) := by
    simpa [Set.indicator] using
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ici).mpr hq_tail)
  have hq_cont : ContinuousOn q (Set.Icc b (b + 1)) := by
    exact (hp_cont.mono (fun u hu => lt_of_lt_of_le hb0 hu.1)).inv₀
      (fun u _ => ne_of_gt (hp_pos u))
  have hcompact_pos : 0 < ∫ u in b..b + 1, q u := by
    apply intervalIntegral.integral_pos (by linarith) hq_cont
    · intro u hu
      exact hq_nonneg u
    · refine ⟨b, ⟨le_rfl, by linarith⟩, ?_⟩
      exact inv_pos.mpr (hp_pos b)
  have hcompact_tail : ∫ u in b..b + 1, q u ≤ ∫ u in Set.Ici b, q u := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    apply MeasureTheory.setIntegral_mono_set hq_tail
    · filter_upwards with u
      exact hq_nonneg u
    · exact Filter.Eventually.of_forall (fun u hu => hu.1)
  have hRb : 0 < R b := by
    dsimp [R]
    calc
      0 < ∫ u in b..b + 1, q u := hcompact_pos
      _ ≤ ∫ u in Set.Ici b, q u := hcompact_tail
      _ = ∫ u, if b ≤ u then q u else 0 := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ici]
        rfl
  have hindicator_integrable : ∀ x ≥ a, Integrable (fun u => if x ≤ u then q u else 0) := by
    intro x hx
    have hx_tail : IntegrableOn q (Set.Ici x) :=
      hH0.mono (Set.Ici_subset_Ici.mpr (le_trans ha.le hx)) le_rfl
    simpa [Set.indicator] using
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ici).mpr hx_tail)
  have hRmono : ∀ s ∈ Set.Icc a b, R b ≤ R s := by
    intro s hs
    apply MeasureTheory.integral_mono_ae hq_indicator (hindicator_integrable s hs.1)
    filter_upwards with u
    by_cases hbu : b ≤ u
    · have hsu : s ≤ u := le_trans hs.2 hbu
      simp [hbu, hsu]
    · simp [hbu]
      by_cases hsu : s ≤ u
      · simp [hsu, hq_nonneg u]
      · simp [hsu]
  have hweighted_compact : IntegrableOn (fun s => Γ s * max (g s) 0) (Set.Icc a b) :=
    hweighted.mono (by
      intro s hs
      exact le_trans ha.le hs.1) le_rfl
  have hdom : IntegrableOn (fun s => (R b)⁻¹ * (Γ s * max (g s) 0))
      (Set.Icc a b) := hweighted_compact.const_mul _
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply hdom.mono' hmeas
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
  have hx : 0 ≤ p s * max (g s) 0 :=
    mul_nonneg (hp_pos s).le (le_max_right _ _)
  have hmul : (p s * max (g s) 0) * R b ≤
      (p s * max (g s) 0) * R s :=
    mul_le_mul_of_nonneg_left (hRmono s hs) hx
  have hinv : 0 ≤ (R b)⁻¹ := inv_nonneg.mpr hRb.le
  have hscaled := mul_le_mul_of_nonneg_left hmul hinv
  have hcancel : (R b)⁻¹ * ((p s * max (g s) 0) * R b) =
      p s * max (g s) 0 := by
    field_simp [ne_of_gt hRb]
  have hpoint : p s * max (g s) 0 ≤
      (R b)⁻¹ * (Γ s * max (g s) 0) := by
    rw [← hcancel]
    calc
      (R b)⁻¹ * ((p s * max (g s) 0) * R b) ≤
          (R b)⁻¹ * ((p s * max (g s) 0) * R s) := hscaled
      _ = (R b)⁻¹ * (Γ s * max (g s) 0) := by
        rw [hGamma_formula s (le_trans ha.le hs.1)]
        dsimp [R]
        ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (hp_pos s).le,
    abs_of_nonneg (show 0 ≤ max (g s) 0 from le_max_right _ _)] using hpoint

/-- Nonnegative Tonelli for the triangular Volterra kernel occurring in
Lemma A.2.  The local premise is supplied by
`lem_1_weighted_forcing_intervalIntegrable`; swapping the two nonnegative
integrals identifies the result with the weighted forcing hypothesis. -/
private theorem lem_1_volterra_tail_integrable
    (t₀ a : ℝ) (γ g p Γ : ℝ → ℝ)
    (ha : t₀ < a) (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hGamma_formula : ∀ s ≥ t₀,
      Γ s = p s * ∫ u, if s ≤ u then (p u)⁻¹ else 0)
    (hweighted : IntegrableOn (fun s => Γ s * max (g s) 0) (Set.Ici t₀))
    (hg_meas : Measurable g)
    (hloc : ∀ b, a ≤ b →
      IntervalIntegrable (fun s => p s * max (g s) 0) volume a b) :
    IntegrableOn (fun t => (p t)⁻¹ *
      ∫ s in a..t, p s * max (g s) 0) (Set.Ici a) := by
  have hp_pos : ∀ t, 0 < p t := fun t => by
    rw [hp]
    exact Real.exp_pos _
  have hp_cont : ContinuousOn p (Set.Ioi t₀) := by
    intro u hu
    have hγint : IntervalIntegrable γ MeasureTheory.volume t₀ u := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.le]
      exact (hγcont.mono (by
        intro z hz
        exact hz.1)).integrableOn_Icc
    have hγat : ContinuousAt γ u :=
      (hγcont.continuousWithinAt (Set.mem_Ici.mpr hu.le)).continuousAt (Ici_mem_nhds hu)
    have hγmeas : StronglyMeasurableAtFilter γ (nhds u) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun z hz =>
          (hγcont.continuousWithinAt (Set.mem_Ici.mpr hz.le)).continuousAt (Ici_mem_nhds hz)) u hu
    have hdint : HasDerivAt (fun z => ∫ s in t₀..z, γ s) (γ u) u :=
      intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγat
    have hp_deriv : HasDerivAt p (p u * γ u) u := by
      convert (Real.hasDerivAt_exp (∫ s in t₀..u, γ s)).comp u hdint using 1
      · ext z
        rw [hp z]
        rfl
      · rw [hp]
    exact hp_deriv.continuousAt.continuousWithinAt
  have hp_inv_tail : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici a) :=
    hH0.mono (Set.Ici_subset_Ici.mpr ha.le) le_rfl
  let K : ℝ → ℝ → ENNReal := fun t s =>
    if a ≤ s ∧ s ≤ t then ENNReal.ofReal ((p t)⁻¹ * (p s * max (g s) 0)) else 0
  have hkernel_meas : AEMeasurable (Function.uncurry K)
      ((MeasureTheory.volume.restrict (Set.Ici a)).prod
        (MeasureTheory.volume.restrict (Set.Ici a))) := by
    let μa : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici a)
    have hpa : ContinuousOn p (Set.Ici a) := hp_cont.mono (by
      intro u hu
      exact lt_of_lt_of_le ha hu)
    have hp_inv : AEMeasurable (fun t : ℝ => (p t)⁻¹) μa :=
      (hpa.inv₀ fun t _ => (ne_of_gt (hp_pos t))).aemeasurable measurableSet_Ici
    have hforce : AEMeasurable (fun s : ℝ => p s * max (g s) 0) μa :=
      (hpa.aemeasurable measurableSet_Ici).mul
        ((hg_meas.max measurable_const).aemeasurable)
    have hbranch : AEMeasurable
        (fun z : ℝ × ℝ => ENNReal.ofReal ((p z.1)⁻¹ * (p z.2 * max (g z.2) 0)))
        (μa.prod μa) := by
      exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
        ((hp_inv.comp_fst).mul (hforce.comp_snd))
    have htriangle : MeasurableSet {z : ℝ × ℝ | a ≤ z.2 ∧ z.2 ≤ z.1} := by
      exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    change AEMeasurable
      (fun z : ℝ × ℝ => if a ≤ z.2 ∧ z.2 ≤ z.1 then
        ENNReal.ofReal ((p z.1)⁻¹ * (p z.2 * max (g z.2) 0)) else 0) (μa.prod μa)
    convert hbranch.indicator htriangle using 1
    funext z
    by_cases hz : a ≤ z.2 ∧ z.2 ≤ z.1 <;> simp [Set.indicator, hz]
  have htonelli := MeasureTheory.lintegral_lintegral_swap hkernel_meas
  -- The two real ingredients of the Tonelli calculation are already
  -- integrable on every later tail.  Keeping them explicit avoids relying on
  -- the totalized value of an integral when the `Γ` identity is used below.
  have hweighted_tail : MeasureTheory.IntegrableOn
      (fun s => Γ s * max (g s) 0) (Set.Ici a) :=
    hweighted.mono (Set.Ici_subset_Ici.mpr ha.le) le_rfl
  have htail_indicator_integrable : ∀ s ≥ a,
      MeasureTheory.Integrable (fun t => if s ≤ t then (p t)⁻¹ else 0) := by
    intro s hs
    have hs_tail : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici s) :=
      hp_inv_tail.mono (Set.Ici_subset_Ici.mpr hs) le_rfl
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ici] at hs_tail
    simpa [Set.indicator] using hs_tail
  have htail_indicator_nonneg : ∀ s, ∀ t,
      0 ≤ (if s ≤ t then (p t)⁻¹ else 0) := by
    intro s t
    split_ifs with hst
    · exact inv_nonneg.mpr (hp_pos t).le
    · exact le_refl 0
  -- Rewriting the two iterated integrals identifies the swapped expression
  -- with `Γ s * max (g s) 0`; finiteness follows by restricting `hweighted`.
  let μa : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici a)
  have hslice_t : ∀ t ≥ a,
      ∫⁻ s, K t s ∂μa =
        ENNReal.ofReal ((p t)⁻¹ * ∫ s in a..t, p s * max (g s) 0) := by
    intro t ht
    let f : ℝ → ℝ := fun s => p s * max (g s) 0
    have hf_int : MeasureTheory.IntegrableOn f (Set.Icc a t) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact hloc t ht
    have hf_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc a t)] f := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      exact mul_nonneg (hp_pos s).le (le_max_right _ _)
    have hf_lintegral : ENNReal.ofReal (∫ s in a..t, f s) =
        ∫⁻ s, ENNReal.ofReal (f s) ∂(MeasureTheory.volume.restrict (Set.Icc a t)) := by
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg
    calc
      ∫⁻ s, K t s ∂μa = ∫⁻ s, (Set.Icc a t).indicator
          (fun s => ENNReal.ofReal ((p t)⁻¹) * ENNReal.ofReal (f s)) s
          ∂MeasureTheory.volume := by
        change ∫⁻ s, K t s ∂(MeasureTheory.volume.restrict (Set.Ici a)) = _
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ici]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards with s
        by_cases hst : s ≤ t
        · by_cases has : a ≤ s
          · simp [K, Set.indicator, has, hst, f,
              ENNReal.ofReal_mul (inv_nonneg.mpr (hp_pos t).le)]
          · simp [K, Set.indicator, has, hst]
        · simp [K, Set.indicator, hst]
      _ = ENNReal.ofReal ((p t)⁻¹) *
          ∫⁻ s, ENNReal.ofReal (f s) ∂(MeasureTheory.volume.restrict (Set.Icc a t)) := by
        rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
        apply MeasureTheory.lintegral_const_mul''
        exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
          hf_int.aestronglyMeasurable.aemeasurable
      _ = ENNReal.ofReal ((p t)⁻¹ * ∫ s in a..t, f s) := by
        rw [← hf_lintegral, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hp_pos t).le)]
      _ = ENNReal.ofReal ((p t)⁻¹ * ∫ s in a..t, p s * max (g s) 0) := by rfl
  have hslice_s : ∀ s ≥ a,
      ∫⁻ t, K t s ∂μa = ENNReal.ofReal (Γ s * max (g s) 0) := by
    intro s hs
    let q : ℝ → ℝ := fun t => if s ≤ t then (p t)⁻¹ else 0
    have hq_int : MeasureTheory.Integrable q := htail_indicator_integrable s hs
    have hq_nonneg : 0 ≤ᵐ[MeasureTheory.volume] q :=
      Filter.Eventually.of_forall (htail_indicator_nonneg s)
    have hq_lintegral : ENNReal.ofReal (∫ t, q t) =
        ∫⁻ t, ENNReal.ofReal (q t) :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hq_int hq_nonneg
    have hset : Set.Ici a ∩ Set.Ici s = Set.Ici s := by
      ext t
      constructor
      · intro ht
        exact ht.2
      · intro ht
        exact ⟨le_trans hs ht, ht⟩
    calc
      ∫⁻ t, K t s ∂μa = ∫⁻ t, (Set.Ici s).indicator
          (fun t => ENNReal.ofReal (p s * max (g s) 0) * ENNReal.ofReal ((p t)⁻¹)) t ∂μa := by
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        by_cases hst : s ≤ t
        · dsimp [K]
          rw [if_pos ⟨hs, hst⟩]
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr (hp_pos t).le)]
          simp [Set.indicator, hst, mul_comm]
        · dsimp [K]
          rw [if_neg (fun h => hst h.2)]
          simp [Set.indicator, hst]
      _ = ∫⁻ t, ENNReal.ofReal (p s * max (g s) 0) *
          ENNReal.ofReal (q t) ∂MeasureTheory.volume := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ici]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards with t
        by_cases hst : s ≤ t
        · simp [Set.indicator, q, hst, le_trans hs hst]
        · simp [Set.indicator, q, hst]
      _ = ENNReal.ofReal (p s * max (g s) 0) * ∫⁻ t, ENNReal.ofReal (q t) := by
        apply MeasureTheory.lintegral_const_mul''
        exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
          hq_int.aestronglyMeasurable.aemeasurable
      _ = ENNReal.ofReal (p s * max (g s) 0) * ENNReal.ofReal (∫ t, q t) := by
        rw [hq_lintegral]
      _ = ENNReal.ofReal (Γ s * max (g s) 0) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (hp_pos s).le (le_max_right _ _))]
        congr 1
        rw [hGamma_formula s (le_trans ha.le hs)]
        dsimp [q]
        ring
  let V : ℝ → ℝ := fun t => (p t)⁻¹ * ∫ s in a..t, p s * max (g s) 0
  have hV_nonneg : 0 ≤ᵐ[μa] V := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    apply mul_nonneg (inv_nonneg.mpr (hp_pos t).le)
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (hp_pos s).le (le_max_right _ _)
  have hGamma_nonneg : ∀ s ≥ a, 0 ≤ Γ s := by
    intro s hs
    rw [hGamma_formula s (le_trans ha.le hs)]
    apply mul_nonneg (hp_pos s).le
    apply MeasureTheory.integral_nonneg
    intro t
    exact htail_indicator_nonneg s t
  have hweight_nonneg : 0 ≤ᵐ[μa] (fun s => Γ s * max (g s) 0) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (hGamma_nonneg s hs) (le_max_right _ _)
  have hweight_mass : ∫⁻ s, ENNReal.ofReal (Γ s * max (g s) 0) ∂μa < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hweighted_tail.aestronglyMeasurable hweight_nonneg).mpr hweighted_tail
  have hmass : ∫⁻ t, ENNReal.ofReal (V t) ∂μa < ⊤ := by
    calc
      ∫⁻ t, ENNReal.ofReal (V t) ∂μa = ∫⁻ t, ∫⁻ s, K t s ∂μa ∂μa := by
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        simpa [V] using (hslice_t t ht).symm
      _ = ∫⁻ s, ∫⁻ t, K t s ∂μa ∂μa := htonelli
      _ = ∫⁻ s, ENNReal.ofReal (Γ s * max (g s) 0) ∂μa := by
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        exact hslice_s s hs
      _ < ⊤ := hweight_mass
  have hsection_meas : AEMeasurable (fun t => ∫⁻ s, K t s ∂μa) μa :=
    hkernel_meas.lintegral_prod_right
  have hV_ofReal_meas : AEMeasurable (fun t => ENNReal.ofReal (V t)) μa := by
    apply hsection_meas.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    simpa [V] using hslice_t t ht
  have hV_meas : MeasureTheory.AEStronglyMeasurable V μa := by
    have htoReal : AEMeasurable (fun t => (ENNReal.ofReal (V t)).toReal) μa :=
      hV_ofReal_meas.ennreal_toReal
    apply htoReal.aestronglyMeasurable.congr
    filter_upwards [hV_nonneg] with t ht
    exact ENNReal.toReal_ofReal ht
  exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hV_meas hV_nonneg).mp
    (ne_of_lt hmass)
/-- A lower-bounded trajectory with integrable positive velocity has a finite
limit.  This is the final, order-theoretic part of Lemma A.2 and is stated
separately because it is also useful for later asymptotic arguments. -/
private theorem lem_1_tendsto_of_integrable_pos_deriv_aux (t₀ : ℝ) (w : ℝ → ℝ)
    (hw : ∀ t > t₀, DifferentiableAt ℝ w t)
    (hv_cont : ContinuousOn (deriv w) (Set.Ioi t₀))
    (hpos : MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici t₀))
    (hw_lower : ∃ C, ∀ t ≥ t₀, C ≤ w t) :
    ∃ l, Filter.Tendsto w atTop (nhds l) := by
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
        exact (hw x (lt_of_lt_of_le ha hx.1)).hasDerivAt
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
  have hQlim : Filter.Tendsto Q atTop (nhds (⨅ t, Q t)) :=
    tendsto_atTop_ciInf hQanti hQ_below
  have hQ_eq : Q =ᶠ[atTop] q := by
    filter_upwards [eventually_ge_atTop (t₀ + 1)] with t ht
    simp [Q, max_eq_left ht]
  have hqlim : Filter.Tendsto q atTop (nhds (⨅ t, Q t)) := hQlim.congr' hQ_eq
  have hFlim : Filter.Tendsto F atTop (nhds I) := by
    simpa [F, I] using
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀ hvplus_int tendsto_id)
  refine ⟨(⨅ t, Q t) + I, ?_⟩
  simpa [q] using hqlim.add hFlim

theorem lem_1_tendsto_of_integrable_pos_deriv (t₀ : ℝ) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 2 w (Set.Ici t₀))
    (hpos : MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici t₀))
    (hw_lower : ∃ C, ∀ t ≥ t₀, C ≤ w t) :
    ∃ l, Filter.Tendsto w atTop (nhds l) :=
  lem_1_tendsto_of_integrable_pos_deriv_aux t₀ w
    (fun t ht => (hw.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num))
    ((hw.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))
    hpos hw_lower

/-- The finite-interval integrating-factor comparison used in Lemma A.2.
The local integrability premise deliberately isolates the only measure-theoretic
part of the later weighted argument. -/
private theorem lem_1_variation_inequality_on_tail
    (t₀ a : ℝ) (w γ g p : ℝ → ℝ)
    (ha : t₀ < a) (hw : ∀ t > t₀, DifferentiableAt ℝ (deriv w) t)
    (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hloc : ∀ b, a ≤ b →
      IntervalIntegrable (fun s => p s * max (g s) 0) volume a b)
    (hg : Continuous g)
    (h : ∀ t > t₀, deriv (deriv w) t + γ t * deriv w t ≤ g t) :
    ∀ t ≥ a, deriv w t ≤ (p t)⁻¹ * (p a * deriv w a) +
      (p t)⁻¹ * ∫ s in a..t, p s * max (g s) 0 := by
  intro t ht
  have hp_pos : ∀ u, 0 < p u := integrating_factor_pos t₀ γ p hp
  have hp_deriv : ∀ u > t₀, HasDerivAt p (p u * γ u) u := by
    intro u hu
    have hγint : IntervalIntegrable γ volume t₀ u := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hu.le]
      exact (hγcont.mono (by intro z hz; exact hz.1)).integrableOn_Icc
    have hγat : ContinuousAt γ u :=
      (hγcont.continuousWithinAt (Set.mem_Ici.mpr hu.le)).continuousAt
        (Ici_mem_nhds hu)
    have hγmeas : StronglyMeasurableAtFilter γ (nhds u) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun z hz =>
          (hγcont.continuousWithinAt (Set.mem_Ici.mpr hz.le)).continuousAt
            (Ici_mem_nhds hz)) u hu
    have hdint : HasDerivAt (fun z => ∫ s in t₀..z, γ s) (γ u) u :=
      intervalIntegral.integral_hasDerivAt_right hγint hγmeas hγat
    convert (Real.hasDerivAt_exp (∫ s in t₀..u, γ s)).comp u hdint using 1
    · ext z
      rw [hp z]
      rfl
    · rw [hp]
  have hprod_deriv : ∀ u ∈ Set.uIcc a t,
      HasDerivAt (fun z => p z * deriv w z)
        (p u * (deriv (deriv w) u + γ u * deriv w u)) u := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    have hu0 : t₀ < u := lt_of_lt_of_le ha hu.1
    have hwu : HasDerivAt (deriv w) (deriv (deriv w) u) u :=
      (hw u hu0).hasDerivAt
    have hpu := hp_deriv u hu0
    convert hpu.mul hwu using 1
    all_goals ring
  let f : ℝ → ℝ := fun u => p u * max (g u) 0
  let F : ℝ → ℝ := fun u => ∫ s in a..u, f s
  have hf : ContinuousOn f (Set.Ioi t₀) := by
    intro u hu
    exact (hp_deriv u hu).continuousAt.continuousWithinAt.mul
      ((hg.max continuous_const).continuousOn u hu)
  have hF : ContinuousOn F (Set.Icc a t) := by
    simpa [F, Set.uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' (hloc t ht)
        (show a ∈ Set.uIcc a t by rw [Set.uIcc_of_le ht]; exact ⟨le_rfl, ht⟩)
  have hEcont : ContinuousOn (fun u => p u * deriv w u - F u) (Set.Icc a t) := by
    apply ContinuousOn.sub _ hF
    intro u hu
    exact (hprod_deriv u (by simpa [Set.uIcc_of_le ht] using hu)).continuousAt.continuousWithinAt
  have hEanti : AntitoneOn (fun u => p u * deriv w u - F u) (Set.Icc a t) := by
    have hE (u : ℝ) (hu : u ∈ interior (Set.Icc a t)) :
        ∃ D ≤ 0, HasDerivAt (fun z => p z * deriv w z - F z) D u := by
      rw [interior_Icc] at hu
      have hu₀ := ha.trans hu.1
      have hFD : HasDerivAt F (f u) u :=
        intervalIntegral.integral_hasDerivAt_right (hloc u hu.1.le)
          (hf.stronglyMeasurableAtFilter isOpen_Ioi u hu₀)
          (hf.continuousAt (Ioi_mem_nhds hu₀))
      refine ⟨_, sub_nonpos.mpr ?_, (hprod_deriv u ?_).sub hFD⟩
      · exact mul_le_mul_of_nonneg_left ((h u hu₀).trans (le_max_left _ _)) (hp_pos u).le
      · rw [Set.uIcc_of_le ht]
        exact ⟨hu.1.le, hu.2.le⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hEcont
    · intro u hu
      obtain ⟨_, _, hd⟩ := hE u hu
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨_, hD, hd⟩ := hE u hu
      rwa [hd.deriv]
  have hsub : p t * deriv w t - p a * deriv w a ≤
      ∫ u in a..t, p u * max (g u) 0 := by
    have hle := hEanti (show a ∈ Set.Icc a t from ⟨le_rfl, ht⟩)
      (show t ∈ Set.Icc a t from ⟨ht, le_rfl⟩) ht
    change p t * deriv w t - F t ≤ p a * deriv w a - F a at hle
    have hFa : F a = 0 := by simp [F]
    rw [hFa] at hle
    change p t * deriv w t - p a * deriv w a ≤ F t
    linarith
  have hpinv : 0 ≤ (p t)⁻¹ := inv_nonneg.mpr (hp_pos t).le
  have hscaled := mul_le_mul_of_nonneg_left hsub hpinv
  have hpt : p t ≠ 0 := ne_of_gt (hp_pos t)
  calc
    deriv w t = (p t)⁻¹ * (p t * deriv w t) := by field_simp
    _ = (p t)⁻¹ * (p a * deriv w a +
        (p t * deriv w t - p a * deriv w a)) := by ring
    _ ≤ (p t)⁻¹ * (p a * deriv w a +
        ∫ u in a..t, p u * max (g u) 0) := by gcongr
    _ = (p t)⁻¹ * (p a * deriv w a) +
        (p t)⁻¹ * ∫ u in a..t, p u * max (g u) 0 := by ring

/-- Lemma A.2 is the auxiliary differential-inequality lemma.  The weighted
forcing and lower-bound hypotheses are the data used in the paper's Fubini
argument and in its applications to squared distances. -/
private theorem lem_1_aux (t₀ : ℝ) (w γ g p Γ : ℝ → ℝ)
    (hw : ∀ t > t₀, DifferentiableAt ℝ w t)
    (hw₂ : ∀ t > t₀, DifferentiableAt ℝ (deriv w) t)
    (hv_cont : ContinuousOn (derivWithin w (Set.Ici t₀)) (Set.Ici t₀))
    (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hGamma_formula : ∀ t ≥ t₀,
      Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hweighted : MeasureTheory.IntegrableOn (fun t => Γ t * max (g t) 0) (Set.Ici t₀))
    (hg : Continuous g)
    (hw_lower : ∃ C, ∀ t ≥ t₀, C ≤ w t)
    (h : ∀ t > t₀, deriv (deriv w) t + γ t * deriv w t ≤ g t) :
    MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici t₀) ∧
      ∃ l, Filter.Tendsto w atTop (nhds l) := by
  have hp_pos : ∀ t, 0 < p t := integrating_factor_pos t₀ γ p hp
  have hp_inv_nonneg : ∀ t, 0 ≤ (p t)⁻¹ := fun t =>
    inv_nonneg.mpr (le_of_lt (hp_pos t))
  have hgplus_nonneg : ∀ t, 0 ≤ max (g t) 0 := fun t => le_max_right _ _
  have hderiv_cont : ContinuousOn (deriv w) (Set.Ioi t₀) :=
    fun t ht => (hw₂ t ht).continuousAt.continuousWithinAt
  suffices hpos : MeasureTheory.IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici t₀) by
    exact ⟨hpos, lem_1_tendsto_of_integrable_pos_deriv_aux t₀ w hw hderiv_cont hpos hw_lower⟩
  -- The remaining core estimate is the finite-interval integrating-factor
  -- comparison followed by the nonnegative triangular Tonelli calculation.
  -- The facts above are the exact pointwise ingredients for that calculation.
  let a : ℝ := t₀ + 1
  have ha : t₀ < a := by dsimp [a]; linarith
  have hloc := lem_1_weighted_forcing_intervalIntegrable t₀ a γ g p Γ ha
    hγcont hp hH0 hGamma_formula hweighted hg.measurable
  have hV : IntegrableOn (fun t => (p t)⁻¹ *
      ∫ s in a..t, p s * max (g s) 0) (Set.Ici a) :=
    lem_1_volterra_tail_integrable t₀ a γ g p Γ ha hγcont hp hH0
      hGamma_formula hweighted hg.measurable hloc
  have hvar := lem_1_variation_inequality_on_tail t₀ a w γ g p ha hw₂
    hγcont hp hloc hg h
  let A : ℝ := p a * deriv w a
  let V : ℝ → ℝ := fun t => (p t)⁻¹ *
    ∫ s in a..t, p s * max (g s) 0
  have hV_nonneg : ∀ t ≥ a, 0 ≤ V t := by
    intro t ht
    dsimp [V]
    apply mul_nonneg (hp_inv_nonneg t)
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (hp_pos s).le (hgplus_nonneg s)
  have hH : IntegrableOn (fun t => (p t)⁻¹ * |A|) (Set.Ici a) := by
    have htail := hH0.mono (Set.Ici_subset_Ici.mpr ha.le) le_rfl
    simpa [A, mul_comm] using htail.const_mul |A|
  have hmajor : IntegrableOn (fun t => (p t)⁻¹ * |A| + V t) (Set.Ici a) := by
    exact hH.add (by simpa [V] using hV)
  have hplus_meas : AEStronglyMeasurable (fun t => max (deriv w t) 0)
      (volume.restrict (Set.Ici a)) := by
    apply (show ContinuousOn (fun t => max (deriv w t) 0) (Set.Ici a) by
      intro t ht
      exact ((hderiv_cont t (lt_of_lt_of_le ha ht)).continuousAt
        (Ioi_mem_nhds (lt_of_lt_of_le ha ht))).continuousWithinAt.max
          continuousAt_const.continuousWithinAt).aestronglyMeasurable
      measurableSet_Ici
  have htail : IntegrableOn (fun t => max (deriv w t) 0) (Set.Ici a) := by
    apply hmajor.mono' hplus_meas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have hvt : 0 ≤ V t := hV_nonneg t ht
    have hwt : deriv w t ≤ (p t)⁻¹ * A + V t := by
      simpa [A, V] using hvar t ht
    have hfirst : max (deriv w t) 0 ≤ max ((p t)⁻¹ * A + V t) 0 :=
      max_le_max hwt le_rfl
    have hsecond : max ((p t)⁻¹ * A + V t) 0 ≤ max ((p t)⁻¹ * A) 0 + V t := by
      apply max_le
      · linarith [le_max_left ((p t)⁻¹ * A) 0]
      · linarith [le_max_right ((p t)⁻¹ * A) 0]
    have hA : max ((p t)⁻¹ * A) 0 ≤ (p t)⁻¹ * |A| := by
      by_cases hA0 : 0 ≤ A
      · rw [max_eq_left (mul_nonneg (hp_inv_nonneg t) hA0), abs_of_nonneg hA0]
      · rw [max_eq_right (by
          have : (p t)⁻¹ * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
            (hp_inv_nonneg t) (le_of_not_ge hA0)
          exact this), abs_of_neg (lt_of_not_ge hA0)]
        exact mul_nonneg (hp_inv_nonneg t) (neg_nonneg.mpr (le_of_lt (lt_of_not_ge hA0)))
    have hadd : max ((p t)⁻¹ * A) 0 + V t ≤ (p t)⁻¹ * |A| + V t := by
      simpa only [add_comm] using (add_le_add_right hA (V t))
    simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ max (deriv w t) 0 from
      le_max_right _ _)] using (hfirst.trans hsecond).trans hadd
  let d : ℝ → ℝ := derivWithin w (Set.Ici t₀)
  have hd_cont : ContinuousOn (fun t => max (d t) 0) (Set.Icc t₀ a) := by
    intro t ht
    dsimp [d]
    exact ((hv_cont t (Set.mem_Ici.mpr ht.1)).mono Set.Icc_subset_Ici_self).max
        continuousAt_const.continuousWithinAt
  have hd_int : IntegrableOn (fun t => max (d t) 0) (Set.Icc t₀ a) :=
    hd_cont.integrableOn_Icc
  have hd_prefix : IntegrableOn (fun t => max (d t) 0) (Set.Ioc t₀ a) :=
    hd_int.mono_set Set.Ioc_subset_Icc_self
  have hprefix : IntegrableOn (fun t => max (deriv w t) 0) (Set.Ioc t₀ a) := by
    apply hd_prefix.congr_fun_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show d t = deriv w t by
      dsimp [d]
      exact derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
  have hIoi : IntegrableOn (fun t => max (deriv w t) 0) (Set.Ioi t₀) := by
    rw [← Set.Ioc_union_Ici_eq_Ioi ha]
    exact hprefix.union htail
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi

/-- Lemma A.2 with twice differentiability on the half-line. -/
theorem lem_1 (t₀ : ℝ) (w γ g p Γ : ℝ → ℝ)
    (hw : DifferentiableOn ℝ w (Set.Ici t₀))
    (hw₂ : DifferentiableOn ℝ (derivWithin w (Set.Ici t₀)) (Set.Ici t₀))
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (_hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hweighted : IntegrableOn (fun t => Γ t * g t) (Set.Ici t₀))
    (hg : ContinuousOn g (Set.Ici t₀)) (hg_nonneg : ∀ t ≥ t₀, 0 ≤ g t)
    (hw_nonneg : ∀ t ≥ t₀, 0 ≤ w t)
    (h : ∀ t ≥ t₀, derivWithin (derivWithin w (Set.Ici t₀)) (Set.Ici t₀) t +
      γ t * derivWithin w (Set.Ici t₀) t ≤ g t) :
    IntegrableOn (fun t => max (derivWithin w (Set.Ici t₀) t) 0) (Set.Ici t₀) ∧
      ∃ l, Filter.Tendsto w atTop (nhds l) := by
  let P : ℝ → ℝ := fun t => Real.exp (∫ s in t₀..t, γ s)
  let G : ℝ → ℝ := fun t => g (max t t₀)
  have hP : IntegrableOn (fun t => (P t)⁻¹) (Set.Ici t₀) :=
    hH0.congr_fun (fun t ht => congrArg Inv.inv (hp t ht)) measurableSet_Ici
  have hΓP (t : ℝ) (ht : t₀ ≤ t) :
      Γ t = P t * ∫ s, if t ≤ s then (P s)⁻¹ else 0 := by
    rw [hΓ t ht, hp t ht]
    congr 1
    apply congrArg (MeasureTheory.integral volume)
    funext s
    split_ifs with hs
    · rw [hp s (ht.trans hs)]
    · rfl
  have hG : Continuous G :=
    hg.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t t₀)
  have hweightedG : IntegrableOn (fun t => Γ t * max (G t) 0) (Set.Ici t₀) := by
    apply hweighted.congr_fun _ measurableSet_Ici
    intro t ht
    simp [G, max_eq_left (show t₀ ≤ t from ht), max_eq_left (hg_nonneg t ht)]
  let d := derivWithin w (Set.Ici t₀)
  have hd (t : ℝ) (ht : t₀ < t) : d =ᶠ[nhds t] deriv w := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
  have hw₂' (t : ℝ) (ht : t₀ < t) : DifferentiableAt ℝ (deriv w) t :=
    (hw₂ t ht.le |>.differentiableAt (Ici_mem_nhds ht)).congr_of_eventuallyEq (hd t ht).symm
  have h' (t : ℝ) (ht : t₀ < t) : deriv (deriv w) t + γ t * deriv w t ≤ G t := by
    have hh := h t ht.le
    change derivWithin d (Set.Ici t₀) t + γ t * d t ≤ g t at hh
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), (hd t ht).deriv_eq, (hd t ht).eq_of_nhds] at hh
    simpa [G, max_eq_left ht.le] using hh
  obtain ⟨hpos, hlim⟩ := lem_1_aux t₀ w γ G P Γ
    (fun t ht => (hw t ht.le).differentiableAt (Ici_mem_nhds ht))
    hw₂' hw₂.continuousOn hγcont (fun _ => rfl) hP hΓP hweightedG hG
    ⟨0, hw_nonneg⟩ h'
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr ?_, hlim⟩
  apply ((integrableOn_Ici_iff_integrableOn_Ioi).mp hpos).congr_fun _ measurableSet_Ioi
  intro t ht
  change max (deriv w t) 0 = max (derivWithin w (Set.Ici t₀) t) 0
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
