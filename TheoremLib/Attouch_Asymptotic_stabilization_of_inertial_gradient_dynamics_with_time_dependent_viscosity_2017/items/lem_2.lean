import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2

/-- An absolutely integrable velocity gives a strong limit for a `C¹` trajectory. -/
theorem tendsto_of_contDiffOn_deriv_integrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (t₀ : ℝ) (x : ℝ → H)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hvelocity : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ici t₀)) :
    ∃ xstar, Filter.Tendsto x Filter.atTop (nhds xstar) := by
  have hderiv_cont : ContinuousOn (deriv x) (Set.Ioi t₀) := by
    exact (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hderiv_meas : MeasureTheory.AEStronglyMeasurable (deriv x)
      (MeasureTheory.volume.restrict (Set.Ioi t₀)) :=
    hderiv_cont.aestronglyMeasurable measurableSet_Ioi
  have hvelocity' : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ioi t₀) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity
  have hderiv_int : MeasureTheory.IntegrableOn (deriv x) (Set.Ioi t₀) :=
    (MeasureTheory.integrable_norm_iff hderiv_meas).mp hvelocity'
  have hderiv : ∀ t ∈ Set.Ioi t₀, HasDerivAt x (deriv x t) t := by
    intro t ht
    exact (hx.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
  exact ⟨Filter.atTop.limUnder x,
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hderiv_int⟩

/-- The integrating-factor identity on an interval strictly inside the domain. -/
private theorem variation_of_constants_on_tail {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (t₀ a : ℝ) (x : ℝ → H) (γ p : ℝ → ℝ) (F : ℝ → H)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀)) (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h : ∀ t > t₀, deriv (deriv x) t + γ t • deriv x t = F t) (ha : t₀ < a) :
    ∀ t ≥ a, deriv x t = (p t)⁻¹ • (p a • deriv x a) +
      (p t)⁻¹ • ∫ s in a..t, p s • F s := by
  intro t ht
  have hp_pos : ∀ u, 0 < p u := fun u => by rw [hp]; exact Real.exp_pos _
  have hp_deriv : ∀ u > t₀, HasDerivAt p (p u * γ u) u := by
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
    convert (Real.hasDerivAt_exp (∫ s in t₀..u, γ s)).comp u hdint using 1
    · ext z
      rw [hp z]
      rfl
    · rw [hp]
  have hx₁ : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) :=
    (hx.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hFcont : ContinuousOn F (Set.Icc a t) := by
    have hdx : ContinuousOn (deriv x) (Set.Ioi t₀) :=
      (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hddx : ContinuousOn (deriv (deriv x)) (Set.Ioi t₀) :=
      hx₁.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    apply ContinuousOn.congr
      ((hddx.add ((hγcont.mono Set.Ioi_subset_Ici_self).smul hdx)).mono
        (by intro u hu; exact lt_of_lt_of_le ha hu.1))
    intro u hu
    exact (h u (lt_of_lt_of_le ha hu.1)).symm
  have hint : IntervalIntegrable (fun u => p u • F u) MeasureTheory.volume a t := by
    apply ContinuousOn.intervalIntegrable
    have hpcont : ContinuousOn p (Set.Icc a t) := by
      intro u hu
      exact (hp_deriv u (lt_of_lt_of_le ha hu.1)).continuousAt.continuousWithinAt
    rw [Set.uIcc_of_le ht]
    exact hpcont.smul hFcont
  have hderiv : ∀ u ∈ Set.uIcc a t,
      HasDerivAt (fun z => p z • deriv x z) (p u • F u) u := by
    intro u hu
    rw [Set.uIcc_of_le ht] at hu
    have hu0 : t₀ < u := lt_of_lt_of_le ha hu.1
    have hxu : HasDerivAt (deriv x) (deriv (deriv x) u) u :=
      (hx₁.contDiffAt (Ioi_mem_nhds hu0)).differentiableAt (by norm_num) |>.hasDerivAt
    have hpu := hp_deriv u hu0
    convert hpu.smul hxu using 1
    rw [← h u hu0]
    simp [smul_add, smul_smul]
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hscaled := congrArg (fun z : H => (p t)⁻¹ • z) hfund
  have hpt : p t ≠ 0 := ne_of_gt (hp_pos t)
  have hsub : deriv x t - ((p t)⁻¹ * p a) • deriv x a =
      (p t)⁻¹ • ∫ s in a..t, p s • F s := by
    simpa [smul_sub, smul_smul, hpt] using hscaled.symm
  calc
    deriv x t = ((p t)⁻¹ * p a) • deriv x a +
        (p t)⁻¹ • ∫ s in a..t, p s • F s := by
      simpa [add_comm, sub_eq_iff_eq_add] using hsub
    _ = (p t)⁻¹ • (p a • deriv x a) + (p t)⁻¹ • ∫ s in a..t, p s • F s := by
      rw [smul_smul]

/-- On a compact interval strictly after the initial time, the velocity is integrable. -/
private theorem deriv_norm_integrableOn_Icc_interior {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (t₀ a b : ℝ) (x : ℝ → H) (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (ha : t₀ < a) :
    MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Icc a b) := by
  have hderiv : ContinuousOn (deriv x) (Set.Ioi t₀) :=
    (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ((hderiv.norm.mono (by
    intro u hu
    exact lt_of_lt_of_le ha hu.1))).integrableOn_Icc

/-- The nonnegative Volterra term in the integrating-factor estimate is
integrable on every tail.  The proof is the Tonelli calculation associated to
the triangular region `a ≤ s ≤ t`. -/
private theorem volterra_tail_integrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (t₀ a : ℝ) (γ p Γ : ℝ → ℝ) (F : ℝ → H)
    (ha : t₀ < a) (hγcont : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hGamma_formula : ∀ s ≥ t₀,
      Γ s = p s * ∫ t, if s ≤ t then (p t)⁻¹ else 0)
    (hFcont : ContinuousOn F (Set.Ioi t₀))
    (hH0 : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hweighted : MeasureTheory.IntegrableOn (fun s => Γ s * ‖F s‖) (Set.Ici t₀)) :
    MeasureTheory.IntegrableOn
      (fun t => (p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖) (Set.Ici a) := by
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
    if a ≤ s ∧ s ≤ t then ENNReal.ofReal ((p t)⁻¹ * (p s * ‖F s‖)) else 0
  have hkernel_meas : AEMeasurable (Function.uncurry K)
      ((MeasureTheory.volume.restrict (Set.Ici a)).prod
        (MeasureTheory.volume.restrict (Set.Ici a))) := by
    let μa : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici a)
    have hpa : ContinuousOn p (Set.Ici a) := hp_cont.mono (by
      intro u hu
      exact lt_of_lt_of_le ha hu)
    have hp_inv : AEMeasurable (fun t : ℝ => (p t)⁻¹) μa :=
      (hpa.inv₀ fun t _ => (ne_of_gt (hp_pos t))).aemeasurable measurableSet_Ici
    have hforce : AEMeasurable (fun s : ℝ => p s * ‖F s‖) μa :=
      (hpa.mul ((hFcont.mono (by
        intro u hu
        exact lt_of_lt_of_le ha hu)).norm)).aemeasurable measurableSet_Ici
    have hbranch : AEMeasurable
        (fun z : ℝ × ℝ => ENNReal.ofReal ((p z.1)⁻¹ * (p z.2 * ‖F z.2‖)))
        (μa.prod μa) := by
      exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
        ((hp_inv.comp_fst).mul (hforce.comp_snd))
    have htriangle : MeasurableSet {z : ℝ × ℝ | a ≤ z.2 ∧ z.2 ≤ z.1} := by
      exact (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    change AEMeasurable
      (fun z : ℝ × ℝ => if a ≤ z.2 ∧ z.2 ≤ z.1 then
        ENNReal.ofReal ((p z.1)⁻¹ * (p z.2 * ‖F z.2‖)) else 0) (μa.prod μa)
    convert hbranch.indicator htriangle using 1
    funext z
    by_cases hz : a ≤ z.2 ∧ z.2 ≤ z.1 <;> simp [Set.indicator, hz]
  have htonelli := MeasureTheory.lintegral_lintegral_swap hkernel_meas
  -- The two real ingredients of the Tonelli calculation are already
  -- integrable on every later tail.  Keeping them explicit avoids relying on
  -- the totalized value of an integral when the `Γ` identity is used below.
  have hweighted_tail : MeasureTheory.IntegrableOn
      (fun s => Γ s * ‖F s‖) (Set.Ici a) :=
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
  -- with `Γ s * ‖F s‖`; finiteness follows by restricting `hweighted`.
  let μa : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici a)
  have hslice_t : ∀ t ≥ a,
      ∫⁻ s, K t s ∂μa =
        ENNReal.ofReal ((p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖) := by
    intro t ht
    let g : ℝ → ℝ := fun s => p s * ‖F s‖
    have hg_cont : ContinuousOn g (Set.Icc a t) := by
      exact (hp_cont.mono (fun s hs => lt_of_lt_of_le ha hs.1)).mul
        ((hFcont.mono (fun s hs => lt_of_lt_of_le ha hs.1)).norm)
    have hg_int : MeasureTheory.IntegrableOn g (Set.Icc a t) :=
      hg_cont.integrableOn_Icc
    have hg_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc a t)] g := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      exact mul_nonneg (hp_pos s).le (norm_nonneg _)
    have hg_lintegral : ENNReal.ofReal (∫ s in a..t, g s) =
        ∫⁻ s, ENNReal.ofReal (g s) ∂(MeasureTheory.volume.restrict (Set.Icc a t)) := by
      rw [intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg
    calc
      ∫⁻ s, K t s ∂μa = ∫⁻ s, (Set.Icc a t).indicator
          (fun s => ENNReal.ofReal ((p t)⁻¹) * ENNReal.ofReal (g s)) s
          ∂MeasureTheory.volume := by
        change ∫⁻ s, K t s ∂(MeasureTheory.volume.restrict (Set.Ici a)) = _
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ici]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards with s
        by_cases hst : s ≤ t
        · by_cases has : a ≤ s
          · simp [K, Set.indicator, has, hst, g,
              ENNReal.ofReal_mul (inv_nonneg.mpr (hp_pos t).le)]
          · simp [K, Set.indicator, has, hst]
        · simp [K, Set.indicator, hst]
      _ = ENNReal.ofReal ((p t)⁻¹) *
          ∫⁻ s, ENNReal.ofReal (g s) ∂(MeasureTheory.volume.restrict (Set.Icc a t)) := by
        rw [MeasureTheory.lintegral_indicator measurableSet_Icc]
        apply MeasureTheory.lintegral_const_mul''
        exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
          hg_int.aestronglyMeasurable.aemeasurable
      _ = ENNReal.ofReal ((p t)⁻¹ * ∫ s in a..t, g s) := by
        rw [← hg_lintegral, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hp_pos t).le)]
      _ = ENNReal.ofReal ((p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖) := by rfl
  have hslice_s : ∀ s ≥ a,
      ∫⁻ t, K t s ∂μa = ENNReal.ofReal (Γ s * ‖F s‖) := by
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
          (fun t => ENNReal.ofReal (p s * ‖F s‖) * ENNReal.ofReal ((p t)⁻¹)) t ∂μa := by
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
      _ = ∫⁻ t, ENNReal.ofReal (p s * ‖F s‖) *
          ENNReal.ofReal (q t) ∂MeasureTheory.volume := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ici]
        apply MeasureTheory.lintegral_congr_ae
        filter_upwards with t
        by_cases hst : s ≤ t
        · simp [Set.indicator, q, hst, le_trans hs hst]
        · simp [Set.indicator, q, hst]
      _ = ENNReal.ofReal (p s * ‖F s‖) * ∫⁻ t, ENNReal.ofReal (q t) := by
        apply MeasureTheory.lintegral_const_mul''
        exact ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
          hq_int.aestronglyMeasurable.aemeasurable
      _ = ENNReal.ofReal (p s * ‖F s‖) * ENNReal.ofReal (∫ t, q t) := by
        rw [hq_lintegral]
      _ = ENNReal.ofReal (Γ s * ‖F s‖) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (hp_pos s).le (norm_nonneg _))]
        congr 1
        rw [hGamma_formula s (le_trans ha.le hs)]
        dsimp [q]
        ring
  let V : ℝ → ℝ := fun t => (p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖
  have hV_nonneg : 0 ≤ᵐ[μa] V := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    apply mul_nonneg (inv_nonneg.mpr (hp_pos t).le)
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (hp_pos s).le (norm_nonneg _)
  have hGamma_nonneg : ∀ s ≥ a, 0 ≤ Γ s := by
    intro s hs
    rw [hGamma_formula s (le_trans ha.le hs)]
    apply mul_nonneg (hp_pos s).le
    apply MeasureTheory.integral_nonneg
    intro t
    exact htail_indicator_nonneg s t
  have hweight_nonneg : 0 ≤ᵐ[μa] (fun s => Γ s * ‖F s‖) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (hGamma_nonneg s hs) (norm_nonneg _)
  have hweight_mass : ∫⁻ s, ENNReal.ofReal (Γ s * ‖F s‖) ∂μa < ⊤ := by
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
      _ = ∫⁻ s, ENNReal.ofReal (Γ s * ‖F s‖) ∂μa := by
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

/-- Lemma A.3 is the scalar convergence lemma used in Proposition 3.11. -/
theorem lem_2 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (x : ℝ → H) (γ p Γ : ℝ → ℝ) (F : ℝ → H)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hγcont : ContinuousOn γ (Set.Ici t₀))
    (_hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hGamma_formula : ∀ s ≥ t₀,
      Γ s = p s * ∫ t, if s ≤ t then (p t)⁻¹ else 0)
    (hweighted : MeasureTheory.IntegrableOn (fun s => Γ s * ‖F s‖) (Set.Ici t₀))
    (h : ∀ t ≥ t₀,
      derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
        γ t • derivWithin x (Set.Ici t₀) t = F t) :
    MeasureTheory.IntegrableOn (fun t => ‖derivWithin x (Set.Ici t₀) t‖) (Set.Ici t₀) ∧
      ∃ xstar, Filter.Tendsto x Filter.atTop (nhds xstar) := by
  have hv_eq (t : ℝ) (ht : t₀ < t) : derivWithin x (Set.Ici t₀) t = deriv x t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  have hInterior : ∀ t > t₀, deriv (deriv x) t + γ t • deriv x t = F t := by
    intro t ht
    have heq : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hv_eq u hu
    have hd : deriv (derivWithin x (Set.Ici t₀)) t = deriv (deriv x) t := by
      simpa only [deriv] using congrArg (fun L : ℝ →L[ℝ] H => L 1) heq.fderiv_eq
    simpa only [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hd, hv_eq t ht] using h t ht.le
  have hvelocity : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ici t₀) := by
    let a : ℝ := t₀ + 1
    have ha : t₀ < a := by dsimp [a]; linarith
    have hp_pos : ∀ t, 0 < p t := fun t => by
      rw [hp]
      exact Real.exp_pos _
    have hp_inv_nonneg : ∀ t, 0 ≤ (p t)⁻¹ := fun t => inv_nonneg.mpr (hp_pos t).le
    have hvariation : ∀ t ≥ a, deriv x t = (p t)⁻¹ • (p a • deriv x a) +
        (p t)⁻¹ • ∫ s in a..t, p s • F s :=
      variation_of_constants_on_tail t₀ a x γ p F hx hγcont hp hInterior ha
    have hF_cont : ContinuousOn F (Set.Ioi t₀) := by
      have hdx : ContinuousOn (deriv x) (Set.Ioi t₀) :=
        (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
      have hx₁ : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) :=
        (hx.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
      have hddx : ContinuousOn (deriv (deriv x)) (Set.Ioi t₀) :=
        hx₁.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
      apply ContinuousOn.congr (hddx.add ((hγcont.mono Set.Ioi_subset_Ici_self).smul hdx))
      intro u hu
      exact (hInterior u hu).symm
    have hpointwise : ∀ t ≥ a, ‖deriv x t‖ ≤
        (p t)⁻¹ * (p a * ‖deriv x a‖) +
          (p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖ := by
      intro t ht
      rw [hvariation t ht]
      calc
        ‖(p t)⁻¹ • (p a • deriv x a) + (p t)⁻¹ • ∫ s in a..t, p s • F s‖ ≤
            ‖(p t)⁻¹ • (p a • deriv x a)‖ + ‖(p t)⁻¹ • ∫ s in a..t, p s • F s‖ := norm_add_le _ _
        _ = |(p t)⁻¹| * (|p a| * ‖deriv x a‖) +
            |(p t)⁻¹| * ‖∫ s in a..t, p s • F s‖ := by
              simp only [norm_smul, Real.norm_eq_abs]
        _ = (p t)⁻¹ * (p a * ‖deriv x a‖) +
            (p t)⁻¹ * ‖∫ s in a..t, p s • F s‖ := by
              rw [abs_of_nonneg (hp_inv_nonneg t), abs_of_pos (hp_pos a)]
        _ ≤ (p t)⁻¹ * (p a * ‖deriv x a‖) +
            (p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖ := by
              apply add_le_add_right
              apply mul_le_mul_of_nonneg_left _ (hp_inv_nonneg t)
              calc
                ‖∫ s in a..t, p s • F s‖ ≤ ∫ s in a..t, ‖p s • F s‖ :=
                  intervalIntegral.norm_integral_le_integral_norm ht
                _ = ∫ s in a..t, p s * ‖F s‖ := by
                  apply intervalIntegral.integral_congr_ae
                  filter_upwards with s hs
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp_pos s)]
    have hp_inv_tail : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici a) :=
      hH0.mono (Set.Ici_subset_Ici.mpr ha.le) le_rfl
    have hhomogeneous : MeasureTheory.IntegrableOn
        (fun t => (p t)⁻¹ * (p a * ‖deriv x a‖)) (Set.Ici a) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        hp_inv_tail.const_mul (p a * ‖deriv x a‖)
    have hforcing : MeasureTheory.IntegrableOn
        (fun t => (p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖) (Set.Ici a) :=
      volterra_tail_integrable t₀ a γ p Γ F ha hγcont hp hGamma_formula hF_cont hH0 hweighted
    have htail_majorant : MeasureTheory.IntegrableOn
        (fun t => (p t)⁻¹ * (p a * ‖deriv x a‖) +
          (p t)⁻¹ * ∫ s in a..t, p s * ‖F s‖) (Set.Ici a) :=
      hhomogeneous.add hforcing
    have htail : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ici a) := by
      have hderiv_global : ContinuousOn (deriv x) (Set.Ioi t₀) :=
        (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
      have hderiv_tail : ContinuousOn (deriv x) (Set.Ici a) :=
        hderiv_global.mono (by
          intro u hu
          exact lt_of_lt_of_le ha hu)
      apply htail_majorant.mono'
      · exact hderiv_tail.norm.aestronglyMeasurable measurableSet_Ici
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hpointwise t ht
    have hv_cont : ContinuousOn (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) :=
      hx.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
    have hprefix : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ioc t₀ a) := by
      have hlocal : MeasureTheory.IntegrableOn
          (fun t => ‖derivWithin x (Set.Ici t₀) t‖) (Set.Icc t₀ a) :=
        (hv_cont.norm.mono Set.Icc_subset_Ici_self).integrableOn_Icc (a := t₀) (b := a)
      apply (hlocal.mono_set Set.Ioc_subset_Icc_self).congr_fun_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hv_eq t ht.1]
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    rw [← Set.Ioc_union_Ici_eq_Ioi ha]
    exact hprefix.union htail
  refine ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr ?_,
    tendsto_of_contDiffOn_deriv_integrable t₀ x hx hvelocity⟩
  apply ((integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity).congr_fun_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  rw [hv_eq t ht]
