import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_3

/-- A continuous nonnegative nonintegrable function has an unbounded interval
primitive on its forward half-line. -/
theorem thm_1_intervalIntegral_tendsto_atTop_of_not_integrable
    (a : ℝ) (f : ℝ → ℝ) (hfcont : ContinuousOn f (Set.Ici a))
    (hfnonneg : ∀ t ≥ a, 0 ≤ f t)
    (hfnotint : ¬ MeasureTheory.IntegrableOn f (Set.Ici a)) :
    Filter.Tendsto (fun t => ∫ s in a..t, f s) Filter.atTop Filter.atTop := by
  have hmono : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t →
      (∫ u in a..s, f u) ≤ ∫ u in a..t, f u := by
    intro s t has hst
    have hlocal : IntervalIntegrable f MeasureTheory.volume s t := by
      apply ContinuousOn.intervalIntegrable
      exact hfcont.mono (by
        intro u hu
        exact has.trans (by simpa [min_eq_left hst] using hu.1))
    have hprefix : IntervalIntegrable f MeasureTheory.volume a s := by
      apply ContinuousOn.intervalIntegrable
      exact hfcont.mono (by
        intro u hu
        simpa [min_eq_left has] using hu.1)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      hprefix hlocal
    have hnonneg : 0 ≤ ∫ u in s..t, f u := by
      apply intervalIntegral.integral_nonneg hst
      intro u hu
      exact hfnonneg u (has.trans hu.1)
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro C
  by_contra hC
  push Not at hC
  have hbound : ∀ t ≥ a, (∫ s in a..t, f s) < C := by
    intro t ht
    obtain ⟨u, htu, huC⟩ := hC t
    exact lt_of_le_of_lt (hmono ht htu) huC
  have hlocal : ∀ T : ℝ, MeasureTheory.IntegrableOn f (Set.Ioc a T) := by
    intro T
    by_cases hT : a ≤ T
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      apply ContinuousOn.intervalIntegrable
      exact hfcont.mono (by
        intro t ht
        simpa [min_eq_left hT] using ht.1)
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
      exact MeasureTheory.integrableOn_empty
  have hIoi : MeasureTheory.IntegrableOn f (Set.Ioi a) := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal
      Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop a] with T hT
    calc
      ∫ t in a..T, ‖f t‖ = ∫ t in a..T, f t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        have hta : a ≤ t := by
          rw [Set.uIoc_of_le hT] at ht
          exact ht.1.le
        exact Real.norm_of_nonneg (hfnonneg t hta)
      _ ≤ C := (hbound T hT).le
  exact hfnotint ((integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi)

/-- The tail definition of `Γ` satisfies its scalar differential equation. -/
theorem thm_1_Gamma_deriv (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : Continuous γ) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t, t₀ ≤ t → HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t := by
  exact (prop_1 t₀ γ p Γ hγ.continuousOn hγnonneg (fun t _ => hp t) h₀ hΓ).1

/-- Away from the endpoint, the within-domain equation for `Γ` is an ordinary
derivative equation. -/
theorem thm_1_Gamma_derivAt (t₀ : ℝ) (γ Γ : ℝ → ℝ)
    (hΓderiv : ∀ t, t₀ ≤ t →
      HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t) :
    ∀ t, t₀ < t → HasDerivAt Γ (γ t * Γ t - 1) t := by
  intro t ht
  exact (hΓderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-/ A point in the minimizer set realizes a lower bound for the potential. -/
theorem sub_nonneg_of_mem_minimizerSet {H : Type*} (Phi : H → ℝ) (minimum : ℝ)
    {xbar x : H} (hxbar : xbar ∈ Optimization.argminSet Phi) (hminimum : Phi xbar = minimum) :
    0 ≤ Phi x - minimum := by
  rw [← hminimum]
  exact sub_nonneg.mpr (hxbar x)

/-- Positivity of the integrating factor appearing in Theorem 1.1. -/
theorem thm_1_p_pos (t₀ : ℝ) (γ p : ℝ → ℝ)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s)) (t : ℝ) : 0 < p t := by
  rw [hp]
  exact Real.exp_pos _

/-- The tail representation of `Γ` is nonnegative on its domain. -/
theorem thm_1_Gamma_nonneg (t₀ : ℝ) (p Γ : ℝ → ℝ)
    (hp : ∀ t, 0 < p t)
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ t₀, 0 ≤ Γ t := by
  intro t ht
  rw [hΓ t ht]
  apply mul_nonneg (le_of_lt (hp t))
  apply MeasureTheory.integral_nonneg
  intro s
  by_cases hs : t ≤ s
  · simp [hs, inv_nonneg.mpr (le_of_lt (hp s))]
  · simp [hs]

/-- A nonnegative `Γ` has nonnegative interval primitives on the forward half-line. -/
theorem thm_1_Gamma_intervalIntegral_nonneg (t₀ : ℝ) (Γ : ℝ → ℝ)
    (hΓnonneg : ∀ t ≥ t₀, 0 ≤ Γ t) :
    ∀ t ≥ t₀, 0 ≤ ∫ s in t₀..t, Γ s := by
  intro t ht
  apply intervalIntegral.integral_nonneg ht
  intro s hs
  exact hΓnonneg s hs.1

/-- The squared velocity rate follows directly from a weighted energy rate. -/
theorem thm_1_squared_rate_of_energy_rate
    (t₀ : ℝ) (Γ W valueGap velocityNorm : ℝ → ℝ)
    (hΓnonneg : ∀ t ≥ t₀, 0 ≤ Γ t)
    (hWdef : ∀ t ≥ t₀,
      W t = (1 / 2 : ℝ) * velocityNorm t ^ 2 + valueGap t)
    (hGapNonneg : ∀ t ≥ t₀, 0 ≤ valueGap t)
    (henergy_rate : Filter.Tendsto
      (fun t => W t * (∫ s in t₀..t, Γ s)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => velocityNorm t ^ 2 * (∫ s in t₀..t, Γ s))
      Filter.atTop (nhds 0) := by
  let F : ℝ → ℝ := fun t => ∫ s in t₀..t, Γ s
  have hFnonneg : ∀ t ≥ t₀, 0 ≤ F t := by
    intro t ht
    exact thm_1_Gamma_intervalIntegral_nonneg t₀ Γ hΓnonneg t ht
  have hsq_le_two_W : ∀ t ≥ t₀, velocityNorm t ^ 2 ≤ 2 * W t := by
    intro t ht
    rw [hWdef t ht]
    nlinarith [hGapNonneg t ht]
  have henergy_rate' : Filter.Tendsto (fun t => W t * F t) Filter.atTop (nhds 0) := by
    simpa [F] using henergy_rate
  have ht0 : ∀ᶠ t : ℝ in Filter.atTop, t₀ ≤ t := Filter.eventually_ge_atTop t₀
  apply squeeze_zero'
  · filter_upwards [ht0] with t ht
    exact mul_nonneg (sq_nonneg _) (hFnonneg t ht)
  · filter_upwards [ht0] with t ht
    exact mul_le_mul_of_nonneg_right (hsq_le_two_W t ht) (hFnonneg t ht)
  · simpa [F, mul_assoc] using henergy_rate'.const_mul 2

/-- First-order support inequality for a convex function with a represented gradient. -/
theorem thm_1_convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hPhi : ∀ u, HasFDerivAt Phi (innerSL ℝ (gradPhi u)) u) (u v : H) :
    Phi u + inner ℝ (gradPhi u) (v - u) ≤ Phi v := by
  let L : ℝ → H := AffineMap.lineMap u v
  have hL : ConvexOn ℝ Set.univ (fun s : ℝ => Phi (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconvex.comp_affineMap (AffineMap.lineMap u v)
  have hderiv : HasDerivAt (fun s : ℝ => Phi (L s))
      (inner ℝ (gradPhi u) (v - u)) 0 := by
    have hline : HasDerivAt (fun s : ℝ => u + s • (v - u)) (v - u) 0 := by
      change HasDerivAt ((fun _ : ℝ => u) + fun s => s • (v - u)) (v - u) 0
      simpa [id] using (hasDerivAt_const (x := (0 : ℝ)) u).add
        ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (v - u))
    simpa [L, AffineMap.lineMap_apply_module', add_comm, innerSL_apply_apply] using
      (hPhi (u + 0 • (v - u))).comp_hasDerivAt 0 hline
  have hslope := hL.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  linarith


open Filter MeasureTheory Set

private theorem thm_1_primitive {a t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici a)) (ht : a ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Ici a) t := by
  have hi : IntervalIntegrable f volume a t :=
    (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | hlt
  · apply intervalIntegral.integral_hasDerivWithinAt_right hi (s := Ici a) (t := Ioi a)
    · exact ⟨Ioi a, self_mem_nhdsWithin,
        (hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    · exact (hf.continuousWithinAt self_mem_Ici).mono Ioi_subset_Ici_self
  · exact (intervalIntegral.integral_hasDerivAt_right hi
      ⟨Ici a, Ici_mem_nhds hlt, hf.aestronglyMeasurable measurableSet_Ici⟩
      (hf.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

/-- A bound on the logarithmic derivative ratio implies H₀ and H₁⁺. -/
theorem thm_1_damping_of_deriv_bound (t₀ : ℝ) (γ p : ℝ → ℝ) (c : ℝ)
    (hγdiff : DifferentiableOn ℝ γ (Ici t₀))
    (hγpos : ∀ t ≥ t₀, 0 < γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hc₀ : 0 ≤ c) (hc : c < 1 / 3)
    (hbound : ∀ t ≥ t₀, -c ≤ derivWithin γ (Ici t₀) t / γ t ^ 2) :
    ∃ h₀ : DampingH0 t₀ p,
      DampingH1Plus t₀ γ
        (integratingFactorGamma t₀ γ hγdiff.continuousOn
          (fun t ht => (hγpos t ht).le) p (fun t => hp t t.property) h₀) := by
  let I := Ici t₀
  let f : ℝ → ℝ := fun t => (p t)⁻¹
  let P : ℝ → ℝ := fun t => ∫ s in t₀..t, f s
  let Q : ℝ → ℝ := fun t => f t / γ t
  have hfactor (t : ℝ) (ht : t ∈ I) : 0 < p t := hp t ht ▸ Real.exp_pos _
  have hpD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt p (p t * γ t) I t := by
    have h := (thm_1_primitive hγdiff.continuousOn ht).exp
    rw [← hp t ht] at h
    exact h.congr (fun u hu => hp u hu) (hp t ht)
  have hfD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt f (-γ t * f t) I t := by
    convert (hpD t ht).inv (hfactor t ht).ne' using 1
    dsimp [f]
    field_simp [(hfactor t ht).ne']
  have hf₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ f t := (inv_pos.mpr (hfactor t ht)).le
  have hfcont : ContinuousOn f I := fun t ht => (hfD t ht).continuousWithinAt
  have hQD (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt Q (-(1 + derivWithin γ I t / γ t ^ 2) * f t) I t := by
    convert (hfD t ht).div (hγdiff t ht).hasDerivWithinAt (hγpos t ht).ne' using 1
    field_simp [(hγpos t ht).ne']
    <;> ring
  have hmono : AntitoneOn (fun t => Q t + (1 - c) * P t) I := by
    have hD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (fun u => Q u + (1 - c) * P u)
        ((-c - derivWithin γ I t / γ t ^ 2) * f t) I t := by
      convert (hQD t ht).add ((thm_1_primitive hfcont ht).const_mul (1 - c)) using 1
      ring
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun t ht => (hD t ht).continuousWithinAt)
      (fun t ht => (hD t (interior_subset ht)).mono interior_subset)
      (fun t ht => mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hbound t (interior_subset ht))) (hf₀ t (interior_subset ht)))
  have hQ₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ Q t := div_nonneg (hf₀ t ht) (hγpos t ht).le
  have hδ : 0 < 1 - c := by linarith
  have hPbound (t s : ℝ) (ht : t₀ ≤ t) (hs : t ≤ s) :
      (1 - c) * (P s - P t) ≤ Q t := by
    have hh := hmono ht (ht.trans hs) hs
    change Q s + (1 - c) * P s ≤ Q t + (1 - c) * P t at hh
    linarith [hQ₀ s (ht.trans hs)]
  have h₀ : DampingH0 t₀ p := by
    change IntegrableOn f I
    by_contra hn
    have hdiv := thm_1_intervalIntegral_tendsto_atTop_of_not_integrable t₀ f hfcont hf₀ hn
    have hb : ∀ᶠ t in atTop, Q t₀ / (1 - c) + 1 ≤ P t :=
      hdiv.eventually (eventually_ge_atTop _)
    obtain ⟨t, ht, htbig⟩ := (eventually_ge_atTop t₀ |>.and hb).exists
    have htlim := hPbound t₀ t le_rfl ht
    have hPa : P t₀ = 0 := intervalIntegral.integral_same
    rw [hPa, sub_zero] at htlim
    have htmax : P t ≤ Q t₀ / (1 - c) :=
      (le_div_iff₀ hδ).mpr (by linarith only [htlim])
    linarith
  refine ⟨h₀, t₀, le_rfl, (1 - c)⁻¹, ?_, ?_⟩
  · rw [← one_div]
    apply (div_lt_iff₀ hδ).mpr
    linarith
  · intro t _
    have ht : t₀ ≤ (t : ℝ) := t.property
    have hfint : IntegrableOn f (Ioi t₀) := h₀.mono_set Ioi_subset_Ici_self
    have hpLim : Tendsto P atTop (nhds (∫ s in Ioi t₀, f s)) :=
      intervalIntegral_tendsto_integral_Ioi t₀ hfint tendsto_id
    have htail : (∫ s in Ioi t₀, f s) - P t = ∫ s in Ioi (t : ℝ), f s := by
      have he := intervalIntegral.integral_Ioi_sub_Ioi hfint ht
      change (∫ s in Ioi t₀, f s) - (∫ s in Ioi (t : ℝ), f s) = P t at he
      linarith
    have htLim : Tendsto (fun s => (1 - c) * (P s - P t)) atTop
        (nhds ((1 - c) * (∫ s in Ioi (t : ℝ), f s))) := by
      rw [← htail]
      exact tendsto_const_nhds.mul (hpLim.sub_const (P t))
    have htailBound := le_of_tendsto htLim
      ((eventually_ge_atTop (t : ℝ)).mono fun s hs => hPbound t s ht hs)
    have hval : integratingFactorGamma t₀ γ hγdiff.continuousOn
          (fun t ht => (hγpos t ht).le) p (fun t => hp t t.property) h₀ t =
        p t * ∫ s in Ioi (t : ℝ), f s := by
      unfold integratingFactorGamma Gamma
      change p t * (∫ s, if (t : ℝ) ≤ s then f s else 0) = _
      rw [show (fun s => if (t : ℝ) ≤ s then f s else 0) = (Ici (t : ℝ)).indicator f by
        ext s
        simp [Set.indicator], integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rw [hval]
    have hγp : 0 < γ t * p t := mul_pos (hγpos t ht) (hfactor t ht)
    have hscaled := mul_le_mul_of_nonneg_left htailBound hγp.le
    have hcancel : γ t * p t * Q t = 1 := by
      dsimp [Q, f]
      field_simp [(hγpos t ht).ne', (hfactor t ht).ne']
    rw [hcancel] at hscaled
    rw [← one_div]
    apply (le_div_iff₀ hδ).mpr
    calc
      _ = γ t * p t * ((1 - c) * (∫ s in Ioi (t : ℝ), f s)) := by ring
      _ ≤ 1 := hscaled

/-- Theorem 1.1, with the velocity rate written as a weighted limit and its
sufficient differentiable damping condition. -/
theorem thm_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Φ : H → ℝ) (xbar : H)
    (hΦ : ContDiff ℝ 1 Φ) (hconvex : ConvexOn ℝ univ Φ)
    (hxbar : xbar ∈ Optimization.argminSet Φ)
    (hx : IsInertialGradientTrajectory t₀ γ Φ x)
    (hγcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : DampingH0 t₀ p)
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (h₁ : DampingH1Plus t₀ γ (fun t : Ici t₀ => Γ t))
    (h₂ : DampingH2 t₀ (fun t : Ici t₀ => Γ t)) :
    (Tendsto (fun t => (Φ (x t) - Φ xbar) * (∫ s in t₀..t, Γ s)) atTop (nhds 0) ∧
      Tendsto (fun t => ‖derivWithin x (Ici t₀) t‖ * Real.sqrt (∫ s in t₀..t, Γ s))
        atTop (nhds 0) ∧
      ∃ xstar ∈ Optimization.argminSet Φ, ∀ f : H →L[ℝ] ℝ,
        Tendsto (fun t => f (x t)) atTop (nhds (f xstar))) ∧
    ∀ (γ' p' : ℝ → ℝ) (c : ℝ)
      (hγdiff : DifferentiableOn ℝ γ' (Ici t₀))
      (hγpos : ∀ t ≥ t₀, 0 < γ' t)
      (hp' : ∀ t ≥ t₀, p' t = Real.exp (∫ s in t₀..t, γ' s))
      (hc₀ : 0 ≤ c) (hc : c < 1 / 3)
      (hbound' : ∀ t ≥ t₀, -c ≤ derivWithin γ' (Ici t₀) t / (γ' t) ^ 2),
      ∃ h₀' : DampingH0 t₀ p',
        DampingH1Plus t₀ γ'
          (integratingFactorGamma t₀ γ' hγdiff.continuousOn
            (fun t ht => (hγpos t ht).le) p'
            (fun t => hp' t t.property) h₀') := by
  obtain ⟨a, ha, m, hm, hbound⟩ := h₁
  have hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m :=
    ⟨a, ha, m, hm, fun t ht => hbound ⟨t, ha.trans ht⟩ ht⟩
  have hΓcont : ContinuousOn Γ (Ici t₀) := fun t ht =>
    ((prop_1 t₀ γ p Γ hγcont hγ hp h₀ hΓ).1 t ht).continuousWithinAt
  have hΓ₀ (t : ℝ) (ht : t ∈ Ici t₀) : 0 ≤ Γ t :=
    (hΓ t ht).symm ▸ integratingFactorGamma_nonneg t₀ γ hγcont hγ p
      (fun u => hp u u.property) h₀ ⟨t, ht⟩
  have hnot : ¬ IntegrableOn Γ (Ici t₀) := by
    intro hi
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ici t₀)] Γ := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using hΓ₀ t ht
    have hfinite := (hasFiniteIntegral_iff_ofReal hnonneg).mp hi.hasFiniteIntegral
    have htop : (∫⁻ t in Ici t₀, ENNReal.ofReal (Γ t)) = ⊤ := by
      unfold DampingH2 at h₂
      rw [← h₂]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      simp [show t₀ ≤ t from ht]
    exact hfinite.ne htop
  have hdiv := thm_1_intervalIntegral_tendsto_atTop_of_not_integrable
    t₀ Γ hΓcont hΓ₀ hnot
  have hr := thm_2 t₀ γ p Γ x Φ xbar hΦ hconvex hxbar hx hγcont hγ hp h₀ hΓ hstrict hdiv
  have hmain :
      Tendsto (fun t => (Φ (x t) - Φ xbar) * (∫ s in t₀..t, Γ s)) atTop (nhds 0) ∧
      Tendsto (fun t => ‖derivWithin x (Ici t₀) t‖ * Real.sqrt (∫ s in t₀..t, Γ s))
        atTop (nhds 0) ∧
      ∃ xstar ∈ Optimization.argminSet Φ, ∀ f : H →L[ℝ] ℝ,
        Tendsto (fun t => f (x t)) atTop (nhds (f xstar)) := by
    exact ⟨hr.1, hr.2.1, thm_3 t₀ γ p Γ x Φ hΦ hconvex ⟨xbar, hxbar⟩
      hx hγcont hγ hp h₀ hΓ hstrict hdiv⟩
  refine ⟨hmain, ?_⟩
  intro γ' p' c hγdiff hγpos hp' hc₀ hc hbound'
  exact thm_1_damping_of_deriv_bound t₀ γ' p' c hγdiff hγpos hp' hc₀ hc hbound'

