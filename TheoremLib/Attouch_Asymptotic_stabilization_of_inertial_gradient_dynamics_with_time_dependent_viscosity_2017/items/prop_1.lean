import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_1

/-- Proposition 2.1: `Γ' = γ Γ - 1` and its normalized solution is unique. -/
theorem prop_1 (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ τ in t₀..t, γ τ))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    (∀ t, t₀ ≤ t → HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t) ∧
    Filter.Tendsto (fun t => Γ t / p t) Filter.atTop (nhds 0) ∧
    ∀ z, (∀ t, t₀ ≤ t → HasDerivWithinAt z (γ t * z t - 1) (Set.Ici t₀) t) →
      Filter.Tendsto (fun t => z t / p t) Filter.atTop (nhds 0) →
      ∀ t, t₀ ≤ t → z t = Γ t := by
  have hp_pos : ∀ t, t₀ ≤ t → 0 < p t := by
    intro t ht
    rw [hp t ht]
    exact Real.exp_pos _
  have hp_ne : ∀ t, t₀ ≤ t → p t ≠ 0 := fun t ht => ne_of_gt (hp_pos t ht)
  have hp_deriv : ∀ t, t₀ ≤ t →
      HasDerivWithinAt p (γ t * p t) (Set.Ici t₀) t := by
    intro t ht
    have hInt : IntervalIntegrable γ MeasureTheory.volume t₀ t :=
      (hγ.mono (by intro x hx; exact hx.1)).intervalIntegrable_of_Icc ht
    have hprim : HasDerivWithinAt (fun u => ∫ τ in t₀..u, γ τ) (γ t)
        (Set.Ici t₀) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · have hright : HasDerivWithinAt (fun u => ∫ τ in t₀..u, γ τ) (γ t₀)
            (Set.Ici t₀) t₀ := by
          apply intervalIntegral.integral_hasDerivWithinAt_right hInt (s := Set.Ici t₀) (t := Set.Ioi t₀)
          · exact ⟨Set.Ioi t₀, self_mem_nhdsWithin,
              (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
          · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
        exact hright
      · have hcont : ContinuousAt γ t :=
          hγ.continuousAt (Ici_mem_nhds hlt)
        exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t₀, Ici_mem_nhds hlt,
            hγ.aestronglyMeasurable measurableSet_Ici⟩ hcont).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ τ in t₀..t, γ τ)).comp_hasDerivWithinAt t hprim
    have heq : (fun u => Real.exp (∫ τ in t₀..u, γ τ)) =ᶠ[nhdsWithin t (Set.Ici t₀)] p := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hp u hu).symm
    have hpexp : HasDerivWithinAt (fun u => Real.exp (∫ τ in t₀..u, γ τ))
        (Real.exp (∫ τ in t₀..t, γ τ) * γ t) (Set.Ici t₀) t := by
      simpa only [Function.comp_apply] using hexp
    have hder := hpexp.congr_of_eventuallyEq heq.symm (hp t ht)
    convert hder using 1
    rw [hp t ht]
    ring
  have hp_cont : ContinuousOn p (Set.Ici t₀) := by
    intro t ht
    exact (hp_deriv t ht).continuousWithinAt
  have hGammaODE : ∀ t, t₀ ≤ t →
      HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t := by
    intro t ht
    let f : ℝ → ℝ := fun s => (p s)⁻¹
    let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
    let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
    have hf_cont : ContinuousOn f (Set.Ici t₀) := by
      intro u hu
      exact (hp_cont u hu).inv₀ (hp_ne u hu)
    have hTF : ∀ u, T u = F u := by
      intro u
      change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
      rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
        funext s
        simp [Set.indicator]
      , MeasureTheory.integral_indicator measurableSet_Ici
      , MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t₀)]
        fun u => F t - ∫ s in t..u, f s := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hTF u]
      have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
        h₀.mono_set (by intro x hx; exact le_trans ht (le_of_lt hx))
      have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
        h₀.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
      have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
      dsimp [F] at hsub ⊢
      linarith
    have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
        (Set.Ici t₀) t := by
      have hInt : IntervalIntegrable f MeasureTheory.volume t t := by simp
      have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
          (Set.Ici t₀) t := by
        rcases ht.eq_or_lt with rfl | hlt
        · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
            (s := Set.Ici t₀) (t := Set.Ioi t₀)
          · exact ⟨Set.Ioi t₀, self_mem_nhdsWithin,
              (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
          · exact (hf_cont.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
        · have hcont : ContinuousAt f t := hf_cont.continuousAt (Ici_mem_nhds hlt)
          exact (intervalIntegral.integral_hasDerivAt_right hInt
            ⟨Set.Ici t₀, Ici_mem_nhds hlt,
              hf_cont.aestronglyMeasurable measurableSet_Ici⟩ hcont).hasDerivWithinAt
      simpa using hderiv.const_sub (F t)
    have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t₀) t := by
      apply hprim.congr_of_eventuallyEq hlocal
      simp [T, hTF]
    have hprod := (hp_deriv t ht).mul hT
    have hΓlocal : Γ =ᶠ[nhdsWithin t (Set.Ici t₀)] fun u => p u * T u := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hΓ u hu
    have hder := hprod.congr_of_eventuallyEq hΓlocal (hΓ t ht)
    change HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t
    convert hder using 1
    dsimp [f]
    field_simp [hp_ne t ht]
    rw [hΓ t ht]
    ring
  have hnormGamma : Filter.Tendsto (fun u => Γ u / p u) Filter.atTop (nhds 0) := by
    let f : ℝ → ℝ := fun s => (p s)⁻¹
    let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
    let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
    have hTF : ∀ u, T u = F u := by
      intro u
      change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
      rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
        funext s
        simp [Set.indicator]
      , MeasureTheory.integral_indicator measurableSet_Ici
      , MeasureTheory.integral_Ici_eq_integral_Ioi]
    have hf : MeasureTheory.IntegrableOn f (Set.Ioi t₀) :=
      h₀.mono_set Set.Ioi_subset_Ici_self
    have hprimlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi t₀ hf Filter.tendsto_id
    have hFlocal : F =ᶠ[Filter.atTop] fun u =>
        (∫ s in Set.Ioi t₀, f s) - ∫ s in t₀..u, f s := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with u hu
      have hsub := intervalIntegral.integral_Ioi_sub_Ioi hf hu
      dsimp [F]
      linarith
    have hFzero : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have hlim : Filter.Tendsto (fun u => (∫ s in Set.Ioi t₀, f s) - ∫ s in t₀..u, f s)
          Filter.atTop (nhds 0) := by
        convert tendsto_const_nhds.sub hprimlim using 1 <;> simp
      exact hlim.congr' hFlocal.symm
    have hTzero : Filter.Tendsto T Filter.atTop (nhds 0) :=
      hFzero.congr' (Filter.Eventually.of_forall fun u => (hTF u).symm)
    apply hTzero.congr'
    filter_upwards [Filter.eventually_ge_atTop t₀] with u hu
    rw [hΓ u hu]
    dsimp [T, f]
    field_simp [hp_ne u hu]
  refine ⟨hGammaODE, hnormGamma, ?_⟩
  · intro z hz hzlim t ht
    let w : ℝ → ℝ := fun u => z u - Γ u
    let q : ℝ → ℝ := fun u => w u / p u
    have hw_deriv : ∀ u, t₀ ≤ u →
        HasDerivWithinAt w (γ u * w u) (Set.Ici t₀) u := by
      intro u hu
      have hraw := (hz u hu).sub (hGammaODE u hu)
      change HasDerivWithinAt w (γ u * w u) (Set.Ici t₀) u
      convert hraw using 1 <;> dsimp [w] <;> ring
    have hq_deriv : ∀ u, t₀ ≤ u →
        HasDerivWithinAt q 0 (Set.Ici t₀) u := by
      intro u hu
      have hraw := (hw_deriv u hu).div (hp_deriv u hu) (hp_ne u hu)
      change HasDerivWithinAt q 0 (Set.Ici t₀) u
      convert hraw using 1
      dsimp [w]
      field_simp [hp_ne u hu]
      ring
    have hq_diff : DifferentiableOn ℝ q (Set.Ici t₀) := by
      intro u hu
      exact (hq_deriv u hu).differentiableWithinAt
    have hq_const : ∀ u, t₀ ≤ u → q u = q t₀ := by
      intro u hu
      symm
      apply (convex_Ici t₀).is_const_of_fderivWithin_eq_zero hq_diff
        (fun v hv => by
          simpa using (hq_deriv v hv).hasFDerivWithinAt.fderivWithin
            ((uniqueDiffOn_Ici t₀) v hv)) (by simp) hu
    have hrep : ∀ u, t₀ ≤ u → z u = q t₀ * p u + Γ u := by
      intro u hu
      have hq := hq_const u hu
      dsimp [q, w] at hq
      apply (sub_eq_iff_eq_add).mp
      apply (div_eq_iff (hp_ne u hu)).mp
      rw [hq]
    have hnormrep : (fun u => z u / p u) =ᶠ[Filter.atTop]
        fun u => q t₀ + Γ u / p u := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with u hu
      rw [hrep u hu]
      field_simp [hp_ne u hu]
    have hC : q t₀ = 0 := by
      have hzlC : Filter.Tendsto (fun u => z u / p u) Filter.atTop (nhds (q t₀)) := by
        simpa only [add_zero] using
          (tendsto_const_nhds.add hnormGamma).congr' hnormrep.symm
      have hzlim' : Filter.Tendsto (fun u : ℝ => z u / p u) Filter.atTop (nhds 0) := by
        simpa using hzlim
      exact (tendsto_nhds_unique'
        (Filter.atTop_neBot : Filter.NeBot (Filter.atTop : Filter ℝ)) hzlim' hzlC).symm
    rw [hrep t ht, hC]
    ring
