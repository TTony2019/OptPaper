import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

private theorem tail_kernel_derivative (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ t₀, HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t := by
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

private theorem energy_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Phi : H → ℝ}
    (hconvex : ConvexOn ℝ Set.univ Phi) {z : H} (hdiff : DifferentiableAt ℝ Phi z)
    (y : H) : inner ℝ (gradient Phi z) (y - z) ≤ Phi y - Phi z := by
  let L : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
  have hconvex' : ConvexOn ℝ Set.univ (Phi ∘ L) := by
    simpa using hconvex.comp_affineMap L
  have hdL : HasDerivAt L (y - z) 0 := by
    change HasDerivAt (fun u : ℝ => AffineMap.lineMap z y u) (y - z) 0
    simp only [AffineMap.lineMap_apply_module']
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).add_const z)
  have hdPhi : HasFDerivAt Phi (fderiv ℝ Phi z) (L 0) := by
    simpa [L] using hdiff.hasFDerivAt
  have hline := hdPhi.comp_hasDerivAt 0 hdL
  have hsupport := hconvex'.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hline
  simpa [L, Function.comp_def, slope_def_field, inner_gradient_left hdiff] using hsupport

/-- Proposition 3.3, with right derivatives at the initial time. -/
theorem prop_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (xbar : H)
    (Phi : H → ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (htraj : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t ∈ Set.Ici t₀, DifferentiableAt ℝ Phi (x t) ∧
        derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
          γ t • derivWithin x (Set.Ici t₀) t + gradient Phi (x t) = 0)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    let I := Set.Ici t₀
    let gap := fun t => Phi (x t) - Phi xbar
    let E := fun t => Γ t ^ 2 * gap t +
      (1 / 2 : ℝ) * ‖x t - xbar + Γ t • derivWithin x I t‖ ^ 2
    (∀ t ≥ t₀, ∃ D, HasDerivWithinAt E D I t ∧
      D ≤ -Γ t * (3 - 2 * γ t * Γ t) * gap t) ∧
    ∀ t₁ ≥ t₀, (∀ t ≥ t₁, γ t * Γ t ≤ 3 / 2) →
      ∀ t ≥ t₁, ∃ D, HasDerivWithinAt E D I t ∧ D ≤ 0 := by
  intro I gap E
  have hΓpos (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Γ t := by
    have heq : Γ t = integratingFactorGamma t₀ γ hγcont hγnonneg p
        (fun u => hp u u.property) h₀ ⟨t, ht⟩ := hΓ t ht
    rw [heq]
    exact integratingFactorGamma_nonneg t₀ γ hγcont hγnonneg p
      (fun u => hp u u.property) h₀ ⟨t, ht⟩
  let v := derivWithin x I
  have hv : ContDiffOn ℝ 1 v I := htraj.1.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hmain : ∀ t ≥ t₀, ∃ D, HasDerivWithinAt E D I t ∧
      D ≤ -Γ t * (3 - 2 * γ t * Γ t) * gap t := by
    intro t ht
    have hxD : HasDerivWithinAt x (v t) I t :=
      (htraj.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD : HasDerivWithinAt v (derivWithin v I t) I t :=
      (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    obtain ⟨hPhi, hODE⟩ := htraj.2 t ht
    have hΓD := tail_kernel_derivative t₀ γ p Γ hγcont hp h₀ hΓ t ht
    have hgap := (hPhi.hasFDerivAt.comp_hasDerivWithinAt t hxD).sub_const (Phi xbar)
    have hY := (hxD.sub_const xbar).add (hΓD.smul hvD)
    have hY' : HasDerivWithinAt (fun s => x s - xbar + Γ s • v s)
        ((-Γ t) • gradient Phi (x t)) I t := by
      convert hY using 1
      have ha : derivWithin v I t = -(γ t • v t + gradient Phi (x t)) := by
        have he : derivWithin v I t + γ t • v t + gradient Phi (x t) = 0 := hODE
        exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using he)
      rw [ha]
      module
    have hEd := ((hΓD.pow 2).mul hgap).add (hY'.norm_sq.const_mul (1 / 2 : ℝ))
    have he : HasDerivWithinAt E
        (2 * Γ t * (γ t * Γ t - 1) * gap t -
          Γ t * inner ℝ (gradient Phi (x t)) (x t - xbar)) I t := by
      convert hEd using 1
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
        ← inner_gradient_left hPhi, pow_one, Nat.cast_ofNat, Pi.pow_apply, Function.comp_apply, gap]
      rw [real_inner_comm (x t - xbar) (gradient Phi (x t)),
        real_inner_comm (v t) (gradient Phi (x t))]
      ring
    refine ⟨_, he, ?_⟩
    have hs := energy_gradient_support hconvex hPhi xbar
    rw [show xbar - x t = -(x t - xbar) by abel, inner_neg_right] at hs
    have hs' : gap t ≤ inner ℝ (gradient Phi (x t)) (x t - xbar) := by
      dsimp [gap]
      linarith
    have hm := mul_le_mul_of_nonneg_left hs' (hΓpos t ht)
    linarith only [hm, show
      -Γ t * (3 - 2 * γ t * Γ t) * gap t =
        2 * Γ t * (γ t * Γ t - 1) * gap t - Γ t * gap t by ring]
  refine ⟨hmain, ?_⟩
  intro t₁ ht₁ h₁ t ht
  have ht₀ := ht₁.trans ht
  obtain ⟨D, hD, hle⟩ := hmain t ht₀
  have hcoef : 0 ≤ 3 - 2 * γ t * Γ t := by linarith [h₁ t ht]
  have hgap : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
  exact ⟨D, hD, hle.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΓpos t ht₀)) hcoef) hgap)⟩
