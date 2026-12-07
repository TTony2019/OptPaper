import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_3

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

private theorem perturbed_energy_bound (t₁ : ℝ) (A w : ℝ → ℝ)
    (hA : ContinuousOn A (Set.Ici t₁)) (hAn : 0 ≤ A t₁ + 1) (hw : ContinuousOn w (Set.Ici t₁))
    (hw₀ : ∀ t ≥ t₁, 0 ≤ w t) (hwint : MeasureTheory.IntegrableOn w (Set.Ioi t₁))
    (hD : ∀ t > t₁, ∃ D, HasDerivAt A D t ∧ D ≤ w t * (A t + 1)) :
    ∀ t ≥ t₁, A t + 1 ≤ (A t₁ + 1) * Real.exp (∫ s in Set.Ioi t₁, w s) := by
  let F := fun t => ∫ s in t₁..t, w s
  let M := fun t => Real.exp (-F t) * (A t + 1)
  have hF : ∀ t ≥ t₁, IntervalIntegrable w MeasureTheory.volume t₁ t := by
    intro t ht
    exact (hw.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hFd (t : ℝ) (ht : t₁ ≤ t) : HasDerivWithinAt F (w t) (Set.Ici t₁) t := by
    rcases ht.eq_or_lt with rfl | hlt
    · apply intervalIntegral.integral_hasDerivWithinAt_right (hF t₁ le_rfl)
        (s := Set.Ici t₁) (t := Set.Ioi t₁)
      · exact ⟨Set.Ioi t₁, self_mem_nhdsWithin,
          (hw.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      · exact (hw.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
    · exact (intervalIntegral.integral_hasDerivAt_right (hF t hlt.le)
          ⟨Set.Ici t₁, Ici_mem_nhds hlt, hw.aestronglyMeasurable measurableSet_Ici⟩
          (hw.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
  have hFc : ContinuousOn F (Set.Ici t₁) := fun t ht => (hFd t ht).continuousWithinAt
  have hMd (t : ℝ) (ht : t₁ < t) :
      ∃ D, HasDerivAt M D t ∧ D ≤ 0 := by
    obtain ⟨D, hDA, hle⟩ := hD t ht
    have hDF := (hFd t ht.le).hasDerivAt (Ici_mem_nhds ht)
    refine ⟨_, (hDF.neg.exp).mul (hDA.add_const 1), ?_⟩
    have hp := mul_nonneg (Real.exp_pos (-F t)).le (sub_nonneg.mpr hle)
    simp only [Pi.neg_apply]
    linarith
  have hM : AntitoneOn M (Set.Ici t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv M) (convex_Ici t₁)
      ((Real.continuous_exp.comp_continuousOn hFc.neg).mul (hA.add continuousOn_const))
    · intro t ht
      have ht' : t₁ < t := by simpa [interior_Ici] using ht
      obtain ⟨D, hDM, _⟩ := hMd t ht'
      rw [hDM.deriv]
      exact hDM.hasDerivWithinAt
    · intro t ht
      have ht' : t₁ < t := by simpa [interior_Ici] using ht
      obtain ⟨D, hDM, hle⟩ := hMd t ht'
      rwa [hDM.deriv]
  intro t ht
  have hMt := hM Set.self_mem_Ici ht ht
  have hFle : F t ≤ ∫ s in Set.Ioi t₁, w s := by
    have heq := intervalIntegral.integral_Ioi_sub_Ioi hwint ht
    have hn : 0 ≤ ∫ s in Set.Ioi t, w s :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi (fun s hs => hw₀ s (ht.trans hs.le))
    change _ ≤ _
    dsimp [F]
    linarith
  have hM' : Real.exp (-F t) * (A t + 1) ≤ A t₁ + 1 := by
    simpa [M, F] using hMt
  calc
    A t + 1 = Real.exp (F t) * (Real.exp (-F t) * (A t + 1)) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ (A t₁ + 1) * Real.exp (F t) := by
      rw [mul_comm (A t₁ + 1)]
      exact mul_le_mul_of_nonneg_left hM' (Real.exp_pos _).le
    _ ≤ (A t₁ + 1) * Real.exp (∫ s in Set.Ioi t₁, w s) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hFle) hAn

/-- The perturbed energy under integrability of the weighted norm of the forcing. -/
theorem rem_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (Phi : H → ℝ)
    (x forcing : ℝ → H) (xbar : H)
    (htraj : IsPerturbedInertialGradientTrajectory t₀ γ Phi x forcing)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (h₁plus : ∃ t₁ ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ t₁, γ t * Γ t ≤ m)
    (hforcing : MeasureTheory.IntegrableOn (fun t => Γ t * ‖forcing t‖) (Set.Ici t₀)) :
    let I := Set.Ici t₀
    let gap := fun t => Phi (x t) - Phi xbar
    let Y := fun t => x t - xbar + Γ t • derivWithin x I t
    let q := fun t => inner ℝ (Y t) (Γ t • forcing t)
    let A := fun t => Γ t ^ 2 * gap t + (1 / 2 : ℝ) * ‖Y t‖ ^ 2
    let E := fun t => A t + ∫ s in Set.Ici t, q s
    (∀ t ≥ t₀, MeasureTheory.IntegrableOn q (Set.Ici t)) ∧
    ∀ t₁ ≥ t₀, (∀ t ≥ t₁, γ t * Γ t ≤ 3 / 2) → AntitoneOn E (Set.Ici t₁) := by
  intro I gap Y q A E
  have hΓD := tail_kernel_derivative t₀ γ p Γ hγcont hp h₀ hΓ
  have hΓpos (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Γ t := by
    have heq : Γ t = integratingFactorGamma t₀ γ hγcont hγnonneg p
        (fun u => hp u u.property) h₀ ⟨t, ht⟩ := hΓ t ht
    rw [heq]
    exact integratingFactorGamma_nonneg t₀ γ hγcont hγnonneg p
      (fun u => hp u u.property) h₀ ⟨t, ht⟩
  have hΓc : ContinuousOn Γ I := fun t ht => (hΓD t ht).continuousWithinAt
  have hgap₀ (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
  let v := derivWithin x I
  have hv : ContDiffOn ℝ 1 v I := htraj.1.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hYc : ContinuousOn Y I := (htraj.1.continuousOn.sub continuousOn_const).add
    (hΓc.smul hv.continuousOn)
  have hAc : ContinuousOn A I := (hΓc.pow 2).mul
      ((hPhi.continuous.comp_continuousOn htraj.1.continuousOn).sub continuousOn_const) |>.add
        (continuousOn_const.mul (hYc.norm.pow 2))
  let w := fun t => Γ t * ‖forcing t‖
  have hforcec : ContinuousOn forcing I := by
    have hgradient : Continuous (gradient Phi) := by
      have hf := hPhi.continuous_fderiv (by norm_num)
      unfold gradient
      fun_prop
    refine ((hv.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).add
      (hγcont.smul hv.continuousOn) |>.add
        (hgradient.comp_continuousOn htraj.1.continuousOn)).congr ?_
    intro t ht
    exact (htraj.2 t ht).2.symm
  have hwc : ContinuousOn w I := hΓc.mul hforcec.norm
  have hqc : ContinuousOn q I := hYc.inner (hΓc.smul hforcec)
  have hqnorm (t : ℝ) (ht : t ≥ t₀) : ‖q t‖ ≤ ‖Y t‖ * w t := by
    simpa only [q, w, norm_smul, Real.norm_eq_abs (Γ t), abs_of_nonneg (hΓpos t ht)] using
      (norm_inner_le_norm (𝕜 := ℝ) (Y t) (Γ t • forcing t))
  let B := fun t => -Γ t * (3 - 2 * γ t * Γ t) * gap t
  have hmain : ∀ t ≥ t₀, ∃ D, HasDerivWithinAt A D I t ∧ D ≤ B t + q t := by
    intro t ht
    have hxD : HasDerivWithinAt x (v t) I t :=
      (htraj.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD : HasDerivWithinAt v (derivWithin v I t) I t :=
      (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    obtain ⟨hPhiD, hODE⟩ := htraj.2 t ht
    have hG := hΓD t ht
    have hgap := (hPhiD.hasFDerivAt.comp_hasDerivWithinAt t hxD).sub_const (Phi xbar)
    have hY := (hxD.sub_const xbar).add (hG.smul hvD)
    have hY' : HasDerivWithinAt Y (Γ t • forcing t - Γ t • gradient Phi (x t)) I t := by
      convert hY using 1
      have ha : derivWithin v I t = forcing t - (γ t • v t + gradient Phi (x t)) :=
        eq_sub_of_add_eq (by simpa only [add_assoc] using hODE)
      rw [ha]
      module
    have hAd := ((hG.pow 2).mul hgap).add (hY'.norm_sq.const_mul (1 / 2 : ℝ))
    have he : HasDerivWithinAt A
        (2 * Γ t * (γ t * Γ t - 1) * gap t -
          Γ t * inner ℝ (gradient Phi (x t)) (x t - xbar) + q t) I t := by
      convert hAd using 1
      simp only [inner_sub_right, real_inner_smul_right, q,
        ← inner_gradient_left hPhiD, pow_one, Nat.cast_ofNat, Pi.pow_apply, Function.comp_apply, gap]
      rw [show Y t = x t - xbar + Γ t • v t by rfl]
      simp only [inner_add_left, real_inner_smul_left]
      rw [← real_inner_comm (x t - xbar) (gradient Phi (x t)),
        real_inner_comm (v t) (gradient Phi (x t)), inner_sub_right]
      ring
    refine ⟨_, he, ?_⟩
    have hs := energy_gradient_support hconvex hPhiD xbar
    rw [show xbar - x t = -(x t - xbar) by abel, inner_neg_right] at hs
    have hs' : gap t ≤ inner ℝ (gradient Phi (x t)) (x t - xbar) := by
      dsimp [gap]
      linarith
    have hm := mul_le_mul_of_nonneg_left hs' (hΓpos t ht)
    linarith only [hm, show B t = 2 * Γ t * (γ t * Γ t - 1) * gap t - Γ t * gap t by
      dsimp [B]; ring]
  have hAn (t : ℝ) : 0 ≤ A t := add_nonneg (mul_nonneg (sq_nonneg _) (hgap₀ t)) (by positivity)
  have hBn (t : ℝ) (ht : t ≥ t₀) (hbound : γ t * Γ t ≤ 3 / 2) : B t ≤ 0 := by
    have hc : 0 ≤ 3 - 2 * γ t * Γ t := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΓpos t ht)) hc) (hgap₀ t)
  obtain ⟨a, ha, m, hm, hdamp⟩ := h₁plus
  have hI : Set.Ici a ⊆ I := fun _ ht => ha.trans ht
  have hD : ∀ t > a, ∃ D, HasDerivAt A D t ∧ D ≤ w t * (A t + 1) := by
    intro t ht
    have ht' := ha.trans ht.le
    obtain ⟨D, hDA, hle⟩ := hmain t ht'
    refine ⟨D, hDA.hasDerivAt (Ici_mem_nhds (ha.trans_lt ht)), ?_⟩
    have hYle : ‖Y t‖ ≤ A t + 1 := by
      dsimp [A]
      nlinarith [sq_nonneg (‖Y t‖ - 1), mul_nonneg (sq_nonneg (Γ t)) (hgap₀ t)]
    calc
      D ≤ B t + q t := hle
      _ ≤ ‖q t‖ := by
        exact (add_le_of_nonpos_left (hBn t ht' ((hdamp t ht.le).trans hm.le))).trans
          (by simpa [Real.norm_eq_abs] using le_abs_self (q t))
      _ ≤ ‖Y t‖ * w t := hqnorm t ht'
      _ ≤ w t * (A t + 1) := by
        rw [mul_comm (w t)]
        exact mul_le_mul_of_nonneg_right hYle (mul_nonneg (hΓpos t ht') (norm_nonneg _))
  let C := (A a + 1) * Real.exp (∫ s in Set.Ioi a, w s)
  have hC : ∀ t ≥ a, A t + 1 ≤ C :=
    perturbed_energy_bound a A w (hAc.mono hI) (by linarith [hAn a]) (hwc.mono hI)
      (fun t ht => mul_nonneg (hΓpos t (ha.trans ht)) (norm_nonneg _))
      (hforcing.mono_set (fun _ ht => ha.trans ht.le)) hD
  have hqint : MeasureTheory.IntegrableOn q I := by
    rw [show I = Set.Icc t₀ a ∪ Set.Ici a from (Set.Icc_union_Ici_eq_Ici ha).symm,
      MeasureTheory.integrableOn_union]
    refine ⟨(hqc.mono Set.Icc_subset_Ici_self).integrableOn_Icc, ?_⟩
    apply ((hforcing.mono_set hI).const_mul C).mono'
      ((hqc.mono hI).aestronglyMeasurable measurableSet_Ici)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have ht' := ha.trans ht
    have hYle : ‖Y t‖ ≤ A t + 1 := by
      dsimp [A]
      nlinarith [sq_nonneg (‖Y t‖ - 1), mul_nonneg (sq_nonneg (Γ t)) (hgap₀ t)]
    change ‖q t‖ ≤ C * w t
    exact (hqnorm t ht').trans
      (mul_le_mul_of_nonneg_right (hYle.trans (hC t ht))
        (mul_nonneg (hΓpos t ht') (norm_nonneg _)))
  let T := fun t => ∫ s in Set.Ici t, q s
  have hT : ∀ t ≥ t₀, HasDerivWithinAt T (-q t) I t := by
    intro t ht
    have heq : T =ᶠ[nhdsWithin t I] fun u => T t - ∫ s in t..u, q s := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change t₀ ≤ u at hu
      have hqt := hqint.mono_set (show Set.Ioi t ⊆ I from fun _ hs => ht.trans hs.le)
      have hqu := hqint.mono_set (show Set.Ioi u ⊆ I from fun _ hs => hu.trans hs.le)
      have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hqt hqu
      dsimp [T]
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_Ici_eq_integral_Ioi]
      linarith
    have hInt : IntervalIntegrable q MeasureTheory.volume t t := by simp
    have hd : HasDerivWithinAt (fun u => ∫ s in t..u, q s) (q t) I t := by
      rcases ht.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t₀) (t := Set.Ioi t₀)
        · exact ⟨Set.Ioi t₀, self_mem_nhdsWithin,
            (hqc.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hqc.continuousWithinAt (by simp [I])).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨I, Ici_mem_nhds hlt, hqc.aestronglyMeasurable measurableSet_Ici⟩
          (hqc.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    exact (hd.const_sub (T t)).congr_of_eventuallyEq heq (by simp)
  refine ⟨fun t ht => hqint.mono_set (fun _ hs => ht.trans hs), ?_⟩
  intro t₁ ht₁ hbound
  have hsubset : Set.Ici t₁ ⊆ I := fun _ ht => ht₁.trans ht
  have hEc : ContinuousOn E I := hAc.add (fun t ht => (hT t ht).continuousWithinAt)
  have hED (t : ℝ) (ht : t ≥ t₁) :
      ∃ D, HasDerivWithinAt E D (Set.Ici t₁) t ∧ D ≤ 0 := by
    have ht' := ht₁.trans ht
    obtain ⟨D, hDA, hle⟩ := hmain t ht'
    exact ⟨D + -q t, ((hDA.add (hT t ht')).mono hsubset), by linarith [hBn t ht' (hbound t ht)]⟩
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := derivWithin E (Set.Ici t₁))
    (convex_Ici t₁) (hEc.mono hsubset)
  · intro t ht
    obtain ⟨D, hD, _⟩ := hED t (interior_subset ht)
    rw [hD.derivWithin ((uniqueDiffOn_Ici t₁) t (interior_subset ht))]
    exact hD.mono interior_subset
  · intro t ht
    obtain ⟨D, hD, hDn⟩ := hED t (interior_subset ht)
    rwa [hD.derivWithin ((uniqueDiffOn_Ici t₁) t (interior_subset ht))]
