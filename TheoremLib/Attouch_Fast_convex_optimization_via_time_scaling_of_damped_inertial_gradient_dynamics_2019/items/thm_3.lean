import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.prop_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_thm_2

namespace AttouchChbaniRiahi2019

private theorem ac_of_dist_le_perturbed {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {f : ℝ → A} {g : ℝ → B} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b)
    (h : ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b, dist (f s) (f t) ≤ dist (g s) (g t)) :
    AbsolutelyContinuousOnInterval f a b := by
  classical
  unfold AbsolutelyContinuousOnInterval at *
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg
    fun _ _ => dist_nonneg) ?_ hg
  rw [Filter.eventually_inf_principal]
  filter_upwards with E hE
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

private theorem ac_of_deriv_upper_perturbed {F D : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b)) (hD : ∀ t ∈ Set.Ioo a b, HasDerivAt F (D t) t)
    (hL : ∀ t ∈ Set.Ioo a b, D t ≤ L) : AbsolutelyContinuousOnInterval F a b := by
  let J : ℝ → ℝ := fun t => L * t - F t
  have hJ : ContinuousOn J (Set.Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.sub hF
  have hJ' : ∀ t ∈ Set.Ioo a b, HasDerivAt J (L - D t) t := by
    intro t ht
    simpa using ((hasDerivAt_id t).const_mul L).sub (hD t ht)
  have hint : IntervalIntegrable (fun t => L - D t) MeasureTheory.volume a b := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg
    · simpa only [Set.uIcc_of_le hab] using hJ
    · simpa only [min_eq_left hab, max_eq_right hab] using hJ'
    · simpa only [min_eq_left hab, max_eq_right hab] using
        (fun t ht => sub_nonneg.mpr (hL t ht) : ∀ t ∈ Set.Ioo a b, 0 ≤ L - D t)
  have hJ_eq : ∀ t ∈ Set.uIcc a b, (∫ s in a..t, (L - D s)) = J t - J a := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ?_ ?_ ?_
    · exact hJ.mono fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
    · exact fun s hs => hJ' s ⟨hs.1, hs.2.trans_le ht.2⟩
    · exact hint.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]
        exact fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
  have hJac : AbsolutelyContinuousOnInterval J a b := by
    apply ac_of_dist_le_perturbed (hint.absolutelyContinuousOnInterval_intervalIntegral
      (c := a) Set.left_mem_uIcc)
    intro s hs t ht
    rw [hJ_eq s hs, hJ_eq t ht, dist_sub_right]
  have hlin : AbsolutelyContinuousOnInterval (fun t : ℝ => L * t) a b :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun t : ℝ => L * t)).contDiffOn.absolutelyContinuousOnInterval
  apply ac_of_dist_le_perturbed (hlin.sub hJac)
  intro s hs t ht
  dsimp [J]
  rw [show L * s - (L * s - F s) = F s by ring,
    show L * t - (L * t - F t) = F t by ring]

private theorem convex_support_perturbed
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (gradΦ : H → H) (hconvex : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y) (u z : H) :
    Φ u - Φ z ≤ inner ℝ (gradΦ u) (u - z) := by
  let L : ℝ → H := AffineMap.lineMap u z
  have hL : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconvex.comp_affineMap (AffineMap.lineMap u z)
  have hline : HasDerivAt L (z - u) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id 0).smul_const (z - u)) using 1
    · ext s
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hderiv : HasDerivAt (fun s : ℝ => Φ (L s))
      (inner ℝ (gradΦ u) (z - u)) 0 := by
    have hΦL : HasFDerivAt Φ (innerSL ℝ (gradΦ u)) (L 0) := by
      simpa [L, AffineMap.lineMap_apply_module'] using (hgrad u).hasFDerivAt
    simpa [L, AffineMap.lineMap_apply_module'] using hΦL.comp_hasDerivAt 0 hline
  have hslope := hL.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradΦ u) (z - u) = -inner ℝ (gradΦ u) (u - z) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

private theorem gamma_pos_perturbed (t0 : ℝ) (γ : ℝ → ℝ) (hH0 : H0 t0 γ)
    {t : ℝ} (ht : t0 ≤ t) : 0 < Gamma t0 γ t := by
  have hp : 0 < p t0 γ t := Real.exp_pos _
  have htail : 0 < ∫ s in Set.Ici t, (p t0 γ s)⁻¹ := by
    apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s =>
        (inv_pos.mpr (show 0 < p t0 γ s from Real.exp_pos _)).le)
      (hH0.mono_set (by intro s hs; exact ht.trans hs))).2
    have hsupp : Function.support (fun s => (p t0 γ s)⁻¹) = Set.univ := by
      ext s
      simp [Function.mem_support, ne_eq, p]
    rw [hsupp]
    simp
  exact mul_pos hp htail

/-- The derivative formula for `Gamma` only needs continuity on the stated
time half-line.  This is kept local because the public unforced version is
private to the preceding item. -/
private theorem gamma_hasDerivWithinAt_perturbed (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 ≤ t) :
    HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t := by
  have hp_ne : ∀ u, t0 ≤ u → p t0 γ u ≠ 0 := by
    intro u hu
    simp [p]
  have hp_deriv : ∀ u, t0 ≤ u →
      HasDerivWithinAt (p t0 γ) (γ u * p t0 γ u) (Set.Ici t0) u := by
    intro u hu
    have hInt : IntervalIntegrable γ MeasureTheory.volume t0 u :=
      (hγ.mono (by
        intro s hs
        have hs' : s ∈ Set.Icc t0 u := by simpa [Set.uIcc_of_le hu] using hs
        exact hs'.1)).intervalIntegrable
    have hprim : HasDerivWithinAt (fun w => ∫ s in t0..w, γ s) (γ u)
        (Set.Ici t0) u := by
      rcases hu.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
          (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..u, γ s)).comp_hasDerivWithinAt u hprim
    have hpexp : HasDerivWithinAt (fun w => Real.exp (∫ s in t0..w, γ s))
        (Real.exp (∫ s in t0..u, γ s) * γ u) (Set.Ici t0) u := by
      simpa only [Function.comp_apply] using hexp
    convert hpexp using 1
    all_goals simp [p]
    all_goals ring
  have hp_cont : ContinuousOn (p t0 γ) (Set.Ici t0) := fun u hu =>
    (hp_deriv u hu).continuousWithinAt
  let f : ℝ → ℝ := fun s => (p t0 γ s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hf_cont : ContinuousOn f (Set.Ici t0) := fun u hu =>
    (hp_cont u hu).inv₀ (hp_ne u hu)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      hH0.mono_set (by intro x hx; exact le_trans ht (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      hH0.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
      (Set.Ici t0) t := by
    have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
        (Set.Ici t0) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right (by simp)
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hf_cont.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right (by simp)
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hf_cont.aestronglyMeasurable measurableSet_Ici⟩
          (hf_cont.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    exact hderiv.const_sub (F t)
  have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t0) t := by
    apply hprim.congr_of_eventuallyEq hlocal
    simp [T, hTF]
  have hprod := (hp_deriv t ht).mul hT
  have hGamma_local : Gamma t0 γ =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => p t0 γ u * T u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change p t0 γ u * ∫ s in Set.Ici u, (p t0 γ s)⁻¹ = p t0 γ u * T u
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF u).symm
  have hGamma_t : Gamma t0 γ t = p t0 γ t * T t := by
    change p t0 γ t * ∫ s in Set.Ici t, (p t0 γ s)⁻¹ = p t0 γ t * T t
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF t).symm
  have hder := hprod.congr_of_eventuallyEq hGamma_local hGamma_t
  have hwithin : HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t := by
    convert hder using 1
    dsimp [f]
    field_simp [hp_ne t ht]
    rw [hGamma_t]
    ring
  exact hwithin

private theorem gamma_hasDerivAt_perturbed (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) t :=
  (gamma_hasDerivWithinAt_perturbed t0 γ hγ hH0 ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem tail_hasDerivAt_perturbed (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (fun u => ∫ s in Set.Ici u, (p t0 γ s)⁻¹) (-(p t0 γ t)⁻¹) t := by
  have hp_int : IntervalIntegrable γ MeasureTheory.volume t0 t :=
    (hγ.mono (by
      intro s hs
      have hs' : s ∈ Set.Icc t0 t := by simpa [Set.uIcc_of_le ht.le] using hs
      exact hs'.1)).intervalIntegrable
  have hp_prim : HasDerivAt (fun u => ∫ s in t0..u, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right hp_int
      ⟨Set.Ici t0, Ici_mem_nhds ht, hγ.aestronglyMeasurable measurableSet_Ici⟩
      (hγ.continuousAt (Ici_mem_nhds ht))
  have hp : HasDerivAt (p t0 γ) (γ t * p t0 γ t) t := by
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..t, γ s)).comp t hp_prim
    convert hexp using 1
    all_goals simp [p]
    all_goals ring
  have hG := gamma_hasDerivAt_perturbed t0 γ hγ hH0 ht
  have hp_ne : ∀ u : ℝ, p t0 γ u ≠ 0 := by intro u; simp [p]
  have hquot : HasDerivAt (fun u => Gamma t0 γ u / p t0 γ u)
      (((γ t * Gamma t0 γ t - 1) * p t0 γ t -
        Gamma t0 γ t * (γ t * p t0 γ t)) / (p t0 γ t) ^ 2) t := by
    convert hG.div hp (hp_ne t) using 1
  have hident : (fun u => Gamma t0 γ u / p t0 γ u) =
      fun u => ∫ s in Set.Ici u, (p t0 γ s)⁻¹ := by
    funext u
    unfold Gamma
    field_simp [hp_ne u]
  rw [hident] at hquot
  convert hquot using 1
  field_simp [hp_ne t]
  ring

/-- The boundedness and integral-value conclusions of Theorem 4.1. -/
theorem theorem_4_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v g : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (_hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (_hβcont : ContinuousOn β (Set.Ici t0)) (hγcont : ContinuousOn γ (Set.Ici t0))
    (hβ : ∀ t ≥ t0, 0 < β t) (_hγ : ∀ t ≥ t0, 0 ≤ γ t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvAC : ∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval v a b)
    (hvdiff : ∀ᵐ t : ℝ, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t)
    (_hgloc : ∀ R, MeasureTheory.IntegrableOn g (Set.Icc t0 R)) (hg : Hg t0 γ g) :
    ((∀ t ≥ t0, DifferentiableWithinAt ℝ β (Set.Ici t0) t) → HGammaBetaOn t0 γ β →
      Bornology.IsBounded (x '' Set.Ici t0) ∧
        Bornology.IsBounded ((fun t => Gamma t0 γ t • v t) '' Set.Ici t0) ∧
        ∃ C : ℝ, ∀ᶠ t in Filter.atTop, |Φ (x t) - m| ≤ C / (β t * Gamma t0 γ t ^ 2)) ∧
      ((∃ t1 ≥ t0, ∃ ρ > 0, ∀ t ≥ t1, ∃ dβ : ℝ,
        HasDerivWithinAt β dβ (Set.Ici t0) t ∧
          Gamma t0 γ t * dβ + β t * (2 * γ t * Gamma t0 γ t - 3) ≤ -ρ * β t) →
        MeasureTheory.IntegrableOn (fun t => β t * Gamma t0 γ t * (Φ (x t) - m)) (Set.Ici t0)) := by
  rcases hmin with ⟨z, hzmin, hm⟩
  have hgap : ∀ t, 0 ≤ Φ (x t) - m := by
    intro t
    exact objective_gap_nonneg Φ m z (x t) hzmin hm
  have hsupport : ∀ t, Φ (x t) - m ≤ inner ℝ (gradΦ (x t)) (x t - z) := by
    intro t
    have hs := convex_support_perturbed Φ gradΦ hconvex hgrad (x t) z
    rw [← hm] at hs
    exact hs
  let w : ℝ → H := fun t => x t - z + Gamma t0 γ t • v t
  have hxAt {t : ℝ} (ht : t0 < t) : HasDerivAt x (v t) t :=
    (hxdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hwderiv : ∀ ⦃t : ℝ⦄, t0 < t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
      HasDerivAt w (Gamma t0 γ t • g t -
        (β t * Gamma t0 γ t) • gradΦ (x t)) t := by
    intro t ht hv
    have hx := (hxAt ht).sub_const z
    have hG := gamma_hasDerivAt_perturbed t0 γ hγcont hH0 ht
    have hraw := hx.add (hG.smul hv)
    change HasDerivAt (fun s => x s - z + Gamma t0 γ s • v s) _ t at hraw ⊢
    convert hraw using 1
    module
  let E : ℝ → ℝ := fun t =>
    β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m) + (1 / 2 : ℝ) * ‖w t‖ ^ 2
  let B : ℝ → ℝ := fun s => β s * Gamma t0 γ s ^ 2
  have hGammaD := Gamma_hasDerivWithinAt t0 γ hγcont hH0
  have hGammaCont : ContinuousOn (Gamma t0 γ) (Set.Ici t0) :=
    fun t ht => (hGammaD t ht).continuousWithinAt
  have hBcont : ContinuousOn B (Set.Ici t0) := _hβcont.mul (hGammaCont.pow 2)
  have hBD {t : ℝ} (ht : t0 < t) (hβD : HasDerivAt β (deriv β t) t) :
      HasDerivAt B (deriv β t * Gamma t0 γ t ^ 2 +
        β t * (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1))) t := by
    convert hβD.mul ((gamma_hasDerivAt_perturbed t0 γ hγcont hH0 ht).pow 2) using 1
    simp
  have hEderiv : ∀ ⦃t : ℝ⦄, t0 < t →
      HasDerivAt β (deriv β t) t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t → HasDerivAt E
      (deriv (fun s => β s * Gamma t0 γ s ^ 2) t * (Φ (x t) - m) +
        inner ℝ (Gamma t0 γ t • g t) (w t) -
        β t * Gamma t0 γ t * inner ℝ (gradΦ (x t)) (x t - z)) t := by
    intro t ht hβD hvD
    have hgap' : HasDerivAt (fun s => Φ (x s) - m)
        (inner ℝ (gradΦ (x t)) (v t)) t := by
      exact ((hgrad (x t)).hasFDerivAt.comp_hasDerivAt t (hxAt ht)).sub_const m
    have hcoef : HasDerivAt (fun s => β s * Gamma t0 γ s ^ 2)
        (deriv (fun s => β s * Gamma t0 γ s ^ 2) t) t := by
      have hd := hBD ht hβD
      rw [hd.deriv]
      exact hd
    have hraw := (hcoef.mul hgap').add ((hwderiv ht hvD).norm_sq.const_mul (1 / 2 : ℝ))
    change HasDerivAt
      (fun s => β s * Gamma t0 γ s ^ 2 * (Φ (x s) - m) +
        (1 / 2 : ℝ) * ‖x s - z + Gamma t0 γ s • v s‖ ^ 2) _ t at hraw
    convert hraw using 1
    all_goals simp [w, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm]
    all_goals ring
  have hEineq : ∀ ⦃t : ℝ⦄, t0 < t → HasDerivAt β (deriv β t) t →
      HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t → deriv E t ≤
      (deriv (fun s => β s * Gamma t0 γ s ^ 2) t - β t * Gamma t0 γ t) *
        (Φ (x t) - m) + Gamma t0 γ t * ‖g t‖ * ‖w t‖ := by
    intro t ht hβD hvD
    have hd := (hEderiv ht hβD hvD).deriv
    have hG : 0 < Gamma t0 γ t := gamma_pos_perturbed t0 γ hH0 ht.le
    have hb : 0 < β t := hβ t ht.le
    have hs := hsupport t
    have hsupport' : -β t * Gamma t0 γ t * inner ℝ (gradΦ (x t)) (x t - z) ≤
        -β t * Gamma t0 γ t * (Φ (x t) - m) := by
      apply mul_le_mul_of_nonpos_left hs
      nlinarith
    have hcs : inner ℝ (Gamma t0 γ t • g t) (w t) ≤
        Gamma t0 γ t * ‖g t‖ * ‖w t‖ := by
      calc
        _ ≤ ‖Gamma t0 γ t • g t‖ * ‖w t‖ := real_inner_le_norm _ _
        _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hG]
    nlinarith
  have hvcont : ContinuousOn v (Set.Ici t0) := by
    intro t ht
    have ht' : t ≤ t + 1 := by linarith
    have hac := (hvAC t0 (t + 1) le_rfl (ht.trans ht')).continuousOn
    rw [Set.uIcc_of_le (ht.trans ht')] at hac
    apply (hac t ⟨ht, ht'⟩).mono_of_mem_nhdsWithin
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by linarith)))
  have hxC1 : ContDiffOn ℝ 1 x (Set.Ici t0) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t0)).2
    refine ⟨fun t ht => (hxdiff t ht).differentiableWithinAt, ?_⟩
    apply hvcont.congr
    exact fun t ht => (hxdiff t ht).derivWithin (uniqueDiffOn_Ici t0 t ht)
  have hΓC1 : ContDiffOn ℝ 1 (Gamma t0 γ) (Set.Ici t0) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t0)).2
    refine ⟨fun t ht => (hGammaD t ht).differentiableWithinAt, ?_⟩
    apply ((hγcont.mul hGammaCont).sub continuousOn_const).congr
    exact fun t ht => (hGammaD t ht).derivWithin (uniqueDiffOn_Ici t0 t ht)
  have hgapC1 : ContDiffOn ℝ 1 (fun t => Φ (x t) - m) (Set.Ici t0) :=
    (_hC1.comp_contDiffOn hxC1).sub contDiffOn_const
  have hEAC (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b)
      (hBdiff : ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ B s)
      (hBupper : ∀ s ∈ Set.Ioo a b, deriv B s ≤ β s * Gamma t0 γ s) :
      AbsolutelyContinuousOnInterval E a b := by
    have hsub : Set.uIcc a b ⊆ Set.Ici t0 := by
      rw [Set.uIcc_of_le hab]
      exact fun s hs => ha.trans hs.1
    have hBG : ContinuousOn (fun s => β s * Gamma t0 γ s) (Set.Icc a b) :=
      (_hβcont.mul hGammaCont).mono (fun s hs => ha.trans hs.1)
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hBG
    have hBAc : AbsolutelyContinuousOnInterval B a b := by
      apply ac_of_deriv_upper_perturbed hab (hBcont.mono (fun s hs => ha.trans hs.1))
        (fun s hs => (hBdiff s hs).hasDerivAt)
      intro s hs
      exact (hBupper s hs).trans ((le_abs_self _).trans (hL s ⟨hs.1.le, hs.2.le⟩))
    have hxAc : AbsolutelyContinuousOnInterval (fun t => x t - z) a b :=
      ((hxC1.sub contDiffOn_const).mono hsub).absolutelyContinuousOnInterval
    have hΓAc := (hΓC1.mono hsub).absolutelyContinuousOnInterval
    have hwAc : AbsolutelyContinuousOnInterval w a b := hxAc.add (hΓAc.smul (hvAC a b ha hab))
    have hnormAc : AbsolutelyContinuousOnInterval (fun s => ‖w s‖) a b := by
      apply ac_of_dist_le_perturbed hwAc
      intro s hs t ht
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_norm_sub_norm_le (w s) (w t)
    have hsqAc := (hnormAc.mul hnormAc).const_mul (1 / 2)
    have hpotAc := hBAc.mul ((hgapC1.mono hsub).absolutelyContinuousOnInterval)
    convert hpotAc.add hsqAc using 1
    funext s
    simp [E, B, pow_two]
  constructor
  · intro hβdiff hHG
    have hβAt {t : ℝ} (ht : t0 < t) : HasDerivAt β (deriv β t) t :=
      ((hβdiff t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
    have hE_nonneg : ∀ t, t0 ≤ t → 0 ≤ E t := by
      intro t ht
      dsimp [E]
      exact add_nonneg
        (mul_nonneg (mul_nonneg (hβ t ht).le (sq_nonneg _)) (hgap t))
        (mul_nonneg (by norm_num) (sq_nonneg _))
    have hcoef_deriv : ∀ ⦃t : ℝ⦄, t0 < t →
        deriv (fun s => β s * Gamma t0 γ s ^ 2) t =
          deriv β t * Gamma t0 γ t ^ 2 + β t *
            (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1)) := by
      intro t ht
      exact (hBD ht (hβAt ht)).deriv
    have hcoef_nonpos : ∀ ⦃t : ℝ⦄, t0 < t →
        deriv (fun s => β s * Gamma t0 γ s ^ 2) t - β t * Gamma t0 γ t ≤ 0 := by
      intro t ht
      rw [hcoef_deriv ht]
      have hG : 0 < Gamma t0 γ t := gamma_pos_perturbed t0 γ hH0 ht.le
      have hHGt := hHG t ht.le
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hHGt
      nlinarith [mul_le_mul_of_nonneg_left hHGt hG.le]
    have hEineq' : ∀ ⦃t : ℝ⦄, t0 < t →
        HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
        deriv E t ≤ Gamma t0 γ t * ‖g t‖ * ‖w t‖ := by
      intro t ht hv
      have hmain := hEineq ht (hβAt ht) hv
      have hterm : (deriv (fun s => β s * Gamma t0 γ s ^ 2) t -
          β t * Gamma t0 γ t) * (Φ (x t) - m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hcoef_nonpos ht) (hgap t)
      linarith
    have hw_sq_le : ∀ t, t0 ≤ t → ‖w t‖ ^ 2 ≤ 2 * E t := by
      intro t ht
      have hpot : 0 ≤ β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m) :=
        mul_nonneg (mul_nonneg (hβ t ht).le (sq_nonneg _)) (hgap t)
      dsimp [E]
      nlinarith
    have hw_le_sqrt : ∀ t, t0 ≤ t → ‖w t‖ ≤ Real.sqrt 2 * Real.sqrt (E t) := by
      intro t ht
      have hsq := hw_sq_le t ht
      have hE := hE_nonneg t ht
      have hnorm : 0 ≤ ‖w t‖ := norm_nonneg _
      have hsqrt : 0 ≤ Real.sqrt 2 * Real.sqrt (E t) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      apply (sq_le_sq₀ hnorm hsqrt).mp
      calc
        ‖w t‖ ^ 2 ≤ 2 * E t := hsq
        _ = (Real.sqrt 2 * Real.sqrt (E t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hE]
    have hE_sqrt_ineq : ∀ ⦃t : ℝ⦄, t0 < t →
        HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
        deriv E t ≤ Real.sqrt 2 * (Gamma t0 γ t * ‖g t‖) * Real.sqrt (E t) := by
      intro t ht hv
      calc
        deriv E t ≤ Gamma t0 γ t * ‖g t‖ * ‖w t‖ := hEineq' ht hv
        _ ≤ Gamma t0 γ t * ‖g t‖ * (Real.sqrt 2 * Real.sqrt (E t)) :=
          mul_le_mul_of_nonneg_left (hw_le_sqrt t ht.le)
            (mul_nonneg (gamma_pos_perturbed t0 γ hH0 ht.le).le (norm_nonneg _))
        _ = Real.sqrt 2 * (Gamma t0 γ t * ‖g t‖) * Real.sqrt (E t) := by ring
    let r : ℝ → ℝ := fun t => Gamma t0 γ t * ‖g t‖
    have hr_nonneg : ∀ t, t0 ≤ t → 0 ≤ r t := by
      intro t ht
      exact mul_nonneg (gamma_pos_perturbed t0 γ hH0 ht).le (norm_nonneg _)
    have hr_int : MeasureTheory.IntegrableOn r (Set.Ici t0) := by
      simpa [r] using hg.2
    have hE_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, t0 ≤ t → E t ≤ M := by
      let I : ℝ := ∫ s in Set.Ici t0, ‖r s‖
      let M : ℝ := (E t0 + 1) * Real.exp (Real.sqrt 2 * I)
      have hI_nonneg : 0 ≤ I := by
        exact MeasureTheory.integral_nonneg_of_ae (Filter.Eventually.of_forall fun s => norm_nonneg _)
      have hM_nonneg : 0 ≤ M := by
        dsimp [M]
        exact mul_nonneg (by linarith [hE_nonneg t0 le_rfl]) (Real.exp_nonneg _)
      refine ⟨M, hM_nonneg, ?_⟩
      intro t ht
      have hrt : MeasureTheory.IntegrableOn r (Set.Icc t0 t) :=
        hr_int.mono_set (Set.Icc_subset_Ici_self)
      have hδ : MeasureTheory.IntegrableOn (fun s => Real.sqrt 2 * r s) (Set.Icc t0 t) :=
        hrt.const_mul _
      have hF_ac : AbsolutelyContinuousOnInterval (fun s => E s + 1) t0 t :=
        (hEAC t0 t le_rfl ht
          (fun s hs => (hBD hs.1 (hβAt hs.1)).differentiableAt)
          (fun s hs => sub_nonpos.mp (hcoef_nonpos hs.1))).add (by
          unfold AbsolutelyContinuousOnInterval
          simpa using (tendsto_const_nhds : Filter.Tendsto
            (fun _ : ℕ × (ℕ → ℝ × ℝ) => (0 : ℝ)) _ (nhds 0)))
      have hF_nonneg : ∀ s ∈ Set.Icc t0 t, 0 ≤ E s + 1 := by
        intro s hs
        linarith [hE_nonneg s hs.1]
      have hF_deriv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t0 t),
          deriv (fun u => E u + 1) s ≤ (Real.sqrt 2 * r s) * (E s + 1) := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have hne : ∀ᵐ s : ℝ, s ≠ t0 := MeasureTheory.Measure.ae_ne _ t0
        filter_upwards [hne, hvdiff] with s hne hv hs
        rw [deriv_add_const]
        have hs0 : t0 < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
        have hsq : Real.sqrt (E s) ≤ E s + 1 := by
          have hEs : 0 ≤ E s := hE_nonneg s hs.1
          nlinarith [Real.sq_sqrt hEs, Real.sqrt_nonneg (E s)]
        have hmain := hE_sqrt_ineq hs0 (hv hs0)
        have hrr : 0 ≤ r s := hr_nonneg s hs.1
        have hmul := mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) hrr)
        dsimp [r] at hmul hmain ⊢
        nlinarith
      have hG := ext_thm_2 t0 t (fun s => E s + 1) (fun s => Real.sqrt 2 * r s)
        ht hF_ac hδ hF_nonneg hF_deriv t ⟨ht, le_rfl⟩
      have hI_le : ∫ s in t0..t, r s ≤ I := by
        calc
          ∫ s in t0..t, r s ≤ ‖∫ s in t0..t, r s‖ := le_abs_self _
          _ ≤ ∫ s in t0..t, ‖r s‖ := intervalIntegral.norm_integral_le_integral_norm ht
          _ = ∫ s in Set.Ioc t0 t, ‖r s‖ := intervalIntegral.integral_of_le ht
          _ ≤ ∫ s in Set.Ici t0, ‖r s‖ := by
            apply MeasureTheory.setIntegral_mono_set
            · exact hr_int.norm
            · exact Filter.Eventually.of_forall fun s => norm_nonneg _
            · exact Filter.Eventually.of_forall fun s hs => hs.1.le
          _ = I := rfl
      have hexp : Real.exp (∫ s in t0..t, Real.sqrt 2 * r s) ≤
          Real.exp (Real.sqrt 2 * I) := by
        rw [intervalIntegral.integral_const_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI_le (Real.sqrt_nonneg _))
      dsimp [M]
      have hbase : 0 ≤ E t0 + 1 := by linarith [hE_nonneg t0 le_rfl]
      have := hG.trans (mul_le_mul_of_nonneg_left hexp hbase)
      linarith
    rcases hE_bound with ⟨M2, hM2, hE_le⟩
    have hpot_le : ∀ t, t0 ≤ t →
        β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m) ≤ M2 := by
      intro t ht
      have hpot : 0 ≤ β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m) :=
        mul_nonneg (mul_nonneg (hβ t ht).le (sq_nonneg _)) (hgap t)
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w t‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
      have : β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m) ≤ E t := by
        dsimp [E]
        linarith
      exact this.trans (hE_le t ht)
    have hw_bound : ∀ t, t0 ≤ t → ‖w t‖ ^ 2 ≤ 2 * M2 := by
      intro t ht
      exact (hw_sq_le t ht).trans (mul_le_mul_of_nonneg_left (hE_le t ht) (by norm_num))
    have hrate : ∃ C : ℝ, ∀ᶠ t in Filter.atTop,
        |Φ (x t) - m| ≤ C / (β t * Gamma t0 γ t ^ 2) := by
      refine ⟨M2, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop t0] with t ht
      rw [abs_of_nonneg (hgap t)]
      apply (le_div_iff₀ (mul_pos (hβ t ht)
        (sq_pos_of_pos (gamma_pos_perturbed t0 γ hH0 ht)))).2
      convert hpot_le t ht using 1
      all_goals ring
    let c : ℝ := t0 + 1
    have hc : t0 < c := by dsimp [c]; linarith
    let q : ℝ → ℝ := fun t => ∫ s in Set.Ici t, (p t0 γ s)⁻¹
    have hq_pos : ∀ ⦃t : ℝ⦄, t0 ≤ t → 0 < q t := by
      intro t ht
      have hG := gamma_pos_perturbed t0 γ hH0 ht
      have hp : 0 < p t0 γ t := Real.exp_pos _
      change 0 < p t0 γ t * q t at hG
      nlinarith
    have hquot_deriv : ∀ (C : ℝ) ⦃t : ℝ⦄, t0 < t →
        HasDerivAt (fun s => (h x z s - C) / q s)
          ((q t * deriv (h x z) t - (-(p t0 γ t)⁻¹) * (h x z t - C)) / q t ^ 2) t := by
      intro C t ht
      have hh := h_hasDerivAt x v z (hxAt ht)
      have hq := tail_hasDerivAt_perturbed t0 γ hγcont hH0 ht
      have hne : q t ≠ 0 := ne_of_gt (hq_pos ht.le)
      have hhd : deriv (h x z) t = inner ℝ (v t) (x t - z) := hh.deriv
      rw [hhd]
      convert (hh.sub_const C).div hq hne using 1
      all_goals dsimp [q]
      all_goals field_simp [hne]
    have hanchor : ∀ ⦃t : ℝ⦄, c ≤ t →
        h x z t + Gamma t0 γ t * deriv (h x z) t ≤ M2 := by
      intro t ht
      have ht0 : t0 ≤ t := hc.le.trans ht
      have hh : deriv (h x z) t = inner ℝ (v t) (x t - z) :=
        (h_hasDerivAt x v z (hxAt (hc.trans_le ht))).deriv
      have hsquare := hw_bound t ht0
      rw [h, hh]
      dsimp [w] at hsquare
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm] at hsquare
      nlinarith [sq_nonneg ‖Gamma t0 γ t • v t‖]
    have hnum_nonpos : ∀ ⦃t : ℝ⦄, c < t →
        q t * deriv (h x z) t - (-(p t0 γ t)⁻¹) * (h x z t - M2) ≤ 0 := by
      intro t ht
      have hp : 0 < p t0 γ t := Real.exp_pos _
      have ha := hanchor (le_of_lt ht)
      have hrewrite : q t * deriv (h x z) t - (-(p t0 γ t)⁻¹) * (h x z t - M2) =
          (h x z t + Gamma t0 γ t * deriv (h x z) t - M2) / p t0 γ t := by
        dsimp [q]
        unfold Gamma
        field_simp [ne_of_gt hp]
        ring
      rw [hrewrite]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
    have hquot_anti : AntitoneOn (fun t => (h x z t - M2) / q t) (Set.Ici c) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici c)
      · intro t ht
        exact (hquot_deriv M2 (lt_of_lt_of_le hc (by simpa using ht))).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : c < t := by simpa only [interior_Ici] using ht
        exact (hquot_deriv M2 (lt_trans hc ht')).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : c < t := by simpa only [interior_Ici] using ht
        rw [(hquot_deriv M2 (lt_trans hc ht')).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (hnum_nonpos ht') (sq_nonneg _)
    have hq_le : ∀ ⦃t : ℝ⦄, c ≤ t → q t ≤ q c := by
      intro t ht
      dsimp [q]
      apply MeasureTheory.setIntegral_mono_set
      · exact hH0.mono_set (by intro s hs; exact hc.le.trans hs)
      · exact Filter.Eventually.of_forall fun s => (inv_pos.mpr (Real.exp_pos _)).le
      · exact Filter.Eventually.of_forall fun s hs => ht.trans hs
    let K : ℝ := max ((h x z c - M2) / q c) 0
    have hK : 0 ≤ K := le_max_right _ _
    have hh_bound : ∀ ⦃t : ℝ⦄, c ≤ t → h x z t ≤ M2 + K * q c := by
      intro t ht
      have hqt : 0 < q t := hq_pos (hc.le.trans ht)
      have hquot := hquot_anti (by simp) (by simpa using ht) ht
      have hlinear : h x z t - M2 ≤ K * q t :=
        (div_le_iff₀ hqt).mp (hquot.trans (le_max_left _ _))
      have htail : K * q t ≤ K * q c := mul_le_mul_of_nonneg_left (hq_le ht) hK
      linarith
    have hxtail : Bornology.IsBounded (x '' Set.Ici c) := by
      refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (2 * (M2 + K * q c)) + ‖z‖, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      have hh := hh_bound ht
      have hsq : ‖x t - z‖ ^ 2 ≤ 2 * (M2 + K * q c) := by
        dsimp [h] at hh
        nlinarith
      have hnorm : ‖x t - z‖ ≤ Real.sqrt (2 * (M2 + K * q c)) := Real.le_sqrt_of_sq_le hsq
      calc
        ‖x t‖ = ‖(x t - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖x t - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hnorm le_rfl
    have hxinit : Bornology.IsBounded (x '' Set.Icc t0 c) :=
      (isCompact_Icc.image_of_continuousOn (by
        intro s hs
        exact (hxdiff s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)).isBounded
    have hxbounded : Bornology.IsBounded (x '' Set.Ici t0) := by
      apply (hxinit.union hxtail).subset
      rintro y ⟨t, ht, rfl⟩
      rcases le_total t c with htc | hct
      · exact Set.mem_union_left _ ⟨t, ⟨ht, htc⟩, rfl⟩
      · exact Set.mem_union_right _ ⟨t, hct, rfl⟩
    have hGbounded : Bornology.IsBounded ((fun t => Gamma t0 γ t • v t) '' Set.Ici t0) := by
      rcases isBounded_iff_forall_norm_le.mp hxbounded with ⟨Bx, hBx⟩
      refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (2 * M2) + (Bx + ‖z‖), ?_⟩
      rintro y ⟨t, ht, rfl⟩
      have hwsq := hw_bound t ht
      have hw_norm : ‖w t‖ ≤ Real.sqrt (2 * M2) := Real.le_sqrt_of_sq_le hwsq
      have hxz : ‖x t - z‖ ≤ Bx + ‖z‖ := by
        calc
          ‖x t - z‖ ≤ ‖x t‖ + ‖z‖ := norm_sub_le _ _
          _ ≤ Bx + ‖z‖ := add_le_add (hBx (x t) ⟨t, ht, rfl⟩) le_rfl
      calc
        ‖Gamma t0 γ t • v t‖ = ‖w t - (x t - z)‖ := by simp [w]
        _ ≤ ‖w t‖ + ‖x t - z‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add hw_norm hxz
    exact ⟨hxbounded, hGbounded, hrate⟩
  · intro hplus
    rcases hplus with ⟨t1, ht1, ρ, hρ, hρineq⟩
    let T : ℝ := max (t0 + 1) (t1 + 1)
    have ht0T : t0 < T := by
      dsimp [T]
      linarith [le_max_left (t0 + 1) (t1 + 1)]
    have ht1T : t1 < T := by
      dsimp [T]
      linarith [le_max_right (t0 + 1) (t1 + 1)]
    have hβAt {t : ℝ} (ht : T ≤ t) : HasDerivAt β (deriv β t) t := by
      obtain ⟨dβ, hdβ, _⟩ := hρineq t (ht1T.le.trans ht)
      have hd := hdβ.hasDerivAt (Ici_mem_nhds (ht0T.trans_le ht))
      rwa [hd.deriv]
    have hcoef_strict : ∀ ⦃t : ℝ⦄, T ≤ t →
        deriv (fun s => β s * Gamma t0 γ s ^ 2) t - β t * Gamma t0 γ t ≤
          -ρ * (β t * Gamma t0 γ t) := by
      intro t ht
      have ht0 : t0 < t := lt_of_lt_of_le ht0T ht
      have hderiv : deriv (fun s => β s * Gamma t0 γ s ^ 2) t =
          deriv β t * Gamma t0 γ t ^ 2 + β t *
            (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1)) := by
        exact (hBD ht0 (hβAt ht)).deriv
      rw [hderiv]
      have hG : 0 ≤ Gamma t0 γ t :=
        (gamma_pos_perturbed t0 γ hH0 ht0.le).le
      obtain ⟨dβ, hdβ, hstrict⟩ := hρineq t (le_trans ht1T.le ht)
      rw [← (hdβ.hasDerivAt (Ici_mem_nhds ht0)).deriv] at hstrict
      have hmul := mul_le_mul_of_nonneg_left hstrict hG
      nlinarith
    have hEAC_tail (b : ℝ) (hb : T ≤ b) : AbsolutelyContinuousOnInterval E T b := by
      apply hEAC T b ht0T.le hb
      · intro s hs
        exact (hBD (ht0T.trans hs.1) (hβAt hs.1.le)).differentiableAt
      · intro s hs
        have hstrict := hcoef_strict hs.1.le
        have hprod : 0 ≤ ρ * (β s * Gamma t0 γ s) :=
          mul_nonneg hρ.le (mul_nonneg (hβ s (ht0T.le.trans hs.1.le)).le
            (gamma_pos_perturbed t0 γ hH0 (ht0T.le.trans hs.1.le)).le)
        dsimp [B]
        linarith
    have hE_dissipative : ∀ ⦃t : ℝ⦄, T ≤ t →
        HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
        deriv E t + ρ * (β t * Gamma t0 γ t * (Φ (x t) - m)) ≤
          Gamma t0 γ t * ‖g t‖ * ‖w t‖ := by
      intro t ht hv
      have hmain := hEineq (lt_of_lt_of_le ht0T ht) (hβAt ht) hv
      have hcoef := hcoef_strict ht
      have hgapterm :
          (deriv (fun s => β s * Gamma t0 γ s ^ 2) t - β t * Gamma t0 γ t) *
              (Φ (x t) - m) ≤
            (-ρ * (β t * Gamma t0 γ t)) * (Φ (x t) - m) :=
        mul_le_mul_of_nonneg_right hcoef (hgap t)
      nlinarith
    have hE_nonneg : ∀ t, T ≤ t → 0 ≤ E t := by
      intro t ht
      dsimp [E]
      exact add_nonneg
        (mul_nonneg (mul_nonneg (hβ t (ht0T.le.trans ht)).le (sq_nonneg _)) (hgap t))
        (mul_nonneg (by norm_num) (sq_nonneg _))
    have hw_sq_le : ∀ t, T ≤ t → ‖w t‖ ^ 2 ≤ 2 * E t := by
      intro t ht
      have hpot : 0 ≤ β t * Gamma t0 γ t ^ 2 * (Φ (x t) - m) :=
        mul_nonneg (mul_nonneg (hβ t (ht0T.le.trans ht)).le (sq_nonneg _)) (hgap t)
      dsimp [E]
      nlinarith
    let r : ℝ → ℝ := fun t => Gamma t0 γ t * ‖g t‖
    have hr_nonneg : ∀ t, T ≤ t → 0 ≤ r t := by
      intro t ht
      exact mul_nonneg (gamma_pos_perturbed t0 γ hH0 (ht0T.le.trans ht)).le (norm_nonneg _)
    have hr_int : MeasureTheory.IntegrableOn r (Set.Ici T) := by
      have := (show MeasureTheory.IntegrableOn (fun t => Gamma t0 γ t * ‖g t‖) (Set.Ici t0) by
        exact hg.2)
      simpa [r] using this.mono_set (Set.Ici_subset_Ici.mpr ht0T.le)
    have hE_sqrt : ∀ ⦃t : ℝ⦄, T < t →
        HasDerivAt v (g t - γ t • v t - β t • gradΦ (x t)) t →
        deriv E t ≤ Real.sqrt 2 * r t * Real.sqrt (E t) := by
      intro t ht hv
      have hmain := hE_dissipative ht.le hv
      have hPnonneg : 0 ≤ β t * Gamma t0 γ t * (Φ (x t) - m) :=
        mul_nonneg (mul_nonneg (hβ t (ht0T.le.trans ht.le)).le
          (gamma_pos_perturbed t0 γ hH0 (ht0T.le.trans ht.le)).le) (hgap t)
      have hwsq := hw_sq_le t ht.le
      have hwle : ‖w t‖ ≤ Real.sqrt 2 * Real.sqrt (E t) := by
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
        calc
          ‖w t‖ ^ 2 ≤ 2 * E t := hwsq
          _ = (Real.sqrt 2 * Real.sqrt (E t)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (hE_nonneg t ht.le)]
      have hmul := mul_le_mul_of_nonneg_left hwle (hr_nonneg t ht.le)
      dsimp [r] at hmul ⊢
      nlinarith
    have hE_tail : ∃ MT : ℝ, 0 ≤ MT ∧ ∀ t, T ≤ t → E t ≤ MT := by
      let I : ℝ := ∫ s in Set.Ici T, ‖r s‖
      let MT : ℝ := (E T + 1) * Real.exp (Real.sqrt 2 * I)
      have hI : 0 ≤ I := MeasureTheory.integral_nonneg_of_ae
        (Filter.Eventually.of_forall fun s => norm_nonneg _)
      have hMT : 0 ≤ MT := by
        dsimp [MT]
        exact mul_nonneg (by linarith [hE_nonneg T le_rfl]) (Real.exp_nonneg _)
      refine ⟨MT, hMT, ?_⟩
      intro t ht
      have hrt : MeasureTheory.IntegrableOn r (Set.Icc T t) :=
        hr_int.mono_set Set.Icc_subset_Ici_self
      have hδ : MeasureTheory.IntegrableOn (fun s => Real.sqrt 2 * r s) (Set.Icc T t) := hrt.const_mul _
      have hF_ac : AbsolutelyContinuousOnInterval (fun s => E s + 1) T t :=
        (hEAC_tail t ht).add (by
          unfold AbsolutelyContinuousOnInterval
          simpa using (tendsto_const_nhds : Filter.Tendsto
            (fun _ : ℕ × (ℕ → ℝ × ℝ) => (0 : ℝ)) _ (nhds 0)))
      have hF_nonneg : ∀ s ∈ Set.Icc T t, 0 ≤ E s + 1 := by
        intro s hs
        linarith [hE_nonneg s hs.1]
      have hF_deriv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc T t),
          deriv (fun u => E u + 1) s ≤ (Real.sqrt 2 * r s) * (E s + 1) := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have hne : ∀ᵐ s : ℝ, s ≠ T := MeasureTheory.Measure.ae_ne _ T
        filter_upwards [hne, hvdiff] with s hne hv hs
        rw [deriv_add_const]
        have hsT : T < s := lt_of_le_of_ne hs.1 (Ne.symm hne)
        have hsq : Real.sqrt (E s) ≤ E s + 1 := by
          have hEs := hE_nonneg s hs.1
          nlinarith [Real.sq_sqrt hEs, Real.sqrt_nonneg (E s)]
        have hmain := hE_sqrt hsT (hv (ht0T.trans hsT))
        have hmul := mul_le_mul_of_nonneg_left hsq
          (mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) (hr_nonneg s hs.1))
        dsimp [r] at hmul hmain ⊢
        nlinarith
      have hG := ext_thm_2 T t (fun s => E s + 1) (fun s => Real.sqrt 2 * r s)
        ht hF_ac hδ hF_nonneg hF_deriv t ⟨ht, le_rfl⟩
      have hI_le : ∫ s in T..t, r s ≤ I := by
        calc
          ∫ s in T..t, r s ≤ ‖∫ s in T..t, r s‖ := le_abs_self _
          _ ≤ ∫ s in T..t, ‖r s‖ := intervalIntegral.norm_integral_le_integral_norm ht
          _ = ∫ s in Set.Ioc T t, ‖r s‖ := intervalIntegral.integral_of_le ht
          _ ≤ ∫ s in Set.Ici T, ‖r s‖ := by
            apply MeasureTheory.setIntegral_mono_set
            · exact hr_int.norm
            · exact Filter.Eventually.of_forall fun s => norm_nonneg _
            · exact Filter.Eventually.of_forall fun s hs => hs.1.le
          _ = I := rfl
      have hexp : Real.exp (∫ s in T..t, Real.sqrt 2 * r s) ≤ Real.exp (Real.sqrt 2 * I) := by
        rw [intervalIntegral.integral_const_mul]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hI_le (Real.sqrt_nonneg _))
      dsimp [MT]
      have hbase : 0 ≤ E T + 1 := by linarith [hE_nonneg T le_rfl]
      have := hG.trans (mul_le_mul_of_nonneg_left hexp hbase)
      linarith
    rcases hE_tail with ⟨MT, hMT, hE_le⟩
    let P : ℝ → ℝ := fun t => β t * Gamma t0 γ t * (Φ (x t) - m)
    have hP_nonneg : ∀ t, t0 ≤ t → 0 ≤ P t := by
      intro t ht
      exact mul_nonneg (mul_nonneg (hβ t ht).le
        (gamma_pos_perturbed t0 γ hH0 ht).le) (hgap t)
    have hw_norm : ∀ t, T ≤ t → ‖w t‖ ≤ Real.sqrt (2 * MT) := by
      intro t ht
      exact Real.le_sqrt_of_sq_le ((hw_sq_le t ht).trans
        (mul_le_mul_of_nonneg_left (hE_le t ht) (by norm_num)))
    have hP_cont : ContinuousOn P (Set.Ici T) := by
      intro s hs
      change ContinuousWithinAt (fun u => β u * Gamma t0 γ u * (Φ (x u) - m)) (Set.Ici T) s
      have hs0 : t0 < s := lt_of_lt_of_le ht0T hs
      have hPhi : ContinuousAt (fun u : ℝ => Φ (x u)) s :=
        ((hgrad (x s)).hasFDerivAt.comp_hasDerivAt s
          (hxAt hs0)).continuousAt
      have hβcont := (hβAt hs).continuousAt
      have hΓcont := (gamma_hasDerivAt_perturbed t0 γ hγcont hH0 hs0).continuousAt
      have hgapcont := hPhi.sub (continuousAt_const : ContinuousAt (fun _ : ℝ => m) s)
      exact ((hβcont.mul hΓcont).mul hgapcont).continuousWithinAt
    have hP_int : ∀ R, T ≤ R → IntervalIntegrable P MeasureTheory.volume T R := by
      intro R hR
      exact (hP_cont.mono (by
        intro s hs
        have hsIcc : s ∈ Set.Icc T R := by simpa [Set.uIcc_of_le hR] using hs
        exact hsIcc.1)).intervalIntegrable
    have hP_bound : ∀ R, T ≤ R →
        (∫ s in T..R, P s) ≤ (E T + Real.sqrt (2 * MT) *
          (∫ s in Set.Ici T, ‖r s‖)) / ρ := by
      intro R hR
      let I : ℝ := ∫ s in Set.Ici T, ‖r s‖
      have hrIcc : MeasureTheory.IntegrableOn r (Set.uIcc T R) := by
        rw [Set.uIcc_of_le hR]
        exact hr_int.mono_set Set.Icc_subset_Ici_self
      have hrII : IntervalIntegrable r MeasureTheory.volume T R := hrIcc.intervalIntegrable
      have hRHS_int : IntervalIntegrable (fun s => Real.sqrt (2 * MT) * r s)
          MeasureTheory.volume T R := hrII.const_mul _
      have hLHS_int : IntervalIntegrable (fun s => deriv E s + ρ * P s)
          MeasureTheory.volume T R :=
        (hEAC_tail R hR).intervalIntegrable_deriv.add ((hP_int R hR).const_mul ρ)
      have hpoint : ∀ᵐ s : ℝ, s ∈ Set.Icc T R →
          deriv E s + ρ * P s ≤ Real.sqrt (2 * MT) * r s := by
        filter_upwards [hvdiff] with s hv hs
        have hd := hE_dissipative hs.1 (hv (ht0T.trans_le hs.1))
        have hmul := mul_le_mul_of_nonneg_left (hw_norm s hs.1) (hr_nonneg s hs.1)
        dsimp [P, r] at hd hmul ⊢
        nlinarith
      have hIntegral := intervalIntegral.integral_mono_ae_restrict hR hLHS_int hRHS_int (by
        exact (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr hpoint)
      rw [intervalIntegral.integral_add (hEAC_tail R hR).intervalIntegrable_deriv
        ((hP_int R hR).const_mul ρ), (hEAC_tail R hR).integral_deriv_eq_sub,
        intervalIntegral.integral_const_mul] at hIntegral
      have hER := hE_nonneg R hR
      have hI : ∫ s in T..R, r s ≤ I := by
        calc
          ∫ s in T..R, r s ≤ ‖∫ s in T..R, r s‖ := le_abs_self _
          _ ≤ ∫ s in T..R, ‖r s‖ := intervalIntegral.norm_integral_le_integral_norm hR
          _ = ∫ s in Set.Ioc T R, ‖r s‖ := intervalIntegral.integral_of_le hR
          _ ≤ ∫ s in Set.Ici T, ‖r s‖ := by
            apply MeasureTheory.setIntegral_mono_set
            · exact hr_int.norm
            · exact Filter.Eventually.of_forall fun s => norm_nonneg _
            · exact Filter.Eventually.of_forall fun s hs => hs.1.le
          _ = I := rfl
      have hmain : ρ * (∫ s in T..R, P s) ≤
          E T + Real.sqrt (2 * MT) * (∫ s in T..R, r s) := by
        rw [intervalIntegral.integral_const_mul] at hIntegral
        linarith [hIntegral, hER]
      have hscale : Real.sqrt (2 * MT) * (∫ s in T..R, r s) ≤
          Real.sqrt (2 * MT) * I := by
        exact mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg _)
      have hsum : E T + Real.sqrt (2 * MT) * (∫ s in T..R, r s) ≤
          E T + Real.sqrt (2 * MT) * I := by
        simpa [add_comm] using add_le_add_left hscale (E T)
      apply (le_div_iff₀ hρ).2
      simpa [mul_comm, I] using hmain.trans hsum
    have hP_tail : MeasureTheory.IntegrableOn P (Set.Ici T) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (b := fun R : ℝ => R) (l := Filter.atTop)
        ((E T + Real.sqrt (2 * MT) * (∫ s in Set.Ici T, ‖r s‖)) / ρ) T ?_
        Filter.tendsto_id ?_
      · intro R
        by_cases hR : T ≤ R
        · exact ((hP_cont.mono (by intro s hs; exact hs.1)).integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hR))]
          exact MeasureTheory.integrableOn_empty
      · filter_upwards [Filter.eventually_ge_atTop T] with R hR
        have hnorm : (∫ s in T..R, ‖P s‖) = ∫ s in T..R, P s := by
          apply intervalIntegral.integral_congr
          intro s hs
          change ‖P s‖ = P s
          have hsIcc : s ∈ Set.Icc T R := by simpa [Set.uIcc_of_le hR] using hs
          exact Real.norm_of_nonneg (hP_nonneg s (ht0T.le.trans hsIcc.1))
        rw [hnorm]
        exact hP_bound R hR
    have hP_prefix : MeasureTheory.IntegrableOn P (Set.Icc t0 T) := by
      have hcont : ContinuousOn P (Set.Icc t0 T) := by
        intro s hs
        change ContinuousWithinAt (fun u => β u * Gamma t0 γ u * (Φ (x u) - m)) (Set.Icc t0 T) s
        have hPhi : ContinuousWithinAt (fun u : ℝ => Φ (x u)) (Set.Icc t0 T) s :=
          ((hgrad (x s)).hasFDerivAt.continuousAt.comp_continuousWithinAt
            ((hxdiff s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self))
        have hβcont : ContinuousWithinAt β (Set.Icc t0 T) s :=
          (_hβcont s hs.1).mono Set.Icc_subset_Ici_self
        have hΓcont : ContinuousWithinAt (Gamma t0 γ) (Set.Icc t0 T) s :=
          ((gamma_hasDerivWithinAt_perturbed t0 γ hγcont hH0 hs.1).continuousWithinAt).mono
            Set.Icc_subset_Ici_self
        have hconst : ContinuousWithinAt (fun _ : ℝ => m) (Set.Icc t0 T) s :=
          continuousWithinAt_const
        have hgapcont : ContinuousWithinAt (fun u : ℝ => Φ (x u) - m) (Set.Icc t0 T) s :=
          hPhi.sub hconst
        exact (hβcont.mul hΓcont).mul hgapcont
      exact hcont.integrableOn_Icc
    have hcover : Set.Ici t0 = Set.Icc t0 T ∪ Set.Ici T := by
      ext s
      constructor
      · intro hs
        rcases le_total s T with hsT | hTs
        · exact Or.inl ⟨hs, hsT⟩
        · exact Or.inr hTs
      · rintro (hs | hs)
        · exact hs.1
        · exact ht0T.le.trans hs
    rw [show (fun t => β t * Gamma t0 γ t * (Φ (x t) - m)) = P by rfl, hcover]
    exact hP_prefix.union hP_tail

end AttouchChbaniRiahi2019
