import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.cor_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.lem_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

/-- An integrable velocity on the forward ray gives a norm limit. -/
theorem thm_4_tendsto_of_integrable_velocity {H : Type*} [NormedAddCommGroup H]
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

private theorem thm_4_gradient_support {H : Type*} [NormedAddCommGroup H]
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

private theorem thm_4_integrable_of_bounded_nonneg_partials {f : ℝ → ℝ} {a C : ℝ}
    (hfcont : ContinuousOn f (Set.Ici a)) (hf_nonneg : ∀ t ≥ a, 0 ≤ f t)
    (hpartial : ∀ T ≥ a, (∫ t in a..T, f t) ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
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
        exact Real.norm_of_nonneg (hf_nonneg t hta)
      _ ≤ C := hpartial T hT
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi

private theorem thm_4_primitive {a t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (ht : a ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Set.Ici a) t := by
  have hi : IntervalIntegrable f MeasureTheory.volume a t :=
    (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | hlt
  · apply intervalIntegral.integral_hasDerivWithinAt_right hi (s := Set.Ici a) (t := Set.Ioi a)
    · exact ⟨Set.Ioi a, self_mem_nhdsWithin,
        (hf.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    · exact (hf.continuousWithinAt Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  · exact (intervalIntegral.integral_hasDerivAt_right hi
      ⟨Set.Ici a, Ici_mem_nhds hlt, hf.aestronglyMeasurable measurableSet_Ici⟩
      (hf.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

private theorem thm_4_kernel_derivative (a : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici a))
    (hp : ∀ t ≥ a, p t = Real.exp (∫ s in a..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici a))
    (hΓ : ∀ t ≥ a, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ a, HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici a) t := by
  have hp_ne (t : ℝ) (ht : a ≤ t) : p t ≠ 0 := hp t ht ▸ Real.exp_ne_zero _
  have hpD (t : ℝ) (ht : a ≤ t) :
      HasDerivWithinAt p (γ t * p t) (Set.Ici a) t := by
    have h := (thm_4_primitive hγ ht).exp
    rw [← hp t ht, mul_comm] at h
    exact h.congr (fun u hu => hp u hu) (hp t ht)
  let f := fun s => (p s)⁻¹
  let P := fun u => ∫ s in a..u, f s
  let T := fun u => ∫ s in Set.Ioi u, f s
  have hf : ContinuousOn f (Set.Ici a) := by
    intro u hu
    exact (hpD u hu).continuousWithinAt.inv₀ (hp_ne u hu)
  have htail (u : ℝ) (hu : a ≤ u) : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
    h₀.mono_set (fun _ hx => hu.trans hx.le)
  have hsplit (u : ℝ) (hu : a ≤ u) : T u = T a - P u := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi (htail a le_rfl) hu
    change T a - T u = P u at h
    linarith
  have hformula (u : ℝ) (hu : a ≤ u) : Γ u = p u * T u := by
    rw [hΓ u hu]
    change p u * (∫ s, if u ≤ s then f s else 0) = p u * (∫ s in Set.Ioi u, f s)
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      ext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  intro t ht
  have hTD : HasDerivWithinAt T (-f t) (Set.Ici a) t :=
    ((thm_4_primitive hf ht).const_sub (T a)).congr (fun u hu => hsplit u hu) (hsplit t ht)
  have hprod := ((hpD t ht).mul hTD).congr (fun u hu => hformula u hu) (hformula t ht)
  convert hprod using 1
  rw [hformula t ht]
  dsimp [f]
  field_simp [hp_ne t ht]
  ring

private theorem thm_4_integrable_from_tail {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Ici a)) (h : MeasureTheory.IntegrableOn f (Set.Ici b)) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  rw [← Set.Icc_union_Ioi_eq_Ici hab]
  exact (hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc.union
    (h.mono_set Set.Ioi_subset_Ici_self)

private theorem thm_4_integrable_from_deriv {a : ℝ} {f g E : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hf₀ : ∀ t ≥ a, 0 ≤ f t)
    (hg : ContinuousOn g (Set.Ici a)) (hg₀ : ∀ t ≥ a, 0 ≤ g t)
    (hgint : MeasureTheory.IntegrableOn g (Set.Ici a))
    (hE₀ : ∀ t ≥ a, 0 ≤ E t)
    (hE : ∀ t ≥ a, ∃ d ≤ g t - f t, HasDerivWithinAt E d (Set.Ici a) t) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  let J := fun t => E t + (∫ s in a..t, f s) - ∫ s in a..t, g s
  have hJ (t : ℝ) (ht : a ≤ t) :
      ∃ d ≤ 0, HasDerivWithinAt J d (Set.Ici a) t := by
    obtain ⟨d, hd, hderiv⟩ := hE t ht
    exact ⟨d + f t - g t, by linarith,
      (hderiv.add (thm_4_primitive hf ht)).sub (thm_4_primitive hg ht)⟩
  have hanti : AntitoneOn J (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun t ht => (hJ t ht).choose_spec.2.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hJ t ht.le).choose_spec.2.hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨d, hd, h⟩ := hJ t ht.le
      rwa [(h.hasDerivAt (Ici_mem_nhds ht)).deriv]
  apply thm_4_integrable_of_bounded_nonneg_partials (C := E a + ∫ s in Set.Ici a, g s) hf hf₀
  intro T hT
  have hm := hanti (Set.self_mem_Ici : a ∈ Set.Ici a) (Set.mem_Ici.mpr hT) hT
  have hbound : (∫ s in a..T, g s) ≤ ∫ s in Set.Ici a, g s := by
    rw [intervalIntegral.integral_of_le hT]
    apply MeasureTheory.setIntegral_mono_set hgint
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact hg₀ s hs
    · exact MeasureTheory.ae_of_all _ (fun _ hs => hs.1.le)
  dsimp [J] at hm
  simp only [intervalIntegral.integral_same, add_zero, sub_zero] at hm
  linarith [hE₀ T hT]

open Filter Set MeasureTheory

private theorem thm_4_interior_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → ℝ}
    (hconvex : ConvexOn ℝ univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    {z : H} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball z r ⊆ Optimization.argminSet Φ) (y : H) :
    (r / 2) * ‖gradient Φ y‖ ≤ inner ℝ (gradient Φ y) (y - z) := by
  let g := gradient Φ y
  change (r / 2) * ‖g‖ ≤ inner ℝ g (y - z)
  by_cases hg : g = 0
  · simp [hg]
  have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let c := r / 2 / ‖g‖
  have hc : 0 < c := by dsimp [c]; positivity
  have hcn : c * ‖g‖ = r / 2 := by dsimp [c]; field_simp
  let w := z + c • g
  have hw : w ∈ Optimization.argminSet Φ := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show w - z = c • g by dsimp [w]; abel,
      norm_smul, Real.norm_of_nonneg hc.le, hcn]
    linarith
  have hs := thm_4_gradient_support hconvex (hΦ.differentiable (by norm_num) y) w
  change inner ℝ g (w - y) ≤ Φ w - Φ y at hs
  rw [show w - y = c • g - (y - z) by dsimp [w]; abel,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hs
  have he : c * ‖g‖ ^ 2 = (r / 2) * ‖g‖ := by
    rw [← hcn, pow_two]
    ring
  linarith [show Φ w ≤ Φ y from hw y]

/-- Theorem 3.9: interior minimizers imply integrable speed and strong
convergence. The third damping hypothesis identifies the same limit. -/
theorem thm_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Φ : H → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hconvex : ConvexOn ℝ univ Φ)
    (hInterior : (interior (Optimization.argminSet Φ)).Nonempty)
    (hx : IsInertialGradientTrajectory t₀ γ Φ x)
    (hγcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m) :
    IntegrableOn (fun t => ‖derivWithin x (Ici t₀) t‖) (Ici t₀) ∧
    ∃ xstar, Tendsto x atTop (nhds xstar) ∧
      (Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop atTop →
        xstar ∈ Optimization.argminSet Φ) := by
  obtain ⟨z, hz⟩ := hInterior
  have hzmin := interior_subset hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨a, ha, m, hm, hsmall⟩ := hstrict
  let I := Ici t₀
  let v := derivWithin x I
  let gap := fun t => Φ (x t) - Φ z
  let g := fun t => gradient Φ (x t)
  let E := fun t => Γ t ^ 2 * gap t + (1 / 2 : ℝ) * ‖x t - z + Γ t • v t‖ ^ 2
  have hΓD := thm_4_kernel_derivative t₀ γ p Γ hγcont hp hH0 hΓ
  have hΓcont : ContinuousOn Γ I := fun t ht => (hΓD t ht).continuousWithinAt
  have hΓ₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ Γ t :=
    (hΓ t ht).symm ▸ integratingFactorGamma_nonneg t₀ γ hγcont hγ p
      (fun u => hp u u.property) hH0 ⟨t, ht⟩
  have hgap₀ (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hzmin (x t))
  have hgapcont : ContinuousOn gap I :=
    (hΦ.continuous.comp_continuousOn hx.1.continuousOn).sub continuousOn_const
  have hgrad : Continuous (gradient Φ) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hΦ.continuous_fderiv (by norm_num))
  have hgcont : ContinuousOn g I := hgrad.comp_continuousOn hx.1.continuousOn
  have hv : ContDiffOn ℝ 1 v I :=
    hx.1.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hEd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt E
      (2 * Γ t * (γ t * Γ t - 1) * gap t -
        Γ t * inner ℝ (g t) (x t - z)) I t := by
    have hxD : HasDerivWithinAt x (v t) I t :=
      (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD : HasDerivWithinAt v (derivWithin v I t) I t :=
      (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    obtain ⟨hdiff, hODE⟩ := hx.2 t ht
    have hgap := (hdiff.hasFDerivAt.comp_hasDerivWithinAt t hxD).sub_const (Φ z)
    have hY := (hxD.sub_const z).add ((hΓD t ht).smul hvD)
    have hY' : HasDerivWithinAt (fun s => x s - z + Γ s • v s)
        ((-Γ t) • g t) I t := by
      convert hY using 1
      have he : derivWithin v I t + γ t • v t + g t = 0 := hODE
      have ha' := eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using he)
      rw [ha']
      module
    have hd := (((hΓD t ht).pow 2).mul hgap).add (hY'.norm_sq.const_mul (1 / 2 : ℝ))
    convert hd using 1
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
      ← inner_gradient_left hdiff, pow_one, Nat.cast_ofNat, Pi.pow_apply, Function.comp_apply, gap, g]
    rw [real_inner_comm (x t - z) (gradient Φ (x t)),
      real_inner_comm (v t) (gradient Φ (x t))]
    ring
  have hsubset : Ici a ⊆ I := Ici_subset_Ici.mpr ha
  have hwgap := (cor_3 t₀ γ p Γ x z Φ hconvex hzmin hΦ hx hp hγcont hγ hH0 hΓ).2
    a ha m hm hsmall |>.2
  have hwgrad : IntegrableOn (fun t => Γ t * ‖g t‖) I := by
    apply thm_4_integrable_from_tail ha (hΓcont.mul hgcont.norm)
    have hi : IntegrableOn (fun t => (r / 2) * (Γ t * ‖g t‖)) (Ici a) := by
      apply thm_4_integrable_from_deriv (E := E)
        ((hΓcont.mul hgcont.norm).const_mul (r / 2) |>.mono hsubset)
        (fun t ht => mul_nonneg (by linarith : 0 ≤ r / 2)
          (mul_nonneg (hΓ₀ t (ha.trans ht)) (norm_nonneg _)))
        ((hΓcont.mul hgapcont).mono hsubset)
        (fun t ht => mul_nonneg (hΓ₀ t (ha.trans ht)) (hgap₀ t)) hwgap
        (fun t _ => by dsimp [E]; have := hgap₀ t; positivity)
      intro t ht
      have ht₀ := ha.trans ht
      refine ⟨_, ?_, (hEd t ht₀).mono hsubset⟩
      have hs := mul_le_mul_of_nonneg_left (thm_4_interior_support hconvex hΦ hr hball (x t))
        (hΓ₀ t ht₀)
      have hc : 2 * (γ t * Γ t - 1) ≤ 1 := by linarith [hsmall t ht]
      have hgapmul := mul_le_mul_of_nonneg_right hc (mul_nonneg (hΓ₀ t ht₀) (hgap₀ t))
      change Γ t * ((r / 2) * ‖g t‖) ≤ Γ t * inner ℝ (g t) (x t - z) at hs
      change 2 * Γ t * (γ t * Γ t - 1) * gap t - Γ t * inner ℝ (g t) (x t - z) ≤
        Γ t * gap t - (r / 2) * (Γ t * ‖g t‖)
      linarith only [hs, hgapmul]
    have hiscaled : IntegrableOn (fun t => (r / 2)⁻¹ * ((r / 2) * (Γ t * ‖g t‖))) (Ici a) :=
      hi.const_mul (r / 2)⁻¹
    refine hiscaled.congr_fun (fun t _ => ?_) measurableSet_Ici
    change (r / 2)⁻¹ * (r / 2 * (Γ t * ‖g t‖)) = Γ t * ‖g t‖
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : r / 2 ≠ 0), one_mul]
  let P := fun t => Real.exp (∫ s in t₀..t, γ s)
  have hP0 : IntegrableOn (fun t => (P t)⁻¹) I :=
    hH0.congr_fun (fun t ht => congrArg Inv.inv (hp t ht)) measurableSet_Ici
  have hPΓ (t : ℝ) (ht : t₀ ≤ t) : Γ t = P t * ∫ s, if t ≤ s then (P s)⁻¹ else 0 := by
    rw [hΓ t ht, hp t ht]
    congr 1
    apply congrArg (MeasureTheory.integral volume)
    funext s
    split_ifs with hs
    · rw [hp s (ht.trans hs)]
    · rfl
  obtain ⟨hvel, xstar, hlim⟩ := lem_2 t₀ x γ P Γ (fun t => -g t) hx.1 hγcont hγ
    (fun _ => rfl) hP0 hPΓ (by simpa only [norm_neg] using hwgrad) (fun t ht =>
      eq_neg_of_add_eq_zero_left (hx.2 t ht).2)
  refine ⟨hvel, xstar, hlim, fun hdiv y => ?_⟩
  have hval := (thm_2 t₀ γ p Γ x Φ z hΦ hconvex hzmin hx hγcont hγ hp hH0 hΓ
    ⟨a, ha, m, hm, hsmall⟩ hdiv).2.2.1
  have heq := tendsto_nhds_unique (hΦ.continuous.continuousAt.tendsto.comp hlim) hval
  exact heq.trans_le (hzmin y)
