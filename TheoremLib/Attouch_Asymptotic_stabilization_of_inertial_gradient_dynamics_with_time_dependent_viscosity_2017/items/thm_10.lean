import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_lem_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_lem_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_9
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.lem_1

set_option maxHeartbeats 600000

open Filter

/-- A minimizer gives the nonnegative potential gap used in Theorem 6.3. -/
theorem thm_10_gap_nonneg {H : Type*} [NormedAddCommGroup H]
    (Phi : H → ℝ) (minimum : ℝ) {xbar y : H}
    (hxbar : xbar ∈ Optimization.argminSet Phi) (hminimum : Phi xbar = minimum) :
    0 ≤ Phi y - minimum := by
  rw [← hminimum]
  exact sub_nonneg.mpr (hxbar y)

/-- A nonnegative continuous tail with uniformly bounded partial integrals is
integrable.  This is the improper-integral passage needed after the weighted
energy estimate. -/
private theorem thm_10_integrable_of_bounded_nonneg_partials {f : ℝ → ℝ} {a C : ℝ}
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

private theorem thm_10_primitive {a t : ℝ} {f : ℝ → ℝ}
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

private theorem thm_10_kernel_derivative (a : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici a))
    (hp : ∀ t ≥ a, p t = Real.exp (∫ s in a..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici a))
    (hΓ : ∀ t ≥ a, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ a, HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici a) t := by
  have hp_ne (t : ℝ) (ht : a ≤ t) : p t ≠ 0 := hp t ht ▸ Real.exp_ne_zero _
  have hpD (t : ℝ) (ht : a ≤ t) :
      HasDerivWithinAt p (γ t * p t) (Set.Ici a) t := by
    have h := (thm_10_primitive hγ ht).exp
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
    ((thm_10_primitive hf ht).const_sub (T a)).congr (fun u hu => hsplit u hu) (hsplit t ht)
  have hprod := ((hpD t ht).mul hTD).congr (fun u hu => hformula u hu) (hformula t ht)
  convert hprod using 1
  rw [hformula t ht]
  dsimp [f]
  field_simp [hp_ne t ht]
  ring

private theorem thm_10_energy_tendsto_zero {a : ℝ} {Γ W W' forceNorm : ℝ → ℝ}
    (hΓcont : ContinuousOn Γ (Set.Ici a)) (hΓnonneg : ∀ t ≥ a, 0 ≤ Γ t)
    (hΓ_tail_not_integrable : ¬ MeasureTheory.IntegrableOn Γ (Set.Ici a))
    (hW_cont : ContinuousOn W (Set.Ici a)) (hW_nonneg : ∀ t ≥ a, 0 ≤ W t)
    (hweightedW : MeasureTheory.IntegrableOn (fun t => Γ t * W t) (Set.Ici a))
    (hforceCont : ContinuousOn forceNorm (Set.Ici a))
    (hforceTail : MeasureTheory.IntegrableOn forceNorm (Set.Ici a))
    (hW_deriv : ∀ t > a, HasDerivAt W (W' t) t)
    (hW'_bound : ∀ t > a, W' t ≤ (1 + W t) * forceNorm t) :
    Tendsto W atTop (nhds 0) := by
  let P : ℝ → ℝ := fun t => ∫ s in a..t, forceNorm s
  have hP_deriv : ∀ t > a, HasDerivAt P (forceNorm t) t := by
    intro t ht
    exact (thm_10_primitive hforceCont ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hP_cont : ContinuousOn P (Set.Ici a) := by
    intro t ht
    exact (thm_10_primitive hforceCont ht).continuousWithinAt
  let R : ℝ → ℝ := fun t => (1 + W t) * Real.exp (-P t)
  have hR_deriv : ∀ t > a, ∃ R' ≤ 0, HasDerivAt R R' t := by
    intro t ht
    have hraw := ((hW_deriv t ht).const_add 1).mul ((hP_deriv t ht).neg.exp)
    refine ⟨(W' t - (1 + W t) * forceNorm t) * Real.exp (-P t),
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hW'_bound t ht)) (Real.exp_pos _).le, ?_⟩
    convert hraw using 1
    simp only [Pi.neg_apply]
    ring
  have hR_cont : ContinuousOn R (Set.Ici a) := by
    exact (continuousOn_const.add hW_cont).mul (Real.continuous_exp.comp_continuousOn hP_cont.neg)
  have hR_anti : AntitoneOn R (Set.Ici a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) (f' := deriv R) hR_cont
    · intro t ht
      obtain ⟨r, _, hr⟩ := hR_deriv t (by simpa only [interior_Ici, Set.mem_Ioi] using ht)
      exact hr.deriv.symm ▸ hr.hasDerivWithinAt
    · intro t ht
      obtain ⟨r, hr, hD⟩ := hR_deriv t (by simpa only [interior_Ici, Set.mem_Ioi] using ht)
      exact hD.deriv.symm ▸ hr
  let Rext : ℝ → ℝ := fun t => R (max a t)
  have hRext_anti : Antitone Rext := fun t s hts =>
    hR_anti (Set.mem_Ici.mpr (le_max_left a t)) (Set.mem_Ici.mpr (le_max_left a s))
      (max_le_max le_rfl hts)
  have hRext_bdd : BddBelow (Set.range Rext) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact mul_nonneg (by linarith [hW_nonneg (max a t) (le_max_left _ _)]) (Real.exp_pos _).le
  have hR_limit : Tendsto R atTop (nhds (⨅ t, Rext t)) := by
    apply (tendsto_atTop_ciInf hRext_anti hRext_bdd).congr'
    filter_upwards [eventually_ge_atTop a] with t ht
    change R (max a t) = R t
    rw [max_eq_right ht]
  have hP_limit : Tendsto P atTop (nhds (∫ t in Set.Ioi a, forceNorm t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hforceTail) tendsto_id
  let L := (⨅ t, Rext t) * Real.exp (∫ t in Set.Ioi a, forceNorm t) - 1
  have hW_limit : Tendsto W atTop (nhds L) := by
    convert ((hR_limit.mul (Real.continuous_exp.continuousAt.tendsto.comp hP_limit)).sub_const 1) using 1
    ext t
    change W t = (1 + W t) * Real.exp (-P t) * Real.exp (P t) - 1
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    ring
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hW_limit <| by
    filter_upwards [eventually_ge_atTop a] with t ht
    exact hW_nonneg t ht
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    obtain ⟨b, hb⟩ := eventually_atTop.mp (hW_limit.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    let c := max a b
    have hc : a ≤ c := le_max_left _ _
    apply hΓ_tail_not_integrable
    rw [← Set.Icc_union_Ioi_eq_Ici hc]
    refine ((hΓcont.mono (fun t ht => ht.1)).integrableOn_Icc).union ?_
    have hw : MeasureTheory.IntegrableOn (fun t => (L / 2)⁻¹ * (Γ t * W t)) (Set.Ioi c) :=
      (hweightedW.mono_set (fun t ht => hc.trans (Set.mem_Ioi.mp ht).le)).const_mul _
    have hΓcont' : ContinuousOn Γ (Set.Ioi c) :=
      hΓcont.mono (fun t ht => hc.trans (Set.mem_Ioi.mp ht).le)
    refine hw.mono' (hΓcont'.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have hΓt := (hΓnonneg t (hc.trans (Set.mem_Ioi.mp ht).le))
    have hWt : L / 2 ≤ W t :=
      (show L / 2 < W t from hb t ((le_max_right a b).trans (Set.mem_Ioi.mp ht).le)).le
    change ‖Γ t‖ ≤ (L / 2)⁻¹ * (Γ t * W t)
    rw [Real.norm_of_nonneg hΓt, inv_mul_eq_div, le_div_iff₀ (half_pos hL_pos)]
    exact mul_le_mul_of_nonneg_left hWt hΓt
  simpa only [hL_zero] using hW_limit

/-- Theorem 6.3: convergence for integrably perturbed trajectories. -/
theorem thm_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ t₁ : ℝ) (γ p Γ : ℝ → ℝ) (x forcing : ℝ → H) (Phi : H → ℝ)
    (h₀ : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀))
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hPhiDiff : ContDiff ℝ 1 Phi)
    (hS : (Optimization.argminSet Phi).Nonempty)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (h₁plus : t₀ ≤ t₁ ∧ ∃ m < 3 / 2, ∀ t ≥ t₁, γ t * Γ t ≤ m)
    (hg : MeasureTheory.IntegrableOn (fun t => Γ t * ‖forcing t‖) (Set.Ici t₀))
    (hsource : IsPerturbedInertialGradientTrajectory t₀ γ Phi x forcing) :
    MeasureTheory.IntegrableOn (fun t => Γ t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₁) ∧
    ((∫⁻ t in Set.Ici t₀, ENNReal.ofReal (Γ t)) = ⊤ →
      MeasureTheory.IntegrableOn (fun t => ‖forcing t‖) (Set.Ici t₀) →
      ∃ xstar ∈ Optimization.argminSet Phi, ∀ f : H →L[ℝ] ℝ,
      Filter.Tendsto (fun t => f (x t)) atTop (nhds (f xstar))) := by
  obtain ⟨m, hm, hm_bound⟩ := h₁plus.2
  let S := Optimization.argminSet Phi
  obtain ⟨xbar, hxbar⟩ := hS
  have hS' : S.Nonempty := ⟨xbar, hxbar⟩
  let minimum := Phi xbar
  have hminimum (z : H) (hz : z ∈ S) : Phi z = minimum :=
    le_antisymm (hz xbar) (hxbar z)
  have hminimum' : minimum = Phi xbar := rfl
  have hregular := hsource.1
  let gradPhi := gradient Phi
  have hgrad (z v : H) : fderiv ℝ Phi z v = inner ℝ (gradPhi z) v :=
    (inner_gradient_left (hPhiDiff.differentiable (by norm_num) z)).symm
  have hgradient (u v : H) : Phi u - Phi v ≤ inner ℝ (gradPhi u) (u - v) := by
    let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u v
    have hc : ConvexOn ℝ Set.univ (Phi ∘ line) := by
      simpa using hconvex.comp_affineMap line
    have hline : HasDerivAt line (v - u) 0 := by
      change HasDerivAt (fun r : ℝ => AffineMap.lineMap u v r) (v - u) 0
      simp only [AffineMap.lineMap_apply_module']
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).add_const u)
    have hd : HasFDerivAt Phi (fderiv ℝ Phi u) (line 0) := by
      simpa [line] using (hPhiDiff.differentiable (by norm_num) u).hasFDerivAt
    have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
      (by norm_num : (0 : ℝ) < 1) (hd.comp_hasDerivAt 0 hline)
    have hsupport : inner ℝ (gradPhi u) (v - u) ≤ Phi v - Phi u := by
      simpa [line, Function.comp_def, slope_def_field, hgrad] using hs
    rw [inner_sub_right] at hsupport ⊢
    linarith
  have hvEq (t : ℝ) (ht : t₀ < t) : derivWithin x (Set.Ici t₀) t = deriv x t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  have htraj (t : ℝ) (ht : t₀ < t) :
      deriv (deriv x) t + γ t • deriv x t + gradPhi (x t) = forcing t := by
    have heq : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact hvEq u hu
    have hd : deriv (derivWithin x (Set.Ici t₀)) t = deriv (deriv x) t := by
      simpa only [deriv] using congrArg (fun L : ℝ →L[ℝ] H => L 1) heq.fderiv_eq
    simpa only [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hd, hvEq t ht] using
      (hsource.2 t ht.le).2
  have hΓD := thm_10_kernel_derivative t₀ γ p Γ hγcont hp h₀ hΓ
  have hΓdiff (t : ℝ) (ht : t₀ < t) : HasDerivAt Γ (γ t * Γ t - 1) t :=
    (hΓD t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hΓnonneg (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Γ t := by
    rw [hΓ t ht, hp t ht]
    apply mul_nonneg (Real.exp_pos _).le
    apply MeasureTheory.integral_nonneg
    intro s
    change 0 ≤ if t ≤ s then (p s)⁻¹ else 0
    split_ifs with hs
    · rw [hp s (ht.trans hs)]
      positivity
    · exact le_rfl
  let valueGap : ℝ → ℝ := fun t => Phi (x t) - minimum
  have hgap_nonneg : ∀ t ≥ t₀, 0 ≤ valueGap t := by
    intro t ht
    exact thm_10_gap_nonneg Phi minimum hxbar rfl
  have hΓcont : ContinuousOn Γ (Set.Ici t₀) := by
    intro t ht
    exact (hΓD t ht).continuousWithinAt
  have hxcont : ContinuousOn x (Set.Ici t₀) := hregular.continuousOn
  have hgap_cont : ContinuousOn valueGap (Set.Ici t₀) := by
    dsimp [valueGap]
    exact (hPhiDiff.continuous.continuousOn.comp hxcont
      (by intro t ht; exact Set.mem_univ _)).sub continuousOn_const
  have hweight_cont : ContinuousOn (fun s => Γ s * valueGap s) (Set.Ici t₀) :=
    hΓcont.mul hgap_cont
  -- Work on the open tail.  This avoids using a one-sided derivative at `t₁`
  -- in the two energy identities below.
  have hx_open : ContDiffOn ℝ 2 x (Set.Ioi t₀) :=
    hregular.mono Set.Ioi_subset_Ici_self
  have hv_open : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
    exact hx_open.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hx_deriv : ∀ ⦃t : ℝ⦄, t₀ < t → HasDerivAt x (deriv x t) t := by
    intro t ht
    exact ((hx_open.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hv_deriv : ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt (deriv x) (deriv (deriv x) t) t := by
    intro t ht
    exact ((hv_open.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds ht)).hasDerivAt
  have hgap_deriv : ∀ ⦃t : ℝ⦄, t₀ < t →
      HasDerivAt valueGap (inner ℝ (gradPhi (x t)) (deriv x t)) t := by
    intro t ht
    have hPhi' : HasFDerivAt Phi (innerSL ℝ (gradPhi (x t))) (x t) := by
      convert ((hPhiDiff.differentiable (by norm_num) (x t)).hasFDerivAt) using 1
      ext z
      exact (hgrad (x t) z).symm
    have hcomp := hPhi'.comp t (hx_deriv ht).hasFDerivAt
    simpa [valueGap] using hcomp.hasDerivAt.sub_const minimum
  have hq_deriv : ∀ ⦃t : ℝ⦄, t₁ < t →
      HasDerivAt (fun s => (x s - xbar) + Γ s • deriv x s)
        (Γ t • (forcing t - gradPhi (x t))) t := by
    intro t ht
    have ht0 : t₀ < t := lt_of_le_of_lt h₁plus.1 ht
    have hraw := ((hx_deriv ht0).sub_const xbar).add
      ((hΓdiff t ht0).smul (hv_deriv ht0))
    have hode := htraj t ht0
    have hv_eq : deriv (deriv x) t =
        forcing t - γ t • deriv x t - gradPhi (x t) := by
      apply (eq_sub_iff_add_eq).2
      apply (eq_sub_iff_add_eq).2
      calc
        (deriv (deriv x) t + gradPhi (x t)) + γ t • deriv x t =
            deriv (deriv x) t + γ t • deriv x t + gradPhi (x t) := by module
        _ = forcing t := hode
    convert hraw using 1
    rw [hv_eq]
    simp only [smul_sub, smul_smul]
    module
  -- Move to a strict interior tail.  Besides avoiding a one-sided derivative
  -- at `t₁`, this gives the compact-interval continuity needed by the two
  -- interval-integral estimates in the proof.
  let a : ℝ := t₁ + 1
  have ha₁ : t₁ < a := by
    dsimp [a]
    linarith
  have ha₀ : t₀ < a := lt_of_le_of_lt h₁plus.1 ha₁
  have hma : ∀ t ≥ a, γ t * Γ t ≤ m := by
    intro t ht
    exact hm_bound t (le_trans ha₁.le ht)
  have hgrad_cont : Continuous gradPhi := by
    have hgrad_eq : gradPhi = fun z : H =>
        (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ Phi z) := by
      funext z
      apply (InnerProductSpace.toDual ℝ H).injective
      ext v
      simpa only [InnerProductSpace.toDual_apply_apply,
        InnerProductSpace.toDual_symm_apply] using (hgrad z v).symm
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hPhiDiff.continuous_fderiv (by norm_num))
  have hforce_cont : ∀ T ≥ a, ContinuousOn forcing (Set.Icc a T) := by
    intro T hTa
    have hsecond_cont : ContinuousOn (deriv (deriv x)) (Set.Icc a T) := by
      exact (hv_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
        (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
    have hvel_cont : ContinuousOn (deriv x) (Set.Icc a T) := by
      exact (hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
        (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
    have hγ_cont : ContinuousOn γ (Set.Icc a T) :=
      hγcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hgradx_cont : ContinuousOn (fun s => gradPhi (x s)) (Set.Icc a T) :=
      hgrad_cont.comp_continuousOn
        (hxcont.mono (by intro s hs; exact le_trans ha₀.le hs.1))
    refine (hsecond_cont.add (hγ_cont.smul hvel_cont)).add hgradx_cont |>.congr ?_
    intro s hs
    symm
    exact htraj s (ha₀.trans_le hs.1)
  have hq_cont : ∀ T ≥ a,
      ContinuousOn (fun s => (x s - xbar) + Γ s • deriv x s) (Set.Icc a T) := by
    intro T hTa
    have hx_tail : ContinuousOn x (Set.Icc a T) :=
      hxcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hΓ_tail : ContinuousOn Γ (Set.Icc a T) :=
      hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hvel_tail : ContinuousOn (deriv x) (Set.Icc a T) :=
      (hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
        (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
    exact (hx_tail.sub continuousOn_const).add (hΓ_tail.smul hvel_tail)
  have hweighted_force_cont : ∀ T ≥ a,
      ContinuousOn (fun s => Γ s * ‖forcing s‖) (Set.Icc a T) := by
    intro T hTa
    exact (hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)).mul
      ((hforce_cont T hTa).norm)
  -- The remaining step is the finite-horizon integration of these identities.
  have hE_deriv : ∀ ⦃s : ℝ⦄, a < s →
      HasDerivAt (fun u => Γ u ^ 2 * valueGap u +
        (1 / 2 : ℝ) * ‖(x u - xbar) + Γ u • deriv x u‖ ^ 2)
        (2 * Γ s * (γ s * Γ s - 1) * valueGap s +
          Γ s ^ 2 * inner ℝ (gradPhi (x s)) (deriv x s) +
          inner ℝ ((x s - xbar) + Γ s • deriv x s)
            (Γ s • (forcing s - gradPhi (x s)))) s := by
    intro s hs
    have hs0 : t₀ < s := lt_trans ha₀ hs
    have hfirst := ((hΓdiff s hs0).pow 2).mul (hgap_deriv hs0)
    have hq := hq_deriv (lt_trans ha₁ hs)
    have hsecond : HasDerivAt
        (fun u => (1 / 2 : ℝ) *
          inner ℝ ((x u - xbar) + Γ u • deriv x u)
            ((x u - xbar) + Γ u • deriv x u))
        (inner ℝ ((x s - xbar) + Γ s • deriv x s)
          (Γ s • (forcing s - gradPhi (x s)))) s := by
      have hinner := HasDerivAt.inner ℝ hq hq
      have hinner' : HasDerivAt
          (fun t => inner ℝ ((x t - xbar) + Γ t • deriv x t)
            ((x t - xbar) + Γ t • deriv x t))
          (2 * inner ℝ ((x s - xbar) + Γ s • deriv x s)
            (Γ s • (forcing s - gradPhi (x s)))) s := by
        convert hinner using 1
        rw [real_inner_comm (Γ s • (forcing s - gradPhi (x s)))
          ((x s - xbar) + Γ s • deriv x s)]
        ring
      convert (hasDerivAt_const s (1 / 2 : ℝ)).mul hinner' using 1 <;>
        simp [real_inner_self_eq_norm_sq] <;> ring
    have hsum := hfirst.add hsecond
    convert hsum using 1
    · funext u
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      rw [real_inner_self_eq_norm_sq]
    · change 2 * Γ s * (γ s * Γ s - 1) * valueGap s +
          Γ s ^ 2 * inner ℝ (gradPhi (x s)) (deriv x s) +
          inner ℝ ((x s - xbar) + Γ s • deriv x s)
            (Γ s • (forcing s - gradPhi (x s))) = _
      rw [Pi.pow_apply]
      ring
  have hE_cont : ∀ T ≥ a, ContinuousOn
      (fun s => Γ s ^ 2 * valueGap s +
        (1 / 2 : ℝ) * ‖(x s - xbar) + Γ s • deriv x s‖ ^ 2) (Set.Icc a T) := by
    intro T hTa
    have hΓtail : ContinuousOn Γ (Set.Icc a T) :=
      hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hgaptail : ContinuousOn valueGap (Set.Icc a T) :=
      hgap_cont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    exact ((hΓtail.pow 2).mul hgaptail).add
      (continuousOn_const.mul ((hq_cont T hTa).norm.pow 2))
  have hE_nonneg : ∀ s ≥ a,
      0 ≤ Γ s ^ 2 * valueGap s +
        (1 / 2 : ℝ) * ‖(x s - xbar) + Γ s • deriv x s‖ ^ 2 := by
    intro s hs
    have hgap : 0 ≤ valueGap s := hgap_nonneg s (le_trans ha₀.le hs)
    positivity
  have hE_ineq : ∀ ⦃s : ℝ⦄, a < s →
      deriv (fun u => Γ u ^ 2 * valueGap u +
        (1 / 2 : ℝ) * ‖(x u - xbar) + Γ u • deriv x u‖ ^ 2) s +
        (3 - 2 * m) * Γ s * valueGap s ≤
        (Γ s * ‖forcing s‖) * ‖(x s - xbar) + Γ s • deriv x s‖ := by
    intro s hs
    let r : H := x s - xbar
    let v : H := deriv x s
    let q : H := r + Γ s • v
    let V : ℝ := valueGap s
    have hΓ0 : 0 ≤ Γ s := (hΓnonneg s (le_trans ha₀.le hs.le))
    have hV : 0 ≤ V := hgap_nonneg s (le_trans ha₀.le hs.le)
    have hconv : V ≤ inner ℝ (gradPhi (x s)) r := by
      simpa [V, r, valueGap, hminimum'] using hgradient (x s) xbar
    have hgrad : -Γ s * inner ℝ (gradPhi (x s)) r ≤ -Γ s * V := by
      nlinarith [mul_le_mul_of_nonneg_left hconv hΓ0]
    have hdamp :
        2 * Γ s * (γ s * Γ s - 1) * V - Γ s * V ≤
          -(3 - 2 * m) * Γ s * V := by
      have hmul := mul_le_mul_of_nonneg_right (hma s hs.le) (mul_nonneg hΓ0 hV)
      nlinarith
    have hforce : inner ℝ q (Γ s • forcing s) ≤ (Γ s * ‖forcing s‖) * ‖q‖ := by
      calc
        inner ℝ q (Γ s • forcing s) ≤ ‖q‖ * ‖Γ s • forcing s‖ := real_inner_le_norm _ _
        _ = (Γ s * ‖forcing s‖) * ‖q‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΓ0]
          ring
    have hexpand :
        inner ℝ q (Γ s • (forcing s - gradPhi (x s))) =
          inner ℝ q (Γ s • forcing s) - Γ s * inner ℝ (gradPhi (x s)) r -
            Γ s ^ 2 * inner ℝ (gradPhi (x s)) v := by
      dsimp [q, r, v]
      rw [smul_sub, inner_sub_right, inner_add_left, inner_smul_right,
        inner_add_left, inner_smul_right]
      simp only [real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (deriv x s) (gradPhi (x s)),
        real_inner_comm (x s - xbar) (gradPhi (x s))]
      ring
    rw [(hE_deriv hs).deriv]
    change 2 * Γ s * (γ s * Γ s - 1) * V +
        Γ s ^ 2 * inner ℝ (gradPhi (x s)) v +
        inner ℝ q (Γ s • (forcing s - gradPhi (x s))) +
        (3 - 2 * m) * Γ s * V ≤ _
    rw [hexpand]
    linarith
  -- On each compact subinterval of the strict tail, use the explicit
  -- derivative formula as the integrand in FTC.  Keeping this expression
  -- separate avoids requiring continuity of `deriv E` at the endpoints.
  let E : ℝ → ℝ := fun s => Γ s ^ 2 * valueGap s +
    (1 / 2 : ℝ) * ‖(x s - xbar) + Γ s • deriv x s‖ ^ 2
  let q : ℝ → H := fun s => (x s - xbar) + Γ s • deriv x s
  let G : ℝ → ℝ := fun s => Γ s * valueGap s
  let F : ℝ → ℝ := fun s => Γ s * ‖forcing s‖
  let D : ℝ → ℝ := fun s =>
    2 * Γ s * (γ s * Γ s - 1) * valueGap s +
      Γ s ^ 2 * inner ℝ (gradPhi (x s)) (deriv x s) +
        inner ℝ (q s) (Γ s • (forcing s - gradPhi (x s)))
  have hE_interval : ∀ T ≥ a,
      E T + (3 - 2 * m) * (∫ s in a..T, G s) ≤
        E a + ∫ s in a..T, F s * ‖q s‖ := by
    intro T hTa
    have hD_cont : ContinuousOn D (Set.Icc a T) := by
      have hΓtail : ContinuousOn Γ (Set.Icc a T) :=
        hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
      have hγtail : ContinuousOn γ (Set.Icc a T) :=
        hγcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
      have hVtail : ContinuousOn valueGap (Set.Icc a T) :=
        hgap_cont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
      have hv_tail : ContinuousOn (deriv x) (Set.Icc a T) :=
        (hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
          (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
      have hgradx : ContinuousOn (fun s => gradPhi (x s)) (Set.Icc a T) :=
        hgrad_cont.comp_continuousOn
          (hxcont.mono (by intro s hs; exact le_trans ha₀.le hs.1))
      have hfirst : ContinuousOn
          (fun s => 2 * Γ s * (γ s * Γ s - 1) * valueGap s) (Set.Icc a T) :=
        ((continuousOn_const.mul hΓtail).mul
          ((hγtail.mul hΓtail).sub continuousOn_const)).mul hVtail
      have hsecond : ContinuousOn
          (fun s => Γ s ^ 2 * inner ℝ (gradPhi (x s)) (deriv x s)) (Set.Icc a T) :=
        (hΓtail.pow 2).mul (hgradx.inner hv_tail)
      have hthird : ContinuousOn
          (fun s => inner ℝ (q s) (Γ s • (forcing s - gradPhi (x s))))
          (Set.Icc a T) := by
        have hforce_minus : ContinuousOn (fun s => forcing s - gradPhi (x s))
            (Set.Icc a T) := (hforce_cont T hTa).sub hgradx
        exact (hq_cont T hTa).inner (hΓtail.smul hforce_minus)
      change ContinuousOn
        (fun s => 2 * Γ s * (γ s * Γ s - 1) * valueGap s +
          Γ s ^ 2 * inner ℝ (gradPhi (x s)) (deriv x s) +
            inner ℝ (q s) (Γ s • (forcing s - gradPhi (x s)))) (Set.Icc a T)
      convert hfirst.add (hsecond.add hthird) using 1 <;> ext s <;>
        simp only [Pi.add_apply] <;> ring
    have hD_int : IntervalIntegrable D MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa] using hD_cont
    have hG_int : IntervalIntegrable G MeasureTheory.volume a T := by
      have hG_cont : ContinuousOn G (Set.Icc a T) := by
        simpa [G] using (hΓcont.mul hgap_cont).mono (by
          intro s hs
          exact le_trans ha₀.le hs.1)
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa] using hG_cont
    have hR_int : IntervalIntegrable (fun s => F s * ‖q s‖)
        MeasureTheory.volume a T := by
      have hR_cont : ContinuousOn (fun s => F s * ‖q s‖) (Set.Icc a T) := by
        simpa [F, q] using (hweighted_force_cont T hTa).mul ((hq_cont T hTa).norm)
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa] using hR_cont
    have hFTC : (∫ s in a..T, D s) = E T - E a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTa
        (by simpa [E] using hE_cont T hTa)
      · intro s hs
        simpa [D, E, q] using hE_deriv hs.1
      · exact hD_int
    have hmono : (∫ s in a..T, D s + (3 - 2 * m) * G s) ≤
        ∫ s in a..T, F s * ‖q s‖ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hTa
        (hD_int.add (hG_int.const_mul _)) hR_int
      intro s hs
      have hsineq := hE_ineq hs.1
      rw [(hE_deriv hs.1).deriv] at hsineq
      change D s + (3 - 2 * m) * G s ≤ F s * ‖q s‖
      convert hsineq using 1 <;> simp [D, G, F, q] <;> ring
    rw [intervalIntegral.integral_add hD_int (hG_int.const_mul _),
      intervalIntegral.integral_const_mul, hFTC] at hmono
    linarith
  -- The completed-square estimate already gives the pointwise hypothesis for
  -- the scalar Gronwall lemma.  Record it separately, since this is also the
  -- tail-local certificate used by the remaining mechanical-energy argument.
  have hden : 0 < 3 - 2 * m := by linarith [hm]
  have hq_energy : ∀ T ≥ a,
      ‖q T‖ ^ 2 / 2 ≤ E a + ∫ s in a..T, F s * ‖q s‖ := by
    intro T hTa
    have hG_nonneg : ∀ s ∈ Set.Icc a T, 0 ≤ G s := by
      intro s hs
      have hsa : a ≤ s := hs.1
      change 0 ≤ Γ s * valueGap s
      exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hsa))
        (hgap_nonneg s (le_trans ha₀.le hsa))
    have hG_int_nonneg : 0 ≤ ∫ s in a..T, G s :=
      intervalIntegral.integral_nonneg hTa hG_nonneg
    have hET : ‖q T‖ ^ 2 / 2 ≤ E T := by
      have hgapT : 0 ≤ valueGap T := hgap_nonneg T (le_trans ha₀.le hTa)
      change ‖(x T - xbar) + Γ T • deriv x T‖ ^ 2 / 2 ≤
        Γ T ^ 2 * valueGap T +
          (1 / 2 : ℝ) * ‖(x T - xbar) + Γ T • deriv x T‖ ^ 2
      have hsq : 0 ≤ Γ T ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg hsq hgapT]
    have hmain := hE_interval T hTa
    have hterm : 0 ≤ (3 - 2 * m) * ∫ s in a..T, G s :=
      mul_nonneg hden.le hG_int_nonneg
    linarith
  let ca : ℝ := Real.sqrt (2 * E a)
  have hEa_nonneg : 0 ≤ E a := by
    simpa [E] using hE_nonneg a le_rfl
  have hca_nonneg : 0 ≤ ca := Real.sqrt_nonneg _
  have hca_sq : ca ^ 2 = 2 * E a := by
    dsimp [ca]
    rw [Real.sq_sqrt]
    linarith
  have hq_bound : ∀ T ≥ a, ‖q T‖ ≤ ca + ∫ s in a..T, F s := by
    intro T hTa
    have hgronwall := integral_gronwall_sqrt_inequality a T ca F (fun s => ‖q s‖) hca_nonneg
      (hweighted_force_cont T hTa) ((hq_cont T hTa).norm)
      (by
        intro s hs
        change 0 ≤ Γ s * ‖forcing s‖
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs.1)) (norm_nonneg _))
      (by
        intro s hs
        have hsenergy := hq_energy s hs.1
        have hrewrite : ca ^ 2 / 2 = E a := by rw [hca_sq]; ring
        simpa [abs_of_nonneg (norm_nonneg _), hrewrite] using hsenergy)
    have hresult := hgronwall T ⟨hTa, le_rfl⟩
    simpa [abs_of_nonneg (norm_nonneg _)] using hresult
  have hF_tail : MeasureTheory.IntegrableOn F (Set.Ici a) := by
    simpa [F] using hg.mono (Set.Ici_subset_Ici.mpr ha₀.le) le_rfl
  have hF_partial : ∀ T ≥ a, (∫ s in a..T, F s) ≤ |∫ s in Set.Ici a, F s| + 1 := by
    intro T hTa
    have hmono : (∫ s in Set.Ioc a T, F s) ≤ ∫ s in Set.Ici a, F s := by
      apply MeasureTheory.setIntegral_mono_set hF_tail
      · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ici] with s hs
        change 0 ≤ Γ s * ‖forcing s‖
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs)) (norm_nonneg _)
      · exact Filter.Eventually.of_forall (fun s hs => le_of_lt hs.1)
    rw [intervalIntegral.integral_of_le hTa]
    calc
      ∫ s in Set.Ioc a T, F s ≤ ∫ s in Set.Ici a, F s := hmono
      _ ≤ |∫ s in Set.Ici a, F s| := le_abs_self _
      _ ≤ |∫ s in Set.Ici a, F s| + 1 := by linarith
  let Qa : ℝ := ca + |∫ s in Set.Ici a, F s| + 1
  have hq_uniform : ∀ T ≥ a, ‖q T‖ ≤ Qa := by
    intro T hTa
    dsimp [Qa]
    linarith [hq_bound T hTa, hF_partial T hTa]
  have hQa_nonneg : 0 ≤ Qa := by
    dsimp [Qa]
    positivity
  have hR_partial : ∀ T ≥ a,
      (∫ s in a..T, F s * ‖q s‖) ≤ Qa * (|∫ s in Set.Ici a, F s| + 1) := by
    intro T hTa
    have hR_int : IntervalIntegrable (fun s => F s * ‖q s‖)
        MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa, F, q] using
        (hweighted_force_cont T hTa).mul ((hq_cont T hTa).norm)
    have hF_int : IntervalIntegrable F MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa, F] using hweighted_force_cont T hTa
    have hmono : (∫ s in a..T, F s * ‖q s‖) ≤ ∫ s in a..T, Qa * F s := by
      apply intervalIntegral.integral_mono_on hTa hR_int (hF_int.const_mul _)
      intro s hs
      have hFs : 0 ≤ F s := by
        change 0 ≤ Γ s * ‖forcing s‖
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs.1)) (norm_nonneg _)
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hq_uniform s hs.1) hFs
    calc
      ∫ s in a..T, F s * ‖q s‖ ≤ ∫ s in a..T, Qa * F s := hmono
      _ = Qa * ∫ s in a..T, F s := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ Qa * (|∫ s in Set.Ici a, F s| + 1) :=
        mul_le_mul_of_nonneg_left (hF_partial T hTa) hQa_nonneg
  let Ma : ℝ := E a + Qa * (|∫ s in Set.Ici a, F s| + 1)
  have hMa_nonneg : 0 ≤ Ma := by
    dsimp [Ma]
    exact add_nonneg hEa_nonneg (mul_nonneg hQa_nonneg (by positivity))
  have hE_bound : ∀ T ≥ a, E T ≤ Ma := by
    intro T hTa
    have hmain := hE_interval T hTa
    have hdrop : 0 ≤ (3 - 2 * m) * ∫ s in a..T, G s := by
      apply mul_nonneg hden.le
      apply intervalIntegral.integral_nonneg hTa
      intro s hs
      change 0 ≤ Γ s * valueGap s
      exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs.1))
        (hgap_nonneg s (le_trans ha₀.le hs.1))
    dsimp [Ma]
    linarith [hR_partial T hTa]
  have hG_partial : ∀ T ≥ a, (∫ s in a..T, G s) ≤ Ma / (3 - 2 * m) := by
    intro T hTa
    have hmain := hE_interval T hTa
    have hET : 0 ≤ E T := by simpa [E] using hE_nonneg T hTa
    apply (le_div_iff₀ hden).2
    linarith [hR_partial T hTa]
  have hG_tail : MeasureTheory.IntegrableOn G (Set.Ici a) := by
    apply thm_10_integrable_of_bounded_nonneg_partials
      (by
        simpa [G] using hweight_cont.mono (fun s hs => le_trans ha₀.le hs))
      (by
        intro s hs
        change 0 ≤ Γ s * valueGap s
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs))
          (hgap_nonneg s (le_trans ha₀.le hs)))
      hG_partial
  -- The second (mechanical) energy is the one whose dissipation contains the
  -- weighted velocity.  Keeping its exact derivative separate makes the
  -- subsequent finite-interval integration independent of endpoint issues.
  let A : ℝ → ℝ := fun s => Γ s ^ 2 *
    ((1 / 2 : ℝ) * ‖deriv x s‖ ^ 2 + valueGap s)
  let W : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ‖deriv x s‖ ^ 2 + valueGap s
  have hW_deriv : ∀ ⦃s : ℝ⦄, t₀ < s →
      HasDerivAt W (inner ℝ (forcing s) (deriv x s) - γ s * ‖deriv x s‖ ^ 2) s := by
    intro s hs0
    have hv := hv_deriv hs0
    have hV := hgap_deriv hs0
    have hkin : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
        (inner ℝ (deriv x s) (deriv (deriv x) s)) s := by
      have hinter := HasDerivAt.inner ℝ hv hv
      have hnormsq : HasDerivAt (fun u => ‖deriv x u‖ ^ 2)
          (2 * inner ℝ (deriv x s) (deriv (deriv x) s)) s := by
        convert hinter using 1
        · ext u
          simp [real_inner_self_eq_norm_sq]
        · rw [real_inner_comm (deriv (deriv x) s) (deriv x s)]
          ring
      convert (hasDerivAt_const s (1 / 2 : ℝ)).mul hnormsq using 1 <;>
        simp [Pi.mul_apply] <;> ring
    have hode : deriv (deriv x) s =
        forcing s - γ s • deriv x s - gradPhi (x s) := by
      apply (eq_sub_iff_add_eq).2
      apply (eq_sub_iff_add_eq).2
      calc
        (deriv (deriv x) s + gradPhi (x s)) + γ s • deriv x s =
            deriv (deriv x) s + γ s • deriv x s + gradPhi (x s) := by module
        _ = forcing s := htraj s hs0
    have hode_inner :
        inner ℝ (deriv x s) (deriv (deriv x) s) +
            inner ℝ (gradPhi (x s)) (deriv x s) =
          inner ℝ (forcing s) (deriv x s) - γ s * ‖deriv x s‖ ^ 2 := by
      rw [hode]
      simp only [inner_sub_right, inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm (gradPhi (x s)) (deriv x s)]
      rw [real_inner_comm (deriv x s) (forcing s)]
      ring
    rw [← hode_inner]
    exact hkin.add hV
  have hA_deriv : ∀ ⦃s : ℝ⦄, a < s →
      HasDerivAt A
        (- Γ s * ‖deriv x s‖ ^ 2 +
          2 * Γ s * (γ s * Γ s - 1) * valueGap s +
          inner ℝ (Γ s • forcing s) (Γ s • deriv x s)) s := by
    intro s hs
    have hs0 : t₀ < s := lt_trans ha₀ hs
    have hΓ' := hΓdiff s hs0
    have hraw := (hΓ'.pow 2).mul (hW_deriv hs0)
    have hforce_scale :
        inner ℝ (Γ s • forcing s) (Γ s • deriv x s) =
          Γ s ^ 2 * inner ℝ (forcing s) (deriv x s) := by
      simp only [inner_smul_left, inner_smul_right,
        real_inner_smul_left, real_inner_smul_right]
      rw [show (starRingEnd ℝ) (Γ s) = Γ s by rfl]
      ring
    convert hraw using 1
    rw [hforce_scale]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, W]
    ring
  have hA_cont : ∀ T ≥ a, ContinuousOn A (Set.Icc a T) := by
    intro T hTa
    have hΓtail : ContinuousOn Γ (Set.Icc a T) :=
      hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hv_tail : ContinuousOn (deriv x) (Set.Icc a T) :=
      (hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
        (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
    have hVtail : ContinuousOn valueGap (Set.Icc a T) :=
      hgap_cont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    exact (hΓtail.pow 2).mul
      ((continuousOn_const.mul (hv_tail.norm.pow 2)).add hVtail)
  have hA_ineq : ∀ ⦃s : ℝ⦄, a < s →
      deriv A s + Γ s * ‖deriv x s‖ ^ 2 ≤
        G s + F s * ‖Γ s • deriv x s‖ := by
    intro s hs
    have hs0 : t₀ < s := lt_trans ha₀ hs
    have hΓ0 : 0 ≤ Γ s := (hΓnonneg s hs0.le)
    have hV : 0 ≤ valueGap s := hgap_nonneg s hs0.le
    have hcoef : 2 * (γ s * Γ s - 1) ≤ 1 := by
      linarith [hma s hs.le, hm]
    have hpot : 2 * Γ s * (γ s * Γ s - 1) * valueGap s ≤ G s := by
      change 2 * Γ s * (γ s * Γ s - 1) * valueGap s ≤ Γ s * valueGap s
      nlinarith [mul_le_mul_of_nonneg_right hcoef (mul_nonneg hΓ0 hV)]
    have hforce : inner ℝ (Γ s • forcing s) (Γ s • deriv x s) ≤
        F s * ‖Γ s • deriv x s‖ := by
      calc
        inner ℝ (Γ s • forcing s) (Γ s • deriv x s) ≤
            ‖Γ s • forcing s‖ * ‖Γ s • deriv x s‖ := real_inner_le_norm _ _
        _ = F s * ‖Γ s • deriv x s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hΓ0]
    rw [(hA_deriv hs).deriv]
    linarith
  let DA : ℝ → ℝ := fun s =>
    - Γ s * ‖deriv x s‖ ^ 2 +
      2 * Γ s * (γ s * Γ s - 1) * valueGap s +
      inner ℝ (Γ s • forcing s) (Γ s • deriv x s)
  have hA_interval : ∀ T ≥ a,
      A T + ∫ s in a..T, Γ s * ‖deriv x s‖ ^ 2 ≤
        A a + (∫ s in a..T, G s) + (∫ s in a..T, F s * ‖Γ s • deriv x s‖) := by
    intro T hTa
    have hv_tail : ContinuousOn (deriv x) (Set.Icc a T) :=
      (hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
        (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
    have hΓtail : ContinuousOn Γ (Set.Icc a T) :=
      hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hγtail : ContinuousOn γ (Set.Icc a T) :=
      hγcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hVtail : ContinuousOn valueGap (Set.Icc a T) :=
      hgap_cont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
    have hDA_cont : ContinuousOn DA (Set.Icc a T) := by
      have hfirst : ContinuousOn (fun s => - Γ s * ‖deriv x s‖ ^ 2) (Set.Icc a T) :=
        (hΓtail.neg.mul (hv_tail.norm.pow 2))
      have hsecond : ContinuousOn
          (fun s => 2 * Γ s * (γ s * Γ s - 1) * valueGap s) (Set.Icc a T) :=
        ((continuousOn_const.mul hΓtail).mul
          ((hγtail.mul hΓtail).sub continuousOn_const)).mul hVtail
      have hthird : ContinuousOn
          (fun s => inner ℝ (Γ s • forcing s) (Γ s • deriv x s)) (Set.Icc a T) :=
        (hΓtail.smul (hforce_cont T hTa)).inner (hΓtail.smul hv_tail)
      change ContinuousOn
        (fun s => - Γ s * ‖deriv x s‖ ^ 2 +
          2 * Γ s * (γ s * Γ s - 1) * valueGap s +
            inner ℝ (Γ s • forcing s) (Γ s • deriv x s)) (Set.Icc a T)
      convert hfirst.add (hsecond.add hthird) using 1 <;>
        ext s <;> simp only [Pi.add_apply] <;> ring
    have hK_int : IntervalIntegrable (fun s => Γ s * ‖deriv x s‖ ^ 2)
        MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa] using hΓtail.mul (hv_tail.norm.pow 2)
    have hG_int : IntervalIntegrable G MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa, G] using hΓtail.mul hVtail
    have hR_int : IntervalIntegrable (fun s => F s * ‖Γ s • deriv x s‖)
        MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa, F] using
        (hΓtail.mul (hforce_cont T hTa).norm).mul ((hΓtail.smul hv_tail).norm)
    have hDA_int : IntervalIntegrable DA MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa] using hDA_cont
    have hFTC : (∫ s in a..T, DA s) = A T - A a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTa (hA_cont T hTa)
      · intro s hs
        simpa [DA] using hA_deriv hs.1
      · exact hDA_int
    have hmono : (∫ s in a..T, DA s + Γ s * ‖deriv x s‖ ^ 2) ≤
        ∫ s in a..T, G s + F s * ‖Γ s • deriv x s‖ := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hTa
        (hDA_int.add hK_int) (hG_int.add hR_int)
      intro s hs
      have h := hA_ineq hs.1
      rw [(hA_deriv hs.1).deriv] at h
      simpa [DA] using h
    rw [intervalIntegral.integral_add hDA_int hK_int,
      intervalIntegral.integral_add hG_int hR_int, hFTC] at hmono
    calc
      A T + (∫ s in a..T, Γ s * ‖deriv x s‖ ^ 2) =
          (A T - A a + (∫ s in a..T, Γ s * ‖deriv x s‖ ^ 2)) + A a := by
        ring
      _ ≤ (∫ s in a..T, G s) + (∫ s in a..T, F s * ‖Γ s • deriv x s‖) + A a := by
        linarith [hmono]
      _ = A a + (∫ s in a..T, G s) + (∫ s in a..T, F s * ‖Γ s • deriv x s‖) := by
        ring
  have hA_nonneg : ∀ T ≥ a, 0 ≤ A T := by
    intro T hTa
    dsimp [A]
    have hV : 0 ≤ valueGap T := hgap_nonneg T (le_trans ha₀.le hTa)
    positivity
  have hA_energy : ∀ T ≥ a, ‖Γ T • deriv x T‖ ^ 2 / 2 ≤ A T := by
    intro T hTa
    have hV : 0 ≤ valueGap T := hgap_nonneg T (le_trans ha₀.le hTa)
    have hsq : 0 ≤ Γ T ^ 2 := sq_nonneg _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hΓnonneg T (le_trans ha₀.le hTa))]
    dsimp [A]
    nlinarith [mul_nonneg hsq hV]
  have hG_partial' : ∀ T ≥ a, (∫ s in a..T, G s) ≤
      |∫ s in Set.Ici a, G s| + 1 := by
    intro T hTa
    have hmono : (∫ s in Set.Ioc a T, G s) ≤ ∫ s in Set.Ici a, G s := by
      apply MeasureTheory.setIntegral_mono_set hG_tail
      · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ici] with s hs
        change 0 ≤ Γ s * valueGap s
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs))
          (hgap_nonneg s (le_trans ha₀.le hs))
      · exact Filter.Eventually.of_forall (fun s hs => le_of_lt hs.1)
    rw [intervalIntegral.integral_of_le hTa]
    calc
      ∫ s in Set.Ioc a T, G s ≤ ∫ s in Set.Ici a, G s := hmono
      _ ≤ |∫ s in Set.Ici a, G s| := le_abs_self _
      _ ≤ |∫ s in Set.Ici a, G s| + 1 := by linarith
  let CA : ℝ := A a + |∫ s in Set.Ici a, G s| + 1
  have hCA_nonneg : 0 ≤ CA := by
    dsimp [CA]
    exact add_nonneg (add_nonneg (hA_nonneg a le_rfl) (abs_nonneg _)) (by norm_num)
  have hA_square : ∀ T ≥ a, ‖Γ T • deriv x T‖ ^ 2 / 2 ≤
      CA + ∫ s in a..T, F s * ‖Γ s • deriv x s‖ := by
    intro T hTa
    have hmain := hA_interval T hTa
    have hdrop : 0 ≤ A T := hA_nonneg T hTa
    have henergy := hA_energy T hTa
    have hKnonneg : 0 ≤ ∫ s in a..T, Γ s * ‖deriv x s‖ ^ 2 := by
      have h : ∀ s ∈ Set.uIcc a T, 0 ≤ Γ s * ‖deriv x s‖ ^ 2 := by
        intro s hs
        have hs' : s ∈ Set.Icc a T := by simpa [Set.uIcc_of_le hTa] using hs
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs'.1)) (sq_nonneg _)
      exact intervalIntegral.integral_nonneg hTa
        (by simpa [Set.uIcc_of_le hTa] using h)
    dsimp [CA]
    linarith [hG_partial' T hTa, hKnonneg]
  let cA : ℝ := Real.sqrt (2 * CA)
  have hcA_nonneg : 0 ≤ cA := Real.sqrt_nonneg _
  have hcA_sq : cA ^ 2 = 2 * CA := by
    dsimp [cA]
    rw [Real.sq_sqrt]
    linarith
  have hGamma_v_bound : ∀ T ≥ a, ‖Γ T • deriv x T‖ ≤
      cA + ∫ s in a..T, F s := by
    intro T hTa
    have hgronwall := integral_gronwall_sqrt_inequality a T cA F (fun s => ‖Γ s • deriv x s‖) hcA_nonneg
      (hweighted_force_cont T hTa) ((hΓcont.mono (by
        intro s hs; exact le_trans ha₀.le hs.1)).smul
          ((hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
            (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1))).norm
      (by
        intro s hs
        change 0 ≤ Γ s * ‖forcing s‖
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs.1)) (norm_nonneg _))
      (by
        intro s hs
        have h := hA_square s hs.1
        have hrewrite : cA ^ 2 / 2 = CA := by rw [hcA_sq]; ring
        simpa [abs_of_nonneg (norm_nonneg _), hrewrite] using h)
    have hresult := hgronwall T ⟨hTa, le_rfl⟩
    simpa [abs_of_nonneg (norm_nonneg _)] using hresult
  let BA : ℝ := cA + |∫ s in Set.Ici a, F s| + 1
  have hBA_nonneg : 0 ≤ BA := by
    dsimp [BA]
    positivity
  have hGamma_v_uniform : ∀ T ≥ a, ‖Γ T • deriv x T‖ ≤ BA := by
    intro T hTa
    dsimp [BA]
    linarith [hGamma_v_bound T hTa, hF_partial T hTa]
  let K : ℝ → ℝ := fun s => Γ s * ‖deriv x s‖ ^ 2
  have hK_cont : ContinuousOn K (Set.Ici a) := by
    have hΓtail : ContinuousOn Γ (Set.Ici a) :=
      hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs)
    have hv_tail : ContinuousOn (deriv x) (Set.Ici a) := by
      intro s hs
      exact ((hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)) s
        (lt_of_lt_of_le ha₀ hs)).mono (Set.Ici_subset_Ioi.mpr ha₀)
    simpa [K] using hΓtail.mul (hv_tail.norm.pow 2)
  have hK_nonneg : ∀ s ≥ a, 0 ≤ K s := by
    intro s hs
    dsimp [K]
    exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs)) (sq_nonneg _)
  have hK_partial : ∀ T ≥ a, (∫ s in a..T, K s) ≤
      A a + |∫ s in Set.Ici a, G s| + 1 +
        BA * (|∫ s in Set.Ici a, F s| + 1) := by
    intro T hTa
    have hmain := hA_interval T hTa
    have hAT : 0 ≤ A T := hA_nonneg T hTa
    have hR_int : IntervalIntegrable (fun s => F s * ‖Γ s • deriv x s‖)
        MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      have hΓtail : ContinuousOn Γ (Set.Icc a T) :=
        hΓcont.mono (by intro s hs; exact le_trans ha₀.le hs.1)
      have hv_tail : ContinuousOn (deriv x) (Set.Icc a T) :=
        (hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono
          (by intro s hs; exact lt_of_lt_of_le ha₀ hs.1)
      simpa [Set.uIcc_of_le hTa, F] using
        (hΓtail.mul (hforce_cont T hTa).norm).mul ((hΓtail.smul hv_tail).norm)
    have hBF_int : IntervalIntegrable (fun s => BA * F s) MeasureTheory.volume a T := by
      apply ContinuousOn.intervalIntegrable
      simpa [Set.uIcc_of_le hTa, F] using
        continuousOn_const.mul (hweighted_force_cont T hTa)
    have hR_bound : (∫ s in a..T, F s * ‖Γ s • deriv x s‖) ≤
        BA * (∫ s in a..T, F s) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hTa hR_int hBF_int
      intro s hs
      have hF : 0 ≤ F s := by
        change 0 ≤ Γ s * ‖forcing s‖
        exact mul_nonneg (hΓnonneg s (le_trans ha₀.le hs.1)) (norm_nonneg _)
      simpa [mul_comm] using
        mul_le_mul_of_nonneg_left (hGamma_v_uniform s hs.1) hF
    change (∫ s in a..T, Γ s * ‖deriv x s‖ ^ 2) ≤ _
    nlinarith [hmain, hAT, hR_bound, hG_partial' T hTa, hF_partial T hTa, hBA_nonneg]
  have hvel_tail : MeasureTheory.IntegrableOn
      (fun t => Γ t * ‖deriv x t‖ ^ 2) (Set.Ici a) := by
    simpa [K] using thm_10_integrable_of_bounded_nonneg_partials hK_cont hK_nonneg hK_partial
  let d : ℝ → H := derivWithin x (Set.Ici t₀)
  have hd_cont : ContinuousOn d (Set.Icc t₁ a) := by
    intro t ht
    dsimp [d]
    exact ((hregular.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)) t
      (le_trans h₁plus.1 ht.1)).mono
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr h₁plus.1))
  have hprefix : MeasureTheory.IntegrableOn
      (fun t => Γ t * ‖deriv x t‖ ^ 2) (Set.Ioc t₁ a) := by
    have hK'cont : ContinuousOn (fun t => Γ t * ‖d t‖ ^ 2) (Set.Icc t₁ a) := by
      exact (hΓcont.mono (by intro t ht; exact le_trans h₁plus.1 ht.1)).mul
        (hd_cont.norm.pow 2)
    have hK'int : MeasureTheory.IntegrableOn (fun t => Γ t * ‖d t‖ ^ 2)
        (Set.Ioc t₁ a) :=
      hK'cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    apply hK'int.congr_fun_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : t₀ < t := lt_of_le_of_lt h₁plus.1 ht.1
    rw [show d t = deriv x t by
      dsimp [d]
      exact derivWithin_of_mem_nhds (Ici_mem_nhds ht0)]
  have hvel_deriv : MeasureTheory.IntegrableOn
      (fun t => Γ t * ‖deriv x t‖ ^ 2) (Set.Ici t₁) := by
    have hIoi : MeasureTheory.IntegrableOn (fun t => Γ t * ‖deriv x t‖ ^ 2)
        (Set.Ioi t₁) := by
      rw [← Set.Ioc_union_Ici_eq_Ioi ha₁]
      exact hprefix.union hvel_tail
    exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  have hvel : MeasureTheory.IntegrableOn
      (fun t => Γ t * ‖d t‖ ^ 2) (Set.Ici t₁) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    apply ((integrableOn_Ici_iff_integrableOn_Ioi).mp hvel_deriv).congr_fun_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [show d t = deriv x t from hvEq t (lt_of_le_of_lt h₁plus.1 ht)]
  refine ⟨hvel, ?_⟩
  intro hdiv hgL1
  -- The first energy estimate also supplies the boundedness needed in the
  -- distance-to-a-minimizer inequality of Lemma A.2.
  have htail_dist : ∀ T ≥ a, ‖x T - xbar‖ ≤ Qa + BA := by
    intro T hTa
    have hrewrite : x T - xbar = q T - Γ T • deriv x T := by
      dsimp [q]
      module
    rw [hrewrite]
    calc
      ‖q T - Γ T • deriv x T‖ ≤ ‖q T‖ + ‖Γ T • deriv x T‖ := norm_sub_le _ _
      _ ≤ Qa + BA := add_le_add (hq_uniform T hTa) (hGamma_v_uniform T hTa)
  have hprefix_bound : ∃ B : ℝ, ∀ t ∈ Set.Icc t₀ a, ‖x t - xbar‖ ≤ B := by
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.bddAbove_image
        ((hxcont.mono (by intro t ht; exact ht.1)).sub continuousOn_const).norm).exists_ge 0
    refine ⟨B, ?_⟩
    intro t ht
    exact hB.2 (‖x t - xbar‖) ⟨t, ht, rfl⟩
  obtain ⟨B0, hB0⟩ := hprefix_bound
  let B : ℝ := max B0 (Qa + BA)
  have htraj_bound : ∀ t ≥ t₀, ‖x t - xbar‖ ≤ B := by
    intro t ht
    by_cases hta : t ≤ a
    · exact (hB0 t ⟨ht, hta⟩).trans (le_max_left _ _)
    · exact (htail_dist t (le_of_not_ge hta)).trans (le_max_right _ _)
  -- Apply Lemma A.2 on the interior tail to the squared distance from an
  -- arbitrary minimizer.  Defining the majorant to be zero before `a` keeps
  -- its measurability and weighted integrability entirely tail-local.
  have hdist : ∀ z ∈ S, ∃ l : ℝ,
      Filter.Tendsto (fun t => ‖x t - z‖) atTop (nhds l) := by
    intro z hz
    let Bz : ℝ := B + ‖xbar - z‖
    have hBz : 0 ≤ Bz := by
      dsimp [Bz, B]
      exact add_nonneg (le_trans (add_nonneg hQa_nonneg hBA_nonneg) (le_max_right _ _))
        (norm_nonneg _)
    let wz : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x t - z‖ ^ 2
    have hwz : ContDiffOn ℝ 2 wz (Set.Ici a) := by
      dsimp [wz]
      exact (contDiffOn_const.mul
        (ContDiffOn.norm_sq ℝ ((hregular.mono (Set.Ici_subset_Ici.mpr ha₀.le)).sub
          (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ => z) (Set.Ici a)))))
    let kz : ℝ → ℝ := fun t => ‖deriv x t‖ ^ 2 + Bz * ‖forcing t‖
    let gz : ℝ → ℝ := fun t => if a ≤ t then kz t else 0
    have hkz_cont : ContinuousOn kz (Set.Ici a) := by
      dsimp [kz]
      have hv_tail : ContinuousOn (deriv x) (Set.Ici a) := by
        intro t ht
        exact ((hx_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)) t
          (lt_of_lt_of_le ha₀ ht)).mono (Set.Ici_subset_Ioi.mpr ha₀)
      have hdderiv_cont : ContinuousOn (fun t => deriv (deriv x) t) (Set.Ici a) :=
        (hv_open.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono (by
          intro t ht
          exact lt_of_lt_of_le ha₀ ht)
      have hforcing_cont : ContinuousOn forcing (Set.Ici a) := by
        have hcomb : ContinuousOn
            (fun t => deriv (deriv x) t + γ t • deriv x t + gradPhi (x t)) (Set.Ici a) := by
          exact ((hdderiv_cont.add
            ((hγcont.mono (by intro t ht; exact le_trans ha₀.le ht)).smul hv_tail))).add
            (hgrad_cont.comp_continuousOn
              (hxcont.mono (by intro t ht; exact le_trans ha₀.le ht)))
        refine hcomb.congr_mono (by intro t ht; exact (htraj t (ha₀.trans_le ht)).symm)
          Set.Subset.rfl
      exact (hv_tail.norm.pow 2).add (continuousOn_const.mul hforcing_cont.norm)
    have hgz_nonneg : ∀ t, 0 ≤ gz t := by
      intro t
      by_cases ht : a ≤ t
      · simp [gz, ht, kz]
        exact add_nonneg (sq_nonneg _) (mul_nonneg hBz (norm_nonneg _))
      · simp [gz, ht]
    have hweighted_gz : MeasureTheory.IntegrableOn
        (fun t => Γ t * gz t) (Set.Ici a) := by
      have hsum : MeasureTheory.IntegrableOn
          (fun t => Γ t * ‖deriv x t‖ ^ 2 + Bz * (Γ t * ‖forcing t‖))
          (Set.Ici a) :=
        hvel_tail.add (hF_tail.const_mul Bz)
      apply hsum.congr_fun_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      have ht' : a ≤ t := Set.mem_Ici.mp ht
      simp only [gz, if_pos ht']
      dsimp [kz]
      ring
    have hwz_deriv : ∀ ⦃t : ℝ⦄, t₀ < t →
        deriv wz t = inner ℝ (x t - z) (deriv x t) := by
      intro t ht
      have hbase := (hx_deriv ht).sub_const z
      have hinter := HasDerivAt.inner ℝ hbase hbase
      have hnormsq : HasDerivAt (fun u => ‖x u - z‖ ^ 2)
          (2 * inner ℝ (x t - z) (deriv x t)) t := by
        convert hinter using 1
        · ext u
          simp [real_inner_self_eq_norm_sq]
        · rw [real_inner_comm (deriv x t) (x t - z)]
          ring
      have hhalf := (hasDerivAt_const t (1 / 2 : ℝ)).mul hnormsq
      have hz' : HasDerivAt wz (inner ℝ (x t - z) (deriv x t)) t := by
        convert hhalf using 1 <;> simp [wz, Pi.mul_apply] <;> ring
      exact hz'.deriv
    have hwz_second_deriv : ∀ ⦃t : ℝ⦄, t₀ < t →
        deriv (deriv wz) t = ‖deriv x t‖ ^ 2 +
          inner ℝ (x t - z) (deriv (deriv x) t) := by
      intro t ht
      have hbase := (hx_deriv ht).sub_const z
      have hinner := HasDerivAt.inner ℝ hbase (hv_deriv ht)
      have hsecond : HasDerivAt
          (fun u => inner ℝ (x u - z) (deriv x u))
          (inner ℝ (deriv x t) (deriv x t) +
            inner ℝ (x t - z) (deriv (deriv x) t)) t := by
        convert hinner using 1
        rw [real_inner_self_eq_norm_sq]
        ring
      have heq : deriv wz =ᶠ[nhds t]
          (fun u => inner ℝ (x u - z) (deriv x u)) := by
        filter_upwards [eventually_gt_nhds ht] with u hu
        exact hwz_deriv hu
      have hderiv_eq : deriv (deriv wz) t =
          deriv (fun u => inner ℝ (x u - z) (deriv x u)) t := by
        simpa only [deriv] using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) heq.fderiv_eq
      rw [hderiv_eq, hsecond.deriv, real_inner_self_eq_norm_sq]
    have hwz_ineq : ∀ t ≥ a,
        deriv (deriv wz) t + γ t * deriv wz t ≤ gz t := by
      intro t ht
      have ht0 : t₀ < t := lt_of_lt_of_le ha₀ ht
      have hzmin : Phi z = minimum := hminimum z hz
      have hgradgap : valueGap t ≤ inner ℝ (gradPhi (x t)) (x t - z) := by
        simpa [valueGap, hzmin] using hgradient (x t) z
      have hode : deriv (deriv x) t =
          forcing t - γ t • deriv x t - gradPhi (x t) := by
        apply (eq_sub_iff_add_eq).2
        apply (eq_sub_iff_add_eq).2
        calc
          (deriv (deriv x) t + gradPhi (x t)) + γ t • deriv x t =
              deriv (deriv x) t + γ t • deriv x t + gradPhi (x t) := by module
          _ = forcing t := htraj t ht0
      have hr : ‖x t - z‖ ≤ Bz := by
        calc
          ‖x t - z‖ = ‖(x t - xbar) + (xbar - z)‖ := by congr 1 <;> module
          _ ≤ ‖x t - xbar‖ + ‖xbar - z‖ := norm_add_le _ _
          _ ≤ B + ‖xbar - z‖ := add_le_add (htraj_bound t ht0.le) le_rfl
          _ = Bz := rfl
      have hforce : inner ℝ (x t - z) (forcing t) ≤ Bz * ‖forcing t‖ := by
        calc
          inner ℝ (x t - z) (forcing t) ≤ ‖x t - z‖ * ‖forcing t‖ :=
            real_inner_le_norm _ _
          _ ≤ Bz * ‖forcing t‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      rw [hwz_second_deriv ht0, hwz_deriv ht0]
      simp only [gz, if_pos ht, kz]
      rw [hode]
      simp only [inner_sub_right, inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (gradPhi (x t)) (x t - z)]
      linarith [hforce, hgradgap, hgap_nonneg t ht0.le]
    let p' : ℝ → ℝ := fun t => Real.exp (∫ s in a..t, γ s)
    have hp' : ∀ t, p' t = Real.exp (∫ s in a..t, γ s) := by
      intro t
      rfl
    have hγ_int : ∀ {u v : ℝ}, t₀ ≤ u → t₀ ≤ v →
        IntervalIntegrable γ MeasureTheory.volume u v := by
      intro u v hu hv
      apply ContinuousOn.intervalIntegrable
      exact hγcont.mono (by
        intro s hs
        exact Set.mem_Ici.mpr (le_trans (le_min hu hv) hs.1))
    have hsum : ∀ t ≥ a, (∫ s in t₀..a, γ s) + (∫ s in a..t, γ s) = ∫ s in t₀..t, γ s := by
      intro t ht
      exact intervalIntegral.integral_add_adjacent_intervals
        (hγ_int (le_refl t₀) ha₀.le) (hγ_int ha₀.le (le_trans ha₀.le ht))
    have hp'_eq : ∀ t ≥ a, p' t = p t * Real.exp (-∫ s in t₀..a, γ s) := by
      intro t ht
      dsimp [p']
      rw [hp t (ha₀.le.trans ht)]
      rw [← Real.exp_add]
      congr 1
      linarith [hsum t ht]
    have hp'_inv : ∀ t ≥ a, (p' t)⁻¹ = Real.exp (∫ s in t₀..a, γ s) * (p t)⁻¹ := by
      intro t ht
      dsimp [p']
      rw [← Real.exp_neg]
      rw [hp t (ha₀.le.trans ht)]
      rw [← Real.exp_neg]
      rw [← Real.exp_add]
      congr 1
      linarith [hsum t ht]
    have hH0' : MeasureTheory.IntegrableOn (fun t => (p' t)⁻¹) (Set.Ici a) := by
      have hbase : MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici a) :=
        h₀.mono (Set.Ici_subset_Ici.mpr ha₀.le) le_rfl
      have hmul : MeasureTheory.IntegrableOn
          (fun t => Real.exp (∫ s in t₀..a, γ s) * (p t)⁻¹) (Set.Ici a) :=
        hbase.const_mul (Real.exp (∫ s in t₀..a, γ s))
      apply MeasureTheory.IntegrableOn.congr_fun_ae hmul
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      exact (hp'_inv t (Set.mem_Ici.mp ht)).symm
    have hΓ' : ∀ t ≥ a, Γ t = p' t * ∫ s, if t ≤ s then (p' s)⁻¹ else 0 := by
      intro t ht
      rw [hΓ t (le_trans ha₀.le ht), hp'_eq t ht]
      have hint : (∫ s, if t ≤ s then (p' s)⁻¹ else 0) =
          Real.exp (∫ s in t₀..a, γ s) *
            (∫ s, if t ≤ s then (p s)⁻¹ else 0) := by
        rw [← MeasureTheory.integral_const_mul]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with s
        by_cases hs : t ≤ s
        · simp [hs, hp'_inv s (le_trans ht hs)]
        · simp [hs]
      rw [hint, mul_assoc]
      congr 1
      rw [Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
    have hgz_cont : ContinuousOn gz (Set.Ici a) :=
      hkz_cont.congr (fun t ht => by simp [gz, show a ≤ t from ht])
    have hwz_first (t : ℝ) (ht : a ≤ t) :
        derivWithin wz (Set.Ici a) t = deriv wz t := by
      have hD := (hx_deriv (ha₀.trans_le ht)).sub_const z
      have hd : DifferentiableAt ℝ wz t := by
        exact (hD.norm_sq.const_mul (1 / 2 : ℝ)).differentiableAt
      exact hd.derivWithin (uniqueDiffOn_Ici a t ht)
    have hwz₂ : ContDiffOn ℝ 1 (derivWithin wz (Set.Ici a)) (Set.Ici a) :=
      hwz.derivWithin (uniqueDiffOn_Ici a) (by norm_num)
    have hsecond_eq (t : ℝ) (ht : a ≤ t) :
        derivWithin (derivWithin wz (Set.Ici a)) (Set.Ici a) t = deriv (deriv wz) t := by
      have hEq : Set.EqOn (derivWithin wz (Set.Ici a)) (deriv wz) (Set.Ici a) :=
        fun u hu => hwz_first u hu
      rw [derivWithin_congr hEq (hwz_first t ht)]
      have hdt := ha₀.trans_le ht
      have heq : deriv wz =ᶠ[nhds t] (fun u => inner ℝ (x u - z) (deriv x u)) := by
        filter_upwards [eventually_gt_nhds hdt] with u hu
        exact hwz_deriv hu
      have hd := (HasDerivAt.inner ℝ ((hx_deriv hdt).sub_const z) (hv_deriv hdt)).differentiableAt
      exact (hd.congr_of_eventuallyEq heq).derivWithin (uniqueDiffOn_Ici a t ht)
    obtain ⟨_, lwz⟩ := lem_1 a wz γ gz p' Γ (hwz.differentiableOn (by norm_num))
      (hwz₂.differentiableOn one_ne_zero)
      (hγcont.mono (by intro t ht; exact le_trans ha₀.le ht))
      (by intro t ht; exact hγnonneg t (le_trans ha₀.le ht)) (fun t _ => hp' t) hH0' hΓ'
      hweighted_gz hgz_cont (fun t _ => hgz_nonneg t) (by
        intro t ht
        dsimp [wz]
        positivity) (by
        intro t ht
        rw [hsecond_eq t ht, hwz_first t ht]
        exact hwz_ineq t ht)
    rcases lwz with ⟨lw, hlw⟩
    refine ⟨Real.sqrt (2 * lw), ?_⟩
    have hscale : Filter.Tendsto (fun t => 2 * wz t) atTop
        (nhds (2 * lw)) := tendsto_const_nhds.mul hlw
    have hsqrt := Real.continuous_sqrt.tendsto (2 * lw) |>.comp hscale
    convert hsqrt using 1
    · ext t
      dsimp [wz]
      rw [show 2 * ((1 / 2 : ℝ) * ‖x t - z‖ ^ 2) = ‖x t - z‖ ^ 2 by ring,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  refine opial_lemma_continuous_weak x S hS' hdist ?_
  have hΓ_tail_not_integrable : ¬ MeasureTheory.IntegrableOn Γ (Set.Ici a) := by
    intro htail
    have hbase : MeasureTheory.IntegrableOn Γ (Set.Ici t₀) := by
      rw [← Set.Icc_union_Ioi_eq_Ici ha₀.le]
      exact (hΓcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc.union
        ((integrableOn_Ici_iff_integrableOn_Ioi).mp htail)
    have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici t₀)] Γ := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      exact hΓnonneg t ht
    exact ((MeasureTheory.hasFiniteIntegral_iff_ofReal hnonneg).mp hbase.2).ne hdiv
  intro z hz
  rcases hz with ⟨u, hu_atTop, hu_weak⟩
  let forceNorm : ℝ → ℝ := fun t => ‖forcing t‖
  have hforceTail : MeasureTheory.IntegrableOn forceNorm (Set.Ici a) :=
    hgL1.mono_set (Set.Ici_subset_Ici.mpr ha₀.le)
  have hforceCont : ContinuousOn forceNorm (Set.Ici a) := by
    have hv := hregular.derivWithin (uniqueDiffOn_Ici t₀)
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hc : ContinuousOn forcing (Set.Ici t₀) := by
      refine ((hv.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).add
        (hγcont.smul hv.continuousOn) |>.add
        (hgrad_cont.comp_continuousOn hxcont)).congr ?_
      intro t ht
      exact (hsource.2 t ht).2.symm
    exact hc.norm.mono (Set.Ici_subset_Ici.mpr ha₀.le)
  have hW_cont : ContinuousOn W (Set.Ici a) := fun t ht =>
    (hW_deriv (ha₀.trans_le ht)).continuousAt.continuousWithinAt
  have hW_nonneg (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
    dsimp [W]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (hgap_nonneg t (ha₀.le.trans ht))
  have hweightedW : MeasureTheory.IntegrableOn (fun t => Γ t * W t) (Set.Ici a) := by
    apply MeasureTheory.IntegrableOn.congr_fun_ae ((hvel_tail.const_mul (1 / 2 : ℝ)).add hG_tail)
    filter_upwards with t
    change (1 / 2 : ℝ) * (Γ t * ‖deriv x t‖ ^ 2) + Γ t * valueGap t =
      Γ t * ((1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + valueGap t)
    ring
  have hW_limit : Tendsto W atTop (nhds 0) := by
    refine thm_10_energy_tendsto_zero
      (hΓcont.mono (Set.Ici_subset_Ici.mpr ha₀.le))
      (fun t ht => hΓnonneg t (ha₀.le.trans ht)) hΓ_tail_not_integrable
      hW_cont hW_nonneg hweightedW hforceCont hforceTail
      (fun t ht => hW_deriv (ha₀.trans ht)) ?_
    intro t ht
    have ht0 := ha₀.trans ht
    have hspeed : ‖deriv x t‖ ≤ 1 + W t := by
      dsimp [W]
      nlinarith [sq_nonneg (‖deriv x t‖ - 1), hgap_nonneg t ht0.le]
    have hinner := real_inner_le_norm (forcing t) (deriv x t)
    have hscaled := mul_le_mul_of_nonneg_right hspeed (norm_nonneg (forcing t))
    have hdiss := mul_nonneg (hγnonneg t ht0.le) (sq_nonneg ‖deriv x t‖)
    dsimp [forceNorm]
    linarith [hinner, hscaled]
  have hgap_limit : Tendsto valueGap atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_limit ?_ ?_
    · filter_upwards [eventually_ge_atTop a] with t ht
      exact hgap_nonneg t (ha₀.le.trans ht)
    · exact Filter.Eventually.of_forall (fun t => le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (sq_nonneg ‖deriv x t‖)))
  have htest := hu_weak (innerSL ℝ (gradPhi z))
  have hgap_seq := hgap_limit.comp hu_atTop
  have hsupp : Phi z - minimum ≤ 0 := by
    have hbound := hgap_seq.add (tendsto_const_nhds.sub htest :
      Tendsto (fun n => inner ℝ (gradPhi z) z - inner ℝ (gradPhi z) (x (u n))) atTop
        (nhds (inner ℝ (gradPhi z) z - inner ℝ (gradPhi z) z)))
    apply ge_of_tendsto (by simpa using hbound)
    apply Filter.Eventually.of_forall
    intro n
    have hs := hgradient z (x (u n))
    rw [inner_sub_right] at hs
    dsimp [valueGap, Function.comp_def]
    linarith
  intro y
  have hy : minimum ≤ Phi y := by rw [hminimum']; exact hxbar y
  linarith
