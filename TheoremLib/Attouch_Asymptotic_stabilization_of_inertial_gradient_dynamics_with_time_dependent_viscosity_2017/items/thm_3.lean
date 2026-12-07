import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_8
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_lem_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.lem_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

private theorem thm_3_gradient_support {H : Type*} [NormedAddCommGroup H]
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

open Filter Set MeasureTheory

/-- Theorem 3.8: every forward inertial-gradient trajectory converges weakly
to a minimizer under the three damping hypotheses. -/
theorem thm_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Φ : H → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hconvex : ConvexOn ℝ univ Φ)
    (hS : (Optimization.argminSet Φ).Nonempty)
    (hx : IsInertialGradientTrajectory t₀ γ Φ x)
    (hγcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m)
    (hdiv : Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop atTop) :
    ∃ xstar ∈ Optimization.argminSet Φ, ∀ f : H →L[ℝ] ℝ,
      Tendsto (fun t => f (x t)) atTop (nhds (f xstar)) := by
  apply opial_lemma_continuous_weak x (Optimization.argminSet Φ) hS
  · intro z hz
    let I := Ici t₀
    let v := derivWithin x I
    let w := squaredDistance Φ x z hz
    have hv : ContDiffOn ℝ 1 v I :=
      hx.1.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
    have hxD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt x (v t) I t :=
      (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hwD (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt w (inner ℝ (v t) (x t - z)) I t := by
      have hd := ((hxD t ht).sub_const z).norm_sq.const_mul (1 / 2 : ℝ)
      convert hd using 1
      rw [real_inner_comm (x t - z) (v t)]
      ring
    have hwEq (t : ℝ) (ht : t ∈ I) :
        derivWithin w I t = inner ℝ (v t) (x t - z) :=
      (hwD t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
    have hw₂ (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt (derivWithin w I)
        (inner ℝ (derivWithin v I t) (x t - z) + inner ℝ (v t) (v t)) I t := by
      have hd := HasDerivWithinAt.inner ℝ
        (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt ((hxD t ht).sub_const z)
      simpa only [add_comm] using hd.congr hwEq (hwEq t ht)
    have hineq (t : ℝ) (ht : t ∈ I) : derivWithin (derivWithin w I) I t +
        γ t * derivWithin w I t ≤ ‖v t‖ ^ 2 := by
      rw [(hw₂ t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht), hwEq t ht,
        real_inner_self_eq_norm_sq]
      have hODE := (hx.2 t ht).2
      change derivWithin v I t + γ t • v t + gradient Φ (x t) = 0 at hODE
      have heq := congrArg (fun a : H => inner ℝ a (x t - z)) hODE
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at heq
      have hs := thm_3_gradient_support hconvex (hx.2 t ht).1 z
      rw [show z - x t = -(x t - z) by abel, inner_neg_right] at hs
      linarith [show Φ z ≤ Φ (x t) from hz (x t)]
    obtain ⟨l, hl⟩ := (lem_1 t₀ w γ (fun t => ‖v t‖ ^ 2) p Γ
      (fun t ht => (hwD t ht).differentiableWithinAt)
      (fun t ht => (hw₂ t ht).differentiableWithinAt) hγcont hγ hp hH0 hΓ
      (prop_8 t₀ γ p Γ x Φ z hΦ hconvex hz hx hγcont hγ hp hH0 hΓ hstrict).1
      (hv.continuousOn.norm.pow 2) (fun t _ => sq_nonneg ‖v t‖)
      (fun t _ => by dsimp [w, squaredDistance]; positivity) hineq).2
    refine ⟨Real.sqrt (2 * l), ?_⟩
    have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hl : Tendsto (fun t => 2 * w t) atTop (nhds (2 * l))))
    convert hlim using 1
    ext t
    change ‖x t - z‖ = Real.sqrt (2 * ((1 / 2 : ℝ) * ‖x t - z‖ ^ 2))
    rw [show 2 * ((1 / 2 : ℝ) * ‖x t - z‖ ^ 2) = ‖x t - z‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  · intro z hz
    obtain ⟨u, hu, hweak⟩ := hz
    obtain ⟨xbar, hxbar⟩ := hS
    have hval := (thm_2 t₀ γ p Γ x Φ xbar hΦ hconvex hxbar hx hγcont hγ
      hp hH0 hΓ hstrict hdiv).2.2.1.comp hu
    let f : H →L[ℝ] ℝ := innerSL ℝ (gradient Φ z)
    have hlinear := (hweak f).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => f z) atTop (nhds (f z)))
    have hgap := hval.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => Φ z) atTop (nhds (Φ z)))
    have hle : f z - f z ≤ Φ xbar - Φ z := by
      refine le_of_tendsto_of_tendsto hlinear hgap (Eventually.of_forall fun n => ?_)
      change f (x (u n)) - f z ≤ Φ (x (u n)) - Φ z
      rw [← map_sub]
      simpa only [f, innerSL_apply_apply] using
        thm_3_gradient_support hconvex (hΦ.differentiable (by norm_num) z) (x (u n))
    intro y
    exact (by linarith : Φ z ≤ Φ xbar).trans (hxbar y)
