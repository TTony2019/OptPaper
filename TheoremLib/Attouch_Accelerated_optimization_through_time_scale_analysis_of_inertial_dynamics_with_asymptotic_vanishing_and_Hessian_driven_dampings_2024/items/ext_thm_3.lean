import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_4

private theorem convex_gradient_support_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H)
    (hfd_grad : ∀ x v : H, fderiv ℝ P.f x v = inner ℝ (P.gradient x) v)
    {x p : H} :
    P.f x - P.f p ≤ inner ℝ (P.gradient x) (x - p) := by
  let g : ℝ → ℝ := fun t => P.f (x + t • (p - x))
  have hconv_g : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    dsimp [g]
    have hident : x + ((a * u + b * v) • (p - x)) =
        a • (x + u • (p - x)) + b • (x + v • (p - x)) := by
      calc
        x + ((a * u + b * v) • (p - x)) =
            (a + b) • x + ((a * u + b * v) • (p - x)) := by simp [hab]
        _ = (a • x + b • x) + ((a * u) • (p - x) + (b * v) • (p - x)) := by
          simp [add_smul, mul_smul]
        _ = a • (x + u • (p - x)) + b • (x + v • (p - x)) := by module
    rw [hident]
    exact P.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hderiv : HasDerivAt g (inner ℝ (P.gradient x) (p - x)) 0 := by
    have hline : HasLineDerivAt ℝ P.f (inner ℝ (P.gradient x) (p - x)) x (p - x) := by
      have hF := (P.continuouslyDifferentiable.differentiable
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x).hasFDerivAt
      simpa [hfd_grad] using
        hF.hasLineDerivAt (p - x)
    simpa [g, HasLineDerivAt] using hline
  have hslope : inner ℝ (P.gradient x) (p - x) ≤ g 1 - g 0 := by
    have h := ConvexOn.le_slope_of_hasDerivAt hconv_g (Set.mem_univ 0) (Set.mem_univ 1)
      (by norm_num : (0 : ℝ) < 1) hderiv
    simpa [slope, div_one] using h
  have hvals : g 1 = P.f p ∧ g 0 = P.f x := by simp [g]
  rw [hvals.1, hvals.2, ← neg_sub, inner_neg_right] at hslope
  linarith

/-- Weighted gradient integrability along convex steepest descent. -/
theorem steepest_descent_weighted_gradient_integrable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (x0 : H)
    (Y : SteepestDescentTrajectory H P x0) :
    MeasureTheory.IntegrableOn (fun s : ℝ => s * ‖P.gradient (Y.y s)‖ ^ 2) (Set.Ici 0) := by
  rcases P.minimizerExists with ⟨p, hp⟩
  have hfd_grad : ∀ x v : H, fderiv ℝ P.f x v = inner ℝ (P.gradient x) v := by
    intro x v
    have hline : HasDerivAt (fun r : ℝ => P.f (x + r • v)) (fderiv ℝ P.f x v) 0 := by
      have hF := (P.continuouslyDifferentiable.differentiable
        (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x).hasFDerivAt
      simpa [HasLineDerivAt] using
        hF.hasLineDerivAt v
    exact hline.unique (P.gradientIsDerivative x v)
  let gap : ℝ → ℝ := fun s => P.f (Y.y s) - P.f p
  let energy : ℝ → ℝ := fun s =>
    s * gap s + (1 / 2 : ℝ) * ‖Y.y s - p‖ ^ 2
  have hgap_nonneg (s : ℝ) : 0 ≤ gap s := sub_nonneg.mpr (hp (Y.y s))
  have hgap_deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt gap (inner ℝ (P.gradient (Y.y s)) (Y.dy s)) s := by
    have hcomp := P.continuouslyDifferentiable.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
      (Y.y s) |>.hasFDerivAt.comp_hasDerivAt s (Y.derivative s hs)
    simpa [gap, Function.comp_def, hfd_grad] using hcomp.sub_const (P.f p)
  have henergy_deriv (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt energy
        (gap s + s * inner ℝ (P.gradient (Y.y s)) (Y.dy s) +
          inner ℝ (Y.y s - p) (Y.dy s)) s := by
    have hprod := (hasDerivAt_id s).mul (hgap_deriv s hs)
    have hprod' : HasDerivAt (fun r => r * gap r)
        (gap s + s * inner ℝ (P.gradient (Y.y s)) (Y.dy s)) s := by
      simpa [id] using hprod
    have hsq := ((Y.derivative s hs).sub_const p).norm_sq.const_mul (1 / 2 : ℝ)
    dsimp [energy]
    convert hprod'.add hsq using 1 <;> ring
  have hdiss (s : ℝ) (hs : 0 ≤ s) :
      deriv energy s ≤ -(s * ‖P.gradient (Y.y s)‖ ^ 2) := by
    have hsupport := convex_gradient_support_local P hfd_grad (x := Y.y s) (p := p)
    have hdy : Y.dy s = -P.gradient (Y.y s) :=
      eq_neg_of_add_eq_zero_left (Y.satisfies s hs)
    have hinter : inner ℝ (Y.y s - p) (-P.gradient (Y.y s)) =
        -inner ℝ (P.gradient (Y.y s)) (Y.y s - p) := by
      rw [inner_neg_right, real_inner_comm]
    rw [(henergy_deriv s hs).deriv, hdy, inner_neg_right, real_inner_self_eq_norm_sq, hinter]
    nlinarith [sq_nonneg ‖P.gradient (Y.y s)‖]
  have henergy_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ energy s := by
    dsimp [energy]
    exact add_nonneg (mul_nonneg hs (hgap_nonneg s))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have henergy_anti : AntitoneOn energy (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro s hs
      exact (henergy_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (henergy_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 ≤ s := interior_subset hs
      exact (hdiss s hs').trans (neg_nonpos.mpr (mul_nonneg hs' (sq_nonneg _)))
  let Ebar : ℝ → ℝ := fun s => energy (max s 0)
  have hEbar_anti : Antitone Ebar := by
    intro a b hab
    apply henergy_anti (show max a 0 ∈ Set.Ici 0 by simp)
      (show max b 0 ∈ Set.Ici 0 by simp)
    exact max_le_max_right _ hab
  have hEbar_bdd : BddBelow (Set.range Ebar) := by
    refine ⟨0, fun z hz => ?_⟩
    rcases hz with ⟨s, rfl⟩
    exact henergy_nonneg _ (le_max_right _ _)
  have hEbar_lim : Filter.Tendsto Ebar Filter.atTop (nhds (⨅ s, Ebar s)) :=
    tendsto_atTop_ciInf hEbar_anti hEbar_bdd
  have henergy_lim : Filter.Tendsto energy Filter.atTop (nhds (⨅ s, Ebar s)) := by
    apply Filter.Tendsto.congr' _ hEbar_lim
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
    simp [Ebar, max_eq_left hs]
  let negEnergy : ℝ → ℝ := fun s => -energy s
  have hneg_deriv_int : MeasureTheory.IntegrableOn (fun s => deriv negEnergy s) (Set.Ioi 0) := by
    apply MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    · intro s hs
      let d := gap s + s * inner ℝ (P.gradient (Y.y s)) (Y.dy s) +
        inner ℝ (Y.y s - p) (Y.dy s)
      have hh : HasDerivAt negEnergy (-d) s := by
        simpa [negEnergy, d] using (henergy_deriv s hs).neg
      have heq : deriv negEnergy s = -d := hh.deriv
      simpa [heq] using hh
    · intro s hs
      have hderiv : deriv negEnergy s = -deriv energy s := by
        let d := gap s + s * inner ℝ (P.gradient (Y.y s)) (Y.dy s) +
          inner ℝ (Y.y s - p) (Y.dy s)
        have hh : HasDerivAt negEnergy (-d) s := by
          simpa [negEnergy, d] using (henergy_deriv s hs.le).neg
        rw [hh.deriv, (henergy_deriv s hs.le).deriv]
      rw [hderiv]
      exact neg_nonneg.mpr ((hdiss s hs.le).trans
        (neg_nonpos.mpr (mul_nonneg hs.le (sq_nonneg _))))
    · exact henergy_lim.neg
  have hq_meas : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => s * ‖P.gradient (Y.y s)‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => -s * deriv gap s)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (aestronglyMeasurable_id.neg.mul (aestronglyMeasurable_deriv gap _))
    apply hmeas.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
    have hdy : Y.dy s = -P.gradient (Y.y s) :=
      eq_neg_of_add_eq_zero_left (Y.satisfies s hs.le)
    rw [(hgap_deriv s hs.le).deriv, hdy, inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hq_int : MeasureTheory.IntegrableOn
      (fun s : ℝ => s * ‖P.gradient (Y.y s)‖ ^ 2) (Set.Ioi 0) := by
    refine hneg_deriv_int.mono' hq_meas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
    have hderiv : deriv negEnergy s = -deriv energy s := by
      let d := gap s + s * inner ℝ (P.gradient (Y.y s)) (Y.dy s) +
        inner ℝ (Y.y s - p) (Y.dy s)
      have hh : HasDerivAt negEnergy (-d) s := by
        simpa [negEnergy, d] using (henergy_deriv s hs.le).neg
      rw [hh.deriv, (henergy_deriv s hs.le).deriv]
    have hq : 0 ≤ s * ‖P.gradient (Y.y s)‖ ^ 2 := mul_nonneg hs.le (sq_nonneg _)
    have hbound : s * ‖P.gradient (Y.y s)‖ ^ 2 ≤ deriv negEnergy s := by
      rw [hderiv]
      linarith [hdiss s hs.le]
    simpa only [Real.norm_eq_abs, abs_of_nonneg hq] using hbound
  exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hq_int
