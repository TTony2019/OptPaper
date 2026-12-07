import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1

namespace AttouchTimeScale

/-- The prescribed gradient represents the Fréchet derivative of the objective. -/
private theorem rescaled_objective_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (x : H) :
    fderiv ℝ P.f x = innerSL ℝ (P.gradient x) := by
  have hfd := P.continuouslyDifferentiable.differentiable_one x |>.hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  exact (hfd.hasLineDerivAt v).unique (P.gradientIsDerivative x v)

/-- C² regularity of the objective gives C¹ regularity of its prescribed gradient. -/
private theorem rescaled_gradient_contDiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) :
    ContDiff ℝ 1 P.gradient := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ P.f) :=
    (contDiff_succ_iff_fderiv.mp P.twiceContinuouslyDifferentiable).2.2
  have heq : P.gradient = (InnerProductSpace.toDual ℝ H).symm ∘ fderiv ℝ P.f := by
    funext x
    rw [Function.comp_apply, rescaled_objective_fderiv P x]
    exact ((InnerProductSpace.toDual ℝ H).symm_apply_apply (P.gradient x)).symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ H).symm.contDiff.comp hfd

/-- The directional Hessian in the problem is the full derivative of the gradient. -/
private theorem rescaled_gradient_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (x : H) :
    HasFDerivAt P.gradient (P.hessian x) x := by
  have hfd := (rescaled_gradient_contDiff P).differentiable_one x |>.hasFDerivAt
  have heq : fderiv ℝ P.gradient x = P.hessian x := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hfd.hasLineDerivAt v).unique (P.hessianIsDerivative x v)
  simpa only [heq] using hfd

/-- The paper's auxiliary curve is C¹ on the trajectory's half-line. -/
private theorem rescaled_auxiliary_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H)
    (alpha beta0 t0 : ℝ) (y : ℝ → H) (hy : ContDiffOn ℝ 2 y (Set.Ici t0)) :
    ContDiffOn ℝ 1
      (fun s => -beta0 • ((2 * s / (alpha + 1)) • derivWithin y (Set.Ici t0) s +
        beta0 • P.gradient (y s) +
        (1 - 2 / (alpha + 1) * (1 + s / beta0)) • y s))
      (Set.Ici t0) := by
  have hv : ContDiffOn ℝ 1 (derivWithin y (Set.Ici t0)) (Set.Ici t0) :=
    hy.derivWithin (uniqueDiffOn_Ici t0) (by norm_num)
  have hy1 : ContDiffOn ℝ 1 y (Set.Ici t0) := hy.of_le (by norm_num)
  have hg := (rescaled_gradient_contDiff P).comp_contDiffOn hy1
  have hk : ContDiffOn ℝ 1 (fun s : ℝ => 2 * s / (alpha + 1)) (Set.Ici t0) :=
    (contDiffOn_const.mul contDiffOn_id).div_const _
  have ha : ContDiffOn ℝ 1
      (fun s : ℝ => 1 - 2 / (alpha + 1) * (1 + s / beta0)) (Set.Ici t0) :=
    contDiffOn_const.sub (contDiffOn_const.mul
      (contDiffOn_const.add (contDiffOn_id.div_const _)))
  exact ((hk.smul hv).add (hg.const_smul beta0) |>.add (ha.smul hy1)).const_smul _

/-- Solving the first equation of (42) for the auxiliary variable. -/
private theorem rescaled_auxiliary_first_equation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H)
    (alpha beta0 t0 : ℝ) (y : ℝ → H) (hbeta0 : 0 < beta0) (s : ℝ) :
    let z := fun r => -beta0 •
      ((2 * r / (alpha + 1)) • derivWithin y (Set.Ici t0) r +
        beta0 • P.gradient (y r) +
        (1 - 2 / (alpha + 1) * (1 + r / beta0)) • y r)
    (2 * s / (alpha + 1)) • derivWithin y (Set.Ici t0) s +
      beta0 • P.gradient (y s) + (1 / beta0) • z s +
      (1 - 2 / (alpha + 1) * (1 + s / beta0)) • y s = 0 := by
  dsimp only
  simp [smul_smul, ne_of_gt hbeta0]
  abel

/-- Differentiating the first residual of (42) expresses it using the residual
of (41) and both residuals of (42); the identity also holds at the initial time. -/
private theorem rescaled_first_residual_hasDerivWithinAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (alpha beta0 t0 : ℝ) (y z : ℝ → H)
    (hbeta0 : 0 < beta0) (hy : ContDiffOn ℝ 2 y (Set.Ici t0))
    (hz : ContDiffOn ℝ 1 z (Set.Ici t0)) (s : ℝ) (hs : s ∈ Set.Ici t0) :
    let dy := derivWithin y (Set.Ici t0)
    let ddy := derivWithin dy (Set.Ici t0)
    let E := fun r => (2 * r / (alpha + 1)) • ddy r + dy r +
      beta0 • P.hessian (y r) (dy r) + P.gradient (y r)
    let F := fun r => (2 * r / (alpha + 1)) • dy r + beta0 • P.gradient (y r) +
      (1 / beta0) • z r + (1 - 2 / (alpha + 1) * (1 + r / beta0)) • y r
    let G := fun r => derivWithin z (Set.Ici t0) r + (1 / beta0) • z r +
      (1 - 2 / (alpha + 1) * (2 + r / beta0)) • y r
    HasDerivWithinAt F (E s - (1 / beta0) • F s + (1 / beta0) • G s)
      (Set.Ici t0) s := by
  dsimp only
  have hv : ContDiffOn ℝ 1 (derivWithin y (Set.Ici t0)) (Set.Ici t0) :=
    hy.derivWithin (uniqueDiffOn_Ici t0) (by norm_num)
  have hyd := (hy.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hvd := (hv.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hzd := (hz.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hgd := (rescaled_gradient_hasFDerivAt P (y s)).comp_hasDerivWithinAt s hyd
  have hk : HasDerivWithinAt (fun r : ℝ => 2 * r / (alpha + 1))
      (2 / (alpha + 1)) (Set.Ici t0) s := by
    simpa using ((hasDerivAt_id s).const_mul 2 |>.div_const (alpha + 1)).hasDerivWithinAt
  have ha : HasDerivWithinAt
      (fun r : ℝ => 1 - 2 / (alpha + 1) * (1 + r / beta0))
      (-(2 / (alpha + 1) * (1 / beta0))) (Set.Ici t0) s :=
    (((hasDerivAt_id s).div_const beta0 |>.const_add 1).const_mul
      (2 / (alpha + 1)) |>.const_sub 1).hasDerivWithinAt
  have hd := ((hk.smul hvd).add (hgd.const_smul beta0) |>.add
    (hzd.const_smul (1 / beta0))).add (ha.smul hyd)
  apply hd.congr_deriv
  dsimp only [Function.comp_apply]
  have hb : beta0 ≠ 0 := ne_of_gt hbeta0
  simp only [sub_smul, smul_add, smul_smul, one_div, inv_mul_cancel₀ hb, one_smul]
  module

/-- Theorem 6.1: for a C² curve on the half-line, the rescaled second-order
 equation (41) is equivalent to the existence of a C¹ auxiliary curve satisfying
 the first-order system (42). All derivatives are taken within the half-line,
 so at its initial time they are right derivatives. -/
theorem rescaled_din_avd_first_order_equiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H)
    (alpha beta0 t0 : ℝ) (y : ℝ → H) (halpha : 0 ≤ alpha) (hbeta0 : 0 < beta0)
    (hy : ContDiffOn ℝ 2 y (Set.Ici t0)) :
    let dy := derivWithin y (Set.Ici t0)
    let ddy := derivWithin dy (Set.Ici t0)
    (∀ s ∈ Set.Ici t0,
      (2 * s / (alpha + 1)) • ddy s + dy s +
        beta0 • P.hessian (y s) (dy s) + P.gradient (y s) = 0) ↔
    (∃ z : ℝ → H, ContDiffOn ℝ 1 z (Set.Ici t0) ∧
      ∀ s ∈ Set.Ici t0,
        (2 * s / (alpha + 1)) • dy s + beta0 • P.gradient (y s) +
          (1 / beta0) • z s +
          (1 - 2 / (alpha + 1) * (1 + s / beta0)) • y s = 0 ∧
        derivWithin z (Set.Ici t0) s + (1 / beta0) • z s +
          (1 - 2 / (alpha + 1) * (2 + s / beta0)) • y s = 0) := by
  dsimp only
  constructor
  · intro hE
    let z : ℝ → H := fun r => -beta0 •
      ((2 * r / (alpha + 1)) • derivWithin y (Set.Ici t0) r +
        beta0 • P.gradient (y r) +
        (1 - 2 / (alpha + 1) * (1 + r / beta0)) • y r)
    have hz : ContDiffOn ℝ 1 z (Set.Ici t0) :=
      rescaled_auxiliary_contDiffOn P alpha beta0 t0 y hy
    let F : ℝ → H := fun r =>
      (2 * r / (alpha + 1)) • derivWithin y (Set.Ici t0) r +
        beta0 • P.gradient (y r) + (1 / beta0) • z r +
        (1 - 2 / (alpha + 1) * (1 + r / beta0)) • y r
    have hF : ∀ r ∈ Set.Ici t0, F r = 0 := by
      intro r hr
      exact rescaled_auxiliary_first_equation P alpha beta0 t0 y hbeta0 r
    refine ⟨z, hz, ?_⟩
    intro s hs
    refine ⟨hF s hs, ?_⟩
    have hd := (rescaled_first_residual_hasDerivWithinAt P alpha beta0 t0 y z
      hbeta0 hy hz s hs).derivWithin (uniqueDiffOn_Ici t0 s hs)
    have hd0 : derivWithin F (Set.Ici t0) s = 0 := by
      calc
        _ = derivWithin (fun _ : ℝ => (0 : H)) (Set.Ici t0) s :=
          derivWithin_congr (fun r hr => hF r hr) (hF s hs)
        _ = 0 := by simp
    dsimp only at hd
    change derivWithin F (Set.Ici t0) s = _ at hd
    rw [hd0, hE s hs] at hd
    change 0 = 0 - (1 / beta0) • F s + (1 / beta0) •
      (derivWithin z (Set.Ici t0) s + (1 / beta0) • z s +
        (1 - 2 / (alpha + 1) * (2 + s / beta0)) • y s) at hd
    rw [hF s hs, smul_zero, sub_zero] at hd
    have hc := congrArg (fun v : H => beta0 • v) hd
    simpa [smul_smul, ne_of_gt hbeta0] using hc.symm
  · rintro ⟨z, hz, hsystem⟩
    intro s hs
    let F : ℝ → H := fun r =>
      (2 * r / (alpha + 1)) • derivWithin y (Set.Ici t0) r +
        beta0 • P.gradient (y r) + (1 / beta0) • z r +
        (1 - 2 / (alpha + 1) * (1 + r / beta0)) • y r
    have hF : ∀ r ∈ Set.Ici t0, F r = 0 := fun r hr => (hsystem r hr).1
    have hd := (rescaled_first_residual_hasDerivWithinAt P alpha beta0 t0 y z
      hbeta0 hy hz s hs).derivWithin (uniqueDiffOn_Ici t0 s hs)
    have hd0 : derivWithin F (Set.Ici t0) s = 0 := by
      calc
        _ = derivWithin (fun _ : ℝ => (0 : H)) (Set.Ici t0) s :=
          derivWithin_congr (fun r hr => hF r hr) (hF s hs)
        _ = 0 := by simp
    dsimp only at hd
    change derivWithin F (Set.Ici t0) s = _ at hd
    rw [hd0, (hsystem s hs).1, (hsystem s hs).2] at hd
    simpa only [smul_zero, sub_zero, add_zero] using hd.symm

end AttouchTimeScale
