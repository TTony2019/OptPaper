import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_2

open scoped Gradient

/-- Convexity makes the directional derivative of the gradient nonnegative. -/
theorem smoothConvexProblem_hessian_quadratic_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (z v : H) :
    0 ≤ inner ℝ (P.hessian z v) v := by
  let phi : ℝ → ℝ := fun r => P.f (z + r • v)
  let p : ℝ → ℝ := fun r => inner ℝ (P.gradient (z + r • v)) v
  have hphi_conv : ConvexOn ℝ Set.univ phi := by
    let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z (z + v)
    simpa [phi, line, Function.comp_def, AffineMap.lineMap_apply_module,
      sub_eq_add_neg, add_smul, one_smul, add_assoc, add_left_comm, add_comm]
      using P.convex.comp_affineMap line
  have hphi_deriv : ∀ r : ℝ, HasDerivAt phi (p r) r := by
    intro r
    have hshift : HasDerivAt ((· - r) : ℝ → ℝ) 1 r :=
      (hasDerivAt_id r).sub_const r
    have hbase : HasDerivAt (fun q : ℝ => P.f (z + r • v + q • v))
        (inner ℝ (P.gradient (z + r • v)) v) (r - r) := by
      simpa using P.gradientIsDerivative (z + r • v) v
    have h := hbase.scomp (h := fun q : ℝ => q - r) r hshift
    convert h using 1
    · ext q
      change P.f (z + q • v) = P.f (z + r • v + (q - r) • v)
      congr 1
      rw [sub_smul]
      module
    · simp [p]
  have hp_mono : Monotone p := by
    intro r s hrs
    have h := hphi_conv.monotoneOn_deriv
      (fun q _ => (hphi_deriv q).differentiableAt)
      (show r ∈ Set.univ by simp) (show s ∈ Set.univ by simp) hrs
    simpa [phi, p, (hphi_deriv r).deriv, (hphi_deriv s).deriv] using h
  have hp_deriv : HasDerivAt p (inner ℝ (P.hessian z v) v) 0 := by
    have hgrad : HasDerivAt (fun s : ℝ => P.gradient (z + s • v))
        (P.hessian z v) 0 := by
      simpa using P.hessianIsDerivative z v
    simpa [p] using hgrad.inner ℝ (hasDerivAt_const (x := (0 : ℝ)) v)
  exact hp_deriv.nonneg_of_monotone hp_mono

/-- Derivative of the mechanical energy along an inverse-time DIN-AVD trajectory. -/
theorem din_avd_mechanical_energy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (t0 a beta0 : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 a (fun s => beta0 * (a + 1) / s)
      (fun _ => 1) x0 x1) (t : ℝ) (ht : t0 ≤ t) :
    HasDerivAt (fun s => P.f (X.trajectory.x s) + (1 / 2 : ℝ) * ‖X.trajectory.velocity s‖ ^ 2)
      (-(a / t) * ‖X.trajectory.velocity t‖ ^ 2 -
        (beta0 * (a + 1) / t) *
          inner ℝ (P.hessian (X.trajectory.x t) (X.trajectory.velocity t))
            (X.trajectory.velocity t)) t := by
  have hfderiv := P.continuouslyDifferentiable.differentiable_one
    (X.trajectory.x t) |>.hasFDerivAt
  have hdir : (fderiv ℝ P.f (X.trajectory.x t)) (X.trajectory.velocity t) =
      inner ℝ (P.gradient (X.trajectory.x t)) (X.trajectory.velocity t) := by
    have hline := hfderiv.hasLineDerivAt (X.trajectory.velocity t)
    exact hline.unique (P.gradientIsDerivative (X.trajectory.x t) (X.trajectory.velocity t))
  have hpot : HasDerivAt (fun s => P.f (X.trajectory.x s))
      (inner ℝ (P.gradient (X.trajectory.x t)) (X.trajectory.velocity t)) t := by
    simpa [hdir] using hfderiv.comp_hasDerivAt t (X.trajectory.positionDerivative t ht)
  have hkin := (X.trajectory.velocityDerivative t ht).norm_sq.const_mul (1 / 2 : ℝ)
  have hode : X.trajectory.acceleration t + (a / t) • X.trajectory.velocity t +
      (beta0 * (a + 1) / t) •
        P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
      P.gradient (X.trajectory.x t) = 0 := by
    simpa only [DinAvdTrajectory, one_smul, add_assoc] using X.trajectory.satisfies t ht
  have hinner : inner ℝ (X.trajectory.acceleration t + (a / t) • X.trajectory.velocity t +
      (beta0 * (a + 1) / t) • P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
      P.gradient (X.trajectory.x t)) (X.trajectory.velocity t) = 0 := by
    simpa using congrArg (fun w => inner ℝ w (X.trajectory.velocity t)) hode
  rw [inner_add_left, inner_add_left, inner_add_left, inner_smul_left,
    inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  simp only [starRingEnd_apply, star_trivial] at hinner
  convert hpot.add hkin using 1
  rw [real_inner_comm (X.trajectory.acceleration t) (X.trajectory.velocity t)]
  nlinarith

/-- The mechanical energy is nonincreasing when both damping coefficients are nonnegative. -/
theorem din_avd_mechanical_energy_antitone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (t0 a beta0 : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 a (fun s => beta0 * (a + 1) / s)
      (fun _ => 1) x0 x1) (ht0 : 0 < t0) (ha : 0 ≤ a) (hbeta0 : 0 ≤ beta0) :
    AntitoneOn (fun s => P.f (X.trajectory.x s) +
      (1 / 2 : ℝ) * ‖X.trajectory.velocity s‖ ^ 2) (Set.Ici t0) := by
  let E : ℝ → ℝ := fun s => P.f (X.trajectory.x s) +
    (1 / 2 : ℝ) * ‖X.trajectory.velocity s‖ ^ 2
  have hE : ∀ s, t0 ≤ s → HasDerivAt E
      (-(a / s) * ‖X.trajectory.velocity s‖ ^ 2 -
        (beta0 * (a + 1) / s) *
          inner ℝ (P.hessian (X.trajectory.x s) (X.trajectory.velocity s))
            (X.trajectory.velocity s)) s := by
    intro s hs
    exact din_avd_mechanical_energy_hasDerivAt P t0 a beta0 x0 x1 X s hs
  have hcont : ContinuousOn E (Set.Ici t0) := by
    intro s hs
    exact (hE s hs).continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici t0) hcont
  · intro s hs
    exact (hE s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [(hE s (interior_subset hs)).deriv]
    have hspos : 0 < s := ht0.trans_le (interior_subset hs)
    have hmain : 0 ≤ a / s * ‖X.trajectory.velocity s‖ ^ 2 := by positivity
    have hcoef : 0 ≤ beta0 * (a + 1) / s := by positivity
    have hhess : 0 ≤ inner ℝ (P.hessian (X.trajectory.x s) (X.trajectory.velocity s))
        (X.trajectory.velocity s) :=
      smoothConvexProblem_hessian_quadratic_nonneg P _ _
    nlinarith

/-- A uniform velocity bound obtained from the decreasing mechanical energy. -/
theorem din_avd_velocity_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (t0 a beta0 : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 a (fun s => beta0 * (a + 1) / s)
      (fun _ => 1) x0 x1) (ht0 : 0 < t0) (ha : 0 ≤ a) (hbeta0 : 0 ≤ beta0) :
    ∀ s, t0 ≤ s → ‖X.trajectory.velocity s‖ ≤
      Real.sqrt (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2) := by
  have hbelow : BddBelow (Set.range P.f) := by
    rcases P.boundedBelow with ⟨m, hm⟩
    exact ⟨m, fun _ hy => by rcases hy with ⟨y, rfl⟩; exact hm y⟩
  have hinf : ∀ y : H, sInf (Set.range P.f) ≤ P.f y := by
    intro y
    exact csInf_le hbelow ⟨y, rfl⟩
  have hrad : 0 ≤ 2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2 := by
    nlinarith [sub_nonneg.mpr (hinf x0), sq_nonneg ‖x1‖]
  intro s hs
  have hmono := din_avd_mechanical_energy_antitone P t0 a beta0 x0 x1 X ht0 ha hbeta0
    (show t0 ∈ Set.Ici t0 by simp) hs hs
  dsimp at hmono
  rw [X.trajectory.initialPosition, X.trajectory.initialVelocity] at hmono
  have hpot : 0 ≤ P.f (X.trajectory.x s) - sInf (Set.range P.f) :=
    sub_nonneg.mpr (hinf (X.trajectory.x s))
  have hsq : ‖X.trajectory.velocity s‖ ^ 2 ≤
      2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2 := by
    nlinarith
  nlinarith [Real.sq_sqrt hrad, sq_nonneg ‖X.trajectory.velocity s‖,
    norm_nonneg (X.trajectory.velocity s), Real.sqrt_nonneg
      (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2)]

private theorem inverse_time_clock_hasDeriv {a s : ℝ} (ha : -1 < a) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => Real.sqrt (2 * (a + 1) * r))
      ((a + 1) / Real.sqrt (2 * (a + 1) * s)) s := by
  have ha1 : 0 < a + 1 := by linarith
  have hrad : 0 < 2 * (a + 1) * s := by positivity
  have hlinear : HasDerivAt (fun r : ℝ => 2 * (a + 1) * r) (2 * (a + 1)) s := by
    convert (hasDerivAt_id s).const_mul (2 * (a + 1)) using 1
    all_goals ring_nf
  have hsqrt := (Real.hasDerivAt_sqrt hrad.ne').comp s hlinear
  convert hsqrt using 1
  field_simp [Real.sq_sqrt hrad.le]

/-- A uniform `1 / (alpha n - 1)` displacement estimate implies pointwise convergence. -/
theorem inverse_time_compact_rate_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x0 : H) (alpha : ℕ → ℝ)
    (halpha_tendsto : Filter.Tendsto alpha Filter.atTop Filter.atTop)
    (x : ℕ → H) (C : ℝ) (hC : ∀ n, ‖x n - x0‖ ≤ C / (alpha n - 1)) :
    Filter.Tendsto x Filter.atTop (nhds x0) := by
  have hden : Filter.Tendsto (fun n => alpha n - 1) Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using halpha_tendsto.atTop_add
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (-1 : ℝ))
        Filter.atTop (nhds (-1 : ℝ)))
  have hupper : Filter.Tendsto (fun n => C / (alpha n - 1)) Filter.atTop (nhds 0) :=
    hden.const_div_atTop C
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) hC hupper)

/-- The supplied Hessian is the Fréchet derivative of the supplied gradient. -/
private theorem smooth_convex_problem_gradient_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (z : H) :
    HasFDerivAt P.gradient (P.hessian z) z := by
  have hdiff : Differentiable ℝ P.f :=
    P.twiceContinuouslyDifferentiable.differentiable (by norm_num)
  have hgradAt : ∀ u : H, HasGradientAt P.f (P.gradient u) u := by
    intro u
    have hcanonical := (hdiff u).hasGradientAt
    have heq : ∇ P.f u = P.gradient u := by
      apply ext_inner_right ℝ
      intro v
      have hline := hcanonical.hasFDerivAt.hasLineDerivAt v
      have hgiven := P.gradientIsDerivative u v
      have hv := hline.unique hgiven
      simpa [HasLineDerivAt, real_inner_comm] using hv
    simpa [heq] using hcanonical
  have hfderivC1 : ContDiff ℝ 1 (fderiv ℝ P.f) := by
    have h2 : ContDiff ℝ ((1 : ℕ∞) + 1) P.f := by
      norm_num
      exact P.twiceContinuouslyDifferentiable
    exact (contDiff_succ_iff_fderiv.1 h2).2.2
  have hgradC1 : ContDiff ℝ 1 P.gradient := by
    have h := ContDiff.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap) hfderivC1
    rw [← gradient_eq hgradAt]
    simpa [gradient, Function.comp_def] using h
  let A := fderiv ℝ P.gradient z
  have hA : HasFDerivAt P.gradient A z := hgradC1.differentiable_one z |>.hasFDerivAt
  have hAeq : A = P.hessian z := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hA.hasLineDerivAt v).unique (P.hessianIsDerivative z v)
  simpa [A, hAeq] using hA

private theorem smooth_convex_problem_gradient_monotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : SmoothConvexProblem H)
    (u v : H) :
    0 ≤ inner ℝ (P.gradient u - P.gradient v) (u - v) := by
  have hsupport : ∀ a b : H, P.f a - P.f b ≤ inner ℝ (P.gradient a) (a - b) := by
    intro a b
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap b a
    have hl : HasDerivAt l (a - b) 1 := by
      convert ((hasDerivAt_id (𝕜 := ℝ) 1).smul_const (a - b)).add_const b using 1
      all_goals simp
    have hc : ConvexOn ℝ Set.univ (P.f ∘ l) := by
      simpa [l] using P.convex.comp_affineMap (AffineMap.lineMap b a)
    have hd : HasDerivAt (P.f ∘ l) (inner ℝ (P.gradient a) (a - b)) 1 := by
      have hshift : HasDerivAt (fun r : ℝ => r - 1) 1 1 :=
        (hasDerivAt_id 1).sub_const 1
      have ha0 : HasDerivAt (fun r : ℝ => P.f (a + r • (a - b)))
          (inner ℝ (P.gradient a) (a - b)) (1 - 1) := by
        norm_num
        exact P.gradientIsDerivative a (a - b)
      have h := ha0.scomp (h := fun r : ℝ => r - 1) 1 hshift
      have hfun : (P.f ∘ l) = fun r : ℝ => P.f (a + (r - 1) • (a - b)) := by
        funext r
        change P.f (AffineMap.lineMap b a r) = P.f (a + (r - 1) • (a - b))
        rw [AffineMap.lineMap_apply_module]
        congr 1
        module
      rw [hfun]
      simpa using h
    have hs := hc.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
      (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hd
    simpa [slope_def_field, l, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using hs
  have huv := hsupport u v
  have hvu := hsupport v u
  rw [show v - u = -(u - v) by abel, inner_neg_right] at hvu
  have hsum : 0 ≤ inner ℝ (P.gradient u) (u - v) - inner ℝ (P.gradient v) (u - v) := by
    linarith
  calc
    0 ≤ inner ℝ (P.gradient u) (u - v) - inner ℝ (P.gradient v) (u - v) := hsum
    _ = inner ℝ (P.gradient u - P.gradient v) (u - v) := by rw [inner_sub_left]

private theorem trajectory_displacement_le_speed_mul {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x v : ℝ → H) {r s M : ℝ} (hrs : r ≤ s)
    (hderiv : ∀ u, r ≤ u → u ≤ s → HasDerivAt x (v u) u)
    (hspeed : ∀ u, r ≤ u → u ≤ s → ‖v u‖ ≤ M) :
    ‖x s - x r‖ ≤ M * (s - r) := by
  have hcont : ContinuousOn x (Set.Icc r s) := by
    intro u hu
    exact (hderiv u hu.1 hu.2).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ x (Set.Ioo r s) := by
    intro u hu
    exact (hderiv u hu.1.le hu.2.le).differentiableAt.differentiableWithinAt
  have hbound : ∀ᵐ u : ℝ, u ∈ Set.Ioo r s → ‖deriv x u‖ ≤ M := by
    filter_upwards [] with u hu
    simpa [(hderiv u hu.1.le hu.2.le).deriv] using hspeed u hu.1.le hu.2.le
  calc
    ‖x s - x r‖ ≤ ∫ u in r..s, M :=
      norm_sub_le_integral_of_norm_deriv_le_of_le hrs hcont hdiff hbound intervalIntegrable_const
    _ = M * (s - r) := by simp [mul_comm]

/-- Chain rule for the gradient along a classical trajectory. -/
private theorem smooth_convex_problem_trajectory_gradient_chain {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x v : ℝ → H) (t : ℝ) (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => P.gradient (x s)) (P.hessian (x t) (v t)) t := by
  simpa [Function.comp_def] using
    (smooth_convex_problem_gradient_fderiv P (x t)).comp_hasDerivAt t hx

/-- Multiplying DIN-AVD by time turns Hessian damping into an exact derivative. -/
private theorem din_avd_initial_modulation_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H)
    (t0 a beta0 : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 a (fun s => beta0 * (a + 1) / s)
      (fun _ => 1) x0 x1) (ht0 : 0 < t0) (t : ℝ) (ht : t0 ≤ t) :
    HasDerivAt (fun s =>
      (a - 1) • (X.trajectory.x s - x0) + s • X.trajectory.velocity s +
        (beta0 * (a + 1)) • (P.gradient (X.trajectory.x s) - P.gradient x0))
      (-t • P.gradient (X.trajectory.x t)) t := by
  have hx := X.trajectory.positionDerivative t ht
  have hv := X.trajectory.velocityDerivative t ht
  have hg := smooth_convex_problem_trajectory_gradient_chain P X.trajectory.x
    X.trajectory.velocity t hx
  have hraw := (((hx.sub_const x0).const_smul (a - 1)).add
    ((hasDerivAt_id t).smul hv)).add
      ((hg.sub_const (P.gradient x0)).const_smul (beta0 * (a + 1)))
  have htpos : 0 < t := ht0.trans_le ht
  have htne : t ≠ 0 := htpos.ne'
  have hta : t * (a * t⁻¹) = a := by field_simp
  have htb : t * (beta0 * (a + 1) * t⁻¹) = beta0 * (a + 1) := by field_simp
  have hode : X.trajectory.acceleration t + (a / t) • X.trajectory.velocity t +
      (beta0 * (a + 1) / t) •
        P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
      P.gradient (X.trajectory.x t) = 0 := by
    simpa only [DinAvdTrajectory, one_smul, add_assoc] using X.trajectory.satisfies t ht
  convert hraw using 1
  apply eq_of_sub_eq_zero
  calc
    _ = -t • (X.trajectory.acceleration t + (a / t) • X.trajectory.velocity t +
        (beta0 * (a + 1) / t) •
          P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
        P.gradient (X.trajectory.x t)) := by
          simp only [smul_add, smul_smul]
          simp [div_eq_mul_inv]
          rw [hta, htb]
          module
    _ = 0 := by rw [hode]; simp

/-- Proposition 7.1: large damping keeps the DIN-AVD trajectory close to its initial point. -/
theorem inverse_time_damping_stays_near_initial_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (alpha : ℕ → ℝ)
    (X : ∀ n, DinAvdTrajectory H P t0 (alpha n)
      (fun t => beta0 * (alpha n + 1) / t) (fun _ => 1) x0 x1)
    (halpha : ∀ n, 3 ≤ alpha n) (halpha_tendsto : Filter.Tendsto alpha Filter.atTop Filter.atTop)
    (ht0 : 0 < t0) (hbeta0 : 0 < beta0) :
    (∀ t, t0 ≤ t → Filter.Tendsto (fun n => (X n).trajectory.x t) Filter.atTop (nhds x0)) ∧
    ∀ T, t0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t0 ≤ t → t ≤ T →
      ‖(X n).trajectory.x t - x0‖ ≤ C / (alpha n - 1) := by
  have hcompact : ∀ T, t0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ n t,
      t0 ≤ t → t ≤ T → ‖(X n).trajectory.x t - x0‖ ≤ C / (alpha n - 1) := by
    have hmod : ∀ n t, t0 ≤ t →
        HasDerivAt (fun s =>
          (alpha n - 1) • ((X n).trajectory.x s - x0) +
            s • (X n).trajectory.velocity s +
            (beta0 * (alpha n + 1)) •
              (P.gradient ((X n).trajectory.x s) - P.gradient x0))
          (-t • P.gradient ((X n).trajectory.x t)) t := by
      intro n t ht
      exact din_avd_initial_modulation_hasDerivAt P t0 (alpha n) beta0 x0 x1 (X n) ht0 t ht
    intro T hT
    let V : ℝ := Real.sqrt (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2)
    let R : ℝ := V * (T - t0)
    have hV : 0 ≤ V := Real.sqrt_nonneg _
    have hR : 0 ≤ R := mul_nonneg hV (by linarith)
    have hvel : ∀ n t, t0 ≤ t → ‖(X n).trajectory.velocity t‖ ≤ V := by
      intro n t ht
      exact din_avd_velocity_bound P t0 (alpha n) beta0 x0 x1 (X n) ht0
        (by linarith [halpha n]) hbeta0.le t ht
    have hpos : ∀ n t, t0 ≤ t → t ≤ T → ‖(X n).trajectory.x t - x0‖ ≤ R := by
      intro n t ht hTt
      have hd := trajectory_displacement_le_speed_mul (X n).trajectory.x
        (X n).trajectory.velocity ht
        (fun u hu0 huT => (X n).trajectory.positionDerivative u hu0)
        (fun u hu0 huT => hvel n u hu0)
      rw [(X n).trajectory.initialPosition] at hd
      calc
        ‖(X n).trajectory.x t - x0‖ ≤ V * (t - t0) := hd
        _ ≤ V * (T - t0) := mul_le_mul_of_nonneg_left (by linarith) hV
        _ = R := rfl
    let K : Set H := Metric.closedBall x0 R
    have hK : Bornology.IsBounded K := by
      simpa [K] using (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall x0 R))
    obtain ⟨L, hL, hLip⟩ := P.gradientLipschitzOnBounded K hK
    let G : ℝ := L * R + ‖P.gradient x0‖
    have hG : 0 ≤ G := by dsimp [G]; positivity
    have hgrad : ∀ n t, t0 ≤ t → t ≤ T → ‖P.gradient ((X n).trajectory.x t)‖ ≤ G := by
      intro n t ht hTt
      have hxK : (X n).trajectory.x t ∈ K := by
        rw [Metric.mem_closedBall]
        simpa [dist_eq_norm] using hpos n t ht hTt
      have hx0K : x0 ∈ K := by simp [K, hR]
      have hdiff := hLip hxK hx0K
      calc
        ‖P.gradient ((X n).trajectory.x t)‖ =
            ‖(P.gradient ((X n).trajectory.x t) - P.gradient x0) + P.gradient x0‖ := by
              congr 1; abel
        _ ≤ ‖P.gradient ((X n).trajectory.x t) - P.gradient x0‖ + ‖P.gradient x0‖ := norm_add_le _ _
        _ ≤ G := by
          have hLR : L * ‖(X n).trajectory.x t - x0‖ ≤ L * R :=
            mul_le_mul_of_nonneg_left (hpos n t ht hTt) hL
          dsimp [G]
          linarith
    let Q : ℕ → ℝ → H := fun n s =>
      (alpha n - 1) • ((X n).trajectory.x s - x0) +
        s • (X n).trajectory.velocity s +
        (beta0 * (alpha n + 1)) •
          (P.gradient ((X n).trajectory.x s) - P.gradient x0)
    let B : ℝ := T * G
    have hB : 0 ≤ B := mul_nonneg (by linarith) hG
    have hQdisp : ∀ n t, t0 ≤ t → t ≤ T → ‖Q n t - Q n t0‖ ≤ B * (t - t0) := by
      intro n t ht hTt
      apply trajectory_displacement_le_speed_mul (Q n)
        (fun s => -s • P.gradient ((X n).trajectory.x s)) ht
      · intro u hu0 huT
        simpa [Q] using hmod n u hu0
      · intro u hu0 huT
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (ht0.trans_le hu0).le]
        calc
          u * ‖P.gradient ((X n).trajectory.x u)‖ ≤ T * G :=
            mul_le_mul (by linarith) (hgrad n u hu0 (huT.trans hTt)) (norm_nonneg _) (by linarith)
          _ = B := rfl
    let Qbound : ℝ := t0 * ‖x1‖ + B * (T - t0)
    have hQbound : ∀ n t, t0 ≤ t → t ≤ T → ‖Q n t‖ ≤ Qbound := by
      intro n t ht hTt
      have hinit : Q n t0 = t0 • x1 := by
        simp [Q, (X n).trajectory.initialPosition, (X n).trajectory.initialVelocity]
      have hd := hQdisp n t ht hTt
      rw [hinit] at hd
      calc
        ‖Q n t‖ = ‖(Q n t - t0 • x1) + t0 • x1‖ := by congr 1; abel
        _ ≤ ‖Q n t - t0 • x1‖ + ‖t0 • x1‖ := norm_add_le _ _
        _ ≤ B * (t - t0) + t0 * ‖x1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0.le]
          linarith
        _ ≤ Qbound := by
          have hBT : B * (t - t0) ≤ B * (T - t0) :=
            mul_le_mul_of_nonneg_left (by linarith) hB
          dsimp [Qbound]
          linarith
    have hQnonneg : 0 ≤ Qbound := by
      dsimp [Qbound]
      exact add_nonneg (mul_nonneg ht0.le (norm_nonneg _))
        (mul_nonneg hB (by linarith))
    have hTV : 0 ≤ T * V := mul_nonneg (by linarith) hV
    refine ⟨Qbound + T * V, add_nonneg hQnonneg hTV, ?_⟩
    intro n t ht hTt
    let d : H := (X n).trajectory.x t - x0
    let a : ℝ := alpha n
    have ha : 0 < a - 1 := by dsimp [a]; linarith [halpha n]
    have hdnonneg : 0 ≤ ‖d‖ := norm_nonneg _
    have hmono : 0 ≤ inner ℝ (P.gradient ((X n).trajectory.x t) - P.gradient x0) d := by
      simpa [d] using smooth_convex_problem_gradient_monotone P ((X n).trajectory.x t) x0
    have hq := hQbound n t ht hTt
    have hv := hvel n t ht
    have hinner : (a - 1) * ‖d‖ ^ 2 ≤ (Qbound + T * V) * ‖d‖ := by
      change (alpha n - 1) * ‖d‖ ^ 2 ≤ (Qbound + T * V) * ‖d‖
      have hqinner : inner ℝ (Q n t) d ≤ Qbound * ‖d‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq hdnonneg)
      have hvinner : inner ℝ (t • (X n).trajectory.velocity t) d ≤ T * V * ‖d‖ := by
        rw [inner_smul_left]
        calc
          t * inner ℝ ((X n).trajectory.velocity t) d ≤ t * (‖(X n).trajectory.velocity t‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (ht0.trans_le ht).le
          _ ≤ T * (V * ‖d‖) := by
            calc
              t * (‖(X n).trajectory.velocity t‖ * ‖d‖) ≤ t * (V * ‖d‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hdnonneg)
                  (by linarith)
              _ ≤ T * (V * ‖d‖) :=
                mul_le_mul_of_nonneg_right hTt (mul_nonneg hV hdnonneg)
          _ = T * V * ‖d‖ := by ring
      have hcoef : 0 ≤ beta0 * (alpha n + 1) :=
        mul_nonneg hbeta0.le (by linarith [halpha n])
      have hqinner' : (alpha n - 1) * ‖d‖ ^ 2 +
          inner ℝ (t • (X n).trajectory.velocity t) d +
          inner ℝ ((beta0 * (alpha n + 1)) •
            (P.gradient ((X n).trajectory.x t) - P.gradient x0)) d ≤ Qbound * ‖d‖ := by
        simpa [Q, d, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq] using hqinner
      have hgradterm : 0 ≤ inner ℝ ((beta0 * (alpha n + 1)) •
          (P.gradient ((X n).trajectory.x t) - P.gradient x0)) d := by
        rw [inner_smul_left]
        exact mul_nonneg hcoef hmono
      have hmain : (alpha n - 1) * ‖d‖ ^ 2 ≤
          Qbound * ‖d‖ - inner ℝ (t • (X n).trajectory.velocity t) d := by
        linarith [hqinner', hgradterm]
      have hvelnorm : ‖t • (X n).trajectory.velocity t‖ * ‖d‖ ≤ T * V * ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht0.trans_le ht).le]
        calc
          t * ‖(X n).trajectory.velocity t‖ * ‖d‖ =
              t * (‖(X n).trajectory.velocity t‖ * ‖d‖) := by ring
          _ ≤ T * (V * ‖d‖) := by
            calc
              t * (‖(X n).trajectory.velocity t‖ * ‖d‖) ≤ t * (V * ‖d‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hdnonneg)
                  (by linarith)
              _ ≤ T * (V * ‖d‖) :=
                mul_le_mul_of_nonneg_right hTt (mul_nonneg hV hdnonneg)
          _ = T * V * ‖d‖ := by ring
      have hvellower : -(T * V * ‖d‖) ≤ inner ℝ (t • (X n).trajectory.velocity t) d := by
        exact neg_le_of_abs_le ((abs_real_inner_le_norm _ _).trans hvelnorm)
      linarith
    by_cases hz : ‖d‖ = 0
    · change ‖d‖ ≤ (Qbound + T * V) / (a - 1)
      rw [hz]
      exact div_nonneg (add_nonneg hQnonneg hTV) ha.le
    · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne hdnonneg (Ne.symm hz)
      change ‖d‖ ≤ (Qbound + T * V) / (a - 1)
      apply (le_div_iff₀ ha).mpr
      nlinarith
  constructor
  · intro t ht
    let T : ℝ := max (t0 + 1) t
    have hT : t0 < T := by
      dsimp [T]
      linarith [le_max_left (t0 + 1) t]
    obtain ⟨C, hCnonneg, hC⟩ := hcompact T hT
    apply inverse_time_compact_rate_tendsto x0 alpha halpha_tendsto
      (fun n => (X n).trajectory.x t) C
    intro n
    exact hC n t ht (le_max_right _ _)
  · exact hcompact
