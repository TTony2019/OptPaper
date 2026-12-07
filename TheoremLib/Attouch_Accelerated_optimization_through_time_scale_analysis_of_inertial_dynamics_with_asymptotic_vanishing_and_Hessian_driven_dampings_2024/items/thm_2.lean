import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.thm_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_thm_2

namespace Attouch2024

/-- Identify the supplied directional gradient with the Fréchet derivative. -/
private theorem objective_hasFDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x : H) :
    HasFDerivAt P.f (innerSL ℝ (P.gradient x)) x := by
  have hf := (P.continuouslyDifferentiable.differentiable (by norm_num) x).hasFDerivAt
  have heq : fderiv ℝ P.f x = innerSL ℝ (P.gradient x) := by
    ext v
    exact (hf.hasLineDerivAt v).unique (P.gradientIsDerivative x v)
  rw [← heq]
  exact hf

/-- C² regularity of the objective gives C¹ regularity of its supplied gradient. -/
private theorem gradient_contDiff_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) : ContDiff ℝ 1 P.gradient := by
  have heq : P.gradient = fun x =>
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ P.f x) := by
    funext x
    exact (HasGradientAt.gradient
      (hasGradientAt_iff_hasFDerivAt.mpr (objective_hasFDerivAt P x))).symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp
    (P.twiceContinuouslyDifferentiable.fderiv_right (by norm_num))

/-- Identify the supplied Hessian without adding an operator continuity assumption. -/
private theorem gradient_hasFDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x : H) :
    HasFDerivAt P.gradient (P.hessian x) x := by
  have hg := ((gradient_contDiff_one P).differentiable (by norm_num) x).hasFDerivAt
  have heq : fderiv ℝ P.gradient x = P.hessian x := by
    ext v
    exact (hg.hasLineDerivAt v).unique (P.hessianIsDerivative x v)
  rw [← heq]
  exact hg

/-- The initial rescaled time is positive and the square-root clock stays in the
original trajectory's domain, including at the initial point. -/
private theorem rescaling_clock_geometry (t0 alpha : ℝ) (ht0 : 0 < t0)
    (h3 : 3 ≤ alpha) (ha : -1 < alpha) :
    let r := rescalingStart t0 alpha ha
    0 < r ∧ r ≤ t0 ^ 2 / 8 ∧
      Real.sqrt (2 * (alpha + 1) * r) = t0 ∧
      ∀ s, r ≤ s → 0 < s ∧ t0 ≤ Real.sqrt (2 * (alpha + 1) * s) ∧
        0 < Real.sqrt (2 * (alpha + 1) * s) ∧
        Real.sqrt (2 * (alpha + 1) * s) ^ 2 = 2 * (alpha + 1) * s := by
  dsimp only
  have hA : 0 < alpha + 1 := by linarith
  have hr : 0 < rescalingStart t0 alpha ha := by
    unfold rescalingStart
    positivity
  have heq : 2 * (alpha + 1) * rescalingStart t0 alpha ha = t0 ^ 2 := by
    unfold rescalingStart
    field_simp
  have hstart : Real.sqrt (2 * (alpha + 1) * rescalingStart t0 alpha ha) = t0 := by
    rw [heq, Real.sqrt_sq_eq_abs, abs_of_pos ht0]
  refine ⟨hr, ?_, hstart, ?_⟩
  · unfold rescalingStart
    exact div_le_div_of_nonneg_left (sq_nonneg t0) (by norm_num) (by linarith)
  · intro s hs
    have hspos : 0 < s := hr.trans_le hs
    have hdom : t0 ≤ Real.sqrt (2 * (alpha + 1) * s) := by
      rw [← hstart]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by positivity))
    exact ⟨hspos, hdom, ht0.trans_le hdom, Real.sq_sqrt (by positivity)⟩

/-- Full derivatives of the clock and its velocity coefficient. -/
private theorem rescaling_clock_derivatives (t0 alpha s : ℝ) (ht0 : 0 < t0)
    (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (hs : rescalingStart t0 alpha ha ≤ s) :
    HasDerivAt (fun u : ℝ => Real.sqrt (2 * (alpha + 1) * u))
      ((alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) s ∧
    HasDerivAt (fun u : ℝ => (alpha + 1) / Real.sqrt (2 * (alpha + 1) * u))
      (-((alpha + 1) ^ 2 / Real.sqrt (2 * (alpha + 1) * s) ^ 3)) s := by
  have hgeom := (rescaling_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs
  have htau := hgeom.2.2.1
  have hspos : 0 < s := hgeom.1
  have harg : 2 * (alpha + 1) * s ≠ 0 := by
    have hA : 0 < alpha + 1 := by linarith
    positivity
  have hd := (Real.hasDerivAt_sqrt harg).comp s
    ((hasDerivAt_id s).const_mul (2 * (alpha + 1)))
  have hd' : HasDerivAt (fun u : ℝ => Real.sqrt (2 * (alpha + 1) * u))
      ((alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) s := by
    convert hd using 1 <;> dsimp only [Function.comp_def]
    field_simp
  refine ⟨hd', ?_⟩
  have hk := (hasDerivAt_const s (alpha + 1)).div hd' htau.ne'
  convert hk using 1 <;> dsimp only [Pi.div_apply]
  field_simp
  <;> ring

/-- Explicit full velocity and acceleration witnesses for the rescaled curve.
These are full derivatives even at the initial rescaled time. -/
private theorem rescaled_full_derivative_witnesses {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let tau := fun s : ℝ => Real.sqrt (2 * (alpha + 1) * s)
    let y := fun s => X.trajectory.x (tau s)
    let v := fun s => ((alpha + 1) / tau s) • X.trajectory.velocity (tau s)
    let w := fun s => (-((alpha + 1) ^ 2 / (tau s) ^ 3)) •
        X.trajectory.velocity (tau s) +
      ((alpha + 1) / tau s) ^ 2 • X.trajectory.acceleration (tau s)
    ∀ s, rescalingStart t0 alpha ha ≤ s →
      HasDerivAt y (v s) s ∧ HasDerivAt v (w s) s := by
  dsimp only
  intro s hs
  have hdom := ((rescaling_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs).2.1
  obtain ⟨htau, hk⟩ := rescaling_clock_derivatives t0 alpha s ht0 h3 ha hs
  constructor
  · exact (X.trajectory.positionDerivative _ hdom).scomp s htau
  · have hv := (X.trajectory.velocityDerivative _ hdom).scomp s htau
    convert hk.smul hv using 1 <;> dsimp only [Pi.smul_apply]
    simp only [smul_smul, Function.comp_def, pow_two]
    exact add_comm _ _

/-- Identify both within derivatives with the explicit witnesses. The second
identity uses congruence on the half-line rather than a full endpoint derivative
of the ambient `derivWithin` function. -/
private theorem rescaled_within_derivative_witnesses {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let tau := fun s : ℝ => Real.sqrt (2 * (alpha + 1) * s)
    let y := fun s => X.trajectory.x (tau s)
    let v := fun s => ((alpha + 1) / tau s) • X.trajectory.velocity (tau s)
    let w := fun s => (-((alpha + 1) ^ 2 / (tau s) ^ 3)) •
        X.trajectory.velocity (tau s) +
      ((alpha + 1) / tau s) ^ 2 • X.trajectory.acceleration (tau s)
    let dy := derivWithin y (Set.Ici r)
    let ddy := derivWithin dy (Set.Ici r)
    ∀ s, r ≤ s → dy s = v s ∧ ddy s = w s ∧
      HasDerivWithinAt y (dy s) (Set.Ici r) s ∧
      HasDerivWithinAt dy (ddy s) (Set.Ici r) s := by
  dsimp only
  have hfull := rescaled_full_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X
  have hv := fun s hs => (hfull s hs).1.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Ici (rescalingStart t0 alpha ha)) s hs)
  intro s hs
  have hw : HasDerivWithinAt
      (derivWithin (fun u => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * u)))
        (Set.Ici (rescalingStart t0 alpha ha)))
      (-((alpha + 1) ^ 2 / Real.sqrt (2 * (alpha + 1) * s) ^ 3) •
          X.trajectory.velocity (Real.sqrt (2 * (alpha + 1) * s)) +
        ((alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) ^ 2 •
          X.trajectory.acceleration (Real.sqrt (2 * (alpha + 1) * s)))
      (Set.Ici (rescalingStart t0 alpha ha)) s :=
    (hfull s hs).2.hasDerivWithinAt.congr
      (fun u hu => hv u hu) (hv s hs)
  have hw' := hw.derivWithin
    ((uniqueDiffOn_Ici (rescalingStart t0 alpha ha)) s hs)
  exact ⟨hv s hs, hw', by rw [hv s hs]; exact (hfull s hs).1.hasDerivWithinAt,
    by rw [hw']; exact hw⟩

/-- The rescaled Cauchy data follow from the original Cauchy data, including
identification of the right derivative at the initial rescaled time. -/
private theorem rescaled_cauchy_data {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let dy := derivWithin y (Set.Ici r)
    y r = x0 ∧ dy r = ((alpha + 1) / t0) • x1 := by
  dsimp only
  have hstart := (rescaling_clock_geometry t0 alpha ht0 h3 ha).2.2.1
  have hv := (rescaled_within_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X
    (rescalingStart t0 alpha ha) le_rfl).1
  constructor
  · rw [hstart, X.trajectory.initialPosition]
  · rw [hv]
    dsimp only
    rw [hstart, X.trajectory.initialVelocity]

/-- Equation (28), using exactly the within derivatives of the public statement. -/
private theorem rescaled_equation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let dy := derivWithin y (Set.Ici r)
    let ddy := derivWithin dy (Set.Ici r)
    ∀ s, r ≤ s →
      (2 * s / (alpha + 1)) • ddy s + dy s +
        (2 * s / (alpha + 1)) • P.hessian (y s) (dy s) +
          P.gradient (y s) = 0 := by
  dsimp only
  intro s hs
  let tau := Real.sqrt (2 * (alpha + 1) * s)
  let k := (alpha + 1) / tau
  let m := 2 * s / (alpha + 1)
  have hg := (rescaling_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs
  have htau : 0 < tau := hg.2.2.1
  have hsquare : tau ^ 2 = 2 * (alpha + 1) * s := hg.2.2.2
  have hA : alpha + 1 ≠ 0 := by linarith
  have h1 : m * k ^ 2 = 1 := by
    dsimp [m, k]
    field_simp
    nlinarith [hsquare]
  have h2 : m * (-((alpha + 1) ^ 2 / tau ^ 3)) + k = alpha / tau := by
    dsimp [m, k]
    field_simp
    nlinarith [hsquare]
  have hbeta : m * k = tau / (alpha + 1) := by
    dsimp [m, k]
    field_simp
    nlinarith [hsquare]
  have hw := rescaled_within_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X s hs
  rw [hw.2.1, hw.1]
  change m • (-((alpha + 1) ^ 2 / tau ^ 3) • X.trajectory.velocity tau +
      k ^ 2 • X.trajectory.acceleration tau) + k • X.trajectory.velocity tau +
      m • P.hessian (X.trajectory.x tau) (k • X.trajectory.velocity tau) +
      P.gradient (X.trajectory.x tau) = 0
  calc
    _ = (m * (-((alpha + 1) ^ 2 / tau ^ 3)) + k) • X.trajectory.velocity tau +
        (m * k ^ 2) • X.trajectory.acceleration tau +
        (m * k) • P.hessian (X.trajectory.x tau) (X.trajectory.velocity tau) +
        P.gradient (X.trajectory.x tau) := by
      simp only [map_smul, smul_add, smul_smul]
      module
    _ = X.trajectory.acceleration tau +
        ((alpha / tau) • X.trajectory.velocity tau +
          (tau / (alpha + 1)) • P.hessian (X.trajectory.x tau) (X.trajectory.velocity tau) +
          P.gradient (X.trajectory.x tau)) := by
      rw [h1, h2, hbeta, one_smul]
      module
    _ = 0 := by simpa only [one_smul] using X.trajectory.satisfies tau hg.2.1

/-- Endpoint form of the paper's fixed explicit perturbation constant.
Proof obligation: positive-base real-power normalization. -/
private theorem perturbation_constant_endpoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha) :
    let r := rescalingStart t0 alpha ha
    let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
      (alpha + 1) ^ ((alpha - 1) / 2))) •
        (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
    c = r ^ ((alpha + 1) / 2) •
      (((alpha + 1) / t0) • x1 + P.gradient x0) := by
  dsimp only
  have hA : 0 < alpha + 1 := by linarith
  have htwo : 0 < (2 : ℝ) ^ ((alpha + 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 0 < (alpha + 1) ^ ((alpha - 1) / 2) := Real.rpow_pos_of_pos hA _
  have ht : t0 ^ (alpha + 1) = t0 ^ alpha * t0 := by
    rw [Real.rpow_add ht0, Real.rpow_one]
  have hAp : (alpha + 1) ^ ((alpha + 1) / 2) =
      (alpha + 1) ^ ((alpha - 1) / 2) * (alpha + 1) := by
    rw [show (alpha + 1) / 2 = (alpha - 1) / 2 + 1 by ring,
      Real.rpow_add hA, Real.rpow_one]
  have hr : (rescalingStart t0 alpha ha) ^ ((alpha + 1) / 2) =
      t0 ^ (alpha + 1) /
        ((2 : ℝ) ^ ((alpha + 1) / 2) * (alpha + 1) ^ ((alpha + 1) / 2)) := by
    unfold rescalingStart
    rw [Real.div_rpow (sq_nonneg t0) (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hA.le]
    congr 1
    rw [← Real.rpow_natCast t0 2, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  rw [hr, hAp, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    rw [ht]
    field_simp
  · congr 1
    field_simp

/-- Integrating-factor step in (31): the weighted defect has zero within
 derivative, including the initial point. No full endpoint derivative of `dy`
 is asserted. Proof obligation: product and Hessian chain rules plus (28). -/
private theorem rescaled_weighted_defect_derivative {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let dy := derivWithin y (Set.Ici r)
    ∀ s, r ≤ s → HasDerivWithinAt
      (fun u => u ^ ((alpha + 1) / 2) • (dy u + P.gradient (y u)))
      0 (Set.Ici r) s := by
  let r := rescalingStart t0 alpha ha
  let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let dy := derivWithin y (Set.Ici r)
  let ddy := derivWithin dy (Set.Ici r)
  let p := (alpha + 1) / 2
  change ∀ s, r ≤ s → HasDerivWithinAt
    (fun u => u ^ p • (dy u + P.gradient (y u))) 0 (Set.Ici r) s
  intro s hs
  have hspos : 0 < s :=
    ((rescaling_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs).1
  have hw := rescaled_within_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X s hs
  have hy : HasDerivWithinAt y (dy s) (Set.Ici r) s := hw.2.2.1
  have hdy : HasDerivWithinAt dy (ddy s) (Set.Ici r) s := hw.2.2.2
  have hg : HasDerivWithinAt (fun u => P.gradient (y u))
      (P.hessian (y s) (dy s)) (Set.Ici r) s :=
    (gradient_hasFDerivAt P (y s)).comp_hasDerivWithinAt s hy
  have hp : HasDerivWithinAt (fun u : ℝ => u ^ p)
      (p * s ^ (p - 1)) (Set.Ici r) s :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hspos.ne')).hasDerivWithinAt
  have hd := hp.smul (hdy.add hg)
  have heq : (2 * s / (alpha + 1)) • ddy s + dy s +
      (2 * s / (alpha + 1)) • P.hessian (y s) (dy s) + P.gradient (y s) = 0 :=
    rescaled_equation P t0 alpha x0 x1 ht0 h3 ha X s hs
  have hA : alpha + 1 ≠ 0 := by linarith
  have hcoef : (p * s ^ (p - 1)) * (2 * s / (alpha + 1)) = s ^ p := by
    rw [Real.rpow_sub hspos, Real.rpow_one]
    dsimp only [p]
    field_simp
  have hzero : s ^ p • (ddy s + P.hessian (y s) (dy s)) +
      (p * s ^ (p - 1)) • (dy s + P.gradient (y s)) = 0 := by
    calc
      _ = (p * s ^ (p - 1)) •
          ((2 * s / (alpha + 1)) • ddy s + dy s +
            (2 * s / (alpha + 1)) • P.hessian (y s) (dy s) + P.gradient (y s)) := by
        simp only [smul_add, smul_smul, hcoef]
        module
      _ = 0 := by rw [heq, smul_zero]
  simpa only [Pi.smul_apply, Pi.add_apply, hzero] using hd

/-- Constancy of the weighted defect on the entire rescaled half-line.
Proof obligation: convex zero-derivative principle and derived Cauchy data. -/
private theorem rescaled_weighted_defect_constant {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let dy := derivWithin y (Set.Ici r)
    ∀ s, r ≤ s →
      s ^ ((alpha + 1) / 2) • (dy s + P.gradient (y s)) =
        r ^ ((alpha + 1) / 2) •
          (((alpha + 1) / t0) • x1 + P.gradient x0) := by
  let r := rescalingStart t0 alpha ha
  let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let dy := derivWithin y (Set.Ici r)
  let F := fun s => s ^ ((alpha + 1) / 2) • (dy s + P.gradient (y s))
  have hd : ∀ s, r ≤ s → HasDerivWithinAt F 0 (Set.Ici r) s :=
    rescaled_weighted_defect_derivative P t0 alpha x0 x1 ht0 h3 ha X
  have hdiff : DifferentiableOn ℝ F (Set.Ici r) :=
    fun s hs => (hd s hs).differentiableWithinAt
  have hzero : ∀ s ∈ Set.Ici r, fderivWithin ℝ F (Set.Ici r) s = 0 := by
    intro s hs
    simpa using (hd s hs).hasFDerivWithinAt.fderivWithin
      ((uniqueDiffOn_Ici r) s hs)
  have hcauchy := rescaled_cauchy_data P t0 alpha x0 x1 ht0 h3 ha X
  change y r = x0 ∧ dy r = ((alpha + 1) / t0) • x1 at hcauchy
  change ∀ s, r ≤ s → F s = r ^ ((alpha + 1) / 2) •
    (((alpha + 1) / t0) • x1 + P.gradient x0)
  intro s hs
  calc
    F s = F r := (convex_Ici r).is_const_of_fderivWithin_eq_zero
      hdiff hzero hs (show r ∈ Set.Ici r from le_refl r)
    _ = _ := by dsimp only [F]; rw [hcauchy.1, hcauchy.2]

/-- Equation (30) with the exact constant in the public statement.
Proof obligation: divide the constant weighted defect by the positive power. -/
private theorem rescaled_perturbation_identity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let dy := derivWithin y (Set.Ici r)
    let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
      (alpha + 1) ^ ((alpha - 1) / 2))) •
        (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
    ∀ s, r ≤ s → dy s + P.gradient (y s) = s ^ (-(alpha + 1) / 2) • c := by
  let r := rescalingStart t0 alpha ha
  let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let dy := derivWithin y (Set.Ici r)
  let p := (alpha + 1) / 2
  let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
    (alpha + 1) ^ ((alpha - 1) / 2))) •
      (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
  change ∀ s, r ≤ s → dy s + P.gradient (y s) = s ^ (-(alpha + 1) / 2) • c
  intro s hs
  have hspos : 0 < s :=
    ((rescaling_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs).1
  have hpow : s ^ p ≠ 0 := (Real.rpow_pos_of_pos hspos p).ne'
  have hconstant := rescaled_weighted_defect_constant P t0 alpha x0 x1 ht0 h3 ha X s hs
  have hendpoint := perturbation_constant_endpoint P t0 alpha x0 x1 ht0 h3 ha
  have hweighted : s ^ p • (dy s + P.gradient (y s)) = c :=
    hconstant.trans hendpoint.symm
  calc
    dy s + P.gradient (y s) = (s ^ p)⁻¹ •
        (s ^ p • (dy s + P.gradient (y s))) := by
      simp [smul_smul, hpow]
    _ = (s ^ p)⁻¹ • c := by rw [hweighted]
    _ = s ^ (-(alpha + 1) / 2) • c := by
      rw [show -(alpha + 1) / 2 = -p by dsimp only [p]; ring,
        Real.rpow_neg hspos.le]

/-- Regularity of the comparison flow required by the stability API.
Proof obligation: its velocity equals the continuous negative gradient. -/
private theorem steepest_descent_regular {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x0 : H)
    (Y : SteepestDescentTrajectory H P x0) :
    ContDiffOn ℝ 1 Y.y (Set.Ici (0 : ℝ)) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici (0 : ℝ))).2
  refine ⟨fun t ht => (Y.derivative t ht).differentiableAt.differentiableWithinAt, ?_⟩
  have hy : ContinuousOn Y.y (Set.Ici (0 : ℝ)) :=
    fun t ht => (Y.derivative t ht).continuousAt.continuousWithinAt
  have hg := (gradient_contDiff_one P).continuous.comp_continuousOn hy
  apply hg.neg.congr
  intro t ht
  rw [(Y.derivative t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact eq_neg_of_add_eq_zero_left (Y.satisfies t ht)

/-- A classical steepest-descent trajectory has bounded speed on each
fixed compact initial interval, using bounded-set gradient Lipschitzness. -/
private theorem sd_compact_speed_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x0 : H)
    (Y : SteepestDescentTrajectory H P x0) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ‖Y.dy s‖ ≤ M := by
  have hc : ContinuousOn Y.y (Set.Icc (0 : ℝ) T) := by
    intro s hs
    exact (Y.derivative s hs.1).continuousAt.continuousWithinAt
  have hK := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).image_of_continuousOn hc
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn hc
  obtain ⟨L, hL, hLip⟩ := P.gradientLipschitzOnBounded _ hK.isBounded
  refine ⟨L * (max B 0 + ‖x0‖) + ‖P.gradient x0‖, by positivity, ?_⟩
  intro s hs
  have hx0 : x0 ∈ Y.y '' Set.Icc (0 : ℝ) T :=
    ⟨0, ⟨le_rfl, hT⟩, Y.initial⟩
  have hdist : ‖Y.y s - x0‖ ≤ max B 0 + ‖x0‖ :=
    (norm_sub_le _ _).trans (add_le_add ((hB s hs).trans (le_max_left B 0)) le_rfl)
  have hg : ‖P.gradient (Y.y s)‖ ≤
      L * (max B 0 + ‖x0‖) + ‖P.gradient x0‖ := by
    calc
      ‖P.gradient (Y.y s)‖ =
          ‖(P.gradient (Y.y s) - P.gradient x0) + P.gradient x0‖ := by rw [sub_add_cancel]
      _ ≤ ‖P.gradient (Y.y s) - P.gradient x0‖ + ‖P.gradient x0‖ := norm_add_le _ _
      _ ≤ L * ‖Y.y s - x0‖ + ‖P.gradient x0‖ :=
        add_le_add (hLip ⟨s, hs, rfl⟩ hx0) le_rfl
      _ ≤ L * (max B 0 + ‖x0‖) + ‖P.gradient x0‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hdist hL) le_rfl
  have hdy : Y.dy s = -P.gradient (Y.y s) := by
    have heq := congrArg (fun v => v - P.gradient (Y.y s)) (Y.satisfies s hs.1)
    simpa only [add_sub_cancel_right, zero_sub] using heq
  simpa only [hdy, norm_neg] using hg

/-- Linear initial displacement, strong enough for the rate in Remark 4.1. -/
private theorem sd_compact_displacement {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x0 : H)
    (Y : SteepestDescentTrajectory H P x0) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ‖Y.y s - x0‖ ≤ M * s := by
  obtain ⟨M, hM, hbound⟩ := sd_compact_speed_bound P x0 Y T hT
  refine ⟨M, hM, ?_⟩
  intro s hs
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (Y.derivative u hu.1).hasDerivWithinAt)
    (fun u hu => hbound u ⟨hu.1, hu.2.le⟩) s hs
  simpa only [Y.initial, sub_zero] using h


/-- An initial discrepancy constant independent of the rescaling parameter.
Only the compact interval containing all rescaled start times is needed.
Proof obligation: bound the continuous SD velocity and use the convex
bounded-derivative estimate. -/
private theorem steepest_descent_initial_displacement {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 : ℝ) (x0 : H) (ht0 : 0 < t0)
    (Y : SteepestDescentTrajectory H P x0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, 0 ≤ u → u ≤ t0 ^ 2 / 8 →
      ‖Y.y u - x0‖ ≤ M * u := by
  obtain ⟨M, hM, hd⟩ := sd_compact_displacement P x0 Y (t0 ^ 2 / 8) (by positivity)
  exact ⟨M, hM, fun u hu hv => hd u ⟨hu, hv⟩⟩

/-- Interval C¹ regularity of the rescaled curve for stability. The explicit
velocity has a full derivative even at the lower endpoint. For a proof using
`uniqueDiffOn_Icc`, handle the equal-endpoint interval separately. -/
private theorem rescaled_interval_regular {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    ∀ b, r ≤ b → ContDiffOn ℝ 1 y (Set.uIcc r b) := by
  let r := rescalingStart t0 alpha ha
  let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let v := fun s => ((alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) •
    X.trajectory.velocity (Real.sqrt (2 * (alpha + 1) * s))
  have hd := rescaled_full_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X
  have hc : ContDiffOn ℝ 1 y (Set.Ici r) := by
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici r)).2
    refine ⟨fun s hs => (hd s hs).1.differentiableAt.differentiableWithinAt, ?_⟩
    have hv : ContinuousOn v (Set.Ici r) :=
      fun s hs => (hd s hs).2.continuousAt.continuousWithinAt
    apply hv.congr
    intro s hs
    exact (hd s hs).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici r s hs)
  change ∀ b, r ≤ b → ContDiffOn ℝ 1 y (Set.uIcc r b)
  intro b hb
  rw [Set.uIcc_of_le hb]
  exact hc.mono (fun _ hu => hu.1)

/-- Exact finite perturbation integral and its tail bound. The lower endpoint
is strictly positive; the exponent need not be greater than -1.
Proof obligation: positive-base continuity, `integral_rpow` on a zero-free
interval, and scalar normalization. -/
private theorem rpow_perturbation_integral {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (alpha r b : ℝ) (c : H) (h3 : 3 ≤ alpha) (hr : 0 < r) (hb : r ≤ b) :
    IntervalIntegrable (fun u : ℝ => ‖u ^ (-(alpha + 1) / 2) • c‖)
      MeasureTheory.volume r b ∧
    (∫ u in r..b, ‖u ^ (-(alpha + 1) / 2) • c‖) =
      ((r ^ (-((alpha - 1) / 2)) - b ^ (-((alpha - 1) / 2))) /
        ((alpha - 1) / 2)) * ‖c‖ ∧
    (∫ u in r..b, ‖u ^ (-(alpha + 1) / 2) • c‖) ≤
      (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * ‖c‖ := by
  have hq : 0 < (alpha - 1) / 2 := by linarith
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(alpha + 1) / 2)) (Set.uIcc r b) :=
    continuousOn_id.rpow_const (fun u hu => Or.inl (ne_of_gt
      (hr.trans_le ((Set.uIcc_of_le hb ▸ hu).1))))
  have heq : ∀ u ∈ Set.uIcc r b,
      ‖u ^ (-(alpha + 1) / 2) • c‖ = u ^ (-(alpha + 1) / 2) * ‖c‖ := by
    intro u hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos
      (Real.rpow_pos_of_pos (hr.trans_le ((Set.uIcc_of_le hb ▸ hu).1)) _)]
  have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(alpha + 1) / 2) * ‖c‖)
      MeasureTheory.volume r b := (hc.mul_const ‖c‖).intervalIntegrable
  have hnorm : IntervalIntegrable (fun u : ℝ => ‖u ^ (-(alpha + 1) / 2) • c‖)
      MeasureTheory.volume r b := hi.congr (fun u hu => (heq u (Set.uIoc_subset_uIcc hu)).symm)
  have hz : (0 : ℝ) ∉ Set.uIcc r b := by
    rw [Set.uIcc_of_le hb]
    exact fun h => (not_le_of_gt hr) h.1
  have hp := integral_rpow (a := r) (b := b)
    (r := -(alpha + 1) / 2) (Or.inr ⟨by linarith, hz⟩)
  have hv : (∫ u in r..b, ‖u ^ (-(alpha + 1) / 2) • c‖) =
      ((r ^ (-((alpha - 1) / 2)) - b ^ (-((alpha - 1) / 2))) /
        ((alpha - 1) / 2)) * ‖c‖ := by
    rw [intervalIntegral.integral_congr (fun u hu => heq u hu),
      intervalIntegral.integral_mul_const, hp]
    congr 1
    rw [show -(alpha + 1) / 2 + 1 = -((alpha - 1) / 2) by ring, div_neg]
    ring
  refine ⟨hnorm, hv, ?_⟩
  rw [hv]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg c)
  calc
    _ ≤ r ^ (-((alpha - 1) / 2)) / ((alpha - 1) / 2) :=
      div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (hr.trans_le hb).le _)) hq.le
    _ = 2 / ((alpha - 1) * r ^ ((alpha - 1) / 2)) := by
      rw [Real.rpow_neg hr.le]
      field_simp

/-- Equation (33) for a fixed parameter, with an explicitly supplied uniform
initial-discrepancy bound. Proof obligation: reuse `gradient_flow_stability`
with explicit full velocity, then the finite power-law integral bound. -/
private theorem rescaled_comparison {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) (M : ℝ) (hM : 0 ≤ M)
    (hdisp : ∀ u : ℝ, 0 ≤ u → u ≤ t0 ^ 2 / 8 → ‖Y.y u - x0‖ ≤ M * u) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
      (alpha + 1) ^ ((alpha - 1) / 2))) •
        (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
    ∀ s, r ≤ s → ‖y s - Y.y s‖ ≤ M * r +
      (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * ‖c‖ := by
  let r := rescalingStart t0 alpha ha
  let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let v := fun s => ((alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) •
    X.trajectory.velocity (Real.sqrt (2 * (alpha + 1) * s))
  let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
    (alpha + 1) ^ ((alpha - 1) / 2))) •
      (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
  change ∀ s, r ≤ s → ‖y s - Y.y s‖ ≤ M * r +
    (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * ‖c‖
  intro s hs
  have hgeom := rescaling_clock_geometry t0 alpha ht0 h3 ha
  have hp := rpow_perturbation_integral alpha r s c h3 hgeom.1 hs
  have hfull := rescaled_full_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X
  have hw := rescaled_within_derivative_witnesses P t0 alpha x0 x1 ht0 h3 ha X
  have hpert := rescaled_perturbation_identity P t0 alpha x0 x1 ht0 h3 ha X
  have hu : ∀ t, r ≤ t → t ≤ s →
      v t + P.gradient (y t) = t ^ (-(alpha + 1) / 2) • c := by
    intro t ht _
    simpa only [(hw t ht).1] using hpert t ht
  have hstab := gradient_flow_stability P.gradient y Y.y v Y.dy
    (fun t => t ^ (-(alpha + 1) / 2) • c) r s
    (gradient_monotone_of_convex_fderiv P (objective_hasFDerivAt P)) hu
    (fun t ht _ => Y.satisfies t (hgeom.1.le.trans ht))
    (fun t ht _ => (hfull t ht).1)
    (fun t ht _ => Y.derivative t (hgeom.1.le.trans ht))
    (rescaled_interval_regular P t0 alpha x0 x1 ht0 h3 ha X s hs)
    ((steepest_descent_regular P x0 Y).mono (by
      rw [Set.uIcc_of_le hs]
      exact fun t ht => hgeom.1.le.trans ht.1)) hp.1 s hs le_rfl
  have hinit : ‖y r - Y.y r‖ ≤ M * r := by
    have hstart : y r = x0 := (rescaled_cauchy_data P t0 alpha x0 x1 ht0 h3 ha X).1
    rw [hstart, norm_sub_rev]
    exact hdisp r hgeom.1.le hgeom.2.1
  exact hstab.trans (add_le_add hinit hp.2.2)

/-- Cancellation of the endpoint power in the integrated perturbation, followed
by the separate velocity and gradient estimates. Proof obligation: use the
endpoint formula and `p = q + 1` at a positive base. -/
private theorem perturbation_tail_cancellation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha) :
    let r := rescalingStart t0 alpha ha
    let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
      (alpha + 1) ^ ((alpha - 1) / 2))) •
        (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
    (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * ‖c‖ =
      (2 * r / (alpha - 1)) * ‖((alpha + 1) / t0) • x1 + P.gradient x0‖ ∧
    (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * ‖c‖ ≤
      (t0 / (alpha - 1)) * ‖x1‖ +
        (t0 ^ 2 / ((alpha - 1) * (alpha + 1))) * ‖P.gradient x0‖ := by
  let r := rescalingStart t0 alpha ha
  have hr : 0 < r := (rescaling_clock_geometry t0 alpha ht0 h3 ha).1
  have hq : 0 < alpha - 1 := by linarith
  have hA : 0 < alpha + 1 := by linarith
  have hpow : 0 < r ^ ((alpha - 1) / 2) := Real.rpow_pos_of_pos hr _
  dsimp only
  rw [perturbation_constant_endpoint P t0 alpha x0 x1 ht0 h3 ha,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have hcancel :
      (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * r ^ ((alpha + 1) / 2) =
        2 * r / (alpha - 1) := by
    rw [show (alpha + 1) / 2 = (alpha - 1) / 2 + 1 by ring,
      Real.rpow_add_one hr.ne']
    field_simp
  change (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) *
      (r ^ ((alpha + 1) / 2) * ‖((alpha + 1) / t0) • x1 + P.gradient x0‖) = _ ∧ _
  rw [← mul_assoc, hcancel]
  refine ⟨rfl, ?_⟩
  calc
    _ ≤ (2 * r / (alpha - 1)) * (‖((alpha + 1) / t0) • x1‖ + ‖P.gradient x0‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hA ht0)]
      dsimp [r, rescalingStart]
      field_simp
      <;> ring

/-- Parameter-independent tail constant. Proof obligation: combine cancellation
with `sqrt (alpha + 1) ≤ alpha - 1` and positive denominators. -/
private theorem perturbation_tail_uniform_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha) :
    let r := rescalingStart t0 alpha ha
    let c := (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
      (alpha + 1) ^ ((alpha - 1) / 2))) •
        (t0 ^ alpha • x1 + (t0 ^ (alpha + 1) / (alpha + 1)) • P.gradient x0)
    (2 / ((alpha - 1) * r ^ ((alpha - 1) / 2))) * ‖c‖ ≤
      (t0 * ‖x1‖ + t0 ^ 2 * ‖P.gradient x0‖) / Real.sqrt (alpha + 1) := by
  have htail := (perturbation_tail_cancellation P t0 alpha x0 x1 ht0 h3 ha).2
  dsimp only at htail ⊢
  have hq : 0 < alpha - 1 := by linarith
  have hA : 0 < alpha + 1 := by linarith
  have hs : 0 < Real.sqrt (alpha + 1) := Real.sqrt_pos.2 hA
  have hsq : Real.sqrt (alpha + 1) ≤ alpha - 1 :=
    Real.sqrt_le_iff.mpr ⟨hq.le, by nlinarith⟩
  have hprod : Real.sqrt (alpha + 1) ≤ (alpha - 1) * (alpha + 1) :=
    hsq.trans (by nlinarith)
  calc
    _ ≤ (t0 / (alpha - 1)) * ‖x1‖ +
        (t0 ^ 2 / ((alpha - 1) * (alpha + 1))) * ‖P.gradient x0‖ := htail
    _ ≤ (t0 / Real.sqrt (alpha + 1)) * ‖x1‖ +
        (t0 ^ 2 / Real.sqrt (alpha + 1)) * ‖P.gradient x0‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht0.le hs hsq) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg t0) hs hprod) (norm_nonneg _))
    _ = _ := by ring

/-- Uniform unsquared bound for the actual constant extension, with a fixed
constant independent of the parameter and observation time. Proof obligation:
split at `r`, use the compact SD displacement bound before it, and the named
comparison and tail bounds after it. -/
private theorem constant_extension_uniform_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) (M : ℝ) (hM : 0 ≤ M)
    (hdisp : ∀ u : ℝ, 0 ≤ u → u ≤ t0 ^ 2 / 8 → ‖Y.y u - x0‖ ≤ M * u) :
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let K := M * t0 ^ 2 / 2 + t0 * ‖x1‖ + t0 ^ 2 * ‖P.gradient x0‖
    0 ≤ K ∧ ∀ (s : ℝ) (hs : 0 ≤ s),
      ‖constantExtension x0 t0 alpha y ha ⟨s, hs⟩ - Y.y s‖ ≤
        K / Real.sqrt (alpha + 1) := by
  let r := rescalingStart t0 alpha ha
  let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let K := M * t0 ^ 2 / 2 + t0 * ‖x1‖ + t0 ^ 2 * ‖P.gradient x0‖
  change 0 ≤ K ∧ ∀ (s : ℝ) (hs : 0 ≤ s),
    ‖constantExtension x0 t0 alpha y ha ⟨s, hs⟩ - Y.y s‖ ≤ K / Real.sqrt (alpha + 1)
  have hgeom := rescaling_clock_geometry t0 alpha ht0 h3 ha
  have hA : 0 < alpha + 1 := by linarith
  have hsqrt : 0 < Real.sqrt (alpha + 1) := Real.sqrt_pos.2 hA
  have hle : Real.sqrt (alpha + 1) ≤ alpha + 1 :=
    Real.sqrt_le_iff.mpr ⟨hA.le, by nlinarith⟩
  have hrbound : M * r ≤ (M * t0 ^ 2 / 2) / Real.sqrt (alpha + 1) := by
    have hd := div_le_div_of_nonneg_left (by positivity : 0 ≤ M * t0 ^ 2 / 2) hsqrt hle
    calc
      M * r = (M * t0 ^ 2 / 2) / (alpha + 1) := by
        dsimp [r, rescalingStart]
        field_simp
        <;> ring
      _ ≤ _ := hd
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨hK, ?_⟩
  intro s hs
  change ‖(if s < r then x0 else y s) - Y.y s‖ ≤ K / Real.sqrt (alpha + 1)
  by_cases hsr : s < r
  · rw [if_pos hsr]
    have h := hdisp s hs (hsr.le.trans hgeom.2.1)
    rw [norm_sub_rev]
    calc
      _ ≤ M * s := h
      _ ≤ M * r := mul_le_mul_of_nonneg_left hsr.le hM
      _ ≤ (M * t0 ^ 2 / 2) / Real.sqrt (alpha + 1) := hrbound
      _ ≤ K / Real.sqrt (alpha + 1) := by
        apply div_le_div_of_nonneg_right _ hsqrt.le
        dsimp [K]
        nlinarith [mul_nonneg ht0.le (norm_nonneg x1),
          mul_nonneg (sq_nonneg t0) (norm_nonneg (P.gradient x0))]
  · rw [if_neg hsr]
    have hcomp := rescaled_comparison P t0 alpha x0 x1 ht0 h3 ha X Y M hM hdisp s (le_of_not_gt hsr)
    have htail := perturbation_tail_uniform_bound P t0 alpha x0 x1 ht0 h3 ha
    have h := hcomp.trans (add_le_add hrbound htail)
    convert h using 1
    dsimp [K]
    ring

/-- Squared rate in the precise form used for bounded-interval convergence.
The constant from the stronger unsquared estimate also works for every T.
Proof obligation: square the preceding estimate and compare denominators. -/
private theorem constant_extension_squared_rate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (X : DinAvdTrajectory H P t0 alpha (fun t => t / (alpha + 1))
      (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) (M : ℝ) (hM : 0 ≤ M)
    (hdisp : ∀ u : ℝ, 0 ≤ u → u ≤ t0 ^ 2 / 8 → ‖Y.y u - x0‖ ≤ M * u) :
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let K := M * t0 ^ 2 / 2 + t0 * ‖x1‖ + t0 ^ 2 * ‖P.gradient x0‖
    ∀ (s : ℝ) (hs : 0 ≤ s),
      ‖constantExtension x0 t0 alpha y ha ⟨s, hs⟩ - Y.y s‖ ^ 2 ≤
        K ^ 2 / Real.sqrt (alpha + 1) := by
  have hu := constant_extension_uniform_bound P t0 alpha x0 x1 ht0 h3 ha X Y M hM hdisp
  dsimp only at hu ⊢
  intro s hs
  have hA : 0 < alpha + 1 := by linarith
  have hsq : 0 < Real.sqrt (alpha + 1) := Real.sqrt_pos.2 hA
  have hle : Real.sqrt (alpha + 1) ≤ alpha + 1 :=
    Real.sqrt_le_iff.mpr ⟨hA.le, by nlinarith⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (hu.2 s hs) 2
  calc
    _ ≤ _ := h
    _ = (M * t0 ^ 2 / 2 + t0 * ‖x1‖ + t0 ^ 2 * ‖P.gradient x0‖) ^ 2 / (alpha + 1) := by
      rw [div_pow, Real.sq_sqrt hA.le]
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hsq hle

/-- Theorem 4.1. Rescaling the original trajectories with damping
`beta(t) = t / (alpha + 1)` gives the rescaled ODE and its Cauchy data,
uniform convergence on bounded nonnegative intervals, and an explicit
perturbation of steepest descent with a comparison bound uniform in time.

The ambient formula for `y` is used only on `Ici (s0 a)`. Its first and
second derivatives are taken within that half-line, including its right
endpoint. The constants in the estimates are independent of `a` and `s`. -/
theorem linear_time_hessian_rescaling_is_perturbed_sd {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 : ℝ) (x0 x1 : H) (ht0 : 0 < t0)
    (X : ∀ a : {alpha : ℝ // 3 ≤ alpha},
      DinAvdTrajectory H P t0 (a : ℝ) (fun t => t / ((a : ℝ) + 1))
        (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) :
    let halpha : ∀ a : {alpha : ℝ // 3 ≤ alpha}, -1 < (a : ℝ) := fun a => by linarith [a.property]
    let s0 : {alpha : ℝ // 3 ≤ alpha} → ℝ :=
      fun a => rescalingStart t0 (a : ℝ) (halpha a)
    let y : {alpha : ℝ // 3 ≤ alpha} → ℝ → H :=
      fun a s => (X a).trajectory.x (Real.sqrt (2 * ((a : ℝ) + 1) * s))
    let dy : {alpha : ℝ // 3 ≤ alpha} → ℝ → H :=
      fun a => derivWithin (y a) (Set.Ici (s0 a))
    let ddy : {alpha : ℝ // 3 ≤ alpha} → ℝ → H :=
      fun a => derivWithin (dy a) (Set.Ici (s0 a))
    let tilde : {alpha : ℝ // 3 ≤ alpha} → Set.Ici (0 : ℝ) → H :=
      fun a => constantExtension x0 t0 (a : ℝ) (y a) (halpha a)
    let c : {alpha : ℝ // 3 ≤ alpha} → H := fun a =>
      (1 / ((2 : ℝ) ^ (((a : ℝ) + 1) / 2) *
        ((a : ℝ) + 1) ^ (((a : ℝ) - 1) / 2))) •
          (t0 ^ (a : ℝ) • x1 +
            (t0 ^ ((a : ℝ) + 1) / ((a : ℝ) + 1)) • P.gradient x0)
    (∀ a, (∀ s, s0 a ≤ s →
      HasDerivWithinAt (y a) (dy a s) (Set.Ici (s0 a)) s ∧
      HasDerivWithinAt (dy a) (ddy a s) (Set.Ici (s0 a)) s ∧
      (2 * s / ((a : ℝ) + 1)) • ddy a s + dy a s +
        (2 * s / ((a : ℝ) + 1)) • P.hessian (y a s) (dy a s) +
          P.gradient (y a s) = 0) ∧
      y a (s0 a) = x0 ∧
      dy a (s0 a) = (((a : ℝ) + 1) / t0) • x1) ∧
    (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : {alpha : ℝ // 3 ≤ alpha}) (s : ℝ) (hs : 0 ≤ s), s ≤ T →
        ‖tilde a ⟨s, hs⟩ - Y.y s‖ ^ 2 ≤ C / Real.sqrt ((a : ℝ) + 1)) ∧
    (∀ a s, s0 a ≤ s →
      dy a s + P.gradient (y a s) = s ^ (-((a : ℝ) + 1) / 2) • c a) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ a s, s0 a ≤ s →
      ‖y a s - Y.y s‖ ≤ C * s0 a +
        (2 / (((a : ℝ) - 1) * (s0 a) ^ (((a : ℝ) - 1) / 2))) * ‖c a‖)  := by
  dsimp only
  obtain ⟨M, hM, hdisp⟩ := steepest_descent_initial_displacement P t0 x0 ht0 Y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    have ha : -1 < (a : ℝ) := by linarith [a.property]
    have hw := rescaled_within_derivative_witnesses P t0 (a : ℝ) x0 x1 ht0 a.property ha (X a)
    refine ⟨?_, rescaled_cauchy_data P t0 (a : ℝ) x0 x1 ht0 a.property ha (X a)⟩
    intro s hs
    exact ⟨(hw s hs).2.2.1, (hw s hs).2.2.2,
      rescaled_equation P t0 (a : ℝ) x0 x1 ht0 a.property ha (X a) s hs⟩
  · intro T hT
    refine ⟨(M * t0 ^ 2 / 2 + t0 * ‖x1‖ + t0 ^ 2 * ‖P.gradient x0‖) ^ 2,
      sq_nonneg _, ?_⟩
    intro a s hs _
    exact constant_extension_squared_rate P t0 (a : ℝ) x0 x1 ht0 a.property
      (by linarith [a.property]) (X a) Y M hM hdisp s hs
  · intro a s hs
    exact rescaled_perturbation_identity P t0 (a : ℝ) x0 x1 ht0 a.property
      (by linarith [a.property]) (X a) s hs
  · refine ⟨M, hM, ?_⟩
    intro a s hs
    exact rescaled_comparison P t0 (a : ℝ) x0 x1 ht0 a.property
      (by linarith [a.property]) (X a) Y M hM hdisp s hs


end Attouch2024
