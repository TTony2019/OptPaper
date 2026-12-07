import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_3
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_4

/-- A convex potential with its Fréchet gradient has a monotone gradient. -/
theorem gradient_monotone_of_convex_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.gradient z)) z) (u v : H) :
    0 ≤ inner ℝ (P.gradient u - P.gradient v) (u - v) := by
  have hsupport : ∀ a b : H, P.f a - P.f b ≤ inner ℝ (P.gradient a) (a - b) := by
    intro a b
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap b a
    have hl : HasDerivAt l (a - b) 1 := by
      convert ((hasDerivAt_id (𝕜 := ℝ) 1).smul_const (a - b)).add_const b using 1 <;> simp
    have hc : ConvexOn ℝ Set.univ (P.f ∘ l) := by
      simpa [l] using P.convex.comp_affineMap (AffineMap.lineMap b a)
    have hd : HasDerivAt (P.f ∘ l) (inner ℝ (P.gradient a) (a - b)) 1 := by
      have ha : HasFDerivAt P.f (innerSL ℝ (P.gradient a)) (l 1) := by
        simpa [l] using hgrad a
      simpa [innerSL_apply_apply] using ha.comp_hasDerivAt 1 hl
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

namespace Attouch2024

/-- Identify the supplied directional gradient with the Fréchet derivative. -/
theorem smooth_objective_hasFDerivAt {H : Type*}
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
theorem smooth_gradient_contDiff_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) : ContDiff ℝ 1 P.gradient := by
  have heq : P.gradient = fun x =>
      (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ P.f x) := by
    funext x
    exact (HasGradientAt.gradient
      (hasGradientAt_iff_hasFDerivAt.mpr (smooth_objective_hasFDerivAt P x))).symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp
    (P.twiceContinuouslyDifferentiable.fderiv_right (by norm_num))

/-- Identify the supplied Hessian without adding an operator continuity assumption. -/
theorem smooth_gradient_hasFDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x : H) :
    HasFDerivAt P.gradient (P.hessian x) x := by
  have hg := ((smooth_gradient_contDiff_one P).differentiable (by norm_num) x).hasFDerivAt
  have heq : fderiv ℝ P.gradient x = P.hessian x := by
    ext v
    exact (hg.hasLineDerivAt v).unique (P.hessianIsDerivative x v)
  rw [← heq]
  exact hg

/-- The initial rescaled time is positive and the square-root clock stays in the
original trajectory's domain, including at the initial point. -/
theorem timeChange_clock_geometry (t0 alpha : ℝ) (ht0 : 0 < t0)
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
theorem timeChange_clock_derivatives (t0 alpha s : ℝ) (ht0 : 0 < t0)
    (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (hs : rescalingStart t0 alpha ha ≤ s) :
    HasDerivAt (fun u : ℝ => Real.sqrt (2 * (alpha + 1) * u))
      ((alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) s ∧
    HasDerivAt (fun u : ℝ => (alpha + 1) / Real.sqrt (2 * (alpha + 1) * u))
      (-((alpha + 1) ^ 2 / Real.sqrt (2 * (alpha + 1) * s) ^ 3)) s := by
  have hgeom := (timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs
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
theorem timeChange_full_derivatives {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (beta : ℝ → ℝ) (X : DinAvdTrajectory H P t0 alpha beta (fun _ => 1) x0 x1) :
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
  have hdom := ((timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs).2.1
  obtain ⟨htau, hk⟩ := timeChange_clock_derivatives t0 alpha s ht0 h3 ha hs
  constructor
  · exact (X.trajectory.positionDerivative _ hdom).scomp s htau
  · have hv := (X.trajectory.velocityDerivative _ hdom).scomp s htau
    convert hk.smul hv using 1 <;> dsimp only [Pi.smul_apply]
    simp only [smul_smul, Function.comp_def, pow_two]
    exact add_comm _ _

/-- Identify both within derivatives with the explicit witnesses. The second
identity uses congruence on the half-line rather than a full endpoint derivative
of the ambient `derivWithin` function. -/
theorem timeChange_within_derivatives {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (beta : ℝ → ℝ) (X : DinAvdTrajectory H P t0 alpha beta (fun _ => 1) x0 x1) :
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
  have hfull := timeChange_full_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X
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
theorem timeChange_cauchy_data {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (beta : ℝ → ℝ) (X : DinAvdTrajectory H P t0 alpha beta (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let y := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
    let dy := derivWithin y (Set.Ici r)
    y r = x0 ∧ dy r = ((alpha + 1) / t0) • x1 := by
  dsimp only
  have hstart := (timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.1
  have hv := (timeChange_within_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X
    (rescalingStart t0 alpha ha) le_rfl).1
  constructor
  · rw [hstart, X.trajectory.initialPosition]
  · rw [hv]
    dsimp only
    rw [hstart, X.trajectory.initialVelocity]

/-- Time change for an arbitrary Hessian damping coefficient. -/
theorem timeChange_equation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (h3 : 3 ≤ alpha) (ha : -1 < alpha)
    (beta : ℝ → ℝ) (X : DinAvdTrajectory H P t0 alpha beta (fun _ => 1) x0 x1) :
    let r := rescalingStart t0 alpha ha
    let tau := fun s => Real.sqrt (2 * (alpha + 1) * s)
    let y := fun s => X.trajectory.x (tau s)
    let dy := derivWithin y (Set.Ici r)
    let ddy := derivWithin dy (Set.Ici r)
    ∀ s, r ≤ s →
      (2 * s / (alpha + 1)) • ddy s + dy s +
        (tau s / (alpha + 1) * beta (tau s)) • P.hessian (y s) (dy s) +
          P.gradient (y s) = 0 := by
  dsimp only
  intro s hs
  let tau := Real.sqrt (2 * (alpha + 1) * s)
  let k := (alpha + 1) / tau
  let m := 2 * s / (alpha + 1)
  have hg := (timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs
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
  have hbeta : (tau / (alpha + 1) * beta tau) * k = beta tau := by
    dsimp [k]
    field_simp
  have hw := timeChange_within_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X s hs
  rw [hw.2.1, hw.1]
  change m • (-((alpha + 1) ^ 2 / tau ^ 3) • X.trajectory.velocity tau +
      k ^ 2 • X.trajectory.acceleration tau) + k • X.trajectory.velocity tau +
      (tau / (alpha + 1) * beta tau) •
        P.hessian (X.trajectory.x tau) (k • X.trajectory.velocity tau) +
      P.gradient (X.trajectory.x tau) = 0
  calc
    _ = (m * (-((alpha + 1) ^ 2 / tau ^ 3)) + k) • X.trajectory.velocity tau +
        (m * k ^ 2) • X.trajectory.acceleration tau +
        ((tau / (alpha + 1) * beta tau) * k) •
          P.hessian (X.trajectory.x tau) (X.trajectory.velocity tau) +
        P.gradient (X.trajectory.x tau) := by
      simp only [map_smul, smul_add, smul_smul]
      module
    _ = X.trajectory.acceleration tau +
        ((alpha / tau) • X.trajectory.velocity tau +
          beta tau • P.hessian (X.trajectory.x tau) (X.trajectory.velocity tau) +
          P.gradient (X.trajectory.x tau)) := by
      rw [h1, h2, hbeta, one_smul]
      module
    _ = 0 := by simpa only [one_smul] using X.trajectory.satisfies tau hg.2.1

/-- Convexity makes the derivative of the gradient positive semidefinite. -/
theorem hessian_quadratic_nonneg_of_convex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : SmoothConvexProblem H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.gradient z)) z)
    (hhess : ∀ z : H, HasFDerivAt P.gradient (P.hessian z) z) (z v : H) :
    0 ≤ inner ℝ (P.hessian z v) v := by
  let φ : ℝ → ℝ := fun r => P.f (z + r • v)
  let p : ℝ → ℝ := fun r => inner ℝ (P.gradient (z + r • v)) v
  have hφconv : ConvexOn ℝ Set.univ φ := by
    let ℓ : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z (z + v)
    simpa [φ, ℓ, Function.comp_def, AffineMap.lineMap_apply_module,
      sub_eq_add_neg, add_smul, one_smul, add_assoc, add_left_comm, add_comm]
      using P.convex.comp_affineMap ℓ
  have hφderiv : ∀ r : ℝ, HasDerivAt φ (p r) r := by
    intro r
    have haffine : HasDerivAt (fun s : ℝ => z + s • v) v r := by
      convert (hasDerivAt_id (𝕜 := ℝ) r).smul_const v |>.const_add z using 1 <;> simp
    simpa [φ, p, innerSL_apply_apply] using (hgrad (z + r • v)).comp_hasDerivAt r haffine
  have hpmono : Monotone p := by
    intro r s hrs
    have h := hφconv.monotoneOn_deriv
      (fun q _ => (hφderiv q).differentiableAt)
      (show r ∈ Set.univ by simp) (show s ∈ Set.univ by simp) hrs
    simpa [φ, p, (hφderiv r).deriv, (hφderiv s).deriv] using h
  have hpderiv : HasDerivAt p (inner ℝ (P.hessian z v) v) 0 := by
    have haffine : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      convert (hasDerivAt_id (𝕜 := ℝ) 0).smul_const v |>.const_add z using 1 <;> simp
    have hgrad' : HasDerivAt (fun s : ℝ => P.gradient (z + s • v))
        (P.hessian z v) 0 := by
      have hhessz : HasFDerivAt P.gradient (P.hessian z) (z + (0 : ℝ) • v) := by
        simpa using hhess z
      simpa using hhessz.comp_hasDerivAt 0 haffine
    simpa [p] using hgrad'.inner ℝ (hasDerivAt_const (x := (0 : ℝ)) v)
  exact hpderiv.nonneg_of_monotone hpmono

/-- Energy dissipation along a steepest-descent trajectory. -/
theorem steepest_descent_energy_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x0 : H} (P : SmoothConvexProblem H)
    (Y : SteepestDescentTrajectory H P x0)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.gradient z)) z)
    (hhess : ∀ z : H, HasFDerivAt P.gradient (P.hessian z) z)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫ u in 0..q, ‖Y.dy u‖ ^ 2 ≤ P.f x0 - sInf (Set.range P.f) := by
  have hy : ContinuousOn Y.y (Set.Icc 0 q) := by
    intro u hu
    exact (Y.derivative u hu.1).continuousAt.continuousWithinAt
  have hgradcont : Continuous P.gradient :=
    continuous_iff_continuousAt.2 fun z => (hhess z).continuousAt
  have hdy : ContinuousOn Y.dy (Set.Icc 0 q) := by
    apply ContinuousOn.congr (hgradcont.comp_continuousOn hy).neg
    intro u hu
    rw [eq_neg_of_add_eq_zero_left (Y.satisfies u hu.1)]
    simp
  have hderiv : ∀ u ∈ Set.uIcc 0 q,
      HasDerivAt (fun v => P.f (Y.y v)) (-‖Y.dy u‖ ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hq] at hu
    have h := (hgrad (Y.y u)).comp_hasDerivAt u (Y.derivative u hu.1)
    have hsat : Y.dy u = -P.gradient (Y.y u) :=
      eq_neg_of_add_eq_zero_left (Y.satisfies u hu.1)
    convert h using 1
    rw [hsat]
    simp [Function.comp_def, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hint : IntervalIntegrable (fun u => -‖Y.dy u‖ ^ 2)
      MeasureTheory.volume 0 q :=
    (hdy.norm.pow 2).neg.intervalIntegrable_of_Icc hq
  have hftc : ∫ u in 0..q, -‖Y.dy u‖ ^ 2 =
      P.f (Y.y q) - P.f (Y.y 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rcases P.boundedBelow with ⟨m, hm⟩
  have hbelow : BddBelow (Set.range P.f) := ⟨m, fun _ hz => by
    rcases hz with ⟨z, rfl⟩
    exact hm z⟩
  have hfloor : sInf (Set.range P.f) ≤ P.f (Y.y q) :=
    csInf_le hbelow ⟨Y.y q, rfl⟩
  rw [intervalIntegral.integral_neg] at hftc
  rw [Y.initial] at hftc
  linarith

theorem smooth_hessian_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) :
    Continuous (fun z : H × H => P.hessian z.1 z.2) := by
  have hc := (smooth_gradient_contDiff_one P).continuous_fderiv_apply (by norm_num)
  have heq : ∀ z, fderiv ℝ P.gradient z = P.hessian z :=
    fun z => (smooth_gradient_hasFDerivAt P z).fderiv
  simpa only [heq] using hc

/-- A finite-interval energy estimate for every nonnegative Hessian damping. -/
theorem timeChange_energy_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (alpha beta0 t0 : ℝ) (x0 x1 : H)
    (y v w : ℝ → H) (rho : ℝ → ℝ)
    (halpha : 3 ≤ alpha) (ht0 : 0 < t0)
    (hrho : ContinuousOn rho (Set.Ici (t0 ^ 2 / (2 * (alpha + 1)))))
    (hrho0 : ∀ u, t0 ^ 2 / (2 * (alpha + 1)) ≤ u → 0 ≤ rho u)
    (hd : ∀ u, t0 ^ 2 / (2 * (alpha + 1)) ≤ u →
      HasDerivAt y (v u) u ∧ HasDerivAt v (w u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (alpha + 1)) ≤ u →
      (2 * u / (alpha + 1)) • w u + v u +
        rho u • P.hessian (y u) (v u) + P.gradient (y u) = 0)
    (hinit : y (t0 ^ 2 / (2 * (alpha + 1))) = x0 ∧
      v (t0 ^ 2 / (2 * (alpha + 1))) = ((alpha + 1) / t0) • x1)
    (hhpos : ∀ z v, 0 ≤ inner ℝ (P.hessian z v) v)
    {q : ℝ} (hq : t0 ^ 2 / (2 * (alpha + 1)) ≤ q) :
    q / (alpha + 1) * ‖v q‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ u in t0 ^ 2 / (2 * (alpha + 1))..q, ‖v u‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f) := by
  let r := t0 ^ 2 / (2 * (alpha + 1))
  let E := fun u => u / (alpha + 1) * ‖v u‖ ^ 2 + P.f (y u)
  let D := fun u => -(alpha / (alpha + 1)) * ‖v u‖ ^ 2 -
    rho u * inner ℝ (P.hessian (y u) (v u)) (v u)
  have hA : 0 < alpha + 1 := by linarith only [halpha]
  have hy : ContinuousOn y (Set.Icc r q) :=
    fun u hu => (hd u hu.1).1.continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Set.Icc r q) :=
    fun u hu => (hd u hu.1).2.continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun u => P.hessian (y u) (v u)) (Set.Icc r q) :=
    (smooth_hessian_continuous P).comp_continuousOn (hy.prodMk hv)
  have hcD : ContinuousOn D (Set.Icc r q) :=
    ((hv.norm.pow 2).const_mul _).sub
      ((hrho.mono (fun _ hu => hu.1)).mul (hh.inner hv))
  have hiD : IntervalIntegrable D MeasureTheory.volume r q :=
    hcD.intervalIntegrable_of_Icc hq
  have hiV : IntervalIntegrable (fun u => ‖v u‖ ^ 2) MeasureTheory.volume r q :=
    (hv.norm.pow 2).intervalIntegrable_of_Icc hq
  have hE : ∀ u ∈ Set.uIcc r q, HasDerivAt E (D u) u := by
    intro u hu
    rw [Set.uIcc_of_le hq] at hu
    have hnorm := (hd u hu.1).2.norm_sq
    have hf := (smooth_objective_hasFDerivAt P (y u)).comp_hasDerivAt u (hd u hu.1).1
    have hcoef := (hasDerivAt_id u).div_const (alpha + 1)
    have he := (hcoef.mul hnorm).add hf
    have ho := congrArg (fun z => inner ℝ z (v u)) (hode u hu.1)
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_zero_left, real_inner_self_eq_norm_sq] at ho
    convert he using 1
    dsimp [D]
    have hi : inner ℝ (v u) (w u) = inner ℝ (w u) (v u) := real_inner_comm _ _
    rw [hi]
    field_simp [hA.ne'] at ho ⊢
    nlinarith only [ho]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE hiD
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hq hiD
    (hiV.const_mul (-(alpha / (alpha + 1)))) (fun u hu => by
      dsimp [D]
      exact sub_le_self _ (mul_nonneg (hrho0 u hu.1) (hhpos _ _)))
  rw [intervalIntegral.integral_const_mul] at hmono
  have hcoef : (1 / 2 : ℝ) ≤ alpha / (alpha + 1) :=
    (le_div_iff₀ hA).2 (by linarith only [halpha])
  have hInt : 0 ≤ ∫ u in r..q, ‖v u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hq (fun u _ => sq_nonneg _)
  obtain ⟨m, hm⟩ := P.boundedBelow
  have hbelow : BddBelow (Set.range P.f) := ⟨m, by rintro _ ⟨z, rfl⟩; exact hm z⟩
  have hfloor := csInf_le hbelow (show P.f (y q) ∈ Set.range P.f from ⟨y q, rfl⟩)
  have hi0 : r / (alpha + 1) * ‖((alpha + 1) / t0) • x1‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x1‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hA ht0)]
    dsimp [r]
    field_simp
  change (∫ u in r..q, D u) =
    q / (alpha + 1) * ‖v q‖ ^ 2 + P.f (y q) -
      (r / (alpha + 1) * ‖v r‖ ^ 2 + P.f (y r)) at hftc
  rw [hinit.1, hinit.2, hi0] at hftc
  have hw := mul_le_mul_of_nonneg_right hcoef hInt
  change q / (alpha + 1) * ‖v q‖ ^ 2 + (1 / 2 : ℝ) * ∫ u in r..q, ‖v u‖ ^ 2 ≤ _
  linarith only [hmono, hftc, hfloor, hw]

/-- Cauchy--Schwarz on an ordered finite interval. -/
theorem interval_integral_norm_le_sqrt_mul_sqrt {H : Type*}
    [NormedAddCommGroup H] {W : ℝ → H} {r s C : ℝ} (hrs : r ≤ s)
    (hC : 0 ≤ C) (hW : ContinuousOn W (Set.Icc r s))
    (hL2 : ∫ u in r..s, ‖W u‖ ^ 2 ≤ C) :
    ∫ u in r..s, ‖W u‖ ≤ Real.sqrt (s - r) * Real.sqrt C := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc r s)
  haveI hμfin : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hWae : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => ‖W u‖) μ := by
    simpa [μ] using
      (hW.norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hsqInt : MeasureTheory.Integrable (fun u : ℝ => ‖W u‖ ^ 2) μ := by
    simpa [μ, intervalIntegral.integral_of_le hrs] using
      ((hW.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hWlp : MeasureTheory.MemLp (fun u : ℝ => ‖W u‖) (ENNReal.ofReal 2) μ := by
    simpa using (MeasureTheory.memLp_two_iff_integrable_sq hWae).2 hsqInt
  have hone : MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ :=
    MeasureTheory.memLp_const 1
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => ‖W u‖)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun u => norm_nonneg (W u)) hone hWlp
  have hholder' : ∫ u in r..s, ‖W u‖ ≤
      (∫ u in r..s, ‖W u‖ ^ 2) ^ (1 / (2 : ℝ)) * (s - r) ^ (1 / (2 : ℝ)) := by
    simpa [μ, intervalIntegral.integral_of_le hrs, MeasureTheory.integral_const,
      Real.volume_real_Ioc_of_le hrs, mul_comm] using hholder
  have henergy : (∫ u in r..s, ‖W u‖ ^ 2) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hL2
  have hlength : (s - r) ^ (1 / (2 : ℝ)) = Real.sqrt (s - r) :=
    (Real.sqrt_eq_rpow _).symm
  rw [hlength] at hholder'
  exact hholder'.trans ((mul_le_mul_of_nonneg_right henergy (Real.sqrt_nonneg _)).trans_eq
    (mul_comm _ _))



theorem integral_norm_gronwall {H : Type*} [NormedAddCommGroup H]
    (e : ℝ → H) (r T B L : ℝ) (hrT : r ≤ T) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (he : ContinuousOn e (Set.Icc r T))
    (hbound : ∀ s ∈ Set.Icc r T, ‖e s‖ ≤ B + L * ∫ u in r..s, ‖e u‖) :
    ∀ s ∈ Set.Icc r T, ‖e s‖ ≤ B * Real.exp (L * (s - r)) := by
  let f : C(Set.Icc r T, ℝ) := ⟨fun s => ‖e s‖, he.norm.restrict⟩
  let g : ℝ → ℝ := f.IccExtend hrT
  have hg : Continuous g := (f.IccExtend hrT).continuous
  have hgeq : ∀ u ∈ Set.Icc r T, g u = ‖e u‖ := by
    intro u hu
    change Set.IccExtend hrT (fun u : Set.Icc r T => ‖e u‖) u = ‖e u‖
    rw [Set.IccExtend_of_mem hrT _ hu]
  let F := fun s => B + L * ∫ u in r..s, g u
  have hd : ∀ s, HasDerivAt F (L * g s) s := by
    intro s
    exact ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_mul L).const_add B
  have hF : ∀ s ∈ Set.Icc r T, 0 ≤ F s ∧ ‖e s‖ ≤ F s := by
    intro s hs
    have heq : (∫ u in r..s, g u) = ∫ u in r..s, ‖e u‖ := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hs.1] at hu
      exact hgeq u ⟨hu.1, hu.2.trans hs.2⟩
    have hi : 0 ≤ ∫ u in r..s, ‖e u‖ :=
      intervalIntegral.integral_nonneg hs.1 (fun _ _ => norm_nonneg _)
    dsimp [F]
    rw [heq]
    exact ⟨by positivity, hbound s hs⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := r) (b := T) (f := F) (f' := fun s => L * g s) (δ := B) (K := L) (ε := 0)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (by simp [F, Real.norm_eq_abs, abs_of_nonneg hB]) (by
      intro s hs
      have hs' : s ∈ Set.Icc r T := ⟨hs.1, hs.2.le⟩
      change ‖L * g s‖ ≤ L * ‖F s‖ + 0
      rw [hgeq s hs', Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (norm_nonneg _)),
        Real.norm_eq_abs, abs_of_nonneg (hF s hs').1, add_zero]
      exact mul_le_mul_of_nonneg_left (hF s hs').2 hL)
  intro s hs
  have hh := h s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (hF s hs).1, gronwallBound_ε0] at hh
  exact (hF s hs).2.trans hh

/-- Stability of an approximate primitive with an error in its state. -/
theorem integrated_perturbation_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    (Q Z gy gz f : ℝ → H) (r T eta I L F : ℝ)
    (hrT : r ≤ T) (heta : 0 ≤ eta) (hI : 0 ≤ I) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hQ : ∀ u ∈ Set.Icc r T, HasDerivAt Q (-gy u + f u) u)
    (hZ : ∀ u ∈ Set.Icc r T, HasDerivAt Z (-gz u) u)
    (hcgy : ContinuousOn gy (Set.Icc r T)) (hcgz : ContinuousOn gz (Set.Icc r T))
    (hcf : ContinuousOn f (Set.Icc r T))
    (hLip : ∀ u ∈ Set.Icc r T, ‖gy u - gz u‖ ≤ L * (‖Q u - Z u‖ + eta))
    (hinit : ‖Q r - Z r‖ ≤ I)
    (hforce : ∀ s ∈ Set.Icc r T, ∫ u in r..s, ‖f u‖ ≤ F) :
    ∀ s ∈ Set.Icc r T,
      ‖Q s - Z s‖ ≤ (I + L * eta * (T - r) + F) * Real.exp (L * (s - r)) := by
  let e := fun u => Q u - Z u
  have he : ContinuousOn e (Set.Icc r T) :=
    fun u hu => ((hQ u hu).sub (hZ u hu)).continuousAt.continuousWithinAt
  have hd : ∀ u ∈ Set.Icc r T,
      HasDerivAt e (-(gy u - gz u) + f u) u := by
    intro u hu
    convert (hQ u hu).sub (hZ u hu) using 1 <;> dsimp [e] <;> module
  let B := I + L * eta * (T - r) + F
  have hB : 0 ≤ B := add_nonneg (add_nonneg hI
    (mul_nonneg (mul_nonneg hL heta) (sub_nonneg.mpr hrT))) hF
  apply integral_norm_gronwall e r T B L hrT hB hL he
  intro s hs
  have hsub : Set.Icc r s ⊆ Set.Icc r T := fun u hu => ⟨hu.1, hu.2.trans hs.2⟩
  have hsub' : Set.uIcc r s ⊆ Set.Icc r T := by
    rw [Set.uIcc_of_le hs.1]
    exact hsub
  have higd : IntervalIntegrable (fun u => gy u - gz u) MeasureTheory.volume r s :=
    ((hcgy.sub hcgz).mono hsub').intervalIntegrable
  have hiff : IntervalIntegrable f MeasureTheory.volume r s :=
    (hcf.mono hsub').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u (hsub' hu)) (higd.neg.add hiff)
  have hi : e s = e r - (∫ u in r..s, gy u - gz u) + ∫ u in r..s, f u := by
    have hadd := intervalIntegral.integral_add higd.neg hiff
    simp only [Pi.neg_apply] at hadd
    rw [hadd, intervalIntegral.integral_neg] at hftc
    calc
      e s = (e s - e r) + e r := by abel
      _ = _ := by rw [← hftc]; abel
  have hib : IntervalIntegrable (fun u => L * (‖e u‖ + eta)) MeasureTheory.volume r s :=
    (((he.mono hsub').norm.add continuousOn_const).const_mul L).intervalIntegrable
  have hint : ‖∫ u in r..s, gy u - gz u‖ ≤ L * (∫ u in r..s, ‖e u‖) + L * eta * (s - r) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le hs.1
      (Filter.Eventually.of_forall fun u hu => hLip u (hsub ⟨hu.1.le, hu.2⟩)) hib
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((he.mono hsub').norm.intervalIntegrable)
        (intervalIntegrable_const), intervalIntegral.integral_const] at h
    simpa only [smul_eq_mul, mul_add, mul_assoc, mul_comm (s-r) eta] using h
  have hfn := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) (f := f) hs.1
  have hst : L * eta * (s - r) ≤ L * eta * (T - r) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 r) (mul_nonneg hL heta)
  calc
    ‖e s‖ ≤ ‖e r‖ + ‖∫ u in r..s, gy u - gz u‖ + ‖∫ u in r..s, f u‖ := by
      rw [hi]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ I + (L * (∫ u in r..s, ‖e u‖) + L * eta * (s - r)) + F :=
      add_le_add (add_le_add hinit hint) (hfn.trans (hforce s hs))
    _ ≤ B + L * ∫ u in r..s, ‖e u‖ := by dsimp [B]; linarith only [hst]



/-- Monotonicity of the gradient makes `id + beta * gradient` expansive. -/
theorem gradient_resolvent_expansive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (beta : ℝ) (hb : 0 ≤ beta) (x y : H) :
    ‖x - y‖ ≤ ‖(x + beta • P.gradient x) - (y + beta • P.gradient y)‖ := by
  have hm := gradient_monotone_of_convex_fderiv P (smooth_objective_hasFDerivAt P) x y
  have hi : ‖x - y‖ ^ 2 ≤
      inner ℝ ((x + beta • P.gradient x) - (y + beta • P.gradient y)) (x-y) := by
    rw [show (x + beta • P.gradient x) - (y + beta • P.gradient y) =
      (x-y) + beta • (P.gradient x-P.gradient y) by module,
      inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    nlinarith only [mul_nonneg hb hm]
  have hcs := real_inner_le_norm
    ((x + beta • P.gradient x) - (y + beta • P.gradient y)) (x-y)
  have hprod := hi.trans hcs
  by_cases h0 : ‖x-y‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mp
      (by nlinarith only [hprod])

/-- The integrated variable removes the acceleration and differentiated gradient. -/
theorem timeChange_Q_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (y v : ℝ → H) (rho : ℝ → ℝ)
    (a s drho : ℝ) (w : H)
    (hy : HasDerivAt y (v s) s) (hv : HasDerivAt v w s)
    (hrho : HasDerivAt rho drho s)
    (hode : (2*s/(a+1)) • w + v s +
      rho s • P.hessian (y s) (v s) + P.gradient (y s) = 0) :
    HasDerivAt
      (fun u => (1-2/(a+1)) • y u + rho u • P.gradient (y u) +
        (2*u/(a+1)) • v u)
      (-P.gradient (y s) + drho • P.gradient (y s)) s := by
  have hg := (smooth_gradient_hasFDerivAt P (y s)).comp_hasDerivAt s hy
  have hc := ((hasDerivAt_id s).const_mul 2).div_const (a+1)
  have hd := ((hy.const_smul (1-2/(a+1))).add (hrho.smul hg)).add (hc.smul hv)
  convert hd using 1
  dsimp only [id_eq, Function.comp_apply]
  have h : (2*s/(a+1)) • w + v s + rho s • P.hessian (y s) (v s) =
      -P.gradient (y s) := eq_neg_of_add_eq_zero_left hode
  rw [← h]
  module

theorem energy_position_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    (y v : ℝ → H) (x0 : H) (r T A K : ℝ) (hr : 0 < r) (hA : 0 < A) (hK : 0 ≤ K)
    (hd : ∀ s, r ≤ s → HasDerivAt y (v s) s)
    (hv : ContinuousOn v (Set.Ici r)) (hinit : y r = x0)
    (he : ∀ s, r ≤ s → s / A * ‖v s‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ u in r..s, ‖v u‖ ^ 2 ≤ K) :
    ∀ s, r ≤ s → s ≤ T → ‖y s - x0‖ ≤ 1 + T + K := by
  intro s hs hsT
  have hs0 : 0 ≤ s := hr.le.trans hs
  have hT : 0 ≤ T := hs0.trans hsT
  have hkin : 0 ≤ s / A * ‖v s‖ ^ 2 := by positivity
  have hI : (∫ u in r..s, ‖v u‖ ^ 2) ≤ 2*K := by linarith only [he s hs, hkin]
  have hv' : ContinuousOn v (Set.Icc r s) := hv.mono (fun _ hu => hu.1)
  have hcs := interval_integral_norm_le_sqrt_mul_sqrt hs (by positivity : 0 ≤ 2*K) hv' hI
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hd u ((Set.uIcc_of_le hs ▸ hu).1)) (hv'.intervalIntegrable_of_Icc hs)
  rw [hinit] at hftc
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := v) hs
  rw [hftc] at hn
  have hroot : Real.sqrt (s-r) * Real.sqrt (2*K) ≤ 1+T+K := by
    have h0 : 0 ≤ Real.sqrt (s-r) * Real.sqrt (2*K) := by positivity
    have hsq : (Real.sqrt (s-r) * Real.sqrt (2*K)) ^ 2 = (s-r)*(2*K) := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hs), Real.sq_sqrt (by positivity : 0 ≤ 2*K)]
    have hR : 0 ≤ 1+T+K := by positivity
    have hTK : 2*T*K ≤ (1+T+K)^2 := by nlinarith only [sq_nonneg (T-K), hT, hK]
    have hmul : (s-r)*(2*K) ≤ T*(2*K) :=
      mul_le_mul_of_nonneg_right (by linarith only [hsT, hr]) (by positivity)
    nlinarith only [hsq, hTK, hmul, h0, hR]
  exact hn.trans (hcs.trans hroot)

theorem energy_mass_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : H) (s T A K : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hA : 0 < A) (hK : 0 ≤ K) (he : s/A*‖v‖^2 ≤ K) :
    ‖(2*s/A) • v‖ ≤ 2*(1+T+K)/Real.sqrt A := by
  have hT : 0 ≤ T := hs.trans hsT
  have hsqA := Real.sq_sqrt hA.le
  have hsqrt : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hE : s*‖v‖^2 ≤ K*A := by
    have h := (div_le_iff₀ hA).1 (show s*‖v‖^2/A ≤ K by convert he using 1 <;> ring)
    simpa only [div_mul_eq_mul_div] using h
  have hmul := mul_le_mul_of_nonneg_left hE hs
  have hTK : T*K ≤ (1+T+K)^2 := by nlinarith only [sq_nonneg (T-K), hT, hK]
  have hST := mul_le_mul_of_nonneg_right hsT (mul_nonneg hK hA.le)
  have hTK' := mul_le_mul_of_nonneg_right hTK hA.le
  have hlin : s*‖v‖ ≤ (1+T+K)*Real.sqrt A := by
    have hnonneg : 0 ≤ (1+T+K)*Real.sqrt A := by positivity
    have hsq : (s*‖v‖)^2 ≤ ((1+T+K)*Real.sqrt A)^2 := by
      simp only [mul_pow, hsqA]
      calc
        _ = s*(s*‖v‖^2) := by ring
        _ ≤ s*(K*A) := hmul
        _ ≤ T*(K*A) := hST
        _ = T*K*A := by ring
        _ ≤ _ := hTK'
    exact (sq_le_sq₀ (mul_nonneg hs (norm_nonneg _)) hnonneg).mp hsq
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2*s/A)]
  calc
    _ = 2*(s*‖v‖)/A := by ring
    _ ≤ 2*((1+T+K)*Real.sqrt A)/A := by gcongr
    _ = _ := by field_simp; nlinarith only [hsqA]

private theorem constant_time_energy_package {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 alpha : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 alpha
      (fun _ => beta0) (fun _ => 1) x0 x1)
    (h3 : 3 ≤ alpha) (ht0 : 0 < t0) (hb : 0 < beta0) (ha : -1 < alpha) :
    let r := rescalingStart t0 alpha ha
    let tau := fun s => Real.sqrt (2*(alpha+1)*s)
    let y := fun s => X.trajectory.x (tau s)
    let v := fun s => ((alpha+1)/tau s) • X.trajectory.velocity (tau s)
    ∀ s, r ≤ s → s/(alpha+1)*‖v s‖^2 +
      (1/2 : ℝ) * ∫ u in r..s, ‖v u‖^2 ≤
      (1/2 : ℝ)*‖x1‖^2 + P.f x0 - sInf (Set.range P.f) := by
  dsimp only
  let beta := fun _ : ℝ => beta0
  let r := rescalingStart t0 alpha ha
  let tau := fun s => Real.sqrt (2*(alpha+1)*s)
  let y := fun s => X.trajectory.x (tau s)
  let v := fun s => ((alpha+1)/tau s) • X.trajectory.velocity (tau s)
  let w := fun s => (-((alpha+1)^2/(tau s)^3)) • X.trajectory.velocity (tau s) +
    ((alpha+1)/tau s)^2 • X.trajectory.acceleration (tau s)
  have hd := timeChange_full_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X
  have hw := timeChange_within_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X
  have hode : ∀ s, r ≤ s → (2*s/(alpha+1)) • w s + v s +
      (beta0*Real.sqrt (2*s/(alpha+1))) • P.hessian (y s) (v s) + P.gradient (y s) = 0 := by
    intro s hs
    have he := timeChange_equation P t0 alpha x0 x1 ht0 h3 ha beta X s hs
    have htau : 0 < tau s := ((timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs).2.2.1
    have hA : alpha+1 ≠ 0 := by linarith only [h3]
    have hs0 : 0 ≤ s := (timeChange_clock_geometry t0 alpha ht0 h3 ha).1.le.trans hs
    have hroot : tau s/(alpha+1) = Real.sqrt (2*s/(alpha+1)) := by
      calc
        _ = tau s/Real.sqrt ((alpha+1)^2) := by rw [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < alpha+1)]
        _ = Real.sqrt (2*(alpha+1)*s/(alpha+1)^2) := (Real.sqrt_div (by positivity) _).symm
        _ = _ := by congr 1; field_simp
    have hc : tau s/(alpha+1)*beta (tau s) = beta0*Real.sqrt (2*s/(alpha+1)) := by
      dsimp [beta]
      rw [hroot, mul_comm]
    change (2*s/(alpha+1)) • derivWithin (derivWithin y (Set.Ici r)) (Set.Ici r) s +
      derivWithin y (Set.Ici r) s + (tau s/(alpha+1)*beta (tau s)) •
        P.hessian (y s) (derivWithin y (Set.Ici r) s) + P.gradient (y s) = 0 at he
    rw [hc] at he
    have hv : derivWithin y (Set.Ici r) s = v s := (hw s hs).1
    have hw' : derivWithin (derivWithin y (Set.Ici r)) (Set.Ici r) s = w s := (hw s hs).2.1
    rwa [hv, hw'] at he
  have hi := timeChange_cauchy_data P t0 alpha x0 x1 ht0 h3 ha beta X
  have hv0 : v r = ((alpha+1)/t0) • x1 := by
    have h := hi.2
    change derivWithin y (Set.Ici r) r = _ at h
    rw [(hw r le_rfl).1] at h
    exact h
  intro s hs
  exact timeChange_energy_bound P alpha beta0 t0 x0 x1 y v w (fun s => beta0*Real.sqrt (2*s/(alpha+1)))
    h3 ht0 (by fun_prop) (fun _ _ => mul_nonneg hb.le (Real.sqrt_nonneg _)) hd hode ⟨hi.1,hv0⟩
    (hessian_quadratic_nonneg_of_convex P (smooth_objective_hasFDerivAt P) (smooth_gradient_hasFDerivAt P)) hs


private theorem constant_time_comparison_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (Y : SteepestDescentTrajectory H P x0)
    (ht0 : 0 < t0) (hbeta : 0 < beta0) (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (alpha : ℝ) (h3 : 3 ≤ alpha)
      (X : DinAvdTrajectory H P t0 alpha
        (fun _ => beta0) (fun _ => 1) x0 x1)
      (s : ℝ), t0^2/(2*(alpha+1)) ≤ s → s ≤ T →
      ‖X.trajectory.x (Real.sqrt (2*(alpha+1)*s)) - Y.y s‖ ≤ C/Real.sqrt (alpha+1) := by
  let K := (1/2 : ℝ)*‖x1‖^2 + P.f x0 - sInf (Set.range P.f)
  obtain ⟨m, hm⟩ := P.boundedBelow
  have hbelow : BddBelow (Set.range P.f) := ⟨m, by rintro _ ⟨z,rfl⟩; exact hm z⟩
  have hfloor := csInf_le hbelow (show P.f x0 ∈ Set.range P.f from ⟨x0,rfl⟩)
  have hK : 0 ≤ K := by dsimp [K]; nlinarith only [hfloor, sq_nonneg ‖x1‖]
  let R := 1+T+K
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hY : ContinuousOn Y.y (Set.Icc (0 : ℝ) T) :=
    fun u hu => (Y.derivative u hu.1).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  let Rball := R + max B 0 + ‖x0‖ + 1
  have hRb : 0 ≤ Rball := by dsimp [Rball]; positivity
  let ball := Metric.closedBall x0 Rball
  obtain ⟨L,hL,hLip⟩ := P.gradientLipschitzOnBounded ball Metric.isBounded_closedBall
  have hx0 : x0 ∈ ball := Metric.mem_closedBall_self hRb
  let G := L*Rball + ‖P.gradient x0‖
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hYball : ∀ u, 0 ≤ u → u ≤ T → Y.y u ∈ ball := by
    intro u hu huT
    change Y.y u ∈ Metric.closedBall x0 Rball
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖Y.y u-x0‖ ≤ ‖Y.y u‖+‖x0‖ := norm_sub_le _ _
      _ ≤ B+‖x0‖ := add_le_add (hB u ⟨hu,huT⟩) le_rfl
      _ ≤ Rball := by dsimp [Rball]; linarith only [hR, le_max_left B 0]
  have hgradbound : ∀ z ∈ ball, ‖P.gradient z‖ ≤ G := by
    intro z hz
    have hl := hLip hz hx0
    have hdist : ‖z-x0‖ ≤ Rball := by
      change dist z x0 ≤ Rball at hz
      simpa only [dist_eq_norm] using hz
    calc
      ‖P.gradient z‖ ≤ ‖P.gradient z-P.gradient x0‖+‖P.gradient x0‖ := norm_le_norm_sub_add _ _
      _ ≤ L*Rball+‖P.gradient x0‖ := add_le_add
        (hl.trans (mul_le_mul_of_nonneg_left hdist hL)) le_rfl
  let D := beta0*Real.sqrt (2*T)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let E := 2*R+2*(‖x0‖+R)+D*G
  let I := E+G*t0^2/2
  let C := (I+L*E*T+D*G)*Real.exp (L*T)+E
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro alpha h3 X s hs hsT
  have ha : -1 < alpha := by linarith only [h3]
  have hA : 0 < alpha+1 := by linarith only [h3]
  have hsqrt : 0 < Real.sqrt (alpha+1) := Real.sqrt_pos.2 hA
  have hrootle : Real.sqrt (alpha+1) ≤ alpha+1 :=
    Real.sqrt_le_iff.mpr ⟨hA.le, by nlinarith only [h3]⟩
  let r := rescalingStart t0 alpha ha
  let tau := fun u => Real.sqrt (2*(alpha+1)*u)
  let y := fun u => X.trajectory.x (tau u)
  let v := fun u => ((alpha+1)/tau u) • X.trajectory.velocity (tau u)
  let w := fun u => (-((alpha+1)^2/(tau u)^3)) • X.trajectory.velocity (tau u) +
    ((alpha+1)/tau u)^2 • X.trajectory.acceleration (tau u)
  let Phi := fun z : H => z
  let rho := fun u : ℝ => beta0*Real.sqrt (2*u/(alpha+1))
  let drho := fun u : ℝ => beta0/((alpha+1)*Real.sqrt (2*u/(alpha+1)))
  let Q := fun u => (1-2/(alpha+1)) • y u + rho u • P.gradient (y u) + (2*u/(alpha+1)) • v u
  let Z := fun u => Phi (Y.y u)
  have hr : 0 < r := (timeChange_clock_geometry t0 alpha ht0 h3 ha).1
  have hrT : r ≤ T := hs.trans hsT
  have hd := timeChange_full_derivatives P t0 alpha x0 x1 ht0 h3 ha
    (fun _ => beta0) X
  have hi := timeChange_cauchy_data P t0 alpha x0 x1 ht0 h3 ha
    (fun _ => beta0) X
  have he := constant_time_energy_package P t0 beta0 alpha x0 x1 X h3 ht0 hbeta ha
  have hv : ContinuousOn v (Set.Ici r) :=
    fun u hu => (hd u hu).2.continuousAt.continuousWithinAt
  have hpos : ∀ u, r ≤ u → u ≤ T → ‖y u-x0‖ ≤ R :=
    energy_position_bound y v x0 r T (alpha+1) K hr hA hK
      (fun u hu => (hd u hu).1) hv hi.1 he
  have hyball : ∀ u, r ≤ u → u ≤ T → y u ∈ ball := by
    intro u hu huT
    change y u ∈ Metric.closedBall x0 Rball
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hpos u hu huT).trans (by dsimp [Rball]; linarith only [le_max_right B 0, norm_nonneg x0])
  have hmass : ∀ u, r ≤ u → u ≤ T → ‖(2*u/(alpha+1)) • v u‖ ≤ 2*R/Real.sqrt (alpha+1) := by
    intro u hu huT
    have hInt : 0 ≤ ∫ z in r..u, ‖v z‖^2 :=
      intervalIntegral.integral_nonneg hu (fun _ _ => sq_nonneg _)
    have hEu : u/(alpha+1)*‖v u‖^2+(1/2 : ℝ)*∫ z in r..u, ‖v z‖^2 ≤ K := he u hu
    exact energy_mass_bound (v u) u T (alpha+1) K (hr.le.trans hu) huT hA hK
      (by linarith only [hEu, hInt])
  have hrho : ∀ u, r ≤ u → HasDerivAt rho (drho u) u := by
    intro u hu
    have hu0 : 0 < u := hr.trans_le hu
    have harg : 0 < 2*u/(alpha+1) := by positivity
    have hd := ((Real.hasDerivAt_sqrt harg.ne').comp u
      (((hasDerivAt_id u).const_mul 2).div_const (alpha+1))).const_mul beta0
    convert hd using 1 <;> dsimp [rho,drho]
    field_simp
    <;> ring
  have hcrho : ContinuousOn rho (Set.Icc r T) := by fun_prop
  have hcdrho : ContinuousOn drho (Set.Icc r T) := by
    apply ContinuousOn.div continuousOn_const
    apply continuousOn_const.mul
    apply Real.continuous_sqrt.continuousOn.comp (by fun_prop) (fun _ _ => Set.mem_univ _)
    intro u hu
    have hu0 : 0 < u := hr.trans_le hu.1
    exact mul_ne_zero hA.ne' (Real.sqrt_pos.2 (by positivity)).ne'
  have hrho0 : ∀ u, r ≤ u → 0 ≤ rho u := fun _ _ => mul_nonneg hbeta.le (Real.sqrt_nonneg _)
  have hdrho0 : ∀ u, r ≤ u → 0 ≤ drho u := by intro u hu; dsimp [drho]; positivity
  have hrhobound : ∀ u, r ≤ u → u ≤ T → rho u ≤ D/Real.sqrt (alpha+1) := by
    intro u hu huT
    have hu0 : 0 ≤ u := hr.le.trans hu
    dsimp [rho,D]
    rw [Real.sqrt_div (by positivity : 0 ≤ 2*u)]
    calc
      _ = (beta0*Real.sqrt (2*u))/Real.sqrt (alpha+1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [huT])) hbeta.le) hsqrt.le
  have hres : ∀ u, r ≤ u → u ≤ T → ‖Q u-Phi (y u)‖ ≤ E/Real.sqrt (alpha+1) := by
    intro u hu huT
    have hyn : ‖y u‖ ≤ ‖x0‖+R := by
      have hn := norm_le_norm_sub_add (y u) x0
      linarith only [hn,hpos u hu huT]
    have hsmall : (2/(alpha+1))*‖y u‖ ≤ 2*(‖x0‖+R)/Real.sqrt (alpha+1) := by
      calc
        _ ≤ (2/(alpha+1))*(‖x0‖+R) := mul_le_mul_of_nonneg_left hyn (by positivity)
        _ = (2*(‖x0‖+R))/(alpha+1) := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsqrt hrootle
    have hgsmall : ‖rho u • P.gradient (y u)‖ ≤ D*G/Real.sqrt (alpha+1) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hrho0 u hu)]
      have h := mul_le_mul (hrhobound u hu huT) (hgradbound _ (hyball u hu huT))
        (norm_nonneg _) (by positivity : 0 ≤ D/Real.sqrt (alpha+1))
      convert h using 1 <;> ring
    have hq : Q u-Phi (y u) = rho u • P.gradient (y u) +
        (2*u/(alpha+1)) • v u - (2/(alpha+1)) • y u := by dsimp [Q,Phi]; module
    rw [hq]
    have hsm : ‖(2/(alpha+1)) • y u‖ = (2/(alpha+1))*‖y u‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hA)]
    calc
      _ ≤ ‖rho u • P.gradient (y u)‖+‖(2*u/(alpha+1)) • v u‖+
          ‖(2/(alpha+1)) • y u‖ := (norm_sub_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ D*G/Real.sqrt (alpha+1)+2*R/Real.sqrt (alpha+1)+2*(‖x0‖+R)/Real.sqrt (alpha+1) := by
        rw [hsm]
        exact add_le_add (add_le_add hgsmall (hmass u hu huT)) hsmall
      _ = _ := by dsimp [E]; ring
  have hode : ∀ u, r ≤ u → (2*u/(alpha+1)) • w u + v u +
      rho u • P.hessian (y u) (v u) + P.gradient (y u) = 0 := by
    intro u hu
    have h := timeChange_equation P t0 alpha x0 x1 ht0 h3 ha (fun _ => beta0) X u hu
    have hw := timeChange_within_derivatives P t0 alpha x0 x1 ht0 h3 ha (fun _ => beta0) X u hu
    have hu0 : 0 ≤ u := hr.le.trans hu
    have hroot : tau u/(alpha+1) = Real.sqrt (2*u/(alpha+1)) := by
      calc
        _ = tau u/Real.sqrt ((alpha+1)^2) := by rw [Real.sqrt_sq_eq_abs,abs_of_pos hA]
        _ = Real.sqrt (2*(alpha+1)*u/(alpha+1)^2) := (Real.sqrt_div (by positivity) _).symm
        _ = _ := by congr 1; field_simp
    have hc : tau u/(alpha+1)*beta0 = rho u := by dsimp [rho]; rw [hroot,mul_comm]
    change (2*u/(alpha+1)) • derivWithin (derivWithin y (Set.Ici r)) (Set.Ici r) u +
      derivWithin y (Set.Ici r) u + (tau u/(alpha+1)*beta0) •
        P.hessian (y u) (derivWithin y (Set.Ici r) u) + P.gradient (y u) = 0 at h
    rw [hc,hw.1,hw.2.1] at h
    exact h
  let force := fun u => drho u • P.gradient (y u)
  have hQ : ∀ u ∈ Set.Icc r T, HasDerivAt Q (-P.gradient (y u) + force u) u :=
    fun u hu => timeChange_Q_hasDerivAt P y v rho alpha u (drho u) (w u)
      (hd u hu.1).1 (hd u hu.1).2 (hrho u hu.1) (hode u hu.1)
  have hZ : ∀ u ∈ Set.Icc r T, HasDerivAt Z (-P.gradient (Y.y u)) u := by
    intro u hu
    have h := Y.derivative u (hr.le.trans hu.1)
    have hv := eq_neg_of_add_eq_zero_left (Y.satisfies u (hr.le.trans hu.1))
    simpa only [hv] using h
  have hYgrad : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖P.gradient (Y.y u)‖ ≤ G :=
    fun u hu => hgradbound _ (hYball u hu.1 hu.2)
  have hdispZ : ‖Phi x0-Z r‖ ≤ G*r := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (show HasDerivAt Y.y (-P.gradient (Y.y u)) u from by
        have h := Y.derivative u hu.1
        rwa [eq_neg_of_add_eq_zero_left (Y.satisfies u hu.1)] at h).hasDerivWithinAt)
      (fun u hu => by simpa only [norm_neg] using hYgrad u ⟨hu.1,hu.2.le⟩)
      r (show r ∈ Set.Icc (0 : ℝ) T from ⟨hr.le,hrT⟩)
    rw [norm_sub_rev]
    simpa only [Z,Phi,Y.initial,sub_zero] using h
  have hinit : ‖Q r-Z r‖ ≤ I/Real.sqrt (alpha+1) := by
    have hres0 := hres r le_rfl hrT
    have htri := norm_sub_le_norm_sub_add_norm_sub (Q r) (Phi x0) (Z r)
    have hy0 : y r = x0 := hi.1
    rw [hy0] at hres0
    have hrbound : G*r ≤ (G*t0^2/2)/Real.sqrt (alpha+1) := by
      calc
        _ = (G*t0^2/2)/(alpha+1) := by dsimp [r,rescalingStart]; field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hsqrt hrootle
    calc
      _ ≤ E/Real.sqrt (alpha+1)+(G*t0^2/2)/Real.sqrt (alpha+1) :=
        htri.trans (add_le_add hres0 (hdispZ.trans hrbound))
      _ = _ := by dsimp [I]; ring
  have hstate : ∀ u, r ≤ u → u ≤ T → ‖y u-Y.y u‖ ≤ ‖Q u-Z u‖+E/Real.sqrt (alpha+1) := by
    intro u hu huT
    have hexp : ‖y u-Y.y u‖ ≤ ‖Phi (y u)-Phi (Y.y u)‖ := le_rfl
    have htri := norm_sub_le_norm_sub_add_norm_sub (Phi (y u)) (Q u) (Z u)
    rw [norm_sub_rev (Phi (y u)) (Q u)] at htri
    exact hexp.trans ((htri.trans (add_le_add (hres u hu huT) le_rfl)).trans_eq (add_comm _ _))
  have hLip' : ∀ u ∈ Set.Icc r T, ‖P.gradient (y u)-P.gradient (Y.y u)‖ ≤
      L*(‖Q u-Z u‖+E/Real.sqrt (alpha+1)) := by
    intro u hu
    exact (hLip (hyball u hu.1 hu.2) (hYball u (hr.le.trans hu.1) hu.2)).trans
      (mul_le_mul_of_nonneg_left (hstate u hu.1 hu.2) hL)
  have hcgy : ContinuousOn (fun u => P.gradient (y u)) (Set.Icc r T) :=
    (smooth_gradient_contDiff_one P).continuous.comp_continuousOn
      (fun u hu => (hd u hu.1).1.continuousAt.continuousWithinAt)
  have hcgz : ContinuousOn (fun u => P.gradient (Y.y u)) (Set.Icc r T) :=
    (smooth_gradient_contDiff_one P).continuous.comp_continuousOn
      (hY.mono (fun u hu => ⟨hr.le.trans hu.1,hu.2⟩))
  have hcforce : ContinuousOn force (Set.Icc r T) := hcdrho.smul hcgy
  have hforce : ∀ u ∈ Set.Icc r T, ∫ z in r..u, ‖force z‖ ≤ D*G/Real.sqrt (alpha+1) := by
    intro u hu
    have hsub : Set.uIcc r u ⊆ Set.Icc r T := by
      rw [Set.uIcc_of_le hu.1]
      exact fun z hz => ⟨hz.1,hz.2.trans hu.2⟩
    have hi1 : IntervalIntegrable (fun z => ‖force z‖) MeasureTheory.volume r u :=
      (hcforce.norm.mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun z => drho z*G) MeasureTheory.volume r u :=
      ((hcdrho.mono hsub).mul_const G).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hu.1 hi1 hi2 (fun z hz => by
      rw [show force z = drho z • P.gradient (y z) from rfl,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg (hdrho0 z hz.1)]
      exact mul_le_mul_of_nonneg_left (hgradbound _ (hyball z hz.1 (hz.2.trans hu.2))) (hdrho0 z hz.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hrho z (hsub hz).1) ((hcdrho.mono hsub).intervalIntegrable)
    rw [intervalIntegral.integral_mul_const,hftc] at hmono
    calc
      _ ≤ (rho u-rho r)*G := hmono
      _ ≤ rho u*G := mul_le_mul_of_nonneg_right (sub_le_self _ (hrho0 r le_rfl)) hG
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hrhobound u hu.1 hu.2) hG
        convert h using 1 <;> ring
  have hstab := integrated_perturbation_bound Q Z (fun u => P.gradient (y u))
    (fun u => P.gradient (Y.y u)) force r T
    (E/Real.sqrt (alpha+1)) (I/Real.sqrt (alpha+1)) L (D*G/Real.sqrt (alpha+1))
    hrT (by positivity) (by positivity) hL (by positivity) hQ hZ hcgy hcgz hcforce hLip' hinit hforce s ⟨hs,hsT⟩
  have hexp : Real.exp (L*(s-r)) ≤ Real.exp (L*T) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hsT,hr]) hL)
  have hB : 0 ≤ (I+L*E*T+D*G)/Real.sqrt (alpha+1) := by positivity
  have hcoef : I/Real.sqrt (alpha+1)+L*(E/Real.sqrt (alpha+1))*(T-r)+D*G/Real.sqrt (alpha+1) ≤
      (I+L*E*T+D*G)/Real.sqrt (alpha+1) := by
    calc
      _ = (I+L*E*(T-r)+D*G)/Real.sqrt (alpha+1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by
        have h := mul_nonneg (mul_nonneg hL hE) hr.le
        nlinarith only [h]) hsqrt.le
  have hfinal := (hstate s hs hsT).trans (add_le_add
    (hstab.trans (mul_le_mul hcoef hexp (Real.exp_pos _).le hB)) le_rfl)
  convert hfinal using 1
  dsimp [C]
  ring


/-- Theorem 3.1. The rescaling of each original trajectory satisfies the rescaled
ODE and its Cauchy data on the rescaled half-line. Its constant extension has the
uniform squared-error estimate on every bounded time interval, hence converges
uniformly there as the real parameter tends to positive infinity.

The ambient formula for `y` is used only on `Ici (s0 a)`. Both derivatives are
within this set, so the differential conclusions include its right endpoint
without imposing regularity below it. -/
theorem constant_hessian_rescaling_converges {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (hbeta0 : 0 < beta0)
    (X : ∀ a : {alpha : ℝ // 3 ≤ alpha},
      DinAvdTrajectory H P t0 (a : ℝ) (fun _ => beta0) (fun _ => 1) x0 x1)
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
    (∀ a, (∀ s, s0 a ≤ s →
      HasDerivWithinAt (y a) (dy a s) (Set.Ici (s0 a)) s ∧
      HasDerivWithinAt (dy a) (ddy a s) (Set.Ici (s0 a)) s ∧
      (2 * s / ((a : ℝ) + 1)) • ddy a s + dy a s +
        (beta0 * Real.sqrt (2 * s / ((a : ℝ) + 1))) •
          P.hessian (y a s) (dy a s) + P.gradient (y a s) = 0) ∧
      y a (s0 a) = x0 ∧
      dy a (s0 a) = (((a : ℝ) + 1) / t0) • x1) ∧
    (∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : {alpha : ℝ // 3 ≤ alpha}) (s : ℝ) (hs : 0 ≤ s), s ≤ T →
        ‖tilde a ⟨s, hs⟩ - Y.y s‖ ^ 2 ≤ C / Real.sqrt ((a : ℝ) + 1))  := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro a
    have ha : -1 < (a : ℝ) := by linarith only [a.property]
    have hw := timeChange_within_derivatives P t0 (a : ℝ) x0 x1 ht0 a.property ha
      (fun _ => beta0) (X a)
    refine ⟨?_, timeChange_cauchy_data P t0 (a : ℝ) x0 x1 ht0 a.property ha
      (fun _ => beta0) (X a)⟩
    intro s hs
    refine ⟨(hw s hs).2.2.1, (hw s hs).2.2.2, ?_⟩
    have heq := timeChange_equation P t0 (a : ℝ) x0 x1 ht0 a.property ha
      (fun _ => beta0) (X a) s hs
    have hA : 0 < (a : ℝ) + 1 := by linarith only [a.property]
    have hs0 : 0 ≤ s := (timeChange_clock_geometry t0 (a : ℝ) ht0 a.property ha).1.le.trans hs
    have hroot : Real.sqrt (2 * ((a : ℝ) + 1) * s) / ((a : ℝ) + 1) =
        Real.sqrt (2 * s / ((a : ℝ) + 1)) := by
      calc
        _ = Real.sqrt (2 * ((a : ℝ) + 1) * s) / Real.sqrt (((a : ℝ) + 1) ^ 2) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_pos hA]
        _ = Real.sqrt (2 * ((a : ℝ) + 1) * s / (((a : ℝ) + 1) ^ 2)) :=
          (Real.sqrt_div (by positivity : 0 ≤ 2 * ((a : ℝ) + 1) * s) _).symm
        _ = _ := by congr 1; field_simp
    simpa only [hroot, mul_comm beta0] using heq
  · intro T hT
    obtain ⟨C,hC,hpost⟩ := constant_time_comparison_rate P t0 beta0 x0 x1 Y ht0 hbeta0 T hT
    let D := P.f x0-sInf (Set.range P.f)
    obtain ⟨m,hm⟩ := P.boundedBelow
    have hbelow : BddBelow (Set.range P.f) := ⟨m, by rintro _ ⟨z,rfl⟩; exact hm z⟩
    have hD : 0 ≤ D := sub_nonneg.mpr (csInf_le hbelow ⟨x0,rfl⟩)
    refine ⟨C^2+D*t0^2/2, by positivity, ?_⟩
    intro a s hs hsT
    have ha : -1 < (a : ℝ) := by linarith only [a.property]
    let r := rescalingStart t0 (a : ℝ) ha
    have hA : 0 < (a : ℝ)+1 := by linarith only [a.property]
    have hsqrt : 0 < Real.sqrt ((a : ℝ)+1) := Real.sqrt_pos.2 hA
    have hrootle : Real.sqrt ((a : ℝ)+1) ≤ (a : ℝ)+1 :=
      Real.sqrt_le_iff.mpr ⟨hA.le, by nlinarith only [a.property]⟩
    change ‖(if s<r then x0 else (X a).trajectory.x (Real.sqrt (2*((a : ℝ)+1)*s))) - Y.y s‖^2 ≤ _
    by_cases hsr : s<r
    · rw [if_pos hsr,norm_sub_rev]
      have hy : ContinuousOn Y.y (Set.Icc 0 s) :=
        fun u hu => (Y.derivative u hu.1).continuousAt.continuousWithinAt
      have hv : ContinuousOn Y.dy (Set.Icc 0 s) := by
        apply ((smooth_gradient_contDiff_one P).continuous.comp_continuousOn hy).neg.congr
        intro u hu
        exact eq_neg_of_add_eq_zero_left (Y.satisfies u hu.1)
      have he := steepest_descent_energy_bound P Y (smooth_objective_hasFDerivAt P)
        (smooth_gradient_hasFDerivAt P) hs
      have hcs := interval_integral_norm_le_sqrt_mul_sqrt hs hD hv he
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => Y.derivative u ((Set.uIcc_of_le hs ▸ hu).1)) (hv.intervalIntegrable_of_Icc hs)
      rw [Y.initial] at hftc
      have hn := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
        (f := Y.dy) hs
      rw [hftc] at hn
      have he' : ‖Y.y s-x0‖^2 ≤ s*D := by
        have h := pow_le_pow_left₀ (norm_nonneg _) (hn.trans hcs) 2
        simpa only [sub_zero,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt hD] using h
      calc
        _ ≤ s*D := he'
        _ ≤ r*D := mul_le_mul_of_nonneg_right hsr.le hD
        _ = (D*t0^2/2)/((a : ℝ)+1) := by dsimp [r,rescalingStart]; field_simp
        _ ≤ (D*t0^2/2)/Real.sqrt ((a : ℝ)+1) :=
          div_le_div_of_nonneg_left (by positivity) hsqrt hrootle
        _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg C]) hsqrt.le
    · rw [if_neg hsr]
      have hb := hpost (a : ℝ) a.property (X a) s (le_of_not_gt hsr) hsT
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hb 2
      calc
        _ ≤ (C/Real.sqrt ((a : ℝ)+1))^2 := hpow
        _ = C^2/((a : ℝ)+1) := by rw [div_pow,Real.sq_sqrt hA.le]
        _ ≤ C^2/Real.sqrt ((a : ℝ)+1) := div_le_div_of_nonneg_left (sq_nonneg C) hsqrt hrootle
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [mul_nonneg hD (sq_nonneg t0)]) hsqrt.le



end Attouch2024
