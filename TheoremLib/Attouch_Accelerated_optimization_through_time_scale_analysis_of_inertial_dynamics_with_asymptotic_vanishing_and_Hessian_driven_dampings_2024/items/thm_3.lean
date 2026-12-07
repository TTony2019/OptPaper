import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.thm_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_3
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_4

namespace AttouchTimeScale

private theorem inverse_time_clock_hasDeriv {a s : ℝ} (ha : -1 < a) (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => Real.sqrt (2 * (a + 1) * r))
      ((a + 1) / Real.sqrt (2 * (a + 1) * s)) s := by
  have ha1 : 0 < a + 1 := by linarith
  have hrad : 0 < 2 * (a + 1) * s := by positivity
  have hlinear : HasDerivAt (fun r : ℝ => 2 * (a + 1) * r) (2 * (a + 1)) s := by
    convert (hasDerivAt_id s).const_mul (2 * (a + 1)) using 1 <;> ring_nf
  have hsqrt := (Real.hasDerivAt_sqrt hrad.ne').comp s hlinear
  convert hsqrt using 1
  field_simp [Real.sq_sqrt hrad.le]

/-- Convexity makes the directional derivative of the gradient nonnegative. -/
theorem inverse_time_smoothConvexProblem_hessian_quadratic_nonneg
    {H : Type*} [NormedAddCommGroup H]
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

/-- The specified gradient is the Riesz representative of the Fréchet derivative. -/
private theorem smoothConvexProblem_gradient_hasFDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (z : H) :
    HasFDerivAt P.f (innerSL ℝ (P.gradient z)) z := by
  have hfd := P.continuouslyDifferentiable.differentiable_one z |>.hasFDerivAt
  have heq : fderiv ℝ P.f z = innerSL ℝ (P.gradient z) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (hfd.hasLineDerivAt v).unique (P.gradientIsDerivative z v)
  simpa [heq] using hfd

/-- A total representative of the accepted rescaling. Only its restriction to the
rescaled half-line is differentiated; the negative-time branch is immaterial. -/
noncomputable def inverseTimeRescaledCurve {H : Type*} (x : ℝ → H)
    (alpha : ℝ) (halpha : -1 < alpha) : ℝ → H :=
  fun s => if hs : 0 ≤ s then rescaledTrajectory x alpha s halpha hs else x 0

/-- Theorem 5.1(i): the rescaled equation and Cauchy data in a real Hilbert space.
The derivatives are taken within the trajectory's half-line, including at its
initial time; no derivative below that time is assumed. -/
theorem inverse_time_hessian_rescaling_equation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 alpha : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 alpha
      (fun t => beta0 * (alpha + 1) / t) (fun _ => 1) x0 x1)
    (halpha : 3 ≤ alpha) (ht0 : 0 < t0) (hbeta0 : 0 < beta0) :
    let ha : -1 < alpha := by linarith only [halpha]
    let s0 := rescalingStart t0 alpha ha
    let y := inverseTimeRescaledCurve X.trajectory.x alpha ha
    let dy := derivWithin y (Set.Ici s0)
    let ddy := derivWithin dy (Set.Ici s0)
    (∀ s, s0 ≤ s →
      HasDerivWithinAt y (dy s) (Set.Ici s0) s ∧
      HasDerivWithinAt dy (ddy s) (Set.Ici s0) s ∧
      (2 * s / (alpha + 1)) • ddy s + dy s +
        beta0 • P.hessian (y s) (dy s) + P.gradient (y s) = 0) ∧
    y s0 = x0 ∧ dy s0 = ((alpha + 1) / t0) • x1  := by
  let ha : -1 < alpha := by linarith only [halpha]
  let r := rescalingStart t0 alpha ha
  let y := inverseTimeRescaledCurve X.trajectory.x alpha ha
  let raw := fun s => X.trajectory.x (Real.sqrt (2 * (alpha + 1) * s))
  let dy := derivWithin y (Set.Ici r)
  let ddy := derivWithin dy (Set.Ici r)
  change (∀ s, r ≤ s → HasDerivWithinAt y (dy s) (Set.Ici r) s ∧
      HasDerivWithinAt dy (ddy s) (Set.Ici r) s ∧
      (2 * s / (alpha + 1)) • ddy s + dy s +
        beta0 • P.hessian (y s) (dy s) + P.gradient (y s) = 0) ∧
    y r = x0 ∧ dy r = ((alpha + 1) / t0) • x1
  have hgeom := Attouch2024.timeChange_clock_geometry t0 alpha ht0 halpha ha
  have heq : Set.EqOn y raw (Set.Ici r) := by
    intro s hs
    have hs0 : 0 ≤ s := hgeom.1.le.trans hs
    simp only [y, raw, inverseTimeRescaledCurve, dif_pos hs0, rescaledTrajectory, rescalingTime]
  have hdy : Set.EqOn dy (derivWithin raw (Set.Ici r)) (Set.Ici r) := by
    intro s hs
    exact derivWithin_congr heq (heq hs)
  have hddy : Set.EqOn ddy (derivWithin (derivWithin raw (Set.Ici r)) (Set.Ici r))
      (Set.Ici r) := by
    intro s hs
    exact derivWithin_congr hdy (hdy hs)
  have hw := Attouch2024.timeChange_within_derivatives P t0 alpha x0 x1 ht0 halpha ha
    (fun t => beta0 * (alpha + 1) / t) X
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hd1 := ((hw s hs).2.2.1).congr (fun u hu => heq hu) (heq hs)
    have hd2 := ((hw s hs).2.2.2).congr (fun u hu => hdy hu) (hdy hs)
    refine ⟨?_, ?_, ?_⟩
    · rw [hdy hs]
      exact hd1
    · rw [hddy hs]
      exact hd2
    · rw [heq hs, hdy hs, hddy hs]
      have he := Attouch2024.timeChange_equation P t0 alpha x0 x1 ht0 halpha ha
        (fun t => beta0 * (alpha + 1) / t) X s hs
      have htau : 0 < Real.sqrt (2 * (alpha + 1) * s) := (hgeom.2.2.2 s hs).2.2.1
      have hA : 0 < alpha + 1 := by linarith
      have hc : Real.sqrt (2 * (alpha + 1) * s) / (alpha + 1) *
          (beta0 * (alpha + 1) / Real.sqrt (2 * (alpha + 1) * s)) = beta0 := by
        field_simp
      simpa only [hc] using he
  · rw [heq (show r ∈ Set.Ici r from le_refl r)]
    exact (Attouch2024.timeChange_cauchy_data P t0 alpha x0 x1 ht0 halpha ha
      (fun t => beta0 * (alpha + 1) / t) X).1
  · rw [hdy (show r ∈ Set.Ici r from le_refl r)]
    exact (Attouch2024.timeChange_cauchy_data P t0 alpha x0 x1 ht0 halpha ha
      (fun t => beta0 * (alpha + 1) / t) X).2


open Attouch2024

private theorem inverse_time_energy_package {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 alpha : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 alpha
      (fun t => beta0 * (alpha+1)/t) (fun _ => 1) x0 x1)
    (h3 : 3 ≤ alpha) (ht0 : 0 < t0) (hb : 0 < beta0) (ha : -1 < alpha) :
    let r := rescalingStart t0 alpha ha
    let tau := fun s => Real.sqrt (2*(alpha+1)*s)
    let y := fun s => X.trajectory.x (tau s)
    let v := fun s => ((alpha+1)/tau s) • X.trajectory.velocity (tau s)
    ∀ s, r ≤ s → s/(alpha+1)*‖v s‖^2 +
      (1/2 : ℝ) * ∫ u in r..s, ‖v u‖^2 ≤
      (1/2 : ℝ)*‖x1‖^2 + P.f x0 - sInf (Set.range P.f) := by
  dsimp only
  let beta := fun t => beta0*(alpha+1)/t
  let r := rescalingStart t0 alpha ha
  let tau := fun s => Real.sqrt (2*(alpha+1)*s)
  let y := fun s => X.trajectory.x (tau s)
  let v := fun s => ((alpha+1)/tau s) • X.trajectory.velocity (tau s)
  let w := fun s => (-((alpha+1)^2/(tau s)^3)) • X.trajectory.velocity (tau s) +
    ((alpha+1)/tau s)^2 • X.trajectory.acceleration (tau s)
  have hd := timeChange_full_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X
  have hw := timeChange_within_derivatives P t0 alpha x0 x1 ht0 h3 ha beta X
  have hode : ∀ s, r ≤ s → (2*s/(alpha+1)) • w s + v s +
      beta0 • P.hessian (y s) (v s) + P.gradient (y s) = 0 := by
    intro s hs
    have he := timeChange_equation P t0 alpha x0 x1 ht0 h3 ha beta X s hs
    have htau : 0 < tau s := ((timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.2 s hs).2.2.1
    have hA : alpha+1 ≠ 0 := by linarith only [h3]
    have hc : tau s/(alpha+1)*beta (tau s) = beta0 := by
      dsimp [beta]
      field_simp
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
  exact timeChange_energy_bound P alpha beta0 t0 x0 x1 y v w (fun _ => beta0)
    h3 ht0 continuousOn_const (fun _ _ => hb.le) hd hode ⟨hi.1,hv0⟩
    (inverse_time_smoothConvexProblem_hessian_quadratic_nonneg P) hs


private theorem lm_phi_derivative {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H)
    (beta : ℝ) (x0 : H) (Y : LevenbergMarquardtTrajectory H P beta x0)
    (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun u => Y.y u + beta • P.gradient (Y.y u)) (-P.gradient (Y.y s)) s := by
  have h := (Y.derivative s hs).add
    (((smooth_gradient_hasFDerivAt P (Y.y s)).comp_hasDerivAt s (Y.derivative s hs)).const_smul beta)
  convert h using 1
  exact (eq_neg_of_add_eq_zero_left (Y.satisfies s hs)).symm

private theorem inverse_time_comparison_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (Y : LevenbergMarquardtTrajectory H P beta0 x0)
    (ht0 : 0 < t0) (T : ℝ) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (alpha : ℝ) (h3 : 3 ≤ alpha)
      (X : DinAvdTrajectory H P t0 alpha
        (fun t => beta0*(alpha+1)/t) (fun _ => 1) x0 x1)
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
  let E := 2*R+2*(‖x0‖+R)
  let I := E+G*t0^2/2
  let C := (I+L*E*T)*Real.exp (L*T)+E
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
  let Phi := fun z => z + beta0 • P.gradient z
  let Q := fun u => (1-2/(alpha+1)) • y u + beta0 • P.gradient (y u) + (2*u/(alpha+1)) • v u
  let Z := fun u => Phi (Y.y u)
  have hr : 0 < r := (timeChange_clock_geometry t0 alpha ht0 h3 ha).1
  have hrT : r ≤ T := hs.trans hsT
  have hd := timeChange_full_derivatives P t0 alpha x0 x1 ht0 h3 ha
    (fun t => beta0*(alpha+1)/t) X
  have hi := timeChange_cauchy_data P t0 alpha x0 x1 ht0 h3 ha
    (fun t => beta0*(alpha+1)/t) X
  have he := inverse_time_energy_package P t0 beta0 alpha x0 x1 X h3 ht0 Y.betaPositive ha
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
    have hq : Q u-Phi (y u) = (2*u/(alpha+1)) • v u - (2/(alpha+1)) • y u := by
      dsimp [Q,Phi]
      module
    rw [hq]
    calc
      _ ≤ ‖(2*u/(alpha+1)) • v u‖+‖(2/(alpha+1)) • y u‖ := norm_sub_le _ _
      _ ≤ 2*R/Real.sqrt (alpha+1)+2*(‖x0‖+R)/Real.sqrt (alpha+1) := by
        have hsm : ‖(2/(alpha+1)) • y u‖ = (2/(alpha+1))*‖y u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hA)]
        rw [hsm]
        exact add_le_add (hmass u hu huT) hsmall
      _ = _ := by dsimp [E]; ring
  have hode : ∀ u, r ≤ u → (2*u/(alpha+1)) • w u + v u +
      beta0 • P.hessian (y u) (v u) + P.gradient (y u) = 0 := by
    intro u hu
    have h := timeChange_equation P t0 alpha x0 x1 ht0 h3 ha
      (fun t => beta0*(alpha+1)/t) X u hu
    have hw := timeChange_within_derivatives P t0 alpha x0 x1 ht0 h3 ha
      (fun t => beta0*(alpha+1)/t) X u hu
    have htau : 0 < tau u := ((timeChange_clock_geometry t0 alpha ht0 h3 ha).2.2.2 u hu).2.2.1
    have hc : tau u/(alpha+1)*(beta0*(alpha+1)/tau u) = beta0 := by field_simp
    change (2*u/(alpha+1)) • derivWithin (derivWithin y (Set.Ici r)) (Set.Ici r) u +
      derivWithin y (Set.Ici r) u + (tau u/(alpha+1)*(beta0*(alpha+1)/tau u)) •
        P.hessian (y u) (derivWithin y (Set.Ici r) u) + P.gradient (y u) = 0 at h
    rw [hc, hw.1, hw.2.1] at h
    exact h
  have hQ : ∀ u ∈ Set.Icc r T, HasDerivAt Q (-P.gradient (y u) + (0 : H)) u := by
    intro u hu
    have h := timeChange_Q_hasDerivAt P y v (fun _ => beta0) alpha u 0 (w u)
      (hd u hu.1).1 (hd u hu.1).2 (hasDerivAt_const _ _) (hode u hu.1)
    simpa only [zero_smul, add_zero] using h
  have hZ : ∀ u ∈ Set.Icc r T, HasDerivAt Z (-P.gradient (Y.y u)) u :=
    fun u hu => lm_phi_derivative P beta0 x0 Y u (hr.le.trans hu.1)
  have hYgrad : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖P.gradient (Y.y u)‖ ≤ G :=
    fun u hu => hgradbound _ (hYball u hu.1 hu.2)
  have hdispZ : ‖Phi x0-Z r‖ ≤ G*r := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (lm_phi_derivative P beta0 x0 Y u hu.1).hasDerivWithinAt)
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
    have hexp := gradient_resolvent_expansive P beta0 Y.betaPositive.le (y u) (Y.y u)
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
  have hstab := integrated_perturbation_bound Q Z (fun u => P.gradient (y u))
    (fun u => P.gradient (Y.y u)) (fun _ => 0) r T
    (E/Real.sqrt (alpha+1)) (I/Real.sqrt (alpha+1)) L 0 hrT (by positivity) (by positivity) hL
    (by norm_num) hQ hZ hcgy hcgz continuousOn_const hLip' hinit
    (by intro u hu; simp) s ⟨hs,hsT⟩
  have hexp : Real.exp (L*(s-r)) ≤ Real.exp (L*T) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith only [hsT,hr]) hL)
  have hB : 0 ≤ (I+L*E*T)/Real.sqrt (alpha+1) := by positivity
  have hcoef : I/Real.sqrt (alpha+1)+L*(E/Real.sqrt (alpha+1))*(T-r)+0 ≤
      (I+L*E*T)/Real.sqrt (alpha+1) := by
    calc
      _ = (I+L*E*(T-r))/Real.sqrt (alpha+1) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by
        have h := mul_nonneg (mul_nonneg hL hE) hr.le
        nlinarith only [h]) hsqrt.le
  have hfinal := (hstate s hs hsT).trans (add_le_add
    (hstab.trans (mul_le_mul hcoef hexp (Real.exp_pos _).le hB)) le_rfl)
  convert hfinal using 1
  dsimp [C]
  ring

/-- Theorem 5.1(ii): in finite dimension the constant extensions converge
uniformly on each compact interval `[delta, T]` with `0 < delta < T` to the
Levenberg--Marquardt trajectory starting at `x0`. -/
theorem inverse_time_hessian_rescaling_converges {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H) (alpha : ℕ → ℝ)
    (X : ∀ n, DinAvdTrajectory H P t0 (alpha n)
      (fun t => beta0 * (alpha n + 1) / t) (fun _ => 1) x0 x1)
    (Y : LevenbergMarquardtTrajectory H P beta0 x0)
    (halpha : ∀ n, 3 ≤ alpha n)
    (halpha_tendsto : Filter.Tendsto alpha Filter.atTop Filter.atTop)
    (ht0 : 0 < t0) :
    let ha : ∀ n, -1 < alpha n := fun n => by linarith only [halpha n]
    ∀ delta T : ℝ, 0 < delta → delta < T →
      TendstoUniformlyOn
        (fun n => constantExtension x0 t0 (alpha n)
          (inverseTimeRescaledCurve (X n).trajectory.x (alpha n) (ha n)) (ha n))
        (fun s : Set.Ici (0 : ℝ) => Y.y s.1) Filter.atTop
        {s : Set.Ici (0 : ℝ) | s.1 ∈ Set.Icc delta T}  := by
  letI : CompleteSpace H := FiniteDimensional.complete ℝ H
  dsimp only
  intro delta T hdelta hdeltaT
  have hT : 0 < T := hdelta.trans hdeltaT
  obtain ⟨C,hC,hbound⟩ := inverse_time_comparison_rate P t0 beta0 x0 x1 Y ht0 T hT
  apply Metric.tendstoUniformlyOn_iff.2
  intro eps heps
  let threshold := max (t0^2/(2*delta)) ((C/eps)^2+1)
  have hevent := halpha_tendsto.eventually (Filter.eventually_ge_atTop threshold)
  filter_upwards [hevent] with n hn
  intro s hs
  have hA : 0 < alpha n+1 := by linarith only [halpha n]
  have hsqrt : 0 < Real.sqrt (alpha n+1) := Real.sqrt_pos.2 hA
  have hstart : t0^2/(2*(alpha n+1)) ≤ delta := by
    have hth : t0^2/(2*delta) ≤ alpha n+1 :=
      (le_max_left _ _).trans (hn.trans (le_add_of_nonneg_right zero_le_one))
    have h := (div_le_iff₀ (by positivity : 0 < 2*delta)).1 hth
    apply (div_le_iff₀ (by positivity : 0 < 2*(alpha n+1))).2
    nlinarith only [h]
  have hpow : (C/eps)^2 < alpha n+1 := by
    have h := (le_max_right (t0^2/(2*delta)) ((C/eps)^2+1)).trans hn
    linarith only [h]
  have hroot : C/eps < Real.sqrt (alpha n+1) :=
    (Real.lt_sqrt (div_nonneg hC heps.le)).2 hpow
  have hlt : C/Real.sqrt (alpha n+1) < eps := by
    apply (div_lt_iff₀ hsqrt).2
    have h := (div_lt_iff₀ heps).1 hroot
    nlinarith only [h]
  have hsr : rescalingStart t0 (alpha n) (by linarith only [halpha n]) ≤ (s : ℝ) :=
    hstart.trans hs.1
  have hs0 : 0 ≤ (s : ℝ) := s.property
  have hb := (hbound (alpha n) (halpha n) (X n) s hsr hs.2).trans_lt hlt
  rw [dist_eq_norm, norm_sub_rev]
  simpa only [constantExtension, if_neg (not_lt.mpr hsr), inverseTimeRescaledCurve,
    dif_pos hs0, rescaledTrajectory, rescalingTime] using hb


end AttouchTimeScale
