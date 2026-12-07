import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.thm_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_thm_3
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_3
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_4

namespace Attouch2024

noncomputable section

/-- The physical-time counterpart of the prescribed constant rescaled extension:
use the initial position before `t0`, and the solution trajectory from `t0` on.
This assigns no ODE or differentiability condition before `t0`. -/
def constantInitialExtension {H : Type*} (x0 : H) (t0 : ℝ) (x : ℝ → H) : ℝ → H :=
  fun t => if t < t0 then x0 else x t

/-- Specification data for the motivation in Remark 3.1. Each field contains a
proposition (or a family of propositions), not a proof of that proposition.

The bounded-interval approximation is the established large-parameter context.
The next two fields specify the integrability estimates suggested by that
approximation for large `alpha`. No threshold, eventual assertion, or transfer
of integrability from bounded-interval convergence is part of this data.
The last field records the established quadratic estimate being compared with
the suggested cubic estimate. Thus the proposed improvement is visible in the
specified weights, without asserting its optimality or its validity. -/
structure CubicGradientEstimateSuggestion where
  largeAlphaApproximation : Prop
  suggestedRescaledIntegrability : {alpha : ℝ // 3 ≤ alpha} → Prop
  suggestedCubicIntegrability : {alpha : ℝ // 3 ≤ alpha} → Prop
  establishedQuadraticIntegrability : {alpha : ℝ // 3 ≤ alpha} → Prop

/-- The actual propositions in Remark 3.1, using the family and approximation
context of Theorem 3.1. The rescaled extension is the accepted `constantExtension`
with threshold `rescalingStart t0 alpha`; its total lift is constant also at
negative arguments, which never enter the integrals or the approximation.
The physical extension uses the same initial value below `t0`.

In particular, the two `suggested` fields are definitions of the proposed
estimates, not hypotheses, theorems, or assertions for every sufficiently large
parameter. Their comparison with the quadratic field expresses the remark's
suggestion that the established weight two may be improved to weight three. -/
def cubicGradientEstimateSuggestion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (X : ∀ a : {alpha : ℝ // 3 ≤ alpha},
      DinAvdTrajectory H P t0 (a : ℝ) (fun _ => beta0) (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) : CubicGradientEstimateSuggestion :=
  let halpha : ∀ a : {alpha : ℝ // 3 ≤ alpha}, -1 < (a : ℝ) := fun a => by linarith only [a.property]
  let tilde : {alpha : ℝ // 3 ≤ alpha} → ℝ → H := fun a s =>
    if hs : 0 ≤ s then
      constantExtension x0 t0 (a : ℝ)
        (fun r => (X a).trajectory.x (Real.sqrt (2 * ((a : ℝ) + 1) * r)))
        (halpha a) ⟨s, hs⟩
    else x0
  let xbar : {alpha : ℝ // 3 ≤ alpha} → ℝ → H :=
    fun a => constantInitialExtension x0 t0 (X a).trajectory.x
  { largeAlphaApproximation :=
      ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (a : {alpha : ℝ // 3 ≤ alpha}) (s : ℝ), 0 ≤ s → s ≤ T →
          ‖tilde a s - Y.y s‖ ^ 2 ≤ C / Real.sqrt ((a : ℝ) + 1)
    suggestedRescaledIntegrability := fun a =>
      MeasureTheory.IntegrableOn
        (fun s : ℝ => s * ‖P.gradient (tilde a s)‖ ^ 2) (Set.Ici 0)
    suggestedCubicIntegrability := fun a =>
      MeasureTheory.IntegrableOn
        (fun t : ℝ => t ^ 3 * ‖P.gradient (xbar a t)‖ ^ 2) (Set.Ici 0)
    establishedQuadraticIntegrability := fun a =>
      MeasureTheory.IntegrableOn
        (fun t : ℝ => t ^ 2 * ‖P.gradient ((X a).trajectory.x t)‖ ^ 2)
        (Set.Ici t0) }

private theorem convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (x z : H) :
    P.f x-P.f z ≤ inner ℝ (P.gradient x) (x-z) := by
  let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z x
  have hl : HasDerivAt l (x-z) 1 := by
    convert ((hasDerivAt_id (𝕜 := ℝ) 1).smul_const (x-z)).add_const z using 1 <;> simp
  have hc : ConvexOn ℝ Set.univ (P.f ∘ l) := by
    simpa [l] using P.convex.comp_affineMap (AffineMap.lineMap z x)
  have hd : HasDerivAt (P.f ∘ l) (inner ℝ (P.gradient x) (x-z)) 1 := by
    have hx : HasFDerivAt P.f (innerSL ℝ (P.gradient x)) (l 1) := by
      simpa [l] using smooth_objective_hasFDerivAt P x
    simpa [innerSL_apply_apply] using hx.comp_hasDerivAt 1 hl
  have h := hc.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hd
  simpa [slope_def_field,l,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using h

private theorem quadratic_energy_dissipation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta alpha : ℝ) (x0 x1 z : H)
    (X : DinAvdTrajectory H P t0 alpha (fun _ => beta) (fun _ => 1) x0 x1)
    (h3 : 3 ≤ alpha) (hb : 0 < beta) (hz : ∀ x, P.f z ≤ P.f x)
    (t : ℝ) (ht : t0 ≤ t) (htb : beta < t) :
    let q := fun u => (alpha-1) • (X.trajectory.x u-z) +
      u • (X.trajectory.velocity u+beta • P.gradient (X.trajectory.x u))
    let E := fun u => u^2*(P.f (X.trajectory.x u)-P.f z)+
      (u/(2*(u-beta)))*‖q u‖^2
    ∃ d : ℝ, HasDerivAt E d t ∧ d ≤ -beta*t^2*‖P.gradient (X.trajectory.x t)‖^2 := by
  dsimp only
  let x := X.trajectory.x
  let v := X.trajectory.velocity
  let g := fun u => P.gradient (x u)
  let q := fun u => (alpha-1) • (x u-z)+u • (v u+beta • g u)
  have ht0 : 0 < t := hb.trans htb
  have hd := X.trajectory.positionDerivative t ht
  have hv := X.trajectory.velocityDerivative t ht
  have hg := (smooth_gradient_hasFDerivAt P (x t)).comp_hasDerivAt t hd
  have hq0 := (hd.sub_const z).const_smul (alpha-1)
  have hq := hq0.add ((hasDerivAt_id t).smul (hv.add (hg.const_smul beta)))
  have hode : X.trajectory.acceleration t+(alpha/t) • v t+
      beta • P.hessian (x t) (v t)+g t = 0 := by
    simpa only [one_smul,add_assoc,x,v,g] using X.trajectory.satisfies t ht
  have hqd : HasDerivAt q (-(t-beta) • g t) t := by
    convert hq using 1
    dsimp only [id_eq,Function.comp_apply,Pi.add_apply]
    change -(t-beta) • g t = (alpha-1) • v t +
      (t • (X.trajectory.acceleration t+beta • P.hessian (x t) (v t)) +
        (1 : ℝ) • (v t+beta • g t))
    have heq := congrArg (fun w => t • w) hode
    simp only [smul_add,smul_smul,smul_zero] at heq
    have hc : t*(alpha/t) = alpha := by field_simp
    rw [hc] at heq
    calc
      _ = (t • X.trajectory.acceleration t + alpha • v t +
          (t*beta) • P.hessian (x t) (v t)+t • g t) + (-(t-beta) • g t) := by rw [heq]; module
      _ = _ := by module
  have hf := (smooth_objective_hasFDerivAt P (x t)).comp_hasDerivAt t hd
  have hfirst := ((hasDerivAt_id t).pow 2).mul (hf.sub_const (P.f z))
  have hcoef := (hasDerivAt_id t).div
    (((hasDerivAt_id t).sub_const beta).const_mul 2) (by linarith : 2*(t-beta) ≠ 0)
  have hsecond := hcoef.mul hqd.norm_sq
  have htotal := hfirst.add hsecond
  have hcoeff : (1*(2*(t-beta))-t*(2*1))/(2*(t-beta))^2 =
      -beta/(2*(t-beta)^2) := by field_simp; ring
  let d := 2*t*(P.f (x t)-P.f z) + t^2*inner ℝ (g t) (v t) -
    beta/(2*(t-beta)^2)*‖q t‖^2-t*inner ℝ (q t) (g t)
  have hderiv : HasDerivAt
      (fun u => u^2*(P.f (x u)-P.f z)+(u/(2*(u-beta)))*‖q u‖^2) d t := by
    convert htotal using 1
    dsimp only [id_eq,Function.comp_apply,Pi.pow_apply,Pi.div_apply]
    simp only [innerSL_apply_apply,inner_smul_right,hcoeff,pow_one,Nat.cast_ofNat,mul_one]
    dsimp [d]
    change _ = 2*t^1*(P.f (x t)-P.f z)+t^2*inner ℝ (g t) (v t)+
      ((1*(2*(t-beta))-t*2)/(2*(t-beta))^2*‖q t‖^2+
        t/(2*(t-beta))*(2*(-(t-beta)*inner ℝ (q t) (g t))))
    have hc : (1*(2*(t-beta))-t*2)/(2*(t-beta))^2 = -beta/(2*(t-beta)^2) := by simpa only [mul_one] using hcoeff
    have hc2 : t/(2*(t-beta))*(2*(-(t-beta)*inner ℝ (q t) (g t))) =
        -t*inner ℝ (q t) (g t) := by
      field_simp [ne_of_gt (sub_pos.mpr htb)]
      <;> ring
    rw [hc,pow_one,hc2,neg_div]
    ring
  refine ⟨d,hderiv,?_⟩
  have hs := convex_support P (x t) z
  have hgap : 0 ≤ P.f (x t)-P.f z := sub_nonneg.mpr (hz (x t))
  have hqnonneg := sq_nonneg ‖q t‖
  have hdot : inner ℝ (q t) (g t) = (alpha-1)*inner ℝ (g t) (x t-z)+
      t*inner ℝ (g t) (v t)+t*beta*‖g t‖^2 := by
    dsimp [q]
    simp only [inner_add_left,inner_smul_left,inner_smul_right,inner_add_right,
      starRingEnd_apply,star_trivial,real_inner_self_eq_norm_sq]
    rw [real_inner_comm (x t-z) (g t),real_inner_comm (v t) (g t)]
    ring
  change 2*t*(P.f (x t)-P.f z)+t^2*inner ℝ (g t) (v t)-
    beta/(2*(t-beta)^2)*‖q t‖^2-t*inner ℝ (q t) (g t) ≤ -beta*t^2*‖g t‖^2
  rw [hdot]
  have hsup : (alpha-1)*t*(P.f (x t)-P.f z) ≤
      (alpha-1)*t*inner ℝ (g t) (x t-z) :=
    mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith only [h3]) ht0.le)
  have hgapcoef : 0 ≤ (alpha-3)*t*(P.f (x t)-P.f z) :=
    mul_nonneg (mul_nonneg (by linarith) ht0.le) hgap
  have hneg : 0 ≤ beta/(2*(t-beta)^2)*‖q t‖^2 := by positivity
  nlinarith only [hsup,hgapcoef,hneg]

private theorem quadratic_gradient_integrable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta alpha : ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 alpha (fun _ => beta) (fun _ => 1) x0 x1)
    (h3 : 3 ≤ alpha) (ht0 : 0 < t0) (hb : 0 < beta) :
    MeasureTheory.IntegrableOn (fun t => t^2*‖P.gradient (X.trajectory.x t)‖^2) (Set.Ici t0) := by
  obtain ⟨z,hz⟩ := P.minimizerExists
  let q := fun u => (alpha-1) • (X.trajectory.x u-z) +
    u • (X.trajectory.velocity u+beta • P.gradient (X.trajectory.x u))
  let E := fun u => u^2*(P.f (X.trajectory.x u)-P.f z)+(u/(2*(u-beta)))*‖q u‖^2
  let f := fun t => t^2*‖P.gradient (X.trajectory.x t)‖^2
  let R := max t0 (beta+1)
  have hR0 : t0 ≤ R := le_max_left _ _
  have hRb : beta < R := (lt_add_one beta).trans_le (le_max_right _ _)
  have hRpos : 0 < R := ht0.trans_le hR0
  have hcf : ContinuousOn f (Set.Ici t0) := by
    have hx : ContinuousOn X.trajectory.x (Set.Ici t0) :=
      fun u hu => (X.trajectory.positionDerivative u hu).continuousAt.continuousWithinAt
    exact (continuousOn_id.pow 2).mul
      (((smooth_gradient_contDiff_one P).continuous.comp_continuousOn hx).norm.pow 2)
  have hEnonneg : ∀ u, R ≤ u → 0 ≤ E u := by
    intro u hu
    have hu0 : 0 ≤ u := hRpos.le.trans hu
    have hub : 0 < u-beta := sub_pos.mpr (hRb.trans_le hu)
    have hgap : 0 ≤ P.f (X.trajectory.x u)-P.f z := sub_nonneg.mpr (hz _)
    exact add_nonneg (mul_nonneg (sq_nonneg _) hgap) (mul_nonneg (div_nonneg hu0 (by positivity)) (sq_nonneg _))
  have hEderiv : ∀ u, R ≤ u → ∃ d, HasDerivAt E d u ∧ d ≤ -beta*f u := by
    intro u hu
    simpa only [neg_mul, mul_assoc] using quadratic_energy_dissipation P t0 beta alpha x0 x1 z X
      h3 hb hz u (hR0.trans hu) (hRb.trans_le hu)
  have hbound : ∀ b, R ≤ b → (∫ t in R..b, f t) ≤ E R/beta := by
    intro b hRb'
    have hc : ContinuousOn f (Set.Icc R b) := hcf.mono (fun u hu => hR0.trans hu.1)
    let F : C(Set.Icc R b,ℝ) := ⟨fun u => f u,hc.restrict⟩
    let g : ℝ → ℝ := F.IccExtend hRb'
    have hg : Continuous g := (F.IccExtend hRb').continuous
    have hgeq : ∀ u ∈ Set.Icc R b, g u = f u := by
      intro u hu
      change Set.IccExtend hRb' (fun u : Set.Icc R b => f u) u = f u
      rw [Set.IccExtend_of_mem hRb' _ hu]
    let J := fun u => E u+beta*∫ t in R..u,g t
    have hJd : ∀ u ∈ Set.Icc R b, ∃ d, HasDerivAt J d u ∧ d ≤ 0 := by
      intro u hu
      obtain ⟨d,hd,hdle⟩ := hEderiv u hu.1
      have hp : HasDerivAt (fun u => beta*∫ t in R..u,g t) (beta*g u) u :=
        (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable R u)
          (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_mul beta
      refine ⟨d+beta*g u, hd.add hp, ?_⟩
      rw [hgeq u hu]
      linarith only [hdle]
    have hJc : ContinuousOn J (Set.Icc R b) := by
      intro u hu
      obtain ⟨d,hd,_⟩ := hJd u hu
      exact hd.continuousAt.continuousWithinAt
    have hJdiff : DifferentiableOn ℝ J (interior (Set.Icc R b)) := by
      intro u hu
      obtain ⟨d,hd,_⟩ := hJd u (interior_subset hu)
      exact hd.differentiableAt.differentiableWithinAt
    have hJmono : AntitoneOn J (Set.Icc R b) := antitoneOn_of_deriv_nonpos
      (convex_Icc _ _) hJc hJdiff (by
        intro u hu
        obtain ⟨d,hd,hdle⟩ := hJd u (interior_subset hu)
        rw [hd.deriv]
        exact hdle)
    have hle := hJmono ⟨le_rfl,hRb'⟩ ⟨hRb',le_rfl⟩ hRb'
    have hIntEq : (∫ t in R..b,g t) = ∫ t in R..b,f t :=
      intervalIntegral.integral_congr (fun u hu => hgeq u (Set.uIcc_of_le hRb' ▸ hu))
    dsimp [J] at hle
    rw [intervalIntegral.integral_same,mul_zero,add_zero,hIntEq] at hle
    apply (le_div_iff₀ hb).2
    nlinarith only [hle,hEnonneg b hRb']
  have htail : MeasureTheory.IntegrableOn f (Set.Ioi R) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (E R/beta) R
      (b := fun b : ℝ => b) (l := Filter.atTop)
    · intro b
      exact ((hcf.mono (fun u hu => hR0.trans hu.1)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact Filter.tendsto_id
    · filter_upwards [Filter.eventually_ge_atTop R] with b hbR
      have heq : (∫ t in R..b, ‖f t‖) = ∫ t in R..b,f t := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact Real.norm_of_nonneg (by dsimp [f]; positivity)
      rw [heq]
      exact hbound b hbR
  have hhead : MeasureTheory.IntegrableOn f (Set.Icc t0 R) :=
    (hcf.mono (fun _ hu => hu.1)).integrableOn_Icc
  have hwhole := hhead.union htail
  have hset : Set.Icc t0 R ∪ Set.Ioi R = Set.Ici t0 := by
    ext t
    simp only [Set.mem_union,Set.mem_Icc,Set.mem_Ioi,Set.mem_Ici]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact hR0.trans h.le
    · intro ht
      by_cases h : t ≤ R
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
  rwa [hset] at hwhole

private theorem extended_time_change {H : Type*} (x : ℝ → H) (x0 : H)
    (t0 alpha : ℝ) (ht0 : 0 < t0) (ha : -1 < alpha)
    (t : ℝ) (ht : 0 < t) :
    constantExtension x0 t0 alpha
      (fun s => x (Real.sqrt (2*(alpha+1)*s))) ha
      ⟨t^2/(2*(alpha+1)),by exact div_nonneg (sq_nonneg t) (le_of_lt (mul_pos (by norm_num) (by linarith only [ha])))⟩ =
      constantInitialExtension x0 t0 x t := by
  have hA : 0 < alpha+1 := by linarith only [ha]
  have hclock : Real.sqrt (2*(alpha+1)*(t^2/(2*(alpha+1)))) = t := by
    have h : 2*(alpha+1)*(t^2/(2*(alpha+1))) = t^2 := by field_simp
    rw [h,Real.sqrt_sq_eq_abs,abs_of_pos ht]
  have hiff : t^2/(2*(alpha+1)) < rescalingStart t0 alpha ha ↔ t<t0 := by
    unfold rescalingStart
    rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 2*(alpha+1))]
    constructor <;> intro h <;> nlinarith only [h,ht,ht0]
  simp only [constantExtension,constantInitialExtension,hclock,hiff]

open MeasureTheory in
private theorem cubic_integrability_time_change {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (X : ∀ a : {alpha : ℝ // 3 ≤ alpha},
      DinAvdTrajectory H P t0 (a : ℝ) (fun _ => beta0) (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) (ht0 : 0 < t0)
    (a : {alpha : ℝ // 3 ≤ alpha}) :
    (cubicGradientEstimateSuggestion P t0 beta0 x0 x1 X Y).suggestedRescaledIntegrability a ↔
    (cubicGradientEstimateSuggestion P t0 beta0 x0 x1 X Y).suggestedCubicIntegrability a := by
  let A := (a : ℝ)+1
  have hA : 0 < A := by dsimp [A]; linarith only [a.property]
  let ha : -1 < (a : ℝ) := by linarith only [a.property]
  let tilde := fun s : ℝ => if hs : 0 ≤ s then
    constantExtension x0 t0 (a : ℝ)
      (fun r => (X a).trajectory.x (Real.sqrt (2*A*r))) ha ⟨s,hs⟩ else x0
  let F := fun s : ℝ => s*‖P.gradient (tilde s)‖^2
  let physical := fun t : ℝ => t^3*‖P.gradient (constantInitialExtension x0 t0 (X a).trajectory.x t)‖^2
  change MeasureTheory.IntegrableOn F (Set.Ici 0) ↔ MeasureTheory.IntegrableOn physical (Set.Ici 0)
  rw [integrableOn_Ici_iff_integrableOn_Ioi,integrableOn_Ici_iff_integrableOn_Ioi]
  have hscale := integrableOn_Ioi_comp_mul_left_iff F 0 (a := 1/(2*A)) (by positivity)
  rw [mul_zero] at hscale
  have hpow := integrableOn_Ioi_comp_rpow_iff' (fun s => F ((1/(2*A))*s)) (p := 2) (by norm_num)
  have heq : Set.EqOn
      (fun t : ℝ => t^(2-1 : ℝ) • F ((1/(2*A))*t^(2 : ℝ)))
      (fun t : ℝ => (1/(2*A)) • physical t) (Set.Ioi 0) := by
    intro t ht
    have hs : 0 ≤ t^2/(2*A) := by positivity
    have hclock : tilde (t^2/(2*A)) = constantInitialExtension x0 t0 (X a).trajectory.x t := by
      dsimp only [tilde]
      rw [dif_pos hs]
      exact extended_time_change (X a).trajectory.x x0 t0 (a : ℝ) ht0 ha t ht
    dsimp only [F,physical]
    rw [show (2-1 : ℝ)=1 by norm_num,Real.rpow_one,Real.rpow_two]
    have he : (1/(2*A))*t^2 = t^2/(2*A) := by ring
    rw [he,hclock]
    simp only [smul_eq_mul]
    ring
  rw [integrableOn_congr_fun heq measurableSet_Ioi] at hpow
  have hc := integrable_smul_iff (𝕜 := ℝ) (show (1/(2*A) : ℝ) ≠ 0 by positivity)
    (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) physical
  exact hscale.symm.trans (hpow.symm.trans hc)

/-- The rigorous content accompanying Remark 3.1's specification: the classical
steepest-descent estimate, the bounded-interval approximation from Theorem 3.1,
the established quadratic tail estimate, and the exact equivalence of the two
suggested estimates under the time change `t = sqrt (2 * (alpha + 1) * s)`.

Neither suggested estimate is asserted. The approximation provides the source's
large-`alpha` motivation, while the specification records the heuristic proposal
separately. All zero-endpoint inertial integrals use the prescribed constant
extensions, so none depends on arbitrary pre-initial values of the trajectory. -/
theorem steepest_descent_motivates_cubic_gradient_estimate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (ht0 : 0 < t0) (hbeta0 : 0 < beta0)
    (X : ∀ a : {alpha : ℝ // 3 ≤ alpha},
      DinAvdTrajectory H P t0 (a : ℝ) (fun _ => beta0) (fun _ => 1) x0 x1)
    (Y : SteepestDescentTrajectory H P x0) :
    let suggestion := cubicGradientEstimateSuggestion P t0 beta0 x0 x1 X Y
    MeasureTheory.IntegrableOn
      (fun s : ℝ => s * ‖P.gradient (Y.y s)‖ ^ 2) (Set.Ici 0) ∧
    suggestion.largeAlphaApproximation ∧
    (∀ a, suggestion.establishedQuadraticIntegrability a) ∧
    (∀ a, suggestion.suggestedRescaledIntegrability a ↔
      suggestion.suggestedCubicIntegrability a)  := by
  dsimp only
  refine ⟨steepest_descent_weighted_gradient_integrable P x0 Y, ?_, ?_, ?_⟩
  · obtain ⟨_, h⟩ := constant_hessian_rescaling_converges P t0 beta0 x0 x1 ht0 hbeta0 X Y
    intro T hT
    obtain ⟨C, hC, hb⟩ := h T hT
    refine ⟨C, hC, ?_⟩
    intro a s hs hsT
    simpa only [cubicGradientEstimateSuggestion, dif_pos hs] using hb a s hs hsT
  · intro a
    exact quadratic_gradient_integrable P t0 beta0 (a : ℝ) x0 x1 (X a) a.property ht0 hbeta0
  · exact cubic_integrability_time_change P t0 beta0 x0 x1 X Y ht0


end

end Attouch2024
