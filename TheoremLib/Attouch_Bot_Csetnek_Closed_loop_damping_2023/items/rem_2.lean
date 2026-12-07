import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.cor_1

open ERealFunction Filter MeasureTheory
open Polynomial

-- The oscillations at the limiting circle are damped by exp(-1/s).
private noncomputable def flatAngular (p : ℝ[X]) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  p.eval s⁻¹ * expNegInvGlue s * g s⁻¹

private theorem flatAngular_hasDerivAt (p : ℝ[X]) {g g' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hb : ∀ y, |g y| ≤ 1) (s : ℝ) :
    HasDerivAt (flatAngular p g)
      (flatAngular (X ^ 2 * (p - derivative p)) g s -
        flatAngular (X ^ 2 * p) g' s) s := by
  by_cases hs : s = 0
  · subst s
    simp only [flatAngular, expNegInvGlue.zero, mul_zero, zero_mul, sub_self]
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (p * X)).abs
    apply squeeze_zero_norm' (a := fun u ↦ |(p * X).eval u⁻¹ * expNegInvGlue u|)
      _ (by simpa only [abs_zero] using hlim.mono_left inf_le_left)
    filter_upwards with u
    rw [slope_def_field]
    simp only [flatAngular, inv_zero, expNegInvGlue.zero, mul_zero, zero_mul, sub_zero, Real.norm_eq_abs,
      eval_mul, eval_X, div_eq_mul_inv]
    rw [show p.eval u⁻¹ * expNegInvGlue u * g u⁻¹ * u⁻¹ =
      (p.eval u⁻¹ * u⁻¹ * expNegInvGlue u) * g u⁻¹ by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb _)
  · have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p s).mul
        ((hg s⁻¹).comp s (hasDerivAt_inv hs))
    convert h using 1
    simp only [flatAngular, eval_mul, eval_pow, eval_X, Function.comp_apply]
    rw [inv_pow]
    ring

private theorem flatAngular_contDiff_one (p : ℝ[X]) {g g' g'' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : ∀ y, HasDerivAt g' (g'' y) y)
    (hb : ∀ y, |g y| ≤ 1) (hb' : ∀ y, |g' y| ≤ 1) :
    ContDiff ℝ 1 (flatAngular p g) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (flatAngular_hasDerivAt p hg hb s).differentiableAt, ?_⟩
  have hd : deriv (flatAngular p g) = fun s ↦
      flatAngular (X ^ 2 * (p - derivative p)) g s - flatAngular (X ^ 2 * p) g' s :=
    funext fun s ↦ (flatAngular_hasDerivAt p hg hb s).deriv
  rw [hd]
  have h₁ : Differentiable ℝ (flatAngular (X ^ 2 * (p - derivative p)) g) :=
    fun s ↦ (flatAngular_hasDerivAt _ hg hb s).differentiableAt
  have h₂ : Differentiable ℝ (flatAngular (X ^ 2 * p) g') :=
    fun s ↦ (flatAngular_hasDerivAt _ hg' hb' s).differentiableAt
  exact h₁.continuous.sub h₂.continuous

private theorem flatAngular_contDiff_two (p : ℝ[X]) {g g' g'' g''' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (hg' : ∀ y, HasDerivAt g' (g'' y) y)
    (hg'' : ∀ y, HasDerivAt g'' (g''' y) y)
    (hb : ∀ y, |g y| ≤ 1) (hb' : ∀ y, |g' y| ≤ 1) (hb'' : ∀ y, |g'' y| ≤ 1) :
    ContDiff ℝ 2 (flatAngular p g) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (flatAngular_hasDerivAt p hg hb s).differentiableAt, by simp, ?_⟩
  have hd : deriv (flatAngular p g) = fun s ↦
      flatAngular (X ^ 2 * (p - derivative p)) g s - flatAngular (X ^ 2 * p) g' s :=
    funext fun s ↦ (flatAngular_hasDerivAt p hg hb s).deriv
  rw [hd]
  exact (flatAngular_contDiff_one _ hg hg' hb hb').sub
    (flatAngular_contDiff_one _ hg' hg'' hb' hb'')

private abbrev HbfPlane := EuclideanSpace ℝ (Fin 2)

-- Here s is the radius minus the radius of the limiting circle. The radial
-- slope subtracts the radial derivative contributed by the angular term.
private noncomputable def hbfRadialSlope (s : ℝ) : ℝ :=
  let q := expNegInvGlue s
  let R := 1 + s
  q * s ^ 2 + q ^ 2 * (R - s ^ 2 - 2 * s ^ 3 - 2 * R) +
    (R ^ 2 * (1 - q)) * ((X ^ 2 : ℝ[X]).eval s⁻¹ * q)

private noncomputable def hbfRadial (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, hbfRadialSlope u

private theorem hbfRadialSlope_contDiff : ContDiff ℝ 1 hbfRadialSlope := by
  unfold hbfRadialSlope
  have h : ContDiff ℝ 1 (fun s : ℝ ↦ (X ^ 2 : ℝ[X]).eval s⁻¹ * expNegInvGlue s) :=
    expNegInvGlue.contDiff_polynomial_eval_inv_mul _
  have hq : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  exact (hq.mul (by fun_prop)).add ((hq.pow 2).mul (by fun_prop)) |>.add
    (((show ContDiff ℝ 1 (fun s : ℝ ↦ (1 + s) ^ 2) by fun_prop).mul
      (contDiff_const.sub hq)).mul h)

private theorem hbfRadial_hasDerivAt (s : ℝ) :
    HasDerivAt hbfRadial (hbfRadialSlope s) s := by
  have hc := hbfRadialSlope_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem hbfRadial_contDiff : ContDiff ℝ 2 hbfRadial := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hbfRadial_hasDerivAt s).differentiableAt, by simp, ?_⟩
  convert hbfRadialSlope_contDiff using 1
  exact funext fun s ↦ (hbfRadial_hasDerivAt s).deriv

private theorem hbfRadial_zero {s : ℝ} (hs : s ≤ 0) : hbfRadial s = 0 := by
  unfold hbfRadial
  calc
    (∫ u in (0 : ℝ)..s, hbfRadialSlope u) = ∫ _ in (0 : ℝ)..s, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have h : u ≤ 0 := (Set.uIcc_of_ge hs ▸ hu).2
      simp [hbfRadialSlope, expNegInvGlue.zero_of_nonpos h]
    _ = 0 := by simp

private noncomputable def hbfAngular (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  (-(1 + s) + expNegInvGlue s * (1 + s + 2 * s ^ 2)) * flatAngular 1 g s

private theorem hbfAngular_contDiff (g : ℝ → ℝ)
    (hg : ContDiff ℝ 2 (flatAngular 1 g)) : ContDiff ℝ 2 (hbfAngular g) := by
  unfold hbfAngular
  fun_prop

private theorem hbfAngular_cos_contDiff : ContDiff ℝ 2 (hbfAngular Real.cos) := by
  apply hbfAngular_contDiff
  refine flatAngular_contDiff_two 1 Real.hasDerivAt_cos (fun t ↦ (Real.hasDerivAt_sin t).neg)
    (fun t ↦ (Real.hasDerivAt_cos t).neg) Real.abs_cos_le_one ?_ ?_
  · intro t
    simpa only [abs_neg] using Real.abs_sin_le_one t
  · intro t
    simpa only [abs_neg] using Real.abs_cos_le_one t

private theorem hbfAngular_sin_contDiff : ContDiff ℝ 2 (hbfAngular Real.sin) := by
  apply hbfAngular_contDiff
  refine flatAngular_contDiff_two 1 Real.hasDerivAt_sin Real.hasDerivAt_cos
    (fun t ↦ (Real.hasDerivAt_sin t).neg) Real.abs_sin_le_one Real.abs_cos_le_one ?_
  intro t
  simpa only [abs_neg] using Real.abs_sin_le_one t

private noncomputable def hbfUncut (z : HbfPlane) (s : ℝ) : ℝ :=
  hbfRadial s + z 1 * hbfAngular Real.cos s - z 0 * hbfAngular Real.sin s

private noncomputable def hbfCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (2 + (Real.log 2)⁻¹ - s)

private noncomputable def hbfPotential (z : HbfPlane) : ℝ :=
  let s := ‖z‖ - 1
  let c := hbfCutoff s
  c * hbfUncut z s + (1 - c) * ‖z‖ ^ 2

private theorem hbfPotential_contDiff : ContDiff ℝ 2 hbfPotential := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hnear : ∀ᶠ z : HbfPlane in nhds 0, ‖z‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [hnear] with z hz
    have hs : ‖z‖ - 1 ≤ 0 := by linarith
    have hc : hbfCutoff (‖z‖ - 1) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hpos : 0 ≤ (Real.log (2 : ℝ))⁻¹ := inv_nonneg.mpr (Real.log_pos (by norm_num)).le
      linarith
    simp [hbfPotential, hc, hbfUncut, hbfRadial_zero hs, hbfAngular, flatAngular,
      expNegInvGlue.zero_of_nonpos hs]
  · have hn : ContDiffAt ℝ 2 (fun z : HbfPlane ↦ ‖z‖) z := contDiffAt_id.norm ℝ hz
    have hs := hn.sub (contDiffAt_const (c := (1 : ℝ)))
    have hc : ContDiffAt ℝ 2 (fun z : HbfPlane ↦ hbfCutoff (‖z‖ - 1)) z := by
      exact Real.smoothTransition.contDiff.contDiffAt.comp z (contDiffAt_const.sub hs)
    have hcoord (i : Fin 2) : ContDiffAt ℝ 2 (fun z : HbfPlane ↦ z i) z := by
      let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
      exact ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).contDiff.contDiffAt
    have hU : ContDiffAt ℝ 2 (fun z : HbfPlane ↦ hbfUncut z (‖z‖ - 1)) z :=
      ((hbfRadial_contDiff.contDiffAt.comp z hs).add
        ((hcoord 1).mul (hbfAngular_cos_contDiff.contDiffAt.comp z hs))).sub
        ((hcoord 0).mul (hbfAngular_sin_contDiff.contDiffAt.comp z hs))
    exact (hc.mul hU).add ((contDiffAt_const.sub hc).mul (hn.pow 2))

private theorem hbfPotential_coercive : Tendsto hbfPotential (cocompact HbfPlane) atTop := by
  have hn : Tendsto (fun z : HbfPlane ↦ ‖z‖) (cocompact HbfPlane) atTop :=
    tendsto_norm_cocompact_atTop
  refine ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn).congr' ?_
  filter_upwards [hn.eventually_ge_atTop (3 + (Real.log 2)⁻¹)] with z hz
  have hc : hbfCutoff (‖z‖ - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  simp [hbfPotential, hc]

/-! The attraction assertion in part (a) is the distance conclusion of
`cluster_points_are_critical` under the assumptions of Corollary 1. -/

private noncomputable def hbfSpiral (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let θ := Real.log (t + 2)
  WithLp.toLp 2 (fun i ↦ (1 + θ⁻¹) * if i = 0 then Real.cos θ else Real.sin θ)

private noncomputable def hbfFrame (θ : ℝ) : HbfPlane :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then Real.cos θ else Real.sin θ)

private noncomputable def hbfTangent (θ : ℝ) : HbfPlane :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then -Real.sin θ else Real.cos θ)

private theorem hbfFrame_hasDerivAt {θ : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt θ d t) :
    HasDerivAt (fun t ↦ hbfFrame (θ t)) (d • hbfTangent (θ t)) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  apply e.symm.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · convert h.cos using 1 <;> simp [hbfTangent, hi, mul_comm]
  · convert h.sin using 1 <;> simp [hbfTangent, hi, mul_comm]

private theorem hbfTangent_hasDerivAt {θ : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt θ d t) :
    HasDerivAt (fun t ↦ hbfTangent (θ t)) ((-d) • hbfFrame (θ t)) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  apply e.symm.hasFDerivAt.comp_hasDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · simpa [hbfFrame, hi, mul_comm] using h.sin.neg
  · convert h.cos using 1 <;> simp [hbfFrame, hi, mul_comm]

private noncomputable def hbfAngle (t : ℝ) := Real.log (t + 2)
private noncomputable def hbfGap (t : ℝ) := (hbfAngle t)⁻¹
private noncomputable def hbfRate (t : ℝ) := (t + 2)⁻¹

private theorem hbfAngle_pos {t : ℝ} (ht : 0 ≤ t) : 0 < hbfAngle t :=
  Real.log_pos (by linarith)

private theorem hbfAngle_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt hbfAngle (hbfRate t) t := by
  simpa [hbfAngle, hbfRate, one_div] using
    ((hasDerivAt_id t).add_const 2).log (by dsimp; linarith)

private theorem hbfGap_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt hbfGap (-(hbfRate t) * hbfGap t ^ 2) t := by
  simpa [hbfGap, div_eq_mul_inv, inv_pow] using
    (hbfAngle_hasDerivAt ht).inv (hbfAngle_pos ht).ne'

private theorem hbfRate_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt hbfRate (-(hbfRate t ^ 2)) t := by
  simpa [hbfRate, div_eq_mul_inv, inv_pow] using
    ((hasDerivAt_id t).add_const 2).inv (by dsimp; linarith)

private theorem hbfSpiral_eq (t : ℝ) :
    hbfSpiral t = (1 + hbfGap t) • hbfFrame (hbfAngle t) := by
  ext i
  rfl

private noncomputable def hbfVelocity (t : ℝ) : HbfPlane :=
  let s := hbfGap t
  let q := hbfRate t
  (-q * s ^ 2) • hbfFrame (hbfAngle t) + (q * (1 + s)) • hbfTangent (hbfAngle t)

private theorem hbfSpiral_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt hbfSpiral (hbfVelocity t) t := by
  have h := ((hbfGap_hasDerivAt ht).const_add 1).smul
    (hbfFrame_hasDerivAt (hbfAngle_hasDerivAt ht))
  convert h using 1
  dsimp [hbfVelocity]
  rw [smul_smul, add_comm, mul_comm (1 + hbfGap t)]

private noncomputable def hbfAcceleration (t : ℝ) : HbfPlane :=
  let s := hbfGap t
  let q := hbfRate t
  (q ^ 2 * (s ^ 2 + 2 * s ^ 3 - (1 + s))) • hbfFrame (hbfAngle t) +
    (q ^ 2 * (-(1 + s) - 2 * s ^ 2)) • hbfTangent (hbfAngle t)

private theorem hbfVelocity_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt hbfVelocity (hbfAcceleration t) t := by
  have hs := hbfGap_hasDerivAt ht
  have hq := hbfRate_hasDerivAt ht
  have hθ := hbfAngle_hasDerivAt ht
  have h := ((hq.neg.mul (hs.pow 2)).smul (hbfFrame_hasDerivAt hθ)).add
    ((hq.mul (hs.const_add 1)).smul (hbfTangent_hasDerivAt hθ))
  apply h.congr_deriv
  dsimp [hbfAcceleration]
  module

private theorem hbfFrame_inner (θ : ℝ) (w : HbfPlane) :
    inner ℝ (hbfFrame θ) w = w 0 * Real.cos θ + w 1 * Real.sin θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, hbfFrame]
  rfl

private theorem hbfTangent_inner (θ : ℝ) (w : HbfPlane) :
    inner ℝ (hbfTangent θ) w = w 1 * Real.cos θ - w 0 * Real.sin θ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, hbfTangent]
  change -(w 0 * Real.sin θ) + w 1 * Real.cos θ = _
  ring

private theorem hbfFrame_norm (θ : ℝ) : ‖hbfFrame θ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, hbfFrame_inner]
  suffices (hbfFrame θ) 0 * Real.cos θ + (hbfFrame θ) 1 * Real.sin θ = 1 by
    rw [this, Real.sqrt_one]
  simpa [hbfFrame, pow_two] using Real.cos_sq_add_sin_sq θ

private theorem hbfLine_hasDerivAt (z w : HbfPlane) :
    HasDerivAt (fun u : ℝ ↦ z + u • w) w 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z

private theorem hbfNormLine_hasDerivAt {z : HbfPlane} (hz : z ≠ 0) (w : HbfPlane) :
    HasDerivAt (fun u : ℝ ↦ ‖z + u • w‖) (inner ℝ z w / ‖z‖) 0 := by
  have h := (hbfLine_hasDerivAt z w).inner ℝ (hbfLine_hasDerivAt z w)
  have h₀ : inner ℝ (z + (0 : ℝ) • w) (z + (0 : ℝ) • w) ≠ 0 := by
    simpa [real_inner_self_eq_norm_sq] using (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  convert h.sqrt h₀ using 1
  · exact funext fun _ ↦ norm_eq_sqrt_real_inner _
  · simp only [zero_smul, add_zero, ← norm_eq_sqrt_real_inner]
    rw [real_inner_comm z w]
    ring

private noncomputable def hbfAngularCoefficient (s : ℝ) : ℝ :=
  -expNegInvGlue s * (1 + s) + expNegInvGlue s ^ 2 * (1 + s + 2 * s ^ 2)

private theorem hbfAngularCoefficient_contDiff : ContDiff ℝ 2 hbfAngularCoefficient := by
  unfold hbfAngularCoefficient
  fun_prop

private theorem hbfUncut_eq (z : HbfPlane) (s : ℝ) :
    hbfUncut z s = hbfRadial s + hbfAngularCoefficient s *
      (z 1 * Real.cos s⁻¹ - z 0 * Real.sin s⁻¹) := by
  simp only [hbfUncut, hbfAngularCoefficient, hbfAngular, flatAngular, eval_one, one_mul]
  ring

private theorem hbfCutoff_eq_one {s : ℝ} (hs : s ≤ 1 + (Real.log 2)⁻¹) :
    hbfCutoff s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

private theorem hbfPotential_force {t : ℝ} (ht : 0 ≤ t) (w : HbfPlane) :
    HasDerivAt (fun u : ℝ ↦ hbfPotential (hbfSpiral t + u • w))
      (inner ℝ (-hbfAcceleration t - hbfVelocity t) w) 0 := by
  let θ := hbfAngle t
  let s := hbfGap t
  let R := 1 + s
  let z := hbfSpiral t
  let q := hbfRate t
  let d := inner ℝ (hbfFrame θ) w
  let line := fun u : ℝ ↦ z + u • w
  let gap := fun u : ℝ ↦ ‖line u‖ - 1
  let j := fun u : ℝ ↦ line u 1 * Real.cos (gap u)⁻¹ - line u 0 * Real.sin (gap u)⁻¹
  have hθ : 0 < θ := hbfAngle_pos ht
  have hs : 0 < s := inv_pos.mpr hθ
  have hR : 0 < R := by dsimp [R]; linarith
  have hz : z = R • hbfFrame θ := hbfSpiral_eq t
  have hnorm : ‖z‖ = R := by rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    hbfFrame_norm, mul_one]
  have hnz : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; linarith
  have hgap₀ : gap 0 = s := by simp [gap, line, hnorm, R]
  have hinv : s⁻¹ = θ := inv_inv θ
  have hq : expNegInvGlue s = q := by
    rw [expNegInvGlue, if_neg hs.not_ge, hinv, Real.exp_neg]
    exact congrArg Inv.inv (Real.exp_log (by linarith))
  have hcap : s ≤ (Real.log 2)⁻¹ :=
    (inv_le_inv₀ hθ (Real.log_pos (by norm_num))).2 (Real.log_le_log (by norm_num) (by linarith))
  have hz₀ : z 0 = R * Real.cos θ := rfl
  have hz₁ : z 1 = R * Real.sin θ := rfl
  have hj₀ : j 0 = 0 := by
    simp only [j, hgap₀, hinv, line, zero_smul, add_zero, hz₀, hz₁]
    ring
  have hg : HasDerivAt gap d 0 := by
    apply ((hbfNormLine_hasDerivAt hnz w).sub_const 1).congr_deriv
    rw [hnorm, hz, real_inner_smul_left]
    exact mul_div_cancel_left₀ _ hR.ne'
  have hgi := hg.inv (by rw [hgap₀]; exact hs.ne')
  have hcoord (i : Fin 2) : HasDerivAt (fun u ↦ line u i) (w i) 0 := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
    let L := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hbfLine_hasDerivAt z w)
  have hj : HasDerivAt j (inner ℝ (hbfTangent θ) w + R * (s ^ 2)⁻¹ * d) 0 := by
    apply (((hcoord 1).mul hgi.cos).sub ((hcoord 0).mul hgi.sin)).congr_deriv
    simp only [line, zero_smul, add_zero, Pi.inv_apply, hgap₀, hinv, hz₀, hz₁, hbfTangent_inner,
      div_eq_mul_inv]
    linear_combination R * (s ^ 2)⁻¹ * d * Real.cos_sq_add_sin_sq θ
  have hCouter : HasDerivAt hbfRadial (hbfRadialSlope s) (gap 0) := by
    simpa only [hgap₀] using hbfRadial_hasDerivAt s
  have hC := hCouter.comp 0 hg
  have hB : HasDerivAt (fun u ↦ hbfAngularCoefficient (gap u))
      ((deriv hbfAngularCoefficient s) * d) 0 := by
    have h := ((hbfAngularCoefficient_contDiff.differentiable (by norm_num) s).hasDerivAt)
    rw [← hgap₀] at h ⊢
    exact h.comp 0 hg
  have hforce := hC.add (hB.mul hj)
  have hd : hbfRadialSlope s * d + (deriv hbfAngularCoefficient s * d * j 0 +
      hbfAngularCoefficient (gap 0) * (inner ℝ (hbfTangent θ) w + R * (s ^ 2)⁻¹ * d)) =
      inner ℝ (-hbfAcceleration t - hbfVelocity t) w := by
    rw [hgap₀, hj₀, mul_zero, zero_add]
    have ha : hbfAcceleration t =
        (q ^ 2 * (s ^ 2 + 2 * s ^ 3 - R)) • hbfFrame θ +
        (q ^ 2 * (-R - 2 * s ^ 2)) • hbfTangent θ := rfl
    have hv : hbfVelocity t =
        (-q * s ^ 2) • hbfFrame θ + (q * R) • hbfTangent θ := rfl
    simp only [ha, hv, inner_sub_left, inner_neg_left,
      inner_add_left, real_inner_smul_left, hbfRadialSlope, hbfAngularCoefficient, hq,
      eval_pow, eval_X]
    dsimp only [d, R]
    rw [← inv_pow]
    field_simp [hs.ne']
    ring
  apply (hforce.congr_deriv hd).congr_of_eventuallyEq
  have hnear : ∀ᶠ u in nhds (0 : ℝ), gap u < 1 + (Real.log 2)⁻¹ :=
    hg.continuousAt.eventually_lt continuousAt_const (by rw [hgap₀]; linarith)
  filter_upwards [hnear] with u hu
  change hbfCutoff (gap u) * hbfUncut (line u) (gap u) +
    (1 - hbfCutoff (gap u)) * ‖line u‖ ^ 2 =
    hbfRadial (gap u) + hbfAngularCoefficient (gap u) * j u
  simp [hbfCutoff_eq_one hu.le, hbfUncut_eq, j]

-- The two subsequences sample opposite points on each turn of the spiral.
private theorem hbfSpiral_nonconvergent : ¬ ∃ l, Tendsto hbfSpiral atTop (nhds l) := by
  rintro ⟨l, hl⟩
  let angle : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let time : ℝ → ℝ := fun θ ↦ Real.exp θ - 2
  have ha : Tendsto angle atTop atTop := by
    have hn : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact hn.atTop_mul_const (by positivity)
  have ht : Tendsto time atTop atTop := tendsto_atTop_add_const_right _ (-2)
    Real.tendsto_exp_atTop
  have hcoord : Tendsto (fun t ↦ hbfSpiral t 0) atTop (nhds (l 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hl
  have hp : Tendsto (fun n ↦ hbfSpiral (time (angle n)) 0) atTop (nhds (l 0)) :=
    hcoord.comp (ht.comp ha)
  have hm : Tendsto (fun n ↦ hbfSpiral (time (angle n + Real.pi)) 0) atTop (nhds (l 0)) :=
    hcoord.comp (ht.comp (tendsto_atTop_add_const_right _ Real.pi ha))
  have hap (n : ℕ) : 0 < angle n := by dsimp [angle]; positivity
  have hsample (θ : ℝ) : hbfSpiral (time θ) 0 = (1 + θ⁻¹) * Real.cos θ := by
    have he : time θ + 2 = Real.exp θ := by dsimp [time]; ring
    simp [hbfSpiral, he]
  have hpos : 1 ≤ l 0 := ge_of_tendsto' hp (fun n ↦ by
    rw [hsample, show Real.cos (angle n) = 1 from Real.cos_nat_mul_two_pi (n + 1)]
    simp only [mul_one, le_add_iff_nonneg_right]
    exact (inv_pos.mpr (hap n)).le)
  have hneg : l 0 ≤ -1 := le_of_tendsto' hm (fun n ↦ by
    rw [hsample, show Real.cos (angle n + Real.pi) = -1 from
      Real.cos_nat_mul_two_pi_add_pi (n + 1)]
    have hinv : 0 < (angle n + Real.pi)⁻¹ := inv_pos.mpr (add_pos (hap n) Real.pi_pos)
    linarith)
  linarith

/-- Without additional geometry, ADIGE-V trajectories need not converge. -/
theorem nonconvergent_trajectory_remark : ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
    ContDiff ℝ 1 f ∧ Filter.Tendsto f (Filter.cocompact _) Filter.atTop ∧
    (∃ gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ C : Set (EuclideanSpace ℝ (Fin 2)), Bornology.IsBounded C →
        ∃ K : NNReal, LipschitzOnWith K gradf C) ∧
      (∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0) ∧
      ∃ x v a : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t, 0 ≤ t → a t + v t + gradf (x t) = 0) ∧
        (∀ t, 0 ≤ t → HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t) ∧
        ¬ ∃ l, Filter.Tendsto x Filter.atTop (nhds l)) := by
  let dual := InnerProductSpace.toDual ℝ HbfPlane
  let gradf : HbfPlane → HbfPlane := fun z ↦ dual.symm (fderiv ℝ hbfPotential z)
  have hgrad : ContDiff ℝ 1 gradf :=
    dual.symm.toContinuousLinearEquiv.contDiff.comp (hbfPotential_contDiff.fderiv_right le_rfl)
  have hdir (z w : HbfPlane) :
      HasDerivAt (fun u : ℝ ↦ hbfPotential (z + u • w)) (inner ℝ (gradf z) w) 0 := by
    have hf := (hbfPotential_contDiff.differentiable (by norm_num) z).hasFDerivAt
    have hf' : HasFDerivAt hbfPotential (fderiv ℝ hbfPotential z) (z + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hf
    have h := hf'.comp_hasDerivAt 0 (hbfLine_hasDerivAt z w)
    simpa [gradf, dual, InnerProductSpace.toDual_symm_apply, Function.comp_def] using h
  refine ⟨hbfPotential, hbfPotential_contDiff.of_le (by norm_num), hbfPotential_coercive,
    gradf, ?_, hdir, hbfSpiral, hbfVelocity, hbfAcceleration, ?_, ?_, hbfSpiral_nonconvergent⟩
  · intro C hC
    obtain ⟨r, hr⟩ := hC.subset_closedBall 0
    obtain ⟨K, hK⟩ := hgrad.contDiffOn.exists_lipschitzOnWith (by norm_num)
      (convex_closedBall (0 : HbfPlane) r) (isCompact_closedBall _ _)
    exact ⟨K, hK.mono hr⟩
  · intro t ht
    have heq (w : HbfPlane) : inner ℝ (gradf (hbfSpiral t)) w =
        inner ℝ (-hbfAcceleration t - hbfVelocity t) w :=
      (hdir (hbfSpiral t) w).unique (hbfPotential_force ht w)
    have hg : gradf (hbfSpiral t) = -hbfAcceleration t - hbfVelocity t := by
      let diff := gradf (hbfSpiral t) - (-hbfAcceleration t - hbfVelocity t)
      have h₀ : inner ℝ diff diff = 0 := by
        change inner ℝ (gradf (hbfSpiral t) - (-hbfAcceleration t - hbfVelocity t)) diff = 0
        rw [inner_sub_left, heq, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h₀)
    rw [hg]
    abel
  · intro t ht
    exact ⟨hbfSpiral_hasDerivAt ht, hbfVelocity_hasDerivAt ht⟩

/-- With dry friction, the forward orbit converges to a point in the friction threshold. -/
theorem dry_friction_trajectory_converges {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x v a : ℝ → H)
    (r : ℝ) (hr : 0 < r) (hf : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hgrad : ∀ C : Set H, Bornology.IsBounded C →
      ∃ K : NNReal, LipschitzOnWith K (gradient f) C)
    (hφ : IsDampingPotential (fun u : H ↦ r * ‖u‖))
    (hsol : IsStrongGlobalADIGEVSolution (fun u : H ↦ r * ‖u‖) f (gradient f) x v a) :
    ∃ xinf, Tendsto x atTop (nhds xinf) ∧ ‖gradient f xinf‖ ≤ r := by
  obtain ⟨hv, hx, _, ha, hvlip, halp, hinc⟩ := hsol
  have hdf (y : H) : HasGradientAt f (gradient f y) y :=
    (hf.differentiable (by norm_num) y).hasGradientAt
  obtain ⟨_, ⟨M, hM⟩, hint, _, _⟩ := adige_v_energy_dissipation f (fun u : H ↦ r * ‖u‖)
    (gradient f) x v a hφ hbdd hdf hgrad ⟨hv, hx, ha, hvlip, halp, hinc⟩
  have hvInt : IntegrableOn v (Set.Ioi (0 : ℝ)) := by
    have hn : IntegrableOn (fun t ↦ ‖v t‖) (Set.Ioi (0 : ℝ)) := by
      have hIoi : IntegrableOn (fun t ↦ r * ‖v t‖) (Set.Ioi (0 : ℝ)) :=
        hint.mono_set Set.Ioi_subset_Ici_self
      simpa [← mul_assoc, inv_mul_cancel₀ hr.ne'] using
        hIoi.const_mul r⁻¹
    exact (integrable_norm_iff
      (hv.mono Set.Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)).mp hn
  have hcont : ContinuousOn x (Set.Ici 0) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hFTC (t : ℝ) (ht : 0 ≤ t) : (∫ q in 0..t, v q) = x t - x 0 := by
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0 := fun _ hq ↦ hq.1
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht (hcont.mono hsub)
    · intro q hq
      exact (hx q hq.1.le).mono (fun _ hz ↦ hq.1.le.trans hz.le)
    · exact (hv.mono hsub).intervalIntegrable_of_Icc ht
  let xinf := (∫ t in Set.Ioi (0 : ℝ), v t) + x 0
  have hlim : Tendsto x atTop (nhds xinf) := by
    apply Tendsto.congr' ?_ ((intervalIntegral_tendsto_integral_Ioi 0 hvInt tendsto_id).add_const (x 0))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change (∫ q in 0..t, v q) + x 0 = x t
    rw [hFTC t ht, sub_add_cancel]
  refine ⟨xinf, hlim, ?_⟩
  by_contra! hlarge
  let g := gradient f xinf
  let δ := (‖g‖ ^ 2 - r * ‖g‖) / 2
  have hg : r < ‖g‖ := hlarge
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith [mul_pos (sub_pos.mpr hg) (hr.trans hg)]
  have hgcont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hf.fderiv_right (m := 0) (by norm_num)).continuous
  have hforce : Tendsto (fun t ↦ inner ℝ g (gradient f (x t))) atTop (nhds (‖g‖ ^ 2)) := by
    rw [← real_inner_self_eq_norm_sq]
    exact (continuous_const.inner hgcont).continuousAt.tendsto.comp hlim
  have hthreshold : r * ‖g‖ + δ < ‖g‖ ^ 2 := by dsimp [δ] at *; linarith
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hforce.eventually (lt_mem_nhds hthreshold))
  let T := max 0 S
  have hT : 0 ≤ T := le_max_left _ _
  let V : ℝ → ℝ := fun t ↦ inner ℝ g (v t)
  have hdec : ∀ᵐ t ∂volume.restrict (Set.Ioi T), deriv V t ≤ -δ := by
    have hsub : Set.Ioi T ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ hT.trans_lt ht
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) ha,
      ae_mono (Measure.restrict_mono hsub le_rfl) hinc,
      ae_restrict_mem measurableSet_Ioi] with t hvt hinc ht
    obtain ⟨w, hw, heq⟩ := hinc
    have hsubgrad := hw (v t - g)
    change (inner ℝ (v t - g - v t) w : EReal) +
      ((r * ‖v t‖ : ℝ) : EReal) ≤ ((r * ‖v t - g‖ : ℝ) : EReal) at hsubgrad
    rw [show v t - g - v t = -g by abel, inner_neg_left, ← EReal.coe_add] at hsubgrad
    have hw' := EReal.coe_le_coe_iff.mp hsubgrad
    have hwbound : -inner ℝ g w ≤ r * ‖g‖ := by
      have htriangle := mul_le_mul_of_nonneg_left (norm_sub_le (v t) g) hr.le
      linarith only [hw', htriangle]
    have htS : S ≤ t := (le_max_right 0 S).trans (show T < t from ht).le
    have hgt : r * ‖g‖ + δ < inner ℝ g (gradient f (x t)) := hS t htS
    have hV : HasDerivAt V (inner ℝ g (a t)) t :=
      (hasDerivAt_const t g).inner ℝ hvt |>.congr_deriv (by simp)
    have haeq : a t = -w - gradient f (x t) := by
      calc
        a t = (a t + w + gradient f (x t)) - w - gradient f (x t) := by abel
        _ = _ := by rw [heq]; simp
    rw [hV.deriv, haeq, inner_sub_right, inner_neg_right]
    linarith
  have hVbound (t : ℝ) (ht : 0 ≤ t) : |V t| ≤ ‖g‖ * M :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _))
  let B := T + (2 * (‖g‖ * M) + 1) / δ
  have hM0 : 0 ≤ M := (norm_nonneg (v 0)).trans (hM 0 (by simp))
  have hTB : T ≤ B := le_add_of_nonneg_right (by positivity)
  obtain ⟨K, hK⟩ := hvlip (max B 1) (zero_lt_one.trans_le (le_max_right _ _))
  have hLip : LipschitzOnWith K v (Set.Icc T B) :=
    hK.mono fun _ ht ↦ ⟨hT.trans ht.1, ht.2.trans (le_max_left _ _)⟩
  have hAC : AbsolutelyContinuousOnInterval V T B := by
    rw [← Set.uIcc_of_le hTB] at hLip
    exact ((innerSL ℝ g).lipschitz.comp_lipschitzOnWith hLip).absolutelyContinuousOnInterval
  have hAE := ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioi_self : Set.Ioc T B ⊆ Set.Ioi T)
    le_rfl) hdec
  have hi := integral_mono_ae hAC.intervalIntegrable_deriv.1
    (intervalIntegrable_const (c := -δ) (μ := volume) (a := T) (b := B)).1 hAE
  rw [← intervalIntegral.integral_of_le hTB, hAC.integral_deriv_eq_sub,
    ← intervalIntegral.integral_of_le hTB, intervalIntegral.integral_const, smul_eq_mul] at hi
  have hcalc : (B - T) * -δ = -(2 * (‖g‖ * M) + 1) := by
    dsimp [B]
    field_simp [hδ.ne']
    <;> ring
  rw [hcalc] at hi
  linarith [(abs_le.mp (hVbound B (hT.trans hTB))).1, (abs_le.mp (hVbound T hT)).2]

/-- Unit dry friction can hold a trajectory at a noncritical point. -/
theorem dry_friction_noncritical_stationary_solution :
    let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2
    IsStrongGlobalADIGEVSolution (fun u : ℝ ↦ ‖u‖) f (gradient f)
        (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) ∧ gradient f 1 = 1 := by
  dsimp only
  let f : ℝ → ℝ := fun z ↦ z ^ 2 / 2
  have hgrad : HasGradientAt f 1 1 := by
    have h := ((hasDerivAt_id (1 : ℝ)).pow 2).div_const 2
    have hd : HasDerivAt f 1 1 := by simpa [f] using h
    exact hd.hasGradientAt'
  have hg : gradient f 1 = 1 := hgrad.gradient
  refine ⟨⟨continuousOn_const, fun t _ ↦ (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt,
    fun _ _ ↦ hg.symm ▸ hgrad, Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ),
    fun T _ ↦ ⟨0, by
      apply LipschitzOnWith.of_dist_le_mul
      simp⟩, fun _ _ ↦ by simp, ?_⟩, hg⟩
  filter_upwards with t
  refine ⟨-1, ?_, by change 0 + (-1) + gradient f 1 = 0; simp [hg]⟩
  intro y
  change (inner ℝ (y - 0) (-1 : ℝ) : EReal) + (‖(0 : ℝ)‖ : EReal) ≤ (‖y‖ : EReal)
  have hinner : inner ℝ y (1 : ℝ) = y := by
    calc
      inner ℝ y (1 : ℝ) = inner ℝ (y • (1 : ℝ)) (1 : ℝ) := by simp [smul_eq_mul]
      _ = y := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; simp
  simpa [hinner, Real.norm_eq_abs] using
    (EReal.coe_le_coe_iff.mpr (neg_le_abs y))
