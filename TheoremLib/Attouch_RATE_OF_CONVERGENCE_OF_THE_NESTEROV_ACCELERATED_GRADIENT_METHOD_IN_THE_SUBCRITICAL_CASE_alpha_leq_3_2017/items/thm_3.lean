import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_8
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_1

open Filter

/-- The real expression for the Lyapunov energy on the solution ray. -/
private noncomputable def avdEnergyExpression (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (phiMin : ℝ)
    (x v : ℝ → H) (z : H) (lam xi : ℝ → ℝ) (p t : ℝ) : ℝ :=
  t ^ (2 * p) * (Phi (x t) - phiMin) +
    (1 / 2 : ℝ) * ‖lam t • (x t - z) + t ^ p • v t‖ ^ 2 +
    (xi t / 2) * ‖x t - z‖ ^ 2

private theorem convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y) {y z : H} :
    Phi y - Phi z ≤ inner ℝ (gradPhi y) (y - z) := by
  let f : ℝ → ℝ := fun s => Phi (y + s • (z - y))
  have hline : ConvexOn ℝ Set.univ f := by
    let ell : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
    have hline' : ConvexOn ℝ Set.univ (Phi ∘ ell) := by
      simpa [ell] using hconvex.comp_affineMap ell
    apply hline'.congr
    intro s _
    simp [f, ell, AffineMap.lineMap_apply_module', add_comm]
  have haffine : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).smul_const (z - y) |>.const_add y using 1 <;> simp
  have hderiv : HasDerivAt f (inner ℝ (gradPhi y) (z - y)) 0 := by
    have hy : HasFDerivAt Phi (innerSL ℝ (gradPhi y))
        (y + (0 : ℝ) • (z - y)) := by
      simpa using hgrad y
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, f] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

/- The improper-integral step is independent of the Lyapunov calculation.
   Keeping it separate makes the latter usable with either parameter choice. -/
private theorem tail_integrable_of_nonneg_interval_bound
    {f : ℝ → ℝ} {a C : ℝ}
    (hlocal : ∀ T, MeasureTheory.IntegrableOn f (Set.Ioc a T))
    (hnonneg : ∀ s, a ≤ s → 0 ≤ f s)
    (hbound : ∀ T, a ≤ T → ∫ s in a..T, f s ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal tendsto_id
  filter_upwards [eventually_ge_atTop a] with T hT
  have hnorm : (∫ s in a..T, ‖f s‖) = ∫ s in a..T, f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [Set.uIoc_of_le hT] at hs
    exact Real.norm_of_nonneg (hnonneg s hs.1.le)
  rw [hnorm]
  exact hbound T hT

/-- Compact-interval form of the energy-drop argument.  This is kept local
    because the same calculation is used with two different parameter choices
    below. -/
private theorem energy_drop_controls_interval
    {E D f : ℝ → ℝ} {a c T : ℝ}
    (hT : a ≤ T) (hc : 0 < c)
    (hED : ∀ s, a ≤ s → HasDerivWithinAt E (D s) (Set.Ici a) s)
    (hDle : ∀ s, a ≤ s → D s + c * f s ≤ 0)
    (hDcont : ContinuousOn D (Set.Icc a T))
    (hfint : IntervalIntegrable f MeasureTheory.volume a T) :
    c * (∫ s in a..T, f s) ≤ E a - E T := by
  have hDint : IntervalIntegrable D MeasureTheory.volume a T := by
    have hDcont' : ContinuousOn D (Set.uIcc a T) := by
      rwa [Set.uIcc_of_le hT]
    exact hDcont'.intervalIntegrable
  have hnegint : IntervalIntegrable (fun s => -(c * f s)) MeasureTheory.volume a T := by
    simpa [neg_mul] using hfint.const_mul (-c)
  have hpoint : ∀ s ∈ Set.Icc a T, D s ≤ -(c * f s) := by
    intro s hs
    linarith [hDle s hs.1]
  have hint : (∫ s in a..T, D s) ≤ ∫ s in a..T, -(c * f s) :=
    intervalIntegral.integral_mono_on hT hDint hnegint hpoint
  have hftc : (∫ s in a..T, D s) = E T - E a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT _ _ hDint
    · intro s hs
      exact (hED s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    · intro s hs
      exact (hED s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le)
  rw [hftc, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hint
  linarith

/- The vector part of the subcritical Lyapunov calculation.  Isolating this
   product-rule computation keeps the subsequent scalar energy calculation
   independent of the particular choice of the quadratic coefficients. -/
private theorem avd_subcritical_U_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (alpha t0 r mu : ℝ) (z : H)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0) :
    ∀ t, t0 ≤ t →
      HasDerivWithinAt
        (fun s => (mu * s ^ (r - 1)) • (x.x s - z) + (s ^ r) • x.velocity s)
        ((mu * (r - 1) * t ^ (r - 2)) • (x.x t - z) +
          ((mu + r - alpha) * t ^ (r - 1)) • x.velocity t -
            t ^ r • gradPhi (x.x t)) (Set.Ici t0) t := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have htne : t ≠ 0 := ne_of_gt htpos
  have hd : HasDerivWithinAt (fun s => x.x s - z) (x.velocity t) (Set.Ici t0) t :=
    (x.velocity_is_deriv t ht).sub_const z
  have hpow : HasDerivWithinAt (fun s : ℝ => s ^ r) (r * t ^ (r - 1)) (Set.Ici t0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl htne)).hasDerivWithinAt
  have hlam : HasDerivWithinAt (fun s : ℝ => mu * s ^ (r - 1))
      (mu * ((r - 1) * t ^ (r - 2))) (Set.Ici t0) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := r - 1)
      (Or.inl htne)).const_mul mu |>.hasDerivWithinAt using 1 <;> ring
  have hraw := hlam.smul hd |>.add (hpow.smul (x.acceleration_is_deriv t ht))
  have hacc : x.acceleration t = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by
    have heq := x.equation t ht
    calc
      x.acceleration t = -((alpha / t) • x.velocity t + gradPhi (x.x t)) := by
        apply eq_neg_of_add_eq_zero_left
        simpa [add_assoc] using heq
      _ = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by module
  rw [hacc] at hraw
  have hscalar : t ^ r * (alpha / t) = alpha * t ^ (r - 1) := by
    calc
      t ^ r * (alpha / t) = alpha * (t ^ r * t⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      _ = alpha * (t ^ r * t ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]
      _ = alpha * t ^ (r - 1) := by
        rw [← Real.rpow_add htpos]
        ring
  have hnegscalar : t ^ r * -(alpha / t) = -(alpha * t ^ (r - 1)) := by
    calc
      t ^ r * -(alpha / t) = -(t ^ r * (alpha / t)) := by ring
      _ = -(alpha * t ^ (r - 1)) := congrArg Neg.neg hscalar
  convert hraw using 1 <;> simp only [smul_sub, mul_smul]
  rw [show t ^ r • (-(alpha / t) • x.velocity t) =
      (-(alpha * t ^ (r - 1))) • x.velocity t by
        rw [smul_smul, hnegscalar]]
  module

/- A lower power is harmless on a positive tail once the higher power is
   integrable.  The measurability hypothesis is deliberately explicit: it is
   supplied below by the continuity of a classical AVD velocity curve. -/
private theorem avd_speed_energy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
    (phiMin alpha t0 r mu : ℝ) (z : H) (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hsupport : ∀ t, Phi (x.x t) - phiMin ≤ inner ℝ (gradPhi (x.x t)) (x.x t - z))
    (hgap : ∀ t, 0 ≤ Phi (x.x t) - phiMin)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hmu0 : 0 < mu) (h2r : 2 * r ≤ mu)
    (hxi : mu ≤ alpha + 1 - 2 * r) : ∀ t, t0 ≤ t →
      let lam : ℝ → ℝ := fun s => mu * s ^ (r - 1)
      let xi : ℝ → ℝ := fun s => mu * (alpha + 1 - 2 * r - mu) * s ^ (2 * (r - 1))
      let E : ℝ → ℝ := fun s => avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi r s
      let D : ℝ → ℝ := fun s =>
        2 * r * s ^ (2 * r - 1) * (Phi (x.x s) - phiMin) -
        mu * s ^ (2 * r - 1) * inner ℝ (gradPhi (x.x s)) (x.x s - z) -
        mu * (1 - r) * (alpha + 1 - 2 * r) * s ^ (2 * r - 3) * ‖x.x s - z‖ ^ 2 -
        (alpha - r - mu) * s ^ (2 * r - 1) * ‖x.velocity s‖ ^ 2
      HasDerivWithinAt E (D t) (Set.Ici t0) t ∧
        D t + (alpha - r - mu) * t ^ (2 * r - 1) * ‖x.velocity t‖ ^ 2 ≤ 0 := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hu : HasDerivWithinAt (fun s => x.x s - z) (x.velocity t) (Set.Ici t0) t :=
    (x.velocity_is_deriv t ht).sub_const z
  have hg : HasDerivWithinAt (fun s => Phi (x.x s) - phiMin)
      (inner ℝ (gradPhi (x.x t)) (x.velocity t)) (Set.Ici t0) t := by
    simpa only [Function.comp_apply, innerSL_apply_apply] using
      ((hgrad (x.x t)).comp_hasDerivWithinAt t (x.velocity_is_deriv t ht)).sub_const phiMin
  have hp2 : HasDerivWithinAt (fun s : ℝ => s ^ (2 * r)) (2 * r * t ^ (2 * r - 1)) (Set.Ici t0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).hasDerivWithinAt
  have hp : HasDerivWithinAt (fun s : ℝ => s ^ r) (r * t ^ (r - 1)) (Set.Ici t0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).hasDerivWithinAt
  have hxi' : HasDerivWithinAt (fun s : ℝ =>
      mu * (alpha + 1 - 2 * r - mu) * s ^ (2 * (r - 1)))
      (mu * (alpha + 1 - 2 * r - mu) *
        (2 * (r - 1) * t ^ (2 * (r - 1) - 1))) (Set.Ici t0) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := 2 * (r - 1))
      (Or.inl htpos.ne')).const_mul (mu * (alpha + 1 - 2 * r - mu)) |>.hasDerivWithinAt using 1 <;> ring
  have hU := avd_subcritical_U_hasDerivAt Phi gradPhi alpha t0 r mu z x t ht
  have hA := hp2.mul hg
  have hB := hU.norm_sq.const_mul (1 / 2 : ℝ)
  have hC := (hxi'.div_const 2).mul hu.norm_sq
  have hAB : t ^ (r - 2) * t ^ (r - 1) = t ^ (2 * r - 3) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hAC : t ^ (r - 2) * t ^ r = t ^ (2 * r - 2) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hBC : t ^ (r - 1) * t ^ r = t ^ (2 * r - 1) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hBB : t ^ (r - 1) * t ^ (r - 1) = t ^ (2 * r - 2) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hCC : t ^ r * t ^ r = t ^ (2 * r) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  constructor
  · dsimp [avdEnergyExpression]
    have hraw : HasDerivWithinAt
        (fun s => s^(2*r) * (Phi (x.x s)-phiMin) +
          (1/2:ℝ) * ‖(mu*s^(r-1)) • (x.x s-z) + s^r • x.velocity s‖^2 +
          (mu*(alpha+1-2*r-mu)*s^(2*(r-1))/2) * ‖x.x s-z‖^2)
        (2*r*t^(2*r-1)*(Phi (x.x t)-phiMin) + t^(2*r)*inner ℝ (gradPhi (x.x t)) (x.velocity t) +
          (1/2:ℝ)*(2*inner ℝ ((mu*t^(r-1)) • (x.x t-z)+t^r • x.velocity t)
            ((mu*(r-1)*t^(r-2)) • (x.x t-z)+((mu+r-alpha)*t^(r-1)) • x.velocity t-t^r • gradPhi (x.x t))) +
          mu*(alpha+1-2*r-mu)*(2*(r-1)*t^(2*(r-1)-1))/2 * ‖x.x t-z‖^2 +
          mu*(alpha+1-2*r-mu)*t^(2*(r-1))/2*(2*inner ℝ (x.x t-z) (x.velocity t))) (Set.Ici t0) t := by
      simpa [add_assoc] using hA.add (hB.add hC)
    change HasDerivWithinAt _ _ (Set.Ici t0) t
    convert hraw using 1
    have hcore (u v g : H) (A B C R S T P : ℝ)
        (hAB : A * B = R) (hAC : A * C = S) (hBC : B * C = T)
        (hBB : B * B = S) (hCC : C * C = P) :
        2 * r * T * (Phi (x.x t) - phiMin) + P * inner ℝ g v +
          inner ℝ ((mu * B) • u + C • v)
            ((mu * (r - 1) * A) • u + ((mu + r - alpha) * B) • v - C • g) +
          (mu * (alpha + 1 - 2 * r - mu) * (2 * (r - 1) * R) / 2) * ‖u‖ ^ 2 +
          (mu * (alpha + 1 - 2 * r - mu) * S / 2) * (2 * inner ℝ u v) =
        2 * r * T * (Phi (x.x t) - phiMin) - mu * T * inner ℝ g u -
          mu * (1-r) * (alpha+1-2*r) * R * ‖u‖^2 -
          (alpha-r-mu) * T * ‖v‖^2 := by
      subst R; subst S; subst T; subst P
      simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm, starRingEnd_apply, star_trivial]
      ring_nf
      linear_combination (mu * (r - alpha + mu) * inner ℝ u v) * hBB
    convert (hcore (x.x t-z) (x.velocity t) (gradPhi (x.x t))
        (t^(r-2)) (t^(r-1)) (t^r) (t^(2*r-3)) (t^(2*r-2))
        (t^(2*r-1)) (t^(2*r)) hAB hAC hBC hBB hCC).symm using 1 <;>
      simp only [show 2 * (r - 1) - 1 = 2 * r - 3 by ring,
        show 2 * (r - 1) = 2 * r - 2 by ring] <;> ring
  · have hpow : 0 ≤ t ^ (2 * r - 1) := Real.rpow_nonneg htpos.le _
    have hI : 0 ≤ inner ℝ (gradPhi (x.x t)) (x.x t-z) :=
      le_trans (hgap t) (hsupport t)
    have hfirst : 2*r*t^(2*r-1) *
        ((Phi (x.x t)-phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t-z)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · linarith [hsupport t]
    have hsecond : -(mu-2*r)*t^(2*r-1)*inner ℝ (gradPhi (x.x t)) (x.x t-z) ≤ 0 := by
      have hmu2r : 0 ≤ mu - 2*r := by linarith
      convert neg_nonpos.mpr (mul_nonneg (mul_nonneg hmu2r hpow) hI) using 1 <;> ring
    have hthird : -mu*(1-r)*(alpha+1-2*r)*t^(2*r-3)*‖x.x t-z‖^2 ≤ 0 := by
      have hr : 0 ≤ 1-r := by linarith
      have hx : 0 ≤ alpha+1-2*r := by linarith
      convert neg_nonpos.mpr (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hmu0.le hr) hx)
          (Real.rpow_nonneg htpos.le (2*r-3))) (sq_nonneg ‖x.x t-z‖)) using 1 <;> ring
    dsimp
    nlinarith

private theorem avd_weighted_speed_integrable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
    (phiMin alpha t0 r mu : ℝ) (z : H) (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hgap : ∀ t, 0 ≤ Phi (x.x t)-phiMin)
    (hsupport : ∀ t, Phi (x.x t)-phiMin ≤ inner ℝ (gradPhi (x.x t)) (x.x t-z))
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hmu0 : 0 < mu) (h2r : 2*r ≤ mu)
    (hxi : mu ≤ alpha+1-2*r) (hc : 0 < alpha-r-mu) :
    MeasureTheory.IntegrableOn (fun t => t^(2*r-1)*‖x.velocity t‖^2) (Set.Ici t0) := by
  let lam : ℝ → ℝ := fun s => mu*s^(r-1)
  let xi : ℝ → ℝ := fun s => mu*(alpha+1-2*r-mu)*s^(2*(r-1))
  let E : ℝ → ℝ := fun s => avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi r s
  let D : ℝ → ℝ := fun s => 2*r*s^(2*r-1)*(Phi (x.x s)-phiMin)-
    mu*s^(2*r-1)*inner ℝ (gradPhi (x.x s)) (x.x s-z)-
    mu*(1-r)*(alpha+1-2*r)*s^(2*r-3)*‖x.x s-z‖^2-
    (alpha-r-mu)*s^(2*r-1)*‖x.velocity s‖^2
  let f : ℝ → ℝ := fun s => s^(2*r-1)*‖x.velocity s‖^2
  have hcalc : ∀ s, t0 ≤ s → HasDerivWithinAt E (D s) (Set.Ici t0) s ∧ D s+(alpha-r-mu)*f s ≤ 0 := by
    intro s hs
    rcases avd_speed_energy_hasDerivAt Phi gradPhi phiMin alpha t0 r mu z x
      hgrad hsupport hgap hr0 hr1 hmu0 h2r hxi s hs with ⟨hd, hi⟩
    constructor
    · simpa [lam, xi, E, D] using hd
    · dsimp [D, f]
      linarith [hi]
  have hE : ∀ s, t0 ≤ s → 0 ≤ E s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le x.t0_pos hs
    have hx : 0 ≤ xi s := by
      dsimp [xi]
      exact mul_nonneg (mul_nonneg hmu0.le (by linarith [hxi])) (Real.rpow_nonneg hspos.le _)
    dsimp [E, avdEnergyExpression]
    exact add_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hspos.le _) (hgap s)) (by positivity))
      (mul_nonneg (by linarith) (sq_nonneg _))
  have hDcont : ∀ T, t0 ≤ T → ContinuousOn D (Set.Icc t0 T) := by
    intro T hT
    have hxx : ContinuousOn x.x (Set.Icc t0 T) :=
      x.twice_continuously_differentiable.continuousOn.mono Set.Icc_subset_Ici_self
    have hv : ContinuousOn x.velocity (Set.Icc t0 T) := fun s hs =>
      (x.acceleration_is_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hpow : ∀ a : ℝ, ContinuousOn (fun s : ℝ => s^a) (Set.Icc t0 T) := by
      intro a; apply continuousOn_id.rpow continuousOn_const
      intro s hs; exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    have hphi : Continuous Phi := continuous_iff_continuousAt.mpr fun y =>
      (hgrad y).differentiableAt.continuousAt
    have hu : ContinuousOn (fun s => x.x s-z) (Set.Icc t0 T) := hxx.sub continuousOn_const
    have hg := hgrad_cont.continuousOn.comp hxx (fun _ _ => Set.mem_univ _)
    have hunorm : ContinuousOn (fun s => ‖x.x s-z‖^2) (Set.Icc t0 T) :=
      (continuous_norm.continuousOn.comp hu (fun _ _ => Set.mem_univ _)).pow 2
    have hvnorm : ContinuousOn (fun s => ‖x.velocity s‖^2) (Set.Icc t0 T) :=
      (continuous_norm.continuousOn.comp hv (fun _ _ => Set.mem_univ _)).pow 2
    dsimp [D]
    have A : ContinuousOn (fun s => 2*r*s^(2*r-1)*(Phi (x.x s)-phiMin)) (Set.Icc t0 T) := (continuousOn_const.mul (hpow (2*r-1))).mul
      ((hphi.continuousOn.comp hxx (fun _ _ => Set.mem_univ _)).sub continuousOn_const)
    have B : ContinuousOn (fun s => mu*s^(2*r-1)*inner ℝ (gradPhi (x.x s)) (x.x s-z)) (Set.Icc t0 T) := (continuousOn_const.mul (hpow (2*r-1))).mul (hg.inner hu)
    have C : ContinuousOn (fun s => mu*(1-r)*(alpha+1-2*r)*s^(2*r-3)*‖x.x s-z‖^2) (Set.Icc t0 T) := (((continuousOn_const.mul continuousOn_const).mul continuousOn_const).mul
      (hpow (2*r-3))).mul hunorm
    have V : ContinuousOn (fun s => (alpha-r-mu)*s^(2*r-1)*‖x.velocity s‖^2) (Set.Icc t0 T) := ((continuousOn_const.sub continuousOn_const |>.sub continuousOn_const).mul
      (hpow (2*r-1))).mul hvnorm
    exact ((A.sub B).sub C).sub V
  have hfint : ∀ T, t0 ≤ T → IntervalIntegrable f MeasureTheory.volume t0 T := by
    intro T hT
    have hv : ContinuousOn x.velocity (Set.Icc t0 T) := fun s hs =>
      (x.acceleration_is_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hp : ContinuousOn (fun s : ℝ => s^(2*r-1)) (Set.Icc t0 T) := by
      apply continuousOn_id.rpow continuousOn_const
      intro s hs; exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    have : ContinuousOn f (Set.Icc t0 T) := hp.mul
      ((continuous_norm.continuousOn.comp hv (fun _ _ => Set.mem_univ _)).pow 2)
    have hu : ContinuousOn f (Set.uIcc t0 T) := by rwa [Set.uIcc_of_le hT]
    exact hu.intervalIntegrable
  have hbound : ∀ T, t0 ≤ T → ∫ s in t0..T, f s ≤ E t0/(alpha-r-mu) := by
    intro T hT
    have hd := energy_drop_controls_interval hT hc (fun s hs => (hcalc s hs).1)
      (fun s hs => (hcalc s hs).2) (hDcont T hT) (hfint T hT)
    apply (le_div_iff₀ hc).mpr
    nlinarith [hE T hT]
  have hlocal : ∀ T, MeasureTheory.IntegrableOn f (Set.Ioc t0 T) := by
    intro T; rcases le_total t0 T with hT|hT
    · simpa [intervalIntegrable_iff, Set.uIoc_of_le hT] using hfint T hT
    · have : Set.Ioc t0 T = ∅ := by
        ext s; simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        intro hs; exact (not_lt_of_ge hT) (lt_of_lt_of_le hs.1 hs.2)
      simp [this]
  have hnn : ∀ s, t0 ≤ s → 0 ≤ f s := fun s hs =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le x.t0_pos hs)) _) (sq_nonneg _)
  exact tail_integrable_of_nonneg_interval_bound hlocal hnn hbound

private theorem weighted_speed_integrable_of_lower_exponent {H : Type*}
    [NormedAddCommGroup H] {v : ℝ → H} {t0 q s : ℝ}
    (ht0 : 0 < t0) (hqs : q < s)
    (hv : MeasureTheory.AEStronglyMeasurable v
      (MeasureTheory.volume.restrict (Set.Ici t0)))
    (hs : MeasureTheory.IntegrableOn (fun t => t ^ s * ‖v t‖ ^ 2) (Set.Ici t0)) :
    MeasureTheory.IntegrableOn (fun t => t ^ q * ‖v t‖ ^ 2) (Set.Ici t0) := by
  let K : ℝ := t0 ^ (q - s)
  have hK : 0 ≤ K := Real.rpow_nonneg ht0.le _
  have hpwrcont : ContinuousOn (fun t : ℝ => t ^ q) (Set.Ici t0) := by
    apply continuousOn_id.rpow continuousOn_const
    intro t ht
    exact Or.inl (ne_of_gt (lt_of_lt_of_le ht0 ht))
  have hpowmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => t ^ q)
      (MeasureTheory.volume.restrict (Set.Ici t0)) :=
    hpwrcont.aestronglyMeasurable measurableSet_Ici
  have hfmeas : MeasureTheory.AEStronglyMeasurable (fun t => t ^ q * ‖v t‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Ici t0)) := hpowmeas.mul (hv.norm.pow 2)
  apply (hs.const_mul K).mono' hfmeas
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
  have htpos : 0 < t := lt_of_lt_of_le ht0 ht
  have hpow : t ^ (q - s) ≤ K := by
    dsimp [K]
    exact Real.rpow_le_rpow_of_nonpos ht0 ht (by linarith)
  have hsq : 0 ≤ ‖v t‖ ^ 2 := sq_nonneg _
  have hq : t ^ q = t ^ (q - s) * t ^ s := by
    rw [← Real.rpow_add htpos]
    congr 1 <;> ring
  rw [hq, Real.norm_eq_abs]
  calc
    |t ^ (q - s) * t ^ s * ‖v t‖ ^ 2| =
        t ^ (q - s) * (t ^ s * ‖v t‖ ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _)
        (Real.rpow_nonneg htpos.le _)) hsq)]
      ring
    _ ≤ K * (t ^ s * ‖v t‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.rpow_nonneg htpos.le _) hsq)

/-- Theorem 2.3: weighted square-speed integrability.

The potential, minimizer, and gradient hypotheses are the standing assumptions
of Section 2 of the paper.  They are necessary: an arbitrary forcing field in
the AVD equation does not imply either speed estimate. -/
theorem avd_speed_integrable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (S : Set H) (z : H)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hS : ∀ y, y ∈ S ↔ Phi y = phiMin)
    (hz : z ∈ S) (hmin : ∀ y, phiMin ≤ Phi y)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0) :
    (3 < alpha → MeasureTheory.IntegrableOn (fun t => t * ‖x.velocity t‖ ^ 2) (Set.Ici t0)) ∧
    (0 < alpha → alpha ≤ 3 → ∀ q, q < alpha - 2 →
      MeasureTheory.IntegrableOn (fun t => t ^ q * ‖x.velocity t‖ ^ 2) (Set.Ici t0)) := by
  have hzmin : Phi z = phiMin := (hS z).mp hz
  have hgap : ∀ t, 0 ≤ Phi (x.x t) - phiMin := by
    intro t
    linarith [hmin (x.x t)]
  have hsupport : ∀ t, Phi (x.x t) - phiMin ≤
      inner ℝ (gradPhi (x.x t)) (x.x t - z) := by
    intro t
    simpa [hzmin] using
      (convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad (y := x.x t) (z := z))
  constructor
  · intro ha
    -- The local `r = 1`, `mu = 2` Lyapunov calculation is shared with the
    -- subcritical branch.  It is separated out below so this item has no
    -- dependency on the unrelated 2018 development.
    convert avd_weighted_speed_integrable Phi gradPhi phiMin alpha t0 (1:ℝ) 2 z x
      hgrad hgrad_cont hgap hsupport (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith) (by linarith) using 1 <;> norm_num [Real.rpow_one]
  · intro ha1 ha3 q hq
    have hmax : max 0 ((q + 1) / 2) < alpha / 3 := by
      apply max_lt <;> linarith
    obtain ⟨r, hlo, hhi⟩ := exists_between hmax
    have hrpos : 0 < r := (le_max_left _ _).trans_lt hlo
    have hqaux : q < 2 * r - 1 := by
      have := (le_max_right (0 : ℝ) ((q + 1) / 2)).trans_lt hlo
      linarith
    have hs := avd_weighted_speed_integrable Phi gradPhi phiMin alpha t0 r (2*r) z x
      hgrad hgrad_cont hgap hsupport hrpos.le (by linarith) (by positivity)
      le_rfl (by linarith) (by linarith)
    apply weighted_speed_integrable_of_lower_exponent x.t0_pos hqaux
    · have hv : ContinuousOn x.velocity (Set.Ici t0) := fun s hs =>
        (x.acceleration_is_deriv s hs).continuousWithinAt
      exact hv.aestronglyMeasurable measurableSet_Ici
    · exact hs
