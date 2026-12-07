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

private theorem avd_convex_gap_le_inner_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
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
        (y + (0 : ℝ) • (z - y)) := by simpa using hgrad y
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, f] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

private theorem tail_integrable_of_nonneg_interval_bound
    {f : ℝ → ℝ} {a C : ℝ}
    (hlocal : ∀ T, MeasureTheory.IntegrableOn f (Set.Ioc a T))
    (hnonneg : ∀ s, a ≤ s → 0 ≤ f s)
    (hbound : ∀ T, a ≤ T → ∫ s in a..T, f s ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ioi a) := by
  apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal tendsto_id
  filter_upwards [eventually_ge_atTop a] with T hT
  have hnorm : (∫ s in a..T, ‖f s‖) = ∫ s in a..T, f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [Set.uIoc_of_le hT] at hs
    exact Real.norm_of_nonneg (hnonneg s hs.1.le)
  rw [hnorm]
  exact hbound T hT

private theorem avd_beta_nonpos {alpha p t : ℝ}
    (halpha : 0 < alpha) (hp : p ≤ 1) (hpa : p < alpha / 3) (ht : 0 < t) :
    -(1 - p) * (alpha - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3) ≤ 0 := by
  have halpha3p : 3 * p < alpha := by nlinarith [hpa]
  have h_one_sub_p : 0 ≤ 1 - p := by linarith
  have halpha_sub_p : 0 ≤ alpha - p := by
    rcases le_total 0 p with hp_nonneg | hp_nonpos
    · linarith
    · linarith
  have hlast : 0 ≤ alpha - 2 * p + 1 := by
    rcases le_total 0 p with hp_nonneg | hp_nonpos
    · linarith
    · linarith
  have hpow : 0 ≤ t ^ (2 * p - 3) := Real.rpow_nonneg (le_of_lt ht) _
  have hprod : 0 ≤ (1 - p) * (alpha - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3) :=
    mul_nonneg (mul_nonneg (mul_nonneg h_one_sub_p halpha_sub_p) hlast) hpow
  linarith

/-- Integrating a differential energy estimate on a compact time interval. -/
private theorem energy_drop_controls_interval
    {E D f : ℝ → ℝ} {a q T : ℝ}
    (hT : a ≤ T) (hq : 0 < q)
    (hED : ∀ s, a ≤ s → HasDerivWithinAt E (D s) (Set.Ici a) s)
    (hDle : ∀ s, a ≤ s → D s + q * f s ≤ 0)
    (hDcont : ContinuousOn D (Set.Icc a T))
    (hfint : IntervalIntegrable f MeasureTheory.volume a T) :
    q * (∫ s in a..T, f s) ≤ E a - E T := by
  have hDcont' : ContinuousOn D (Set.uIcc a T) := by
    rwa [Set.uIcc_of_le hT]
  have hDint : IntervalIntegrable D MeasureTheory.volume a T := hDcont'.intervalIntegrable
  have hnegint : IntervalIntegrable (fun s => -(q * f s)) MeasureTheory.volume a T := by
    simpa [neg_mul] using hfint.const_mul (-q)
  have hpoint : ∀ s ∈ Set.Icc a T, D s ≤ -(q * f s) := by
    intro s hs
    linarith [hDle s hs.1]
  have hint : (∫ s in a..T, D s) ≤ ∫ s in a..T, -(q * f s) :=
    intervalIntegral.integral_mono_on hT hDint hnegint hpoint
  have hftc : (∫ s in a..T, D s) = E T - E a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT _ _ hDint
    · intro s hs
      exact (hED s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    · intro s hs
      exact (hED s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le)
  rw [hftc, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hint
  linarith

/-- The pointwise weighted-energy calculation underlying Theorem 2.2. -/
private theorem avd_weighted_energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 p : ℝ) (z : H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hmin : ∀ y : H, phiMin ≤ Phi y) (hzmin : Phi z = phiMin)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (halpha : 0 < alpha) (hp : p ≤ 1) (hpa : p < alpha / 3) :
    ∀ t, t0 ≤ t →
      let lam : ℝ → ℝ := fun s => (alpha - p) * s ^ (p - 1)
      let xi : ℝ → ℝ := fun s => (1 - p) * (alpha - p) * s ^ (2 * (p - 1))
      let u : ℝ → H := fun s => x.x s - z
      let gap : ℝ → ℝ := fun s => Phi (x.x s) - phiMin
      let beta : ℝ → ℝ := fun s =>
        -(1 - p) * (alpha - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3)
      let E : ℝ → ℝ := fun s =>
        avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p s
      let D : ℝ → ℝ := fun s =>
        2 * p * s ^ (2 * p - 1) * gap s
        - (alpha - p) * s ^ (2 * p - 1) *
            inner ℝ (gradPhi (x.x s)) (u s)
        + beta s * ‖u s‖ ^ 2
      HasDerivWithinAt E (D t) (Set.Ici t0) t ∧
        D t + (alpha - 3 * p) * t ^ (2 * p - 1) * gap t ≤ 0 := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hu : HasDerivWithinAt (fun s => x.x s - z) (x.velocity t) (Set.Ici t0) t :=
    (x.velocity_is_deriv t ht).sub_const z
  have hgap : HasDerivWithinAt (fun s => Phi (x.x s) - phiMin)
      (inner ℝ (gradPhi (x.x t)) (x.velocity t)) (Set.Ici t0) t := by
    simpa only [Function.comp_apply, innerSL_apply_apply] using
      ((hgrad (x.x t)).comp_hasDerivWithinAt t (x.velocity_is_deriv t ht)).sub_const phiMin
  have hp2 : HasDerivWithinAt (fun s : ℝ => s ^ (2 * p))
      (2 * p * t ^ (2 * p - 1)) (Set.Ici t0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).hasDerivWithinAt
  have htp : HasDerivWithinAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) (Set.Ici t0) t :=
    (Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).hasDerivWithinAt
  have hlam : HasDerivWithinAt (fun s : ℝ => (alpha - p) * s ^ (p - 1))
      ((alpha - p) * ((p - 1) * t ^ (p - 2))) (Set.Ici t0) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := p - 1)
      (Or.inl htpos.ne')).const_mul (alpha - p) |>.hasDerivWithinAt using 1 <;> ring
  have hxi : HasDerivWithinAt (fun s : ℝ =>
      (1 - p) * (alpha - p) * s ^ (2 * (p - 1)))
      ((1 - p) * (alpha - p) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) (Set.Ici t0) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := 2 * (p - 1))
      (Or.inl htpos.ne')).const_mul ((1 - p) * (alpha - p)) |>.hasDerivWithinAt using 1 <;> ring
  have hw : HasDerivWithinAt
      (fun s => ((alpha - p) * s ^ (p - 1)) • (x.x s - z) + (s ^ p) • x.velocity s)
      (((alpha - p) * t ^ (p - 1)) • x.velocity t +
        ((alpha - p) * ((p - 1) * t ^ (p - 2))) • (x.x t - z) +
        (t ^ p) • x.acceleration t + (p * t ^ (p - 1)) • x.velocity t) (Set.Ici t0) t := by
    convert hlam.smul hu |>.add (htp.smul (x.acceleration_is_deriv t ht)) using 1 <;>
      module
  have hacc : x.acceleration t = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by
    have heq := x.equation t ht
    calc
      x.acceleration t = -((alpha / t) • x.velocity t + gradPhi (x.x t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using heq)
      _ = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by
        rw [neg_add_rev]
        simpa [sub_eq_add_neg] using
          (add_comm (-gradPhi (x.x t)) (-((alpha / t) • x.velocity t)))
  have hpow_p : t ^ p = t ^ (p - 1) * t := by
    calc
      t ^ p = t ^ ((p - 1) + 1) := by congr 1 <;> ring
      _ = t ^ (p - 1) * t ^ 1 := Real.rpow_add htpos _ _
      _ = t ^ (p - 1) * t := by rw [Real.rpow_one]
  have htp_div : t ^ p * (alpha / t) = alpha * t ^ (p - 1) := by
    rw [hpow_p]
    field_simp [htpos.ne']
  have hw' :
      ((alpha - p) * t ^ (p - 1)) • x.velocity t +
        ((alpha - p) * ((p - 1) * t ^ (p - 2))) • (x.x t - z) +
        (t ^ p) • x.acceleration t + (p * t ^ (p - 1)) • x.velocity t =
      ((alpha - p) * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
        (t ^ p) • gradPhi (x.x t) := by
    rw [hacc]
    simp only [smul_sub, smul_neg, smul_smul]
    rw [show t ^ p * -(alpha / t) = -(alpha * t ^ (p - 1)) by
      rw [mul_neg, htp_div]]
    module
  have hA : HasDerivWithinAt (fun s => s ^ (2 * p) * (Phi (x.x s) - phiMin))
      (2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
        t ^ (2 * p) * inner ℝ (gradPhi (x.x t)) (x.velocity t)) (Set.Ici t0) t := by
    simpa [mul_assoc] using hp2.mul hgap
  have hB : HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖((alpha - p) * s ^ (p - 1)) •
      (x.x s - z) + (s ^ p) • x.velocity s‖ ^ 2)
      (inner ℝ (((alpha - p) * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
        (((alpha - p) * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
          t ^ p • gradPhi (x.x t))) (Set.Ici t0) t := by
    have hB0 := hw.norm_sq
    have hB1 := hB0.const_mul (1 / 2 : ℝ)
    rw [hw'] at hB1
    convert hB1 using 1 <;> ring
  have hU2 := hu.norm_sq
  have hC : HasDerivWithinAt (fun s =>
      (((1 - p) * (alpha - p) * s ^ (2 * (p - 1))) / 2) * ‖x.x s - z‖ ^ 2)
      ((((1 - p) * (alpha - p) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) / 2) *
          ‖x.x t - z‖ ^ 2 +
        (((1 - p) * (alpha - p) * t ^ (2 * (p - 1))) / 2) *
          (2 * inner ℝ (x.x t - z) (x.velocity t))) (Set.Ici t0) t := by
    simpa using (hxi.div_const 2).mul hU2
  have hpow_pp2 : t ^ (p - 1) * t ^ (p - 2) = t ^ (2 * p - 3) := by
    rw [← Real.rpow_add htpos]
    congr 1 <;> ring
  have hpow_p_p2 : t ^ p * t ^ (p - 2) = t ^ (2 * p - 2) := by
    rw [← Real.rpow_add htpos]
    congr 1 <;> ring
  have hpow_p_pm1 : t ^ p * t ^ (p - 1) = t ^ (2 * p - 1) := by
    rw [← Real.rpow_add htpos]
    congr 1 <;> ring
  have hpow_2pm2 : 2 * (p - 1) - 1 = 2 * p - 3 := by ring
  have hderiv_eq :
      2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
        t ^ (2 * p) * inner ℝ (gradPhi (x.x t)) (x.velocity t) +
        inner ℝ (((alpha - p) * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
          (((alpha - p) * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
            t ^ p • gradPhi (x.x t)) +
        (((1 - p) * (alpha - p) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) / 2) *
          ‖x.x t - z‖ ^ 2 +
        (((1 - p) * (alpha - p) * t ^ (2 * (p - 1))) / 2) *
          (2 * inner ℝ (x.x t - z) (x.velocity t)) =
      2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) -
        (alpha - p) * t ^ (2 * p - 1) *
          inner ℝ (gradPhi (x.x t)) (x.x t - z) +
        (-(1 - p) * (alpha - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3)) *
          ‖x.x t - z‖ ^ 2 := by
    have hcore (u v g : H) :
        2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
          t ^ (2 * p) * inner ℝ g v +
          inner ℝ (((alpha - p) * t ^ (p - 1)) • u + t ^ p • v)
            (((alpha - p) * (p - 1) * t ^ (p - 2)) • u - t ^ p • g) +
          (((1 - p) * (alpha - p) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) / 2) *
            ‖u‖ ^ 2 +
          (((1 - p) * (alpha - p) * t ^ (2 * (p - 1))) / 2) * (2 * inner ℝ u v) =
        2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) -
          (alpha - p) * t ^ (2 * p - 1) * inner ℝ g u +
          (-(1 - p) * (alpha - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3)) *
            ‖u‖ ^ 2 := by
      have halgebra (A B C P R S T : ℝ)
          (hAB : A * B = R) (hAC : A * C = S) (hBC : B * C = T) (hCC : C * C = P) :
          2 * p * T * (Phi (x.x t) - phiMin) + P * inner ℝ g v +
            inner ℝ (((alpha - p) * B) • u + C • v)
              (((alpha - p) * (p - 1) * A) • u - C • g) +
            ((1 - p) * (alpha - p) * (2 * (p - 1) * R) / 2) * ‖u‖ ^ 2 +
            ((1 - p) * (alpha - p) * S / 2) * (2 * inner ℝ u v) =
          2 * p * T * (Phi (x.x t) - phiMin) -
            (alpha - p) * T * inner ℝ g u +
            (-(1 - p) * (alpha - p) * (alpha - 2 * p + 1) * R) * ‖u‖ ^ 2 := by
        rw [← hAB, ← hAC, ← hBC, ← hCC]
        simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
          map_mul, map_sub, starRingEnd_apply, star_trivial]
        rw [real_inner_comm v u, real_inner_comm u g, real_inner_comm v g]
        rw [real_inner_self_eq_norm_sq]
        ring
      have hCC : t ^ p * t ^ p = t ^ (2 * p) := by
        calc
          t ^ p * t ^ p = t ^ (p + p) := (Real.rpow_add htpos p p).symm
          _ = t ^ (2 * p) := by congr 1 <;> ring
      have hxiS : t ^ (2 * (p - 1)) = t ^ (2 * p - 2) := by congr 1 <;> ring
      simpa [hpow_2pm2, hxiS] using
        (halgebra (t ^ (p - 2)) (t ^ (p - 1)) (t ^ p) (t ^ (2 * p))
          (t ^ (2 * p - 3)) (t ^ (2 * p - 2)) (t ^ (2 * p - 1))
          (by simpa [mul_comm] using hpow_pp2)
          (by simpa [mul_comm] using hpow_p_p2)
          (by simpa [mul_comm] using hpow_p_pm1) hCC)
    exact hcore (x.x t - z) (x.velocity t) (gradPhi (x.x t))
  have hderiv := hA.add (hB.add hC)
  constructor
  · dsimp [avdEnergyExpression]
    have hderiv' : HasDerivWithinAt
        (fun s => s ^ (2 * p) * (Phi (x.x s) - phiMin) +
          (1 / 2 : ℝ) * ‖((alpha - p) * s ^ (p - 1)) • (x.x s - z) +
            s ^ p • x.velocity s‖ ^ 2 +
          ((1 - p) * (alpha - p) * s ^ (2 * (p - 1)) / 2) * ‖x.x s - z‖ ^ 2)
        (2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
          t ^ (2 * p) * inner ℝ (gradPhi (x.x t)) (x.velocity t) +
          inner ℝ (((alpha - p) * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
            (((alpha - p) * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
              t ^ p • gradPhi (x.x t)) +
          (((1 - p) * (alpha - p) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) / 2) *
            ‖x.x t - z‖ ^ 2 +
          (((1 - p) * (alpha - p) * t ^ (2 * (p - 1))) / 2) *
            (2 * inner ℝ (x.x t - z) (x.velocity t))) (Set.Ici t0) t := by
      simpa [add_assoc] using hderiv
    rw [hderiv_eq] at hderiv'
    exact hderiv'
  · have hsupport := avd_convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad
      (y := x.x t) (z := z)
    have hbeta := avd_beta_nonpos halpha hp hpa htpos
    have halpha_sub_p : 0 ≤ alpha - p := by
      have hthree : 3 * p < alpha := by nlinarith [hpa]
      rcases le_total 0 p with hp' | hp' <;> linarith
    have hfirst : (alpha - p) * t ^ (2 * p - 1) *
        ((Phi (x.x t) - phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t - z)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · exact mul_nonneg halpha_sub_p (Real.rpow_nonneg htpos.le _)
      · exact sub_nonpos.mpr (by simpa [hzmin] using hsupport)
    have hsecond : (-(1 - p) * (alpha - p) * (alpha - 2 * p + 1) *
        t ^ (2 * p - 3)) * ‖x.x t - z‖ ^ 2 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg hbeta (sq_nonneg _)
    dsimp
    linarith [hfirst, hsecond]

/-- Theorem 2.2: weighted objective-gap integrability. -/
theorem avd_objective_gap_integrable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 p : ℝ) (S : Set H) (z : H)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hSnonempty : S.Nonempty) (halpha : 0 < alpha)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y : H, phiMin ≤ Phi y)
    (hz : z ∈ S) (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hp : p ≤ 1) (hpa : p < alpha / 3) :
    let lam : ℝ → ℝ := fun t => (alpha - p) * t ^ (p - 1)
    let xi : ℝ → ℝ := fun t => (1 - p) * (alpha - p) * t ^ (2 * (p - 1))
    let hzmin : IsMinOn Phi Set.univ z := fun y _ => by
      rw [(hS z).mp hz]
      exact hmin y
    let hxi : ∀ t ∈ Set.Ici t0, 0 ≤ xi t := fun t ht => by
      have hcoef : 0 ≤ alpha - p := by
        rcases le_total 0 p with h | h <;> linarith
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hcoef)
        (Real.rpow_nonneg (x.t0_pos.le.trans ht) _)
    MeasureTheory.IntegrableOn (fun t => t ^ (2 * p - 1) * (Phi (x.x t) - phiMin))
      (Set.Ici t0) ∧
    (∫ t in Set.Ici t0, t ^ (2 * p - 1) * (Phi (x.x t) - phiMin)) ≤
      (lyapunovEnergy H Phi x.x x.velocity z hzmin lam xi p t0 x.t0_pos.le
        x.velocity_is_deriv hxi ⟨t0, Set.mem_Ici.mpr (le_refl t0)⟩ : ℝ) / (alpha - 3 * p) := by
  change _ ∧ _ ≤ avdEnergyExpression H Phi (Phi z) x.x x.velocity z
    (fun t => (alpha - p) * t ^ (p - 1))
    (fun t => (1 - p) * (alpha - p) * t ^ (2 * (p - 1))) p t0 / (alpha - 3 * p)
  rw [(hS z).mp hz]
  have halpha3p : 3 * p < alpha := by nlinarith [hpa]
  have hden : 0 < alpha - 3 * p := by linarith
  have halpha_sub_p : 0 < alpha - p := by
    rcases le_total 0 p with hp_nonneg | hp_nonpos
    · nlinarith
    · linarith
  have h_one_sub_p : 0 ≤ 1 - p := by linarith
  let lam : ℝ → ℝ := fun t => (alpha - p) * t ^ (p - 1)
  let xi : ℝ → ℝ := fun t => (1 - p) * (alpha - p) * t ^ (2 * (p - 1))
  let gap : ℝ → ℝ := fun t => Phi (x.x t) - phiMin
  let E : ℝ → ℝ := fun t => avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p t
  have hgap_nonneg : ∀ t, 0 ≤ gap t := by
    intro t
    exact sub_nonneg.mpr (hmin (x.x t))
  have hxi_nonneg : ∀ t, t0 ≤ t → 0 ≤ xi t := by
    intro t ht
    dsimp [xi]
    exact mul_nonneg (mul_nonneg h_one_sub_p (le_of_lt halpha_sub_p))
      (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le x.t0_pos ht)) _)
  have henergy_nonneg : ∀ t, t0 ≤ t → 0 ≤ E t := by
    intro t ht
    have hfirst : 0 ≤ t ^ (2 * p) * gap t :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le x.t0_pos ht)) _) (hgap_nonneg t)
    have hsecond : 0 ≤ (1 / 2 : ℝ) * ‖lam t • (x.x t - z) + t ^ p • x.velocity t‖ ^ 2 := by
      positivity
    have hthird : 0 ≤ (xi t / 2) * ‖x.x t - z‖ ^ 2 := by
      exact mul_nonneg (by linarith [hxi_nonneg t ht]) (sq_nonneg _)
    dsimp [E, avdEnergyExpression]
    linarith
  have hsupport : ∀ t, gap t ≤ inner ℝ (gradPhi (x.x t)) (x.x t - z) := by
    intro t
    have hzmin : Phi z = phiMin := (hS z).mp hz
    simpa [gap, hzmin] using
      (avd_convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad (y := x.x t) (z := z))
  let u : ℝ → H := fun t => x.x t - z
  let beta : ℝ → ℝ := fun t =>
    -(1 - p) * (alpha - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3)
  let D : ℝ → ℝ := fun t =>
    2 * p * t ^ (2 * p - 1) * gap t
    - (alpha - p) * t ^ (2 * p - 1) * inner ℝ (gradPhi (x.x t)) (u t)
    + beta t * ‖u t‖ ^ 2
  let f : ℝ → ℝ := fun t => t ^ (2 * p - 1) * gap t
  have hcalc : ∀ t, t0 ≤ t → HasDerivWithinAt E (D t) (Set.Ici t0) t ∧
      D t + (alpha - 3 * p) * f t ≤ 0 := by
    intro t ht
    simpa [lam, xi, gap, E, u, beta, D, f, mul_assoc] using
      (avd_weighted_energy_hasDerivAt Phi gradPhi phiMin alpha t0 p z hconvex hgrad hmin
        ((hS z).mp hz) x
        halpha hp hpa t ht)
  have hfnn : ∀ t, t0 ≤ t → 0 ≤ f t := by
    intro t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le x.t0_pos ht)) _) (hgap_nonneg t)
  have hDcont : ∀ T, t0 ≤ T → ContinuousOn D (Set.Icc t0 T) := by
    intro T hT
    have hxx : ContinuousOn x.x (Set.Icc t0 T) :=
      x.twice_continuously_differentiable.continuousOn.mono Set.Icc_subset_Ici_self
    have hvel : ContinuousOn x.velocity (Set.Icc t0 T) := by
      intro s hs
      exact (x.acceleration_is_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hPhi : Continuous Phi := continuous_iff_continuousAt.mpr fun y =>
      (hgrad y).differentiableAt.continuousAt
    have hgapcont : ContinuousOn gap (Set.Icc t0 T) := by
      exact (hPhi.continuousOn.comp hxx (fun _ _ => Set.mem_univ _)).sub continuousOn_const
    have hucont : ContinuousOn u (Set.Icc t0 T) := by
      exact hxx.sub continuousOn_const
    have hgradx : ContinuousOn (fun s => gradPhi (x.x s)) (Set.Icc t0 T) := by
      exact hgrad_cont.continuousOn.comp hxx (fun _ _ => Set.mem_univ _)
    have hpwr : ∀ r : ℝ, ContinuousOn (fun s : ℝ => s ^ r) (Set.Icc t0 T) := by
      intro r
      apply continuousOn_id.rpow continuousOn_const
      intro s hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    have hinter : ContinuousOn (fun s => inner ℝ (gradPhi (x.x s)) (u s)) (Set.Icc t0 T) :=
      hgradx.inner hucont
    have hnormsq : ContinuousOn (fun s => ‖u s‖ ^ 2) (Set.Icc t0 T) :=
      (continuous_norm.continuousOn.comp hucont (fun _ _ => Set.mem_univ _)).pow 2
    dsimp [D, beta]
    exact
      ((continuousOn_const.mul (hpwr (2 * p - 1))).mul hgapcont).sub
        ((continuousOn_const.mul (hpwr (2 * p - 1))).mul hinter) |>.add
        ((continuousOn_const.mul (hpwr (2 * p - 3))).mul hnormsq)
  have hfint : ∀ T, t0 ≤ T → IntervalIntegrable f MeasureTheory.volume t0 T := by
    intro T hT
    have hpwr : ContinuousOn (fun s : ℝ => s ^ (2 * p - 1)) (Set.Icc t0 T) := by
      apply continuousOn_id.rpow continuousOn_const
      intro s hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    have hPhi : Continuous Phi := continuous_iff_continuousAt.mpr fun y =>
      (hgrad y).differentiableAt.continuousAt
    have hxx : ContinuousOn x.x (Set.Icc t0 T) :=
      x.twice_continuously_differentiable.continuousOn.mono Set.Icc_subset_Ici_self
    have hgapcont : ContinuousOn gap (Set.Icc t0 T) :=
      (hPhi.continuousOn.comp hxx (fun _ _ => Set.mem_univ _)).sub continuousOn_const
    have hfcont : ContinuousOn f (Set.Icc t0 T) := hpwr.mul hgapcont
    have hfcont' : ContinuousOn f (Set.uIcc t0 T) := by
      rwa [Set.uIcc_of_le hT]
    exact hfcont'.intervalIntegrable
  have hbound : ∀ T, t0 ≤ T → ∫ s in t0..T, f s ≤ E t0 / (alpha - 3 * p) := by
    intro T hT
    have hdrop := energy_drop_controls_interval hT hden
      (fun s hs => (hcalc s hs).1) (fun s hs => (hcalc s hs).2) (hDcont T hT) (hfint T hT)
    have hET : 0 ≤ E T := henergy_nonneg T hT
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hlocal : ∀ T, MeasureTheory.IntegrableOn f (Set.Ioc t0 T) := by
    intro T
    rcases le_total t0 T with hT | hT
    · simpa [intervalIntegrable_iff, Set.uIoc_of_le hT] using (hfint T hT)
    · have hempty : Set.Ioc t0 T = ∅ := by
        ext s
        simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        intro hs
        exact (not_lt_of_ge hT) (lt_of_lt_of_le hs.1 hs.2)
      simp [hempty]
  have hIoi : MeasureTheory.IntegrableOn f (Set.Ioi t0) :=
    tail_integrable_of_nonneg_interval_bound hlocal hfnn hbound
  have hIoi_bound : (∫ t in Set.Ioi t0, f t) ≤ E t0 / (alpha - 3 * p) := by
    apply le_of_tendsto (MeasureTheory.intervalIntegral_tendsto_integral_Ioi t0 hIoi tendsto_id)
    filter_upwards [eventually_ge_atTop t0] with T hT
    exact hbound T hT
  refine ⟨?_, ?_⟩
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hIoi
  · rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [f, E, lam, xi, gap] using hIoi_bound

/-- The two damping regimes of Theorem 2.2. -/
theorem avd_objective_gap_integrable_regimes (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (S : Set H) (z : H)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hS : ∀ y, y ∈ S ↔ Phi y = phiMin)
    (halpha : 0 < alpha) (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y, phiMin ≤ Phi y)
    (hz : z ∈ S) (x : ClassicalAVDSolution H Phi gradPhi alpha t0) :
    (3 < alpha → MeasureTheory.IntegrableOn (fun t => t * (Phi (x.x t) - phiMin))
      (Set.Ici t0)) ∧
    (alpha ≤ 3 → ∀ q < 2 * alpha / 3 - 1,
      MeasureTheory.IntegrableOn (fun t => t ^ q * (Phi (x.x t) - phiMin))
        (Set.Ici t0)) := by
  have h := fun p hp hpa =>
    (avd_objective_gap_integrable H Phi gradPhi phiMin alpha t0 p S z hconvex hS
      ⟨z, hz⟩ halpha hgrad hgrad_cont hmin hz x hp hpa).1
  constructor
  · intro ha
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      h 1 le_rfl (by linarith)
  · intro ha q hq
    simpa [show 2 * ((q + 1) / 2) - 1 = q by ring] using
      h ((q + 1) / 2) (by linarith) (by linarith)