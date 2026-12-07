import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_8
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3

/- The elementary convexity estimate used in the Lyapunov calculation below.
   It is stated separately because it is also the point at which the supplied
   vector field is connected to the derivative of the potential. -/
private theorem convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y) {y z : H} :
    Phi y - Phi z ≤ inner ℝ (gradPhi y) (y - z) := by
  let f : ℝ → ℝ := fun s => Phi (y + s • (z - y))
  have hline : ConvexOn ℝ Set.univ f := by
    let ℓ : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
    have hline' : ConvexOn ℝ Set.univ (Phi ∘ ℓ) := by
      simpa [ℓ] using hconvex.comp_affineMap ℓ
    apply hline'.congr
    intro s _
    simp [f, ℓ, AffineMap.lineMap_apply_module', add_comm]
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

/- A derivative estimate is only available on the solution ray.  This wrapper
   packages the standard mean-value argument with precisely that domain. -/
private theorem energy_antitone_of_deriv_nonpos {E : ℝ → ℝ} {t0 : ℝ}
    (hcont : ContinuousOn E (Set.Ici t0))
    (D : ℝ → ℝ)
    (hderiv : ∀ t, t0 ≤ t → HasDerivWithinAt E (D t) (Set.Ici t0) t)
    (hderiv_nonpos : ∀ t, t0 ≤ t → D t ≤ 0) :
    ∀ ⦃s t⦄, t0 ≤ s → s ≤ t → E t ≤ E s := by
  have hanti : AntitoneOn E (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0) hcont
    · intro u hu
      exact (hderiv u (interior_subset hu)).differentiableWithinAt.mono interior_subset
    · intro u hu
      have hu' := interior_subset hu
      have hAt := (hderiv u hu').hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
      rw [hAt.deriv]
      exact hderiv_nonpos u hu'
  intro s t hs hst
  exact hanti hs (le_trans hs hst) hst

private theorem gap_nonneg_of_global_min {H : Type*} [NormedAddCommGroup H]
    (Phi : H → ℝ) (phiMin : ℝ) (hmin : ∀ y : H, phiMin ≤ Phi y) (y : H) :
    0 ≤ Phi y - phiMin := by
  linarith [hmin y]

/-- The real expression for the Lyapunov energy, used for differentiation on the ray. -/
private noncomputable def avdEnergyExpression (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (phiMin : ℝ)
    (x v : ℝ → H) (z : H) (lam xi : ℝ → ℝ) (p t : ℝ) : ℝ :=
  t ^ (2 * p) * (Phi (x t) - phiMin) +
    (1 / 2 : ℝ) * ‖lam t • (x t - z) + t ^ p • v t‖ ^ 2 +
    (xi t / 2) * ‖x t - z‖ ^ 2

/- The elementary differentiated form of (6).  Keeping the coefficient
   calculation separate makes the two choices of `p` below share exactly the
   same Lyapunov argument. -/
private theorem lyapunov_specialized_hasDerivAt_nonpos
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 p : ℝ) (z : H)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα3p : 3 * p ≤ alpha)
    (hα4p : 4 * p - 1 ≤ alpha) :
    ∀ t, t0 ≤ t →
      let lam : ℝ → ℝ := fun s => 2 * p * s ^ (p - 1)
      let xi : ℝ → ℝ := fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))
      let E : ℝ → ℝ := fun s => avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p s
      let D : ℝ → ℝ := fun s =>
        2 * p * s ^ (2 * p - 1) *
          ((Phi (x.x s) - phiMin) - inner ℝ (gradPhi (x.x s)) (x.x s - z)) -
        s ^ p * ((alpha - p) * s ^ (p - 1) - lam s) * ‖x.velocity s‖ ^ 2 -
          2 * p * (1 - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3) * ‖x.x s - z‖ ^ 2
      HasDerivWithinAt E (D t) (Set.Ici t0) t := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hu : HasDerivWithinAt (fun s => x.x s - z) (x.velocity t) (Set.Ici t0) t :=
    (x.velocity_is_deriv t ht).sub_const z
  have hgap : HasDerivWithinAt (fun s => Phi (x.x s) - phiMin)
      (inner ℝ (gradPhi (x.x t)) (x.velocity t)) (Set.Ici t0) t := by
    simpa only [Function.comp_apply, innerSL_apply_apply] using
      ((hgrad (x.x t)).comp_hasDerivWithinAt t (x.velocity_is_deriv t ht)).sub_const phiMin
  have hp2 : HasDerivAt (fun s : ℝ => s ^ (2 * p))
      (2 * p * t ^ (2 * p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
  have htp : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
  have hlam : HasDerivAt (fun s : ℝ => 2 * p * s ^ (p - 1))
      (2 * p * (p - 1) * t ^ (p - 2)) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := p - 1)
      (Or.inl htpos.ne')).const_mul (2 * p) using 1 <;> ring
  have hxi : HasDerivAt (fun s : ℝ => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)))
      (2 * p * (alpha - 4 * p + 1) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := 2 * (p - 1))
      (Or.inl htpos.ne')).const_mul (2 * p * (alpha - 4 * p + 1)) using 1 <;> ring
  have hw : HasDerivWithinAt
      (fun s => (2 * p * s ^ (p - 1)) • (x.x s - z) + s ^ p • x.velocity s)
      ((2 * p * t ^ (p - 1)) • x.velocity t +
        (2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) +
        t ^ p • x.acceleration t + (p * t ^ (p - 1)) • x.velocity t) (Set.Ici t0) t := by
    convert hlam.hasDerivWithinAt.smul hu |>.add (htp.hasDerivWithinAt.smul (x.acceleration_is_deriv t ht)) using 1 <;> module
  have hacc : x.acceleration t = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by
    have heq := x.equation t ht
    calc
      x.acceleration t = -((alpha / t) • x.velocity t + gradPhi (x.x t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using heq)
      _ = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by module
  have hpow_p : t ^ p = t ^ (p - 1) * t := by
    calc
      t ^ p = t ^ ((p - 1) + 1) := by congr 1 <;> ring
      _ = t ^ (p - 1) * t ^ 1 := Real.rpow_add htpos _ _
      _ = t ^ (p - 1) * t := by rw [Real.rpow_one]
  have htp_div : t ^ p * (alpha / t) = alpha * t ^ (p - 1) := by
    rw [hpow_p]
    field_simp [htpos.ne']
  have hw' :
      (2 * p * t ^ (p - 1)) • x.velocity t +
        (2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) +
        t ^ p • x.acceleration t + (p * t ^ (p - 1)) • x.velocity t =
      (2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
        ((alpha - 3 * p) * t ^ (p - 1)) • x.velocity t - t ^ p • gradPhi (x.x t) := by
    rw [hacc]
    simp only [smul_sub, smul_neg, smul_smul]
    rw [show t ^ p * -(alpha / t) = -(alpha * t ^ (p - 1)) by rw [mul_neg, htp_div]]
    module
  have hA := hp2.hasDerivWithinAt.mul hgap
  have hB := hw.norm_sq.const_mul (1 / 2 : ℝ)
  rw [hw'] at hB
  have hC := (hxi.div_const 2).hasDerivWithinAt.mul hu.norm_sq
  have hpp2 : t ^ (p - 1) * t ^ (p - 2) = t ^ (2 * p - 3) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hpp1 : t ^ p * t ^ (p - 1) = t ^ (2 * p - 1) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hpp : t ^ p * t ^ p = t ^ (2 * p) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hpow2 : t ^ (2 * (p - 1)) = t ^ (2 * p - 2) := by congr 1 <;> ring
  have hpow2' : t ^ (2 * (p - 1) - 1) = t ^ (2 * p - 3) := by congr 1 <;> ring
  have hderiv : HasDerivWithinAt
      (fun s => avdEnergyExpression H Phi phiMin x.x x.velocity z
        (fun r => 2 * p * r ^ (p - 1))
        (fun r => 2 * p * (alpha - 4 * p + 1) * r ^ (2 * (p - 1))) p s)
      (2 * p * t ^ (2 * p - 1) *
          ((Phi (x.x t) - phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t - z)) -
        t ^ p * ((alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1)) *
          ‖x.velocity t‖ ^ 2 -
        2 * p * (1 - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3) *
          ‖x.x t - z‖ ^ 2) (Set.Ici t0) t := by
    have hraw : HasDerivWithinAt
        (fun s => s ^ (2 * p) * (Phi (x.x s) - phiMin) +
          (1 / 2 : ℝ) * ‖(2 * p * s ^ (p - 1)) • (x.x s - z) + s ^ p • x.velocity s‖ ^ 2 +
          (2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)) / 2) * ‖x.x s - z‖ ^ 2)
        (2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
          t ^ (2 * p) * inner ℝ (gradPhi (x.x t)) (x.velocity t) +
          1 / 2 * (2 * inner ℝ ((2 * p * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
            ((2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
              ((alpha - 3 * p) * t ^ (p - 1)) • x.velocity t - t ^ p • gradPhi (x.x t))) +
          2 * p * (alpha - 4 * p + 1) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1)) / 2 * ‖x.x t - z‖ ^ 2 +
          2 * p * (alpha - 4 * p + 1) * t ^ (2 * (p - 1)) / 2 *
            (2 * inner ℝ (x.x t - z) (x.velocity t))) (Set.Ici t0) t := by
      simpa [add_assoc] using hA.add (hB.add hC)
    change HasDerivWithinAt _ _ _ t
    convert hraw using 1
    have hcore (u v g : H) (A B C R S T P : ℝ)
        (hAB : A * B = R) (hSBB : S = B * B) (hACBB : A * C = B * B)
        (hBC : B * C = T) (hCC : C * C = P) :
        2 * p * T * (Phi (x.x t) - phiMin) + P * inner ℝ g v +
          inner ℝ ((2 * p * B) • u + C • v)
            ((2 * p * (p - 1) * A) • u - ((alpha - 3 * p) * B) • v - C • g) +
          (2 * p * (alpha - 4 * p + 1) * (2 * (p - 1) * R) / 2) * ‖u‖ ^ 2 +
          (2 * p * (alpha - 4 * p + 1) * S / 2) * (2 * inner ℝ u v) =
        2 * p * T * ((Phi (x.x t) - phiMin) - inner ℝ g u) -
          C * ((alpha - p) * B - 2 * p * B) * ‖v‖ ^ 2 -
          2 * p * (1 - p) * (alpha - 2 * p + 1) * R * ‖u‖ ^ 2 := by
      subst R
      subst S
      subst T
      subst P
      simp only [inner_add_left, inner_sub_right, inner_smul_left,
        inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
      simp only [starRingEnd_apply, star_trivial]
      ring_nf
      linear_combination (-2 * p * (1 - p) * inner ℝ u v) * hACBB
    have hAC : t ^ (p - 2) * t ^ p = t ^ (2 * p - 2) := by
      rw [← Real.rpow_add htpos]; congr 1 <;> ring
    have hCC : t ^ p * t ^ p = t ^ (2 * p) := by
      rw [← Real.rpow_add htpos]; congr 1 <;> ring
    have hBB : t ^ (p - 1) * t ^ (p - 1) = t ^ (2 * p - 2) := by
      rw [← Real.rpow_add htpos]; congr 1 <;> ring
    have hcore' := hcore (x.x t - z) (x.velocity t) (gradPhi (x.x t))
      (t ^ (p - 2)) (t ^ (p - 1)) (t ^ p) (t ^ (2 * p - 3))
      (t ^ (2 * p - 2)) (t ^ (2 * p - 1)) (t ^ (2 * p))
      (by simpa [mul_comm] using hpp2) hBB.symm (hAC.trans hBB.symm)
      (by simpa [mul_comm] using hpp1) hCC
    simpa [hpow2, hpow2'] using hcore'.symm
  simpa using hderiv

/-- Theorem 2.1: value rates for unperturbed AVD. -/
theorem avd_value_rate (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (S : Set H)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hPhi : ContDiff ℝ 1 Phi)
    (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hSnonempty : S.Nonempty)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hmin : ∀ y : H, phiMin ≤ Phi y)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0) :
    (alpha > 3 → IsBigOAtTop (fun t => Phi (x.x t) - phiMin) (fun t => t⁻¹ ^ 2)
      (t0 := t0)) ∧
    (0 < alpha → alpha ≤ 3 → IsBigOAtTop (fun t => Phi (x.x t) - phiMin)
      (fun t => t⁻¹ ^ (2 * alpha / 3)) (t0 := t0)) ∧
    (0 < alpha → alpha ≤ 3 → ∀ t ≥ t0,
      Phi (x.x t) - phiMin ≤
        (t0 ^ (2 * alpha / 3) * (Phi (x.x t0) - phiMin + ‖x.velocity t0‖ ^ 2) +
          alpha * (alpha + 1) / 3 * t0 ^ (2 * alpha / 3 - 2) *
            Metric.infDist (x.x t0) S ^ 2) / t ^ (2 * alpha / 3)) := by
  have hclosed : IsClosed S := by
    have hlevel : S = {z | Phi z = phiMin} := Set.ext hS
    rw [hlevel]
    exact isClosed_eq hPhi.continuous continuous_const
  have hconvexS : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    apply (hS _).mpr
    apply le_antisymm _ (hmin _)
    calc
      Phi (a • y + b • z) ≤ a * Phi y + b * Phi z :=
        hconvex.2 (Set.mem_univ y) (Set.mem_univ z) ha hb hab
      _ = phiMin := by rw [(hS y).mp hy, (hS z).mp hz, ← add_mul, hab, one_mul]
  obtain ⟨z, hzS, hdist⟩ :=
    exists_norm_eq_iInf_of_complete_convex hSnonempty hclosed.isComplete hconvexS (x.x t0)
  have hzdist : ‖x.x t0 - z‖ = Metric.infDist (x.x t0) S := by
    simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using hdist
  have hz : Phi z = phiMin := (hS z).mp hzS
  have hgap : ∀ t, 0 ≤ Phi (x.x t) - phiMin := fun t =>
    gap_nonneg_of_global_min Phi phiMin hmin (x.x t)
  have hsupport : ∀ t, Phi (x.x t) - phiMin ≤
      inner ℝ (gradPhi (x.x t)) (x.x t - z) := by
    intro t
    simpa [hz] using
      (convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad (y := x.x t) (z := z))
  have rate_for_admissible_p : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → 3 * p ≤ alpha →
      4 * p - 1 ≤ alpha → ∀ t, t0 ≤ t →
        Phi (x.x t) - phiMin ≤
          avdEnergyExpression H Phi phiMin x.x x.velocity z
            (fun s => 2 * p * s ^ (p - 1))
            (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 *
            (t⁻¹) ^ (2 * p) := by
    intro p hp0 hp1 hα3p hα4p t ht
    let lam : ℝ → ℝ := fun s => 2 * p * s ^ (p - 1)
    let xi : ℝ → ℝ := fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))
    let E : ℝ → ℝ := fun s => avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p s
    let D : ℝ → ℝ := fun s =>
      2 * p * s ^ (2 * p - 1) *
          ((Phi (x.x s) - phiMin) - inner ℝ (gradPhi (x.x s)) (x.x s - z)) -
        s ^ p * ((alpha - p) * s ^ (p - 1) - lam s) * ‖x.velocity s‖ ^ 2 -
          2 * p * (1 - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3) * ‖x.x s - z‖ ^ 2
    have hEderiv : ∀ r, t0 ≤ r → HasDerivWithinAt E (D r) (Set.Ici t0) r := by
      intro r hr
      simpa [E, D, lam, xi] using
        lyapunov_specialized_hasDerivAt_nonpos Phi gradPhi phiMin alpha t0 p z hgrad x
          hp0 hp1 hα3p hα4p r hr
    have hDnonpos : ∀ r, t0 ≤ r → D r ≤ 0 := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le x.t0_pos hr
      have hfirst_factor : 0 ≤ 2 * p * r ^ (2 * p - 1) := by positivity
      have hfirst_gap : (Phi (x.x r) - phiMin) -
          inner ℝ (gradPhi (x.x r)) (x.x r - z) ≤ 0 := sub_nonpos.mpr (hsupport r)
      have hfirst : 2 * p * r ^ (2 * p - 1) *
          ((Phi (x.x r) - phiMin) - inner ℝ (gradPhi (x.x r)) (x.x r - z)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfirst_factor hfirst_gap
      have hbracket : 0 ≤ (alpha - p) * r ^ (p - 1) - lam r := by
        rw [show (alpha - p) * r ^ (p - 1) - lam r =
          (alpha - 3 * p) * r ^ (p - 1) by simp [lam]; ring]
        exact mul_nonneg (by linarith [hα3p]) (Real.rpow_nonneg hrpos.le _)
      have hsecond_factor : 0 ≤ r ^ p * ((alpha - p) * r ^ (p - 1) - lam r) *
          ‖x.velocity r‖ ^ 2 := by positivity
      have hsecond : -r ^ p * ((alpha - p) * r ^ (p - 1) - lam r) *
          ‖x.velocity r‖ ^ 2 ≤ 0 := by linarith
      have hlast_coeff : 0 ≤ 2 * p * (1 - p) * (alpha - 2 * p + 1) * r ^ (2 * p - 3) *
          ‖x.x r - z‖ ^ 2 := by
        have h1p : 0 ≤ 1 - p := by linarith [hp1]
        have : 0 ≤ alpha - 2 * p + 1 := by nlinarith [hα3p, hp0]
        positivity
      have hthird : -2 * p * (1 - p) * (alpha - 2 * p + 1) * r ^ (2 * p - 3) *
          ‖x.x r - z‖ ^ 2 ≤ 0 := by linarith
      dsimp [D]
      linarith
    have hEcont : ContinuousOn E (Set.Ici t0) := by
      intro r hr
      exact (hEderiv r hr).continuousWithinAt
    have hanti := energy_antitone_of_deriv_nonpos hEcont D hEderiv hDnonpos
    have hxi_nonneg : ∀ r, t0 ≤ r → 0 ≤ xi r := by
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le x.t0_pos hr
      dsimp [xi]
      have : 0 ≤ alpha - 4 * p + 1 := by linarith [hα4p]
      positivity
    have hEextra_nonneg : ∀ r, t0 ≤ r →
        0 ≤ (1 / 2 : ℝ) * ‖lam r • (x.x r - z) + r ^ p • x.velocity r‖ ^ 2 +
          (xi r / 2) * ‖x.x r - z‖ ^ 2 := by
      intro r hr
      apply add_nonneg
      · positivity
      · exact mul_nonneg (div_nonneg (hxi_nonneg r hr) (by norm_num)) (sq_nonneg _)
    have hmain : t ^ (2 * p) * (Phi (x.x t) - phiMin) ≤ E t0 := by
      calc
        t ^ (2 * p) * (Phi (x.x t) - phiMin) ≤ E t := by
          dsimp [E, avdEnergyExpression]
          linarith [hEextra_nonneg t ht]
        _ ≤ E t0 := hanti (le_refl t0) ht
    have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
    have hmul := mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg htpos.le (-(2 * p)))
    have hcancel : t ^ (-(2 * p)) * (t ^ (2 * p) * (Phi (x.x t) - phiMin)) =
        Phi (x.x t) - phiMin := by
      rw [← mul_assoc, ← Real.rpow_add htpos]
      norm_num
    have hinv : t ^ (-(2 * p)) = (t⁻¹) ^ (2 * p) := by
      rw [Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le]
    calc
      Phi (x.x t) - phiMin = t ^ (-(2 * p)) *
          (t ^ (2 * p) * (Phi (x.x t) - phiMin)) := hcancel.symm
      _ ≤ t ^ (-(2 * p)) * E t0 := hmul
      _ = E t0 * (t⁻¹) ^ (2 * p) := by rw [hinv]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hα
    refine ⟨(fun t _ => hgap t), (fun t ht => ?_), ⟨?_, max t0 1, ?_, ?_, le_max_left _ _, ?_⟩⟩
    · exact sq_nonneg _
    · exact
        avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * (1 : ℝ) * s ^ ((1 : ℝ) - 1))
          (fun s => 2 * (1 : ℝ) * (alpha - 4 * (1 : ℝ) + 1) * s ^ (2 * ((1 : ℝ) - 1)))
          1 t0 + 1
    · have hE0 : 0 ≤ avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * (1 : ℝ) * s ^ ((1 : ℝ) - 1))
          (fun s => 2 * (1 : ℝ) * (alpha - 4 * (1 : ℝ) + 1) * s ^ (2 * ((1 : ℝ) - 1)))
          1 t0 := by
        unfold avdEnergyExpression
        have hcoef : 0 ≤ alpha - 4 * (1 : ℝ) + 1 := by linarith
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact mul_nonneg (Real.rpow_nonneg x.t0_pos.le _) (hgap t0)
        · positivity
        · apply mul_nonneg
          · refine div_nonneg ?_ (by norm_num)
            dsimp
            exact mul_nonneg (mul_nonneg (by norm_num) hcoef) (Real.rpow_nonneg x.t0_pos.le _)
          · exact sq_nonneg _
      linarith
    · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    · intro t ht
      have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht
      have hrate := rate_for_admissible_p 1 (by norm_num) (by norm_num)
        (by linarith) (by linarith) t ht0
      have hE0 : 0 ≤ avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * (1 : ℝ) * s ^ ((1 : ℝ) - 1))
          (fun s => 2 * (1 : ℝ) * (alpha - 4 * (1 : ℝ) + 1) * s ^ (2 * ((1 : ℝ) - 1)))
          1 t0 := by
        unfold avdEnergyExpression
        have hcoef : 0 ≤ alpha - 4 * (1 : ℝ) + 1 := by linarith
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact mul_nonneg (Real.rpow_nonneg x.t0_pos.le _) (hgap t0)
        · positivity
        · apply mul_nonneg
          · refine div_nonneg ?_ (by norm_num)
            dsimp
            exact mul_nonneg (mul_nonneg (by norm_num) hcoef) (Real.rpow_nonneg x.t0_pos.le _)
          · exact sq_nonneg _
      have hbase : 0 ≤ (t⁻¹) ^ 2 := sq_nonneg _
      have hC : avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * (1 : ℝ) * s ^ ((1 : ℝ) - 1))
          (fun s => 2 * (1 : ℝ) * (alpha - 4 * (1 : ℝ) + 1) * s ^ (2 * ((1 : ℝ) - 1)))
          1 t0 ≤
          avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * (1 : ℝ) * s ^ ((1 : ℝ) - 1))
          (fun s => 2 * (1 : ℝ) * (alpha - 4 * (1 : ℝ) + 1) * s ^ (2 * ((1 : ℝ) - 1)))
          1 t0 + 1 := by linarith
      calc
        Phi (x.x t) - phiMin ≤ avdEnergyExpression H Phi phiMin x.x x.velocity z
            (fun s => 2 * (1 : ℝ) * s ^ ((1 : ℝ) - 1))
            (fun s => 2 * (1 : ℝ) * (alpha - 4 * (1 : ℝ) + 1) * s ^ (2 * ((1 : ℝ) - 1)))
            1 t0 * (t⁻¹) ^ 2 := by simpa using hrate
        _ ≤ _ := mul_le_mul_of_nonneg_right hC hbase
  · intro hαpos hαle
    let p : ℝ := alpha / 3
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hp1 : p ≤ 1 := by dsimp [p]; linarith
    have hα3p : 3 * p ≤ alpha := by dsimp [p]; linarith
    have hα4p : 4 * p - 1 ≤ alpha := by dsimp [p]; nlinarith
    refine ⟨(fun t _ => hgap t), (fun t ht => ?_),
      ⟨avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * p * s ^ (p - 1))
          (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 + 1,
        max t0 1, ?_, ?_, le_max_left _ _, ?_⟩⟩
    · exact Real.rpow_nonneg (inv_nonneg.mpr (le_trans x.t0_pos.le ht)) _
    · have hE0 : 0 ≤ avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * p * s ^ (p - 1))
          (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 := by
        unfold avdEnergyExpression
        have hcoef : 0 ≤ alpha - 4 * p + 1 := by linarith [hα4p]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact mul_nonneg (Real.rpow_nonneg x.t0_pos.le _) (hgap t0)
        · positivity
        · apply mul_nonneg
          · refine div_nonneg ?_ (by norm_num)
            dsimp
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) hcoef)
              (Real.rpow_nonneg x.t0_pos.le _)
          · exact sq_nonneg _
      linarith
    · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    · intro t ht
      have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht
      have hrate := rate_for_admissible_p p hp0 hp1 hα3p hα4p t ht0
      have hE0 : 0 ≤ avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * p * s ^ (p - 1))
          (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 := by
        unfold avdEnergyExpression
        have hcoef : 0 ≤ alpha - 4 * p + 1 := by linarith [hα4p]
        refine add_nonneg (add_nonneg ?_ ?_) ?_
        · exact mul_nonneg (Real.rpow_nonneg x.t0_pos.le _) (hgap t0)
        · positivity
        · apply mul_nonneg
          · refine div_nonneg ?_ (by norm_num)
            dsimp
            exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) hcoef)
              (Real.rpow_nonneg x.t0_pos.le _)
          · exact sq_nonneg _
      have hbase : 0 ≤ (t⁻¹) ^ (2 * p) := Real.rpow_nonneg (inv_nonneg.mpr
        (le_trans x.t0_pos.le ht0)) _
      have hC : avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * p * s ^ (p - 1))
          (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 ≤
          avdEnergyExpression H Phi phiMin x.x x.velocity z
          (fun s => 2 * p * s ^ (p - 1))
          (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 + 1 := by linarith
      calc
        Phi (x.x t) - phiMin ≤ avdEnergyExpression H Phi phiMin x.x x.velocity z
            (fun s => 2 * p * s ^ (p - 1))
            (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 *
            (t⁻¹) ^ (2 * p) := hrate
        _ ≤ (avdEnergyExpression H Phi phiMin x.x x.velocity z
            (fun s => 2 * p * s ^ (p - 1))
            (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 + 1) *
            (t⁻¹) ^ (2 * p) := mul_le_mul_of_nonneg_right hC hbase
        _ = _ := by dsimp [p]; ring_nf
  · intro hαpos hαle t ht
    let p : ℝ := alpha / 3
    let a : ℝ := t0 ^ (p - 1)
    let b : ℝ := t0 ^ p
    let u : H := x.x t0 - z
    let v : H := x.velocity t0
    have hp0 : 0 ≤ p := by dsimp [p]; linarith
    have hp1 : p ≤ 1 := by dsimp [p]; linarith
    have hα3p : 3 * p ≤ alpha := by dsimp [p]; linarith
    have hα4p : 4 * p - 1 ≤ alpha := by dsimp [p]; linarith
    have ha_sq : a ^ 2 = t0 ^ (2 * (p - 1)) := by
      dsimp [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul x.t0_pos.le]
      congr 1
      push_cast
      ring
    have hb_sq : b ^ 2 = t0 ^ (2 * p) := by
      dsimp [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul x.t0_pos.le]
      congr 1
      push_cast
      ring
    have hnorm :
        (1 / 2 : ℝ) * ‖(2 * p * a) • u + b • v‖ ^ 2 ≤
          (2 * p * a) ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
      have hsum := norm_add_le ((2 * p * a) • u) (b • v)
      have hsq : ‖(2 * p * a) • u + b • v‖ ^ 2 ≤
          (‖(2 * p * a) • u‖ + ‖b • v‖) ^ 2 := by
        gcongr
      have hdiff := sq_nonneg (‖(2 * p * a) • u‖ - ‖b • v‖)
      have hlin : (1 / 2 : ℝ) * ‖(2 * p * a) • u + b • v‖ ^ 2 ≤
          ‖(2 * p * a) • u‖ ^ 2 + ‖b • v‖ ^ 2 := by nlinarith
      simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hlin
    have hrate := rate_for_admissible_p p hp0 hp1 hα3p hα4p t ht
    let C : ℝ := t0 ^ (2 * p) * (Phi (x.x t0) - phiMin + ‖v‖ ^ 2) +
      p * (alpha + 1) * t0 ^ (2 * (p - 1)) * ‖u‖ ^ 2
    have hE0 : avdEnergyExpression H Phi phiMin x.x x.velocity z
        (fun s => 2 * p * s ^ (p - 1))
        (fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))) p t0 ≤ C := by
      calc
        _ ≤ t0 ^ (2 * p) * (Phi (x.x t0) - phiMin) +
            ((2 * p * a) ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2) +
            (2 * p * (alpha - 4 * p + 1) * t0 ^ (2 * (p - 1)) / 2) * ‖u‖ ^ 2 :=
          add_le_add_left (add_le_add_right hnorm _) _
        _ = C := by
          rw [mul_pow, ha_sq, hb_sq]
          dsimp only [C]
          ring
    have htpos := x.t0_pos.trans_le ht
    have hbase : 0 ≤ (t⁻¹) ^ (2 * p) :=
      Real.rpow_nonneg (inv_nonneg.mpr htpos.le) _
    have hdivide : (t⁻¹) ^ (2 * p) = (t ^ (2 * p))⁻¹ := Real.inv_rpow htpos.le _
    have hExp : 2 * p = 2 * alpha / 3 := by dsimp [p]; ring
    have hExp' : 2 * (p - 1) = 2 * alpha / 3 - 2 := by dsimp [p]; ring
    calc
      _ ≤ C * (t⁻¹) ^ (2 * p) := hrate.trans (mul_le_mul_of_nonneg_right hE0 hbase)
      _ = _ := by
        rw [hdivide, ← div_eq_mul_inv]
        dsimp only [C, u, v]
        rw [hzdist, hExp, hExp']
        dsimp [p]
        ring
