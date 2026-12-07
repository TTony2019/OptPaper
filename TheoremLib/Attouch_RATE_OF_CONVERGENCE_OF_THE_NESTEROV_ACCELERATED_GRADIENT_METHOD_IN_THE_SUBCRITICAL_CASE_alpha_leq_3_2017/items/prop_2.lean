import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_8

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

private theorem endpoint_energy_eq_kinetic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (phiMin : ℝ) (x v : ℝ → H) (z : H)
    (lam xi : ℝ → ℝ) (p t : ℝ) (hxt : x t = z) (hPhi : Phi z = phiMin) :
    avdEnergyExpression H Phi phiMin x v z lam xi p t =
      (1 / 2 : ℝ) * ‖t ^ p • v t‖ ^ 2 := by
  unfold avdEnergyExpression
  rw [hxt, hPhi]
  simp

/-- Proposition 3.2: the weighted speed decreases between two returns to a minimizer. -/
theorem avd_return_speed_bound (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 t1 t2 : ℝ) (S : Set H)
    (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hmin : ∀ y, phiMin ≤ Phi y)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hapos : 0 < alpha) (ha : alpha ≤ 3) (ht1 : t0 ≤ t1) (ht2 : t0 ≤ t2) (ht : t1 ≤ t2)
    (hreturn : x.x t1 = x.x t2 ∧ x.x t1 ∈ S) :
    t2 ^ (alpha / 3) * ‖x.velocity t2‖ ≤ t1 ^ (alpha / 3) * ‖x.velocity t1‖ := by
  let p : ℝ := alpha / 3
  let lam : ℝ → ℝ := fun u => 2 * (alpha / 3) * u ^ (alpha / 3 - 1)
  let xi : ℝ → ℝ := fun u =>
    2 * (alpha - 4 * (alpha / 3) + 1) * (alpha / 3) * u ^ (2 * (alpha / 3 - 1))
  have hp_pos : 0 < p := by
    dsimp [p]
    nlinarith [hapos]
  have hp_le_one : p ≤ 1 := by
    dsimp [p]
    nlinarith [ha]
  rcases hreturn with ⟨h12, hzS⟩
  let z := x.x t1
  have hz1 : x.x t1 = z := rfl
  have hz2 : x.x t2 = z := by simpa [z] using h12.symm
  have hPhiZ : Phi z = phiMin := by
    apply (hS z).mp
    simpa [z] using hzS
  have ht1pos : 0 < t1 := lt_of_lt_of_le x.t0_pos ht1
  have ht2pos : 0 < t2 := lt_of_lt_of_le x.t0_pos ht2
  have ht1pow : 0 ≤ t1 ^ p := Real.rpow_nonneg (le_of_lt ht1pos) _
  have ht2pow : 0 ≤ t2 ^ p := Real.rpow_nonneg (le_of_lt ht2pos) _
  have hE1 : avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p t1 =
      (1 / 2 : ℝ) * ‖t1 ^ p • x.velocity t1‖ ^ 2 :=
    endpoint_energy_eq_kinetic Phi phiMin x.x x.velocity z lam xi p t1 hz1 hPhiZ
  have hE2 : avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p t2 =
      (1 / 2 : ℝ) * ‖t2 ^ p • x.velocity t2‖ ^ 2 :=
    endpoint_energy_eq_kinetic Phi phiMin x.x x.velocity z lam xi p t2 hz2 hPhiZ
  have hsupport : ∀ r, Phi (x.x r) - phiMin ≤
      inner ℝ (gradPhi (x.x r)) (x.x r - z) := by
    intro r
    simpa [hPhiZ] using
      (convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad (y := x.x r) (z := z))
  let E := avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p
  let D : ℝ → ℝ := fun r =>
    2 * p * r ^ (2 * p - 1) *
      (Phi (x.x r) - phiMin - inner ℝ (gradPhi (x.x r)) (x.x r - z)) -
    r ^ p * ((alpha - p) * r ^ (p - 1) - lam r) * ‖x.velocity r‖ ^ 2 -
    2 * p * (1 - p) * (alpha - 2 * p + 1) * r ^ (2 * p - 3) * ‖x.x r - z‖ ^ 2
  have hthree : 3 * p = alpha := by dsimp [p]; ring
  have hderiv : ∀ r, t0 ≤ r → HasDerivWithinAt E (D r) (Set.Ici t0) r := by
    intro r hr
    simpa [E, D, lam, xi, p, mul_assoc, mul_left_comm, mul_comm] using
      lyapunov_specialized_hasDerivAt_nonpos Phi gradPhi phiMin alpha t0 p z hgrad x
        hp_pos.le hp_le_one hthree.le (by linarith) r hr
  have hnonpos : ∀ r, t0 ≤ r → D r ≤ 0 := by
    intro r hr
    have hrpos := x.t0_pos.trans_le hr
    have hfirst := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (show 0 ≤ 2 * p by positivity)
        (Real.rpow_nonneg hrpos.le (2 * p - 1))) (sub_nonpos.mpr (hsupport r))
    have hzero : (alpha - p) * r ^ (p - 1) - lam r = 0 := by
      have heq : alpha - p = 2 * p := by linarith
      apply sub_eq_zero.mpr
      change (alpha - p) * r ^ (p - 1) = 2 * p * r ^ (p - 1)
      rw [heq]
    have hlast : 0 ≤ 2 * p * (1 - p) * (alpha - 2 * p + 1) *
        r ^ (2 * p - 3) * ‖x.x r - z‖ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (by linarith)) (by linarith)) (Real.rpow_nonneg hrpos.le _)) (sq_nonneg _)
    dsimp only [D]
    rw [hzero]
    simp only [mul_zero, zero_mul, sub_zero]
    exact sub_nonpos_of_le (hfirst.trans hlast)
  have hmono' := energy_antitone_of_deriv_nonpos
    (fun r hr => (hderiv r hr).continuousWithinAt) D hderiv hnonpos ht1 ht
  have hmono : avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p t2 ≤
      avdEnergyExpression H Phi phiMin x.x x.velocity z lam xi p t1 := by
    simpa only [p, lam, xi] using hmono'
  rw [hE2, hE1] at hmono
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht2pow,
    abs_of_nonneg ht1pow] at hmono
  have hsq : (t2 ^ p * ‖x.velocity t2‖) ^ 2 ≤ (t1 ^ p * ‖x.velocity t1‖) ^ 2 := by
    nlinarith
  have hA : 0 ≤ t2 ^ p * ‖x.velocity t2‖ := mul_nonneg ht2pow (norm_nonneg _)
  have hB : 0 ≤ t1 ^ p * ‖x.velocity t1‖ := mul_nonneg ht1pow (norm_nonneg _)
  have hspeed : t2 ^ p * ‖x.velocity t2‖ ≤ t1 ^ p * ‖x.velocity t1‖ := by
    nlinarith [sq_nonneg (t1 ^ p * ‖x.velocity t1‖ + t2 ^ p * ‖x.velocity t2‖)]
  simpa [p] using hspeed

/-- At damping three, the return-speed weight is time itself. -/
theorem avd_return_speed_bound_at_three (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin t0 t1 t2 : ℝ) (S : Set H)
    (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hmin : ∀ y, phiMin ≤ Phi y)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (x : ClassicalAVDSolution H Phi gradPhi 3 t0)
    (ht1 : t0 ≤ t1) (ht2 : t0 ≤ t2) (ht : t1 ≤ t2)
    (hreturn : x.x t1 = x.x t2 ∧ x.x t1 ∈ S) :
    t2 * ‖x.velocity t2‖ ≤ t1 * ‖x.velocity t1‖ := by
  simpa [show (3 : ℝ) / 3 = 1 by norm_num, Real.rpow_one] using
    avd_return_speed_bound H Phi gradPhi phiMin 3 t0 t1 t2 S hS hconvex hmin hgrad x
      (by norm_num) le_rfl ht1 ht2 ht hreturn