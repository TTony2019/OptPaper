import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.lem_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_8
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_1

/- The paper's `argmin Phi` hypothesis has two logically distinct parts: it
   supplies a minimizer and says that `phiMin` is a global lower bound.  The
   latter was missing from the generated first pass. -/
private theorem global_min_gap_nonneg {H : Type*} [NormedAddCommGroup H]
    (Phi : H → ℝ) (phiMin : ℝ) (hmin : ∀ y, phiMin ≤ Phi y) (y : H) :
    0 ≤ Phi y - phiMin := by
  linarith [hmin y]

private theorem perturbed_avd_p_properties {alpha p : ℝ} (ha : 0 < alpha)
    (hp : p = min 1 (alpha / 3)) :
    0 < p ∧ p ≤ 1 ∧ 3 * p ≤ alpha ∧ 0 ≤ alpha - p := by
  rw [hp]
  have hmin_pos : 0 < min (1 : ℝ) (alpha / 3) :=
    lt_min (by norm_num) (by linarith)
  have hthree : 3 * min (1 : ℝ) (alpha / 3) ≤ alpha := by
    nlinarith [min_le_right (1 : ℝ) (alpha / 3)]
  constructor
  · exact hmin_pos
  constructor
  · exact min_le_left _ _
  constructor
  · exact hthree
  · nlinarith

private theorem perturbed_avd_xi_coefficient_nonneg {alpha p : ℝ} (ha : 0 < alpha)
    (hp : p = min 1 (alpha / 3)) :
    0 ≤ alpha - 4 * p + 1 := by
  rcases le_total alpha 3 with halpha | halpha
  · have hmin : min (1 : ℝ) (alpha / 3) = alpha / 3 :=
      min_eq_right (by linarith)
    rw [hp, hmin]
    linarith
  · have hmin : min (1 : ℝ) (alpha / 3) = 1 :=
      min_eq_left (by linarith)
    rw [hp, hmin]
    linarith

private theorem perturbed_avd_convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y : H, HasGradientAt Phi (gradPhi y) y) {y z : H} :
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
      simpa using (hgrad y).hasFDerivAt
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, f] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

/-- Chain rule for a trajectory and a potential supplied with its Hilbert gradient. -/
theorem perturbed_avd_phi_comp_hasDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
    (hgrad : ∀ y, HasGradientAt Phi (gradPhi y) y) (u v : ℝ → H) (t : ℝ)
    (A : Set ℝ) (hu : HasDerivWithinAt u (v t) A t) :
    HasDerivWithinAt (fun s : ℝ => Phi (u s)) (inner ℝ (gradPhi (u t)) (v t)) A t := by
  simpa using HasFDerivAt.comp_hasDerivWithinAt t (l := Phi) (f := u)
    (hgrad (u t)).hasFDerivAt hu

/-- Derivative of the momentum term used in the perturbed energy.  This
    isolates the ODE substitution from the subsequent scalar energy algebra. -/
private theorem perturbed_avd_momentum_hasDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (g : ℝ → H) (alpha t0 p : ℝ) (z : H)
    (x : PerturbedAVDSolution H Phi gradPhi g alpha t0) :
    ∀ t, t0 ≤ t → HasDerivWithinAt
      (fun s : ℝ => (2 * p * s ^ (p - 1)) • (x.x s - z) +
        s ^ p • x.velocity s)
      ((2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) +
        ((3 * p - alpha) * t ^ (p - 1)) • x.velocity t +
        t ^ p • g t - t ^ p • gradPhi (x.x t)) (Set.Ici t0) t := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hu : HasDerivWithinAt (fun s : ℝ => x.x s - z) (x.velocity t) (Set.Ici t0) t :=
    (x.velocity_is_deriv t ht).sub_const z
  have hlam : HasDerivAt (fun s : ℝ => 2 * p * s ^ (p - 1))
      (2 * p * ((p - 1) * t ^ (p - 2))) t := by
    simpa only [show p - 1 - 1 = p - 2 by ring] using
      (Real.hasDerivAt_rpow_const (x := t) (p := p - 1)
        (Or.inl htpos.ne')).const_mul (2 * p)
  have htp : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
  have hraw := hlam.hasDerivWithinAt.smul hu |>.add (htp.hasDerivWithinAt.smul (x.acceleration_is_deriv t ht))
  have heq : x.acceleration t = g t - (alpha / t) • x.velocity t - gradPhi (x.x t) := by
    rw [← x.equation t ht]
    module
  have hpowers : t ^ p * (alpha / t) = alpha * t ^ (p - 1) := by
    have hdiv : t ^ p / t = t ^ (p - 1) := by
      convert (Real.rpow_sub htpos p 1).symm using 1 <;> simp
    calc
      t ^ p * (alpha / t) = alpha * (t ^ p / t) := by field_simp
      _ = alpha * t ^ (p - 1) := by rw [hdiv]
  have hvalue :
      (2 * p * t ^ (p - 1)) • x.velocity t +
        (2 * p * ((p - 1) * t ^ (p - 2))) • (x.x t - z) +
        (t ^ p • x.acceleration t + (p * t ^ (p - 1)) • x.velocity t) =
      (2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) +
        ((3 * p - alpha) * t ^ (p - 1)) • x.velocity t +
        t ^ p • g t - t ^ p • gradPhi (x.x t) := by
    rw [heq]
    simp only [smul_sub, smul_smul]
    rw [hpowers]
    module
  rw [← hvalue]
  simpa using hraw

/-- A scalarized norm-square chain rule, kept separate from the AVD algebra. -/
private theorem half_norm_sq_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : ℝ → H) (f' : ℝ → H) (t : ℝ)
    (A : Set ℝ) (hf : HasDerivWithinAt f (f' t) A t) :
    HasDerivWithinAt (fun s : ℝ => (1 / 2 : ℝ) * ‖f s‖ ^ 2)
      (inner ℝ (f t) (f' t)) A t := by
  have hsq := hf.inner ℝ hf
  convert hsq.const_mul (1 / 2 : ℝ) using 1 <;>
    simp [real_inner_self_eq_norm_sq, real_inner_comm] <;> ring

/-- Derivative of the weighted potential-gap contribution to the perturbed
    Lyapunov energy. -/
theorem perturbed_avd_weighted_gap_hasDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (g : ℝ → H) (phiMin alpha p t0 : ℝ)
    (hgrad : ∀ y, HasGradientAt Phi (gradPhi y) y)
    (x : PerturbedAVDSolution H Phi gradPhi g alpha t0) :
    ∀ t, t0 ≤ t → HasDerivWithinAt
      (fun s : ℝ => s ^ (2 * p) * (Phi (x.x s) - phiMin))
      (2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
        t ^ (2 * p) * inner ℝ (gradPhi (x.x t)) (x.velocity t)) (Set.Ici t0) t := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hpow : HasDerivAt (fun s : ℝ => s ^ (2 * p))
      (2 * p * t ^ (2 * p - 1)) t := by
    convert Real.hasDerivAt_rpow_const (x := t) (p := 2 * p)
      (Or.inl htpos.ne') using 1 <;> ring
  have hphi := perturbed_avd_phi_comp_hasDeriv Phi gradPhi hgrad x.x x.velocity t (Set.Ici t0)
    (x.velocity_is_deriv t ht)
  exact hpow.hasDerivWithinAt.mul (hphi.sub_const phiMin)

/-- The base perturbed Lyapunov energy has the usual dissipative derivative,
    plus exactly the work done by the forcing term. -/
private theorem perturbed_avd_base_energy_hasDerivAt {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (g : ℝ → H) (phiMin alpha t0 p : ℝ) (z : H)
    (hgrad : ∀ y, HasGradientAt Phi (gradPhi y) y)
    (x : PerturbedAVDSolution H Phi gradPhi g alpha t0) :
    ∀ t, t0 ≤ t → HasDerivWithinAt
      (fun s : ℝ => s ^ (2 * p) * (Phi (x.x s) - phiMin) +
        (1 / 2 : ℝ) * ‖(2 * p * s ^ (p - 1)) • (x.x s - z) + s ^ p • x.velocity s‖ ^ 2 +
        (2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)) / 2) * ‖x.x s - z‖ ^ 2)
      (2 * p * t ^ (2 * p - 1) *
          ((Phi (x.x t) - phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t - z)) -
        t ^ p * ((alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1)) *
          ‖x.velocity t‖ ^ 2 -
        2 * p * (1 - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3) *
          ‖x.x t - z‖ ^ 2 +
        inner ℝ ((2 * p * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
          (t ^ p • g t)) (Set.Ici t0) t := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hu : HasDerivWithinAt (fun s => x.x s - z) (x.velocity t) (Set.Ici t0) t :=
    (x.velocity_is_deriv t ht).sub_const z
  have hA := perturbed_avd_weighted_gap_hasDerivAt Phi gradPhi g phiMin alpha p t0 hgrad x t ht
  have hw := perturbed_avd_momentum_hasDerivAt Phi gradPhi g alpha t0 p z x t ht
  have hxi : HasDerivAt (fun s : ℝ =>
      2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)))
      (2 * p * (alpha - 4 * p + 1) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1))) t := by
    convert (Real.hasDerivAt_rpow_const (x := t) (p := 2 * (p - 1))
      (Or.inl htpos.ne')).const_mul (2 * p * (alpha - 4 * p + 1)) using 1 <;> ring
  have hB := half_norm_sq_hasDerivAt
    (fun s : ℝ => (2 * p * s ^ (p - 1)) • (x.x s - z) + s ^ p • x.velocity s)
    (fun s : ℝ => (2 * p * (p - 1) * s ^ (p - 2)) • (x.x s - z) +
      ((3 * p - alpha) * s ^ (p - 1)) • x.velocity s + s ^ p • g s -
        s ^ p • gradPhi (x.x s)) t (Set.Ici t0) hw
  have hC := (hxi.div_const 2).hasDerivWithinAt.mul hu.norm_sq
  have hpp2 : t ^ (p - 1) * t ^ (p - 2) = t ^ (2 * p - 3) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hpp1 : t ^ p * t ^ (p - 1) = t ^ (2 * p - 1) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hpp : t ^ p * t ^ p = t ^ (2 * p) := by
    rw [← Real.rpow_add htpos]; congr 1 <;> ring
  have hpow2 : t ^ (2 * (p - 1)) = t ^ (2 * p - 2) := by congr 1 <;> ring
  have hpow2' : t ^ (2 * (p - 1) - 1) = t ^ (2 * p - 3) := by congr 1 <;> ring
  have hraw : HasDerivWithinAt
      (fun s : ℝ => s ^ (2 * p) * (Phi (x.x s) - phiMin) +
        (1 / 2 : ℝ) * ‖(2 * p * s ^ (p - 1)) • (x.x s - z) + s ^ p • x.velocity s‖ ^ 2 +
        (2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)) / 2) * ‖x.x s - z‖ ^ 2)
      (2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin) +
        t ^ (2 * p) * inner ℝ (gradPhi (x.x t)) (x.velocity t) +
        inner ℝ ((2 * p * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
          ((2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) +
            ((3 * p - alpha) * t ^ (p - 1)) • x.velocity t + t ^ p • g t -
              t ^ p • gradPhi (x.x t)) +
        2 * p * (alpha - 4 * p + 1) * (2 * (p - 1) * t ^ (2 * (p - 1) - 1)) / 2 *
          ‖x.x t - z‖ ^ 2 +
        2 * p * (alpha - 4 * p + 1) * t ^ (2 * (p - 1)) / 2 *
          (2 * inner ℝ (x.x t - z) (x.velocity t))) (Set.Ici t0) t := by
    simpa [add_assoc] using hA.add (hB.add hC)
  have hcore (u v gr : H) (A B C R S T P : ℝ)
      (hAB : A * B = R) (hSBB : S = B * B) (hACBB : A * C = B * B)
      (hBC : B * C = T) (hCC : C * C = P) :
      2 * p * T * (Phi (x.x t) - phiMin) + P * inner ℝ gr v +
        inner ℝ ((2 * p * B) • u + C • v)
          ((2 * p * (p - 1) * A) • u - ((alpha - 3 * p) * B) • v - C • gr) +
        (2 * p * (alpha - 4 * p + 1) * (2 * (p - 1) * R) / 2) * ‖u‖ ^ 2 +
        (2 * p * (alpha - 4 * p + 1) * S / 2) * (2 * inner ℝ u v) =
      2 * p * T * ((Phi (x.x t) - phiMin) - inner ℝ gr u) -
        C * ((alpha - p) * B - 2 * p * B) * ‖v‖ ^ 2 -
        2 * p * (1 - p) * (alpha - 2 * p + 1) * R * ‖u‖ ^ 2 := by
    subst R; subst S; subst T; subst P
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
  have hsplit :
      inner ℝ ((2 * p * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
        ((2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) +
          ((3 * p - alpha) * t ^ (p - 1)) • x.velocity t + t ^ p • g t -
            t ^ p • gradPhi (x.x t)) =
      inner ℝ ((2 * p * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t)
        ((2 * p * (p - 1) * t ^ (p - 2)) • (x.x t - z) -
          ((alpha - 3 * p) * t ^ (p - 1)) • x.velocity t -
            t ^ p • gradPhi (x.x t)) +
      inner ℝ ((2 * p * t ^ (p - 1)) • (x.x t - z) + t ^ p • x.velocity t) (t ^ p • g t) := by
    rw [← inner_add_right]
    congr 1
    module
  rw [hsplit] at hraw
  convert hraw using 1
  rw [← hcore']
  simp only [← hpow2, ← hpow2']
  ring

/-- The dissipative part of the perturbed Lyapunov derivative is nonpositive.
    Isolating this scalar sign calculation keeps the subsequent FTC argument
    independent of the Hilbert-space chain-rule expansion. -/
private theorem perturbed_avd_residual_nonpos {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (g : ℝ → H) (phiMin alpha t0 p : ℝ) (z : H)
    (x : PerturbedAVDSolution H Phi gradPhi g alpha t0)
    (hp_pos : 0 < p) (hp_le_one : p ≤ 1) (hthree_p_le : 3 * p ≤ alpha)
    (hsupport : ∀ t, Phi (x.x t) - phiMin ≤
      inner ℝ (gradPhi (x.x t)) (x.x t - z)) :
    ∀ t, t0 ≤ t →
      2 * p * t ^ (2 * p - 1) *
          ((Phi (x.x t) - phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t - z)) -
        t ^ p * ((alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1)) *
          ‖x.velocity t‖ ^ 2 -
        2 * p * (1 - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3) *
          ‖x.x t - z‖ ^ 2 ≤ 0 := by
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hgap : Phi (x.x t) - phiMin - inner ℝ (gradPhi (x.x t)) (x.x t - z) ≤ 0 := by
    linarith [hsupport t]
  have hlead : 0 ≤ 2 * p * t ^ (2 * p - 1) := by positivity
  have hfirst : 2 * p * t ^ (2 * p - 1) *
      ((Phi (x.x t) - phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t - z)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlead hgap
  have hcoef : 0 ≤ (alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1) := by
    have : 0 ≤ alpha - 3 * p := by linarith
    rw [show (alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1) =
      (alpha - 3 * p) * t ^ (p - 1) by ring]
    exact mul_nonneg this (Real.rpow_nonneg htpos.le _)
  have hsecondprod : 0 ≤ t ^ p *
      ((alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1)) * ‖x.velocity t‖ ^ 2 := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) hcoef) (sq_nonneg _)
  have halpha2 : 0 ≤ alpha - 2 * p + 1 := by linarith
  have hthirdprod : 0 ≤ 2 * p * (1 - p) * (alpha - 2 * p + 1) *
      t ^ (2 * p - 3) * ‖x.x t - z‖ ^ 2 := by
    rw [pow_two]
    have h2p : 0 ≤ 2 * p := by positivity
    have h1p : 0 ≤ 1 - p := by linarith
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg h2p h1p) halpha2)
        (Real.rpow_nonneg htpos.le _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith

/-- Theorem 5.1: the perturbed AVD value rate. -/
theorem perturbed_avd_value_rate (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (g : ℝ → H) (phiMin alpha t0 p : ℝ) (S : Set H)
    (hS : ∀ z, z ∈ S ↔ Phi z = phiMin) (hSnonempty : S.Nonempty)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hPhi : ContDiff ℝ 1 Phi)
    (hgrad : ∀ y, HasGradientAt Phi (gradPhi y) y)
    (hgrad_cont : Continuous gradPhi)
    (hmin : ∀ y, phiMin ≤ Phi y)
    (x : PerturbedAVDSolution H Phi gradPhi g alpha t0) (hp : p = min 1 (alpha / 3))
    (ha : 0 < alpha)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g
      (MeasureTheory.volume.restrict (Set.Ici t0)))
    (hg : MeasureTheory.IntegrableOn (fun t => t ^ p * ‖g t‖) (Set.Ici t0)) :
    IsBigOAtTop (fun t => Phi (x.x t) - phiMin) (fun t => t⁻¹ ^ (2 * p)) (t0 := t0) := by
  rcases hSnonempty with ⟨z, hzS⟩
  have hz : Phi z = phiMin := (hS z).mp hzS
  have hgap_nonneg : ∀ t ∈ Set.Ici t0, 0 ≤ Phi (x.x t) - phiMin := by
    intro t ht
    exact global_min_gap_nonneg Phi phiMin hmin (x.x t)
  have ht_nonneg : ∀ t ∈ Set.Ici t0, 0 ≤ t⁻¹ ^ (2 * p) := by
    intro t ht
    exact Real.rpow_nonneg (inv_nonneg.mpr (le_trans x.t0_pos.le ht)) _
  have hp_pos : 0 < p := (perturbed_avd_p_properties ha hp).1
  have hp_le_one : p ≤ 1 := (perturbed_avd_p_properties ha hp).2.1
  have hthree_p_le : 3 * p ≤ alpha := (perturbed_avd_p_properties ha hp).2.2.1
  have halpha_sub_p_nonneg : 0 ≤ alpha - p :=
    (perturbed_avd_p_properties ha hp).2.2.2
  have hxiCoeff : 0 ≤ alpha - 4 * p + 1 :=
    perturbed_avd_xi_coefficient_nonneg ha hp
  have hsupport : ∀ t, Phi (x.x t) - phiMin ≤
      inner ℝ (gradPhi (x.x t)) (x.x t - z) := by
    intro t
    simpa [hz] using
      (perturbed_avd_convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad
        (y := x.x t) (z := z))
  have hresidual_nonpos : ∀ t, t0 ≤ t →
      2 * p * t ^ (2 * p - 1) *
          ((Phi (x.x t) - phiMin) - inner ℝ (gradPhi (x.x t)) (x.x t - z)) -
        t ^ p * ((alpha - p) * t ^ (p - 1) - 2 * p * t ^ (p - 1)) *
          ‖x.velocity t‖ ^ 2 -
        2 * p * (1 - p) * (alpha - 2 * p + 1) * t ^ (2 * p - 3) *
          ‖x.x t - z‖ ^ 2 ≤ 0 := by
    exact perturbed_avd_residual_nonpos Phi gradPhi g phiMin alpha t0 p z x hp_pos
      hp_le_one hthree_p_le hsupport
  let q : ℝ → H := fun s =>
    (2 * p * s ^ (p - 1)) • (x.x s - z) + s ^ p • x.velocity s
  let B : ℝ → ℝ := fun s =>
    s ^ (2 * p) * (Phi (x.x s) - phiMin) + (1 / 2 : ℝ) * ‖q s‖ ^ 2 +
      (2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)) / 2) * ‖x.x s - z‖ ^ 2
  let R : ℝ → ℝ := fun s =>
    2 * p * s ^ (2 * p - 1) *
        ((Phi (x.x s) - phiMin) - inner ℝ (gradPhi (x.x s)) (x.x s - z)) -
      s ^ p * ((alpha - p) * s ^ (p - 1) - 2 * p * s ^ (p - 1)) *
        ‖x.velocity s‖ ^ 2 -
      2 * p * (1 - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3) *
        ‖x.x s - z‖ ^ 2
  let F : ℝ → ℝ := fun s => inner ℝ (q s) (s ^ p • g s)
  let m : ℝ → ℝ := fun s => s ^ p * ‖g s‖
  have hBderiv : ∀ s, t0 ≤ s → HasDerivWithinAt B (R s + F s) (Set.Ici t0) s := by
    intro s hs
    simpa [B, R, F, q] using
      perturbed_avd_base_energy_hasDerivAt Phi gradPhi g phiMin alpha t0 p z hgrad x s hs
  have hRnonpos : ∀ s, t0 ≤ s → R s ≤ 0 := by
    intro s hs
    simpa [R] using hresidual_nonpos s hs
  have hm_nonneg : ∀ s, s ∈ Set.Ici t0 → 0 ≤ m s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le x.t0_pos hs
    exact mul_nonneg (Real.rpow_nonneg hspos.le _) (norm_nonneg _)
  have hBnonneg : ∀ s, t0 ≤ s → 0 ≤ B s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le x.t0_pos hs
    have hgap := hgap_nonneg s hs
    have hfirst : 0 ≤ s ^ (2 * p) * (Phi (x.x s) - phiMin) :=
      mul_nonneg (Real.rpow_nonneg hspos.le _) hgap
    have hsecond : 0 ≤ (1 / 2 : ℝ) * ‖q s‖ ^ 2 := by positivity
    have hthird : 0 ≤
        (2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)) / 2) *
          ‖x.x s - z‖ ^ 2 := by
      have hcoef : 0 ≤ 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1)) / 2 := by
        positivity
      exact mul_nonneg hcoef (sq_nonneg _)
    dsimp [B]
    linarith
  have hqnorm_cont : ∀ T, t0 ≤ T → ContinuousOn (fun s => ‖q s‖) (Set.Icc t0 T) := by
    intro T hT
    have hxcont : ContinuousOn x.x (Set.Icc t0 T) :=
      x.twice_continuously_differentiable.continuousOn.mono Set.Icc_subset_Ici_self
    have hvcont : ContinuousOn x.velocity (Set.Icc t0 T) := by
      intro s hs
      exact (x.acceleration_is_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hpow : ∀ r : ℝ, ContinuousOn (fun s : ℝ => s ^ r) (Set.Icc t0 T) := by
      intro r
      apply ContinuousOn.rpow continuousOn_id continuousOn_const
      intro s hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    exact ((continuousOn_const.mul (hpow (p - 1))).smul (hxcont.sub continuousOn_const)).add
      ((hpow p).smul hvcont) |>.norm
  have hq_cont : ∀ T, t0 ≤ T → ContinuousOn q (Set.Icc t0 T) := by
    intro T hT
    have hxcont : ContinuousOn x.x (Set.Icc t0 T) :=
      x.twice_continuously_differentiable.continuousOn.mono Set.Icc_subset_Ici_self
    have hvcont : ContinuousOn x.velocity (Set.Icc t0 T) := by
      intro s hs
      exact (x.acceleration_is_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hpow : ∀ r : ℝ, ContinuousOn (fun s : ℝ => s ^ r) (Set.Icc t0 T) := by
      intro r
      apply ContinuousOn.rpow continuousOn_id continuousOn_const
      intro s hs
      exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    exact ((continuousOn_const.mul (hpow (p - 1))).smul (hxcont.sub continuousOn_const)).add
      ((hpow p).smul hvcont)
  have hm_local : ∀ T, t0 ≤ T → MeasureTheory.IntegrableOn m (Set.Icc t0 T) := by
    intro T hT
    apply hg.mono_set
    intro s hs
    exact hs.1
  have hF_interval : ∀ T, t0 ≤ T → IntervalIntegrable F MeasureTheory.volume t0 T := by
    intro T hT
    have hg_local : MeasureTheory.AEStronglyMeasurable g
        (MeasureTheory.volume.restrict (Set.Icc t0 T)) :=
      hg_meas.mono_measure (MeasureTheory.Measure.restrict_mono
        (by intro s hs; exact hs.1) le_rfl)
    have hpow_cont : ContinuousOn (fun s : ℝ => s ^ p) (Set.Icc t0 T) := by
        apply ContinuousOn.rpow continuousOn_id continuousOn_const
        intro s hs
        exact Or.inl (ne_of_gt (lt_of_lt_of_le x.t0_pos hs.1))
    have hpow_meas : MeasureTheory.AEStronglyMeasurable (fun s : ℝ => s ^ p)
        (MeasureTheory.volume.restrict (Set.Icc t0 T)) :=
      hpow_cont.aestronglyMeasurable measurableSet_Icc
    have hq_meas : MeasureTheory.AEStronglyMeasurable q
        (MeasureTheory.volume.restrict (Set.Icc t0 T)) :=
      (hq_cont T hT).aestronglyMeasurable measurableSet_Icc
    have hF_meas : MeasureTheory.AEStronglyMeasurable F
        (MeasureTheory.volume.restrict (Set.Icc t0 T)) := by
      exact hq_meas.inner (hpow_meas.smul hg_local)
    have hm_int : IntervalIntegrable m MeasureTheory.volume t0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (hm_local T hT)
    have hmq_int : IntervalIntegrable (fun s => m s * ‖q s‖)
        MeasureTheory.volume t0 T := by
      have hq_u : ContinuousOn (fun s => ‖q s‖) (Set.uIcc t0 T) := by
        simpa [Set.uIcc_of_le hT] using hqnorm_cont T hT
      exact hm_int.mul_continuousOn hq_u
    have hF_uIoc_meas : MeasureTheory.AEStronglyMeasurable F
        (MeasureTheory.volume.restrict (Set.uIoc t0 T)) := by
      simpa [Set.uIoc_of_le hT] using hF_meas.mono_measure
        (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hF_dom : (fun s => ‖F s‖) ≤ᵐ[
        MeasureTheory.volume.restrict (Set.uIoc t0 T)] fun s => ‖m s * ‖q s‖‖ := by
      rw [Set.uIoc_of_le hT]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
      have hspos : 0 < s := lt_of_lt_of_le x.t0_pos (le_of_lt hs.1)
      dsimp [F, m]
      calc
        ‖inner ℝ (q s) (s ^ p • g s)‖ ≤ ‖q s‖ * ‖s ^ p • g s‖ :=
          by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (q s) (s ^ p • g s)
        _ = ‖q s‖ * (s ^ p * ‖g s‖) := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hspos.le _)]
        _ = (s ^ p * ‖g s‖) * ‖q s‖ := by ring
        _ ≤ |(s ^ p * ‖g s‖) * ‖q s‖| := le_abs_self _
    exact hmq_int.mono_fun hF_uIoc_meas hF_dom
  have henergy_le_work : ∀ t, t0 ≤ t →
      B t ≤ B t0 + ∫ s in t0..t, F s := by
    intro t ht
    have hsub : B t - B t0 ≤ ∫ s in t0..t, F s := by
      apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
        (fun s hs => (hBderiv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
        (fun s hs => (hBderiv s hs.1.le).mono (fun r hr => hs.1.le.trans hr.le))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).1 (hF_interval t ht))
      intro s hs
      linarith [hRnonpos s hs.1.le]
    linarith
  have hF_bound : ∀ s, t0 ≤ s → F s ≤ m s * ‖q s‖ := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le x.t0_pos hs
    dsimp [F, m]
    calc
      inner ℝ (q s) (s ^ p • g s) ≤ |inner ℝ (q s) (s ^ p • g s)| := le_abs_self _
      _ = ‖inner ℝ (q s) (s ^ p • g s)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖q s‖ * ‖s ^ p • g s‖ := by
        simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (q s) (s ^ p • g s)
      _ = (s ^ p * ‖g s‖) * ‖q s‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hspos.le _)]
        ring
  have henergy_le_normwork : ∀ t, t0 ≤ t →
      B t ≤ B t0 + ∫ s in t0..t, m s * ‖q s‖ := by
    intro t ht
    have hmq : IntervalIntegrable (fun s => m s * ‖q s‖)
        MeasureTheory.volume t0 t := by
      have hm_int : IntervalIntegrable m MeasureTheory.volume t0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (hm_local t ht)
      have hq_u : ContinuousOn (fun s => ‖q s‖) (Set.uIcc t0 t) := by
        simpa [Set.uIcc_of_le ht] using hqnorm_cont t ht
      exact hm_int.mul_continuousOn hq_u
    have hmono : (∫ s in t0..t, F s) ≤ ∫ s in t0..t, m s * ‖q s‖ := by
      apply intervalIntegral.integral_mono_on ht (hF_interval t ht) hmq
      intro s hs
      exact hF_bound s hs.1
    linarith [henergy_le_work t ht]
  have hB0 : 0 ≤ B t0 := hBnonneg t0 le_rfl
  let c : ℝ := Real.sqrt (2 * B t0 + 1)
  have hc_sq : c ^ 2 = 2 * B t0 + 1 := by
    dsimp [c]
    rw [Real.sq_sqrt]
    nlinarith
  have hc : 0 < c := by
    dsimp [c]
    apply Real.sqrt_pos.2
    nlinarith
  have hB0_le : B t0 ≤ c ^ 2 / 2 := by
    rw [hc_sq]
    nlinarith
  have hhalf_square : ∀ T, t0 ≤ T → ∀ u ∈ Set.Icc t0 T,
      (1 / 2 : ℝ) * ‖q u‖ ^ 2 ≤ (1 / 2 : ℝ) * c ^ 2 +
        ∫ s in t0..u, m s * ‖q s‖ := by
    intro T hT u hu
    have hu0 : t0 ≤ u := hu.1
    have hupos : 0 < u := lt_of_lt_of_le x.t0_pos hu0
    have hfirst : 0 ≤ u ^ (2 * p) * (Phi (x.x u) - phiMin) :=
      mul_nonneg (Real.rpow_nonneg hupos.le _) (hgap_nonneg u hu0)
    have hthird : 0 ≤
        (2 * p * (alpha - 4 * p + 1) * u ^ (2 * (p - 1)) / 2) *
          ‖x.x u - z‖ ^ 2 := by
      have hcoef : 0 ≤ 2 * p * (alpha - 4 * p + 1) * u ^ (2 * (p - 1)) / 2 := by
        positivity
      exact mul_nonneg hcoef (sq_nonneg _)
    have hhalf_le : (1 / 2 : ℝ) * ‖q u‖ ^ 2 ≤ B u := by
      dsimp [B]
      linarith
    linarith [henergy_le_normwork u hu0]
  have h_q_local : ∀ T, t0 ≤ T → ∀ u ∈ Set.Icc t0 T,
      ‖q u‖ ≤ c + ∫ s in t0..u, m s := by
    intro T hT u hu
    have h := square_root_gronwall t0 T c m (fun s => ‖q s‖) hc (hm_local T hT)
      (by intro s hs; exact hm_nonneg s hs.1) (hqnorm_cont T hT)
      (hhalf_square T hT) u hu
    simpa [abs_of_nonneg (norm_nonneg _)] using h
  let M : ℝ := |∫ s in Set.Ici t0, m s| + 1
  have hMpos : 0 < M := by
    dsimp [M]
    linarith [abs_nonneg (∫ s in Set.Ici t0, m s)]
  have h_int_m : ∀ t, t0 ≤ t → ∫ s in t0..t, m s ≤ M := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    have hmono : (∫ s in Set.Ioc t0 t, m s) ≤ ∫ s in Set.Ici t0, m s := by
      apply MeasureTheory.setIntegral_mono_set hg
      · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ici] with s hs
        exact hm_nonneg s hs
      · exact Filter.Eventually.of_forall fun s hs => le_of_lt hs.1
    calc
      ∫ s in Set.Ioc t0 t, m s ≤ ∫ s in Set.Ici t0, m s := hmono
      _ ≤ |∫ s in Set.Ici t0, m s| := le_abs_self _
      _ ≤ M := by dsimp [M]; linarith
  let Q : ℝ := c + M
  have hQ : ∀ t, t0 ≤ t → ‖q t‖ ≤ Q := by
    intro t ht
    have hlocal := h_q_local t ht t ⟨ht, le_rfl⟩
    dsimp [Q]
    linarith [h_int_m t ht]
  have hQnonneg : 0 ≤ Q := by
    dsimp [Q]
    linarith [hc.le, hMpos.le]
  let D : ℝ := B t0 + Q * M + 1
  have hDpos : 0 < D := by
    dsimp [D]
    have hQM : 0 ≤ Q * M := mul_nonneg hQnonneg hMpos.le
    linarith
  have hweighted : ∀ t, t0 ≤ t →
      t ^ (2 * p) * (Phi (x.x t) - phiMin) ≤ D := by
    intro t ht
    have hmq : IntervalIntegrable (fun s => m s * ‖q s‖)
        MeasureTheory.volume t0 t := by
      have hm_int : IntervalIntegrable m MeasureTheory.volume t0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (hm_local t ht)
      have hq_u : ContinuousOn (fun s => ‖q s‖) (Set.uIcc t0 t) := by
        simpa [Set.uIcc_of_le ht] using hqnorm_cont t ht
      exact hm_int.mul_continuousOn hq_u
    have hmQ : IntervalIntegrable (fun s => m s * Q) MeasureTheory.volume t0 t := by
      have hm_int : IntervalIntegrable m MeasureTheory.volume t0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (hm_local t ht)
      simpa [mul_comm] using hm_int.const_mul Q
    have hwork : (∫ s in t0..t, m s * ‖q s‖) ≤ Q * ∫ s in t0..t, m s := by
      have hmono : (∫ s in t0..t, m s * ‖q s‖) ≤ ∫ s in t0..t, m s * Q := by
        apply intervalIntegral.integral_mono_on ht hmq hmQ
        intro s hs
        exact mul_le_mul_of_nonneg_left (hQ s hs.1)
          (hm_nonneg s hs.1)
      calc
        ∫ s in t0..t, m s * ‖q s‖ ≤ ∫ s in t0..t, m s * Q := hmono
        _ = Q * ∫ s in t0..t, m s := by
          rw [show (fun s => m s * Q) = fun s => Q * m s by funext s; ring,
            ← intervalIntegral.integral_const_mul]
    have hB : B t ≤ B t0 + Q * M := by
      calc
        B t ≤ B t0 + ∫ s in t0..t, m s * ‖q s‖ := henergy_le_normwork t ht
        _ ≤ B t0 + Q * ∫ s in t0..t, m s := by linarith
        _ ≤ B t0 + Q * M := by
          linarith [mul_le_mul_of_nonneg_left (h_int_m t ht) hQnonneg]
    have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
    have hsecond : 0 ≤ (1 / 2 : ℝ) * ‖q t‖ ^ 2 := by positivity
    have hthird : 0 ≤
        (2 * p * (alpha - 4 * p + 1) * t ^ (2 * (p - 1)) / 2) *
          ‖x.x t - z‖ ^ 2 := by
      have hcoef : 0 ≤ 2 * p * (alpha - 4 * p + 1) * t ^ (2 * (p - 1)) / 2 := by
        positivity
      exact mul_nonneg hcoef (sq_nonneg _)
    have hgap_le : t ^ (2 * p) * (Phi (x.x t) - phiMin) ≤ B t := by
      dsimp [B]
      linarith
    dsimp [D]
    linarith
  refine ⟨hgap_nonneg, ht_nonneg, ⟨D, max t0 1, hDpos, by positivity, le_max_left _ _, ?_⟩⟩
  intro t ht
  have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_max_right _ _) ht)
  have hw := hweighted t ht0
  have hmul := mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg htpos.le (-(2 * p)))
  have hcancel : t ^ (-(2 * p)) * (t ^ (2 * p) * (Phi (x.x t) - phiMin)) =
      Phi (x.x t) - phiMin := by
    rw [← mul_assoc, ← Real.rpow_add htpos]
    norm_num
  have hinv : t ^ (-(2 * p)) = (t⁻¹) ^ (2 * p) := by
    rw [Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le]
  calc
    Phi (x.x t) - phiMin = t ^ (-(2 * p)) *
        (t ^ (2 * p) * (Phi (x.x t) - phiMin)) := hcancel.symm
    _ ≤ t ^ (-(2 * p)) * D := hmul
    _ = D * (t⁻¹) ^ (2 * p) := by rw [hinv]; ring
