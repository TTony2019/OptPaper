import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_8
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_3

open Filter

/- The supporting-hyperplane estimate is local because the analogous helpers
   in the preceding rate theorems are private. -/
private theorem avd4_convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (gradPhi : H → H)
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

private theorem avd4_energy_antitone_of_deriv_nonpos {E : ℝ → ℝ} {t0 : ℝ}
    (hcont : ContinuousOn E (Set.Ici t0))
    (hderiv : ∀ t, t0 < t → HasDerivAt E (deriv E t) t)
    (hderiv_nonpos : ∀ t, t0 < t → deriv E t ≤ 0) :
    ∀ ⦃s t⦄, t0 ≤ s → s ≤ t → E t ≤ E s := by
  have hanti : AntitoneOn E (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0) hcont
    · intro u hu
      rw [interior_Ici] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact hderiv_nonpos u hu
  intro s t hs hst
  exact hanti hs (le_trans hs hst) hst

/-- Derivative of the scaled mechanical energy used in the two decay parts. -/
private theorem avd4_gamma_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 p : ℝ)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (W : ℝ → ℝ)
    (hW : ∀ t, t0 < t → HasDerivAt W (-(alpha / t) * ‖x.velocity t‖ ^ 2) t)
    (hWdef : ∀ t, W t = Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2)
    (t : ℝ) (ht : t0 < t) :
    HasDerivAt (fun s => s ^ (2 * p) * W s)
      ((p - alpha) * t ^ (2 * p - 1) * ‖x.velocity t‖ ^ 2 +
        2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin)) t := by
  have htpos : 0 < t := lt_trans x.t0_pos ht
  have hpwr : HasDerivAt (fun s : ℝ => s ^ (2 * p))
      (2 * p * t ^ (2 * p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
  have hprod := hpwr.mul (hW t ht)
  rw [hWdef t] at hprod
  convert hprod using 1
  have hpow : t ^ (p * 2) = t ^ (p * 2 - 1) * t := by
    calc
      t ^ (p * 2) = t ^ ((p * 2 - 1) + 1) := by congr 1 <;> ring
      _ = t ^ (p * 2 - 1) * t ^ 1 := Real.rpow_add htpos _ _
      _ = t ^ (p * 2 - 1) * t := by rw [Real.rpow_one]
  field_simp [ne_of_gt htpos]
  rw [hpow]
  ring

/-- The `p = 1` Lyapunov energy from the bounded-orbit part of Theorem 2.4. -/
private theorem avd4_special_energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (z : H)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (t : ℝ) (ht : t0 < t) :
    HasDerivAt
      (fun s => s ^ 2 * (Phi (x.x s) - phiMin) +
        (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x s - z) + s • x.velocity s‖ ^ 2 +
        (alpha - 3) * ‖x.x s - z‖ ^ 2)
      (2 * t * ((Phi (x.x t) - phiMin) -
          inner ℝ (gradPhi (x.x t)) (x.x t - z)) +
        (3 - alpha) * t * ‖x.velocity t‖ ^ 2) t := by
  have htpos : 0 < t := lt_trans x.t0_pos ht
  have hu : HasDerivAt (fun s => x.x s - z) (x.velocity t) t :=
    ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).sub_const z
  have hgap : HasDerivAt (fun s => Phi (x.x s) - phiMin)
      (inner ℝ (gradPhi (x.x t)) (x.velocity t)) t := by
    simpa only [innerSL_apply_apply] using
      ((hgrad (x.x t)).comp_hasDerivAt t ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))).sub_const phiMin
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert hasDerivAt_pow 2 t using 1 <;> ring
  have hq : HasDerivAt
      (fun s => (2 : ℝ) • (x.x s - z) + s • x.velocity s)
      ((3 : ℝ) • x.velocity t + t • x.acceleration t) t := by
    convert (hu.const_smul (2 : ℝ)).add ((hasDerivAt_id t).smul
      ((x.acceleration_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))) using 1
    · simp [id]
      module
  have hacc : t • x.acceleration t = -alpha • x.velocity t - t • gradPhi (x.x t) := by
    have hacc0 : x.acceleration t = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by
      have heq := x.equation t ht.le
      calc
        x.acceleration t = -((alpha / t) • x.velocity t + gradPhi (x.x t)) :=
          eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using heq)
        _ = -(alpha / t) • x.velocity t - gradPhi (x.x t) := by module
    have htne : t ≠ 0 := ne_of_gt htpos
    rw [hacc0]
    rw [smul_sub, smul_smul]
    have hscalar : t * -(alpha / t) = -alpha := by field_simp [htne]
    rw [hscalar]
  have hq' : (3 : ℝ) • x.velocity t + t • x.acceleration t =
      (3 - alpha) • x.velocity t - t • gradPhi (x.x t) := by
    rw [hacc]
    module
  have hA := hsq.mul hgap
  have hB := (hq.norm_sq.const_mul (1 / 2 : ℝ))
  have hC := hu.norm_sq.const_mul (alpha - 3)
  rw [hq'] at hB
  convert hA.add hB |>.add hC using 1
  have hpow : t ^ 2 = t * t := by ring
  rw [hpow]
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
    inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
  rw [real_inner_comm (x.velocity t) (gradPhi (x.x t))]
  rw [← inner_sub_right]
  rw [real_inner_comm (x.x t - z) (gradPhi (x.x t))]
  ring

private theorem avd4_special_energy_antitone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (z : H)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hmin : ∀ y, phiMin ≤ Phi y) (hzmin : Phi z = phiMin)
    (ha : 3 ≤ alpha) :
    ∀ ⦃s t⦄, t0 ≤ s → s ≤ t →
      t ^ 2 * (Phi (x.x t) - phiMin) +
          (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x t - z) + t • x.velocity t‖ ^ 2 +
          (alpha - 3) * ‖x.x t - z‖ ^ 2 ≤
        s ^ 2 * (Phi (x.x s) - phiMin) +
          (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x s - z) + s • x.velocity s‖ ^ 2 +
          (alpha - 3) * ‖x.x s - z‖ ^ 2 := by
  let E : ℝ → ℝ := fun r =>
    r ^ 2 * (Phi (x.x r) - phiMin) +
      (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x r - z) + r • x.velocity r‖ ^ 2 +
      (alpha - 3) * ‖x.x r - z‖ ^ 2
  have hcont : ContinuousOn E (Set.Ici t0) := by
    have hx : ContinuousOn x.x (Set.Ici t0) :=
      x.twice_continuously_differentiable.continuousOn
    have hv : ContinuousOn x.velocity (Set.Ici t0) := by
      intro r hr
      exact (x.acceleration_is_deriv r hr).continuousWithinAt
    have hPhi : Continuous Phi := continuous_iff_continuousAt.mpr fun y =>
      (hgrad y).differentiableAt.continuousAt
    have hgap : ContinuousOn (fun r => Phi (x.x r) - phiMin) (Set.Ici t0) :=
      (hPhi.continuousOn.comp hx (fun _ _ => Set.mem_univ _)).sub continuousOn_const
    have hq : ContinuousOn (fun r : ℝ => r ^ 2) (Set.Ici t0) :=
      continuousOn_id.pow 2
    have hu : ContinuousOn (fun r => x.x r - z) (Set.Ici t0) := hx.sub continuousOn_const
    dsimp [E]
    exact ((hq.mul hgap).add
      (continuousOn_const.mul (((hu.const_smul (2 : ℝ)).add
        ((continuousOn_id.smul hv))).norm.pow 2))).add
      (continuousOn_const.mul (hu.norm.pow 2))
  have hderiv : ∀ r, t0 < r → HasDerivAt E (deriv E r) r := by
    intro r hr
    have hd := avd4_special_energy_hasDerivAt Phi gradPhi phiMin alpha t0 z x hgrad r hr
    dsimp [E]
    rw [hd.deriv]
    exact hd
  have hnonpos : ∀ r, t0 < r → deriv E r ≤ 0 := by
    intro r hr
    have hr0 : 0 ≤ r := (lt_trans x.t0_pos hr).le
    have hsupport := avd4_convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad
      (y := x.x r) (z := z)
    have hgap : Phi (x.x r) - phiMin ≤ inner ℝ (gradPhi (x.x r)) (x.x r - z) := by
      simpa [hzmin] using hsupport
    have hfirst : 2 * r * (Phi (x.x r) - phiMin -
        inner ℝ (gradPhi (x.x r)) (x.x r - z)) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) hr0) (sub_nonpos.mpr hgap)
    have hsecond : (3 - alpha) * r * ‖x.velocity r‖ ^ 2 ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr0) (sq_nonneg _)
    have hd := avd4_special_energy_hasDerivAt Phi gradPhi phiMin alpha t0 z x hgrad r hr
    change deriv (fun s =>
      s ^ 2 * (Phi (x.x s) - phiMin) +
        (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x s - z) + s • x.velocity s‖ ^ 2 +
        (alpha - 3) * ‖x.x s - z‖ ^ 2) r ≤ 0
    rw [hd.deriv]
    linarith
  intro s t hs hst
  exact avd4_energy_antitone_of_deriv_nonpos hcont hderiv hnonpos hs hst

/-- The special energy controls both the orbit and the velocity when
    `alpha ≥ 3`.  This is the bounded-orbit part of Theorem 2.4. -/
private theorem avd4_orbit_and_speed_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (z : H)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hmin : ∀ y, phiMin ≤ Phi y) (hzmin : Phi z = phiMin)
    (ha : 3 ≤ alpha) :
    Bornology.IsBounded (x.x '' Set.Ici t0) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t, t0 ≤ t → ‖x.velocity t‖ ≤ K * t⁻¹ := by
  let u : ℝ → H := fun t => x.x t - z
  let h : ℝ → ℝ := fun t => ‖u t‖ ^ 2
  let E : ℝ → ℝ := fun t =>
    t ^ 2 * (Phi (x.x t) - phiMin) +
      (1 / 2 : ℝ) * ‖(2 : ℝ) • u t + t • x.velocity t‖ ^ 2 +
      (alpha - 3) * h t
  let C : ℝ := E t0
  have hC : 0 ≤ C := by
    dsimp [C, E, h, u]
    apply add_nonneg
    · apply add_nonneg
      · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hmin _))
      · positivity
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  have hE : ∀ t, t0 ≤ t → E t ≤ C := by
    intro t ht
    dsimp [E, C, h, u]
    exact avd4_special_energy_antitone Phi gradPhi phiMin alpha t0 z x
      hconvex hgrad hmin hzmin ha le_rfl ht
  have hquad : ∀ t, t0 ≤ t →
      2 * h t + 2 * t * inner ℝ (u t) (x.velocity t) ≤ C := by
    intro t ht
    have hsquare : (1 / 2 : ℝ) * ‖(2 : ℝ) • u t + t • x.velocity t‖ ^ 2 ≤ C := by
      have hgap : 0 ≤ Phi (x.x t) - phiMin := sub_nonneg.mpr (hmin _)
      have hrest : 0 ≤ t ^ 2 * (Phi (x.x t) - phiMin) +
          (alpha - 3) * h t := by
        exact add_nonneg (mul_nonneg (sq_nonneg _) hgap)
          (mul_nonneg (by linarith) (sq_nonneg _))
      have := hE t ht
      dsimp [E] at this
      linarith
    have hexpand : ‖(2 : ℝ) • u t + t • x.velocity t‖ ^ 2 =
        4 * h t + 4 * t * inner ℝ (u t) (x.velocity t) +
          t ^ 2 * ‖x.velocity t‖ ^ 2 := by
      dsimp [h]
      rw [norm_add_sq_real]
      simp only [norm_smul, Real.norm_ofNat, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
      rw [Real.norm_eq_abs]
      simp only [mul_pow, sq_abs]
      rw [real_inner_comm (x.velocity t) (u t)]
      ring
    have hlast : 0 ≤ t ^ 2 * ‖x.velocity t‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [hexpand] at hsquare
    nlinarith
  let R : ℝ → ℝ := fun t => t * h t
  have hRderiv : ∀ t, t0 < t →
      HasDerivAt R (h t + 2 * t * inner ℝ (u t) (x.velocity t)) t := by
    intro t ht
    have hu : HasDerivAt u (x.velocity t) t := by
      dsimp [u]
      exact ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).sub_const z
    have hh : HasDerivAt h (2 * inner ℝ (u t) (x.velocity t)) t := by
      dsimp [h]
      convert hu.norm_sq using 1 <;> ring
    dsimp [R]
    convert (hasDerivAt_id t).mul hh using 1 <;> simp [id] <;> ring
  let Q : ℝ → ℝ := fun t => R t - C * t
  have hQcont : ContinuousOn Q (Set.Ici t0) := by
    have hx : ContinuousOn x.x (Set.Ici t0) :=
      x.twice_continuously_differentiable.continuousOn
    have hu : ContinuousOn u (Set.Ici t0) := by
      dsimp [u]
      exact hx.sub continuousOn_const
    have hh : ContinuousOn h (Set.Ici t0) := by
      dsimp [h]
      exact hu.norm.pow 2
    dsimp [Q, R]
    exact (continuousOn_id.mul hh).sub (continuousOn_const.mul continuousOn_id)
  have hQderiv : ∀ t, t0 < t → HasDerivAt Q (deriv Q t) t := by
    intro t ht
    have hd := hRderiv t ht
    have hq := hd.sub ((hasDerivAt_id t).const_mul C)
    have hdq : deriv Q t = h t + 2 * t * inner ℝ (u t) (x.velocity t) - C := by
      simpa [Q, id] using hq.deriv
    simpa [hdq, Q, id] using hq
  have hQnonpos : ∀ t, t0 < t → deriv Q t ≤ 0 := by
    intro t ht
    have hd := hRderiv t ht
    have hq := hd.sub ((hasDerivAt_id t).const_mul C)
    have hdq : deriv Q t = h t + 2 * t * inner ℝ (u t) (x.velocity t) - C := by
      simpa [Q, id] using hq.deriv
    rw [hdq]
    have hh : 0 ≤ h t := sq_nonneg _
    linarith [hquad t ht.le]
  have hQanti : ∀ ⦃s t⦄, t0 ≤ s → s ≤ t → Q t ≤ Q s :=
    avd4_energy_antitone_of_deriv_nonpos hQcont hQderiv hQnonpos
  have hhbound : ∀ t, t0 ≤ t → h t ≤ h t0 + C := by
    intro t ht
    have hq := hQanti le_rfl ht
    have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
    have ht0pos : 0 < t0 := x.t0_pos
    have h0 : 0 ≤ h t0 := sq_nonneg _
    dsimp [Q, R] at hq
    nlinarith
  let B2 : ℝ := h t0 + C
  have hB2 : 0 ≤ B2 := add_nonneg (sq_nonneg _) hC
  have hubound : ∀ t, t0 ≤ t → ‖u t‖ ≤ Real.sqrt B2 := by
    intro t ht
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hB2]
    simpa [B2, h] using hhbound t ht
  have horbit : Bornology.IsBounded (x.x '' Set.Ici t0) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt B2 + ‖z‖, ?_⟩
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    have hu := hubound t ht
    calc
      ‖x.x t‖ = ‖u t + z‖ := by dsimp [u]; congr 1; abel
      _ ≤ ‖u t‖ + ‖z‖ := norm_add_le _ _
      _ ≤ Real.sqrt B2 + ‖z‖ := by linarith
  let K : ℝ := Real.sqrt (2 * C) + 2 * Real.sqrt B2
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  refine ⟨horbit, K, hK, ?_⟩
  intro t ht
  have hsquare : (1 / 2 : ℝ) * ‖(2 : ℝ) • u t + t • x.velocity t‖ ^ 2 ≤ C := by
    have hgap : 0 ≤ Phi (x.x t) - phiMin := sub_nonneg.mpr (hmin _)
    have hrest : 0 ≤ t ^ 2 * (Phi (x.x t) - phiMin) + (alpha - 3) * h t :=
      add_nonneg (mul_nonneg (sq_nonneg _) hgap) (mul_nonneg (by linarith) (sq_nonneg _))
    have := hE t ht
    dsimp [E] at this
    linarith
  have hsqbound : ‖(2 : ℝ) • u t + t • x.velocity t‖ ≤ Real.sqrt (2 * C) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * C)]
    nlinarith
  have htu : t * ‖x.velocity t‖ ≤ K := by
    have hu := hubound t ht
    calc
      t * ‖x.velocity t‖ = ‖t • x.velocity t‖ := by
        rw [norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le x.t0_pos ht).le]
      _ = ‖((2 : ℝ) • u t + t • x.velocity t) - (2 : ℝ) • u t‖ := by congr 1; module
      _ ≤ ‖(2 : ℝ) • u t + t • x.velocity t‖ + ‖(2 : ℝ) • u t‖ := norm_sub_le _ _
      _ = ‖(2 : ℝ) • u t + t • x.velocity t‖ + 2 * ‖u t‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ Real.sqrt (2 * C) + 2 * Real.sqrt B2 := by gcongr
      _ = K := rfl
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  calc
    ‖x.velocity t‖ ≤ K / t := by
      apply (le_div_iff₀ htpos).mpr
      simpa [mul_comm] using htu
    _ = K * t⁻¹ := by rw [div_eq_mul_inv]

/-- Nonnegativity of the scaled mechanical energy on the positive solution
    ray.  This is the lower-bound input for the Gamma convergence argument. -/
private theorem avd4_scaled_mechanical_energy_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 p : ℝ)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (hgap : ∀ t, 0 ≤ Phi (x.x t) - phiMin) (t : ℝ) (ht : t0 ≤ t) :
    0 ≤ t ^ (2 * p) *
      (Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2) := by
  have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
  have hW : 0 ≤ Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2 := by
    exact add_nonneg (hgap t) (mul_nonneg (by norm_num) (sq_nonneg _))
  exact mul_nonneg (Real.rpow_nonneg htpos.le _) hW

/-- A nonnegative differentiable function with integrable derivative and
    integrable `G / t` must vanish at infinity. -/
private theorem avd4_gamma_limit_zero_of_deriv_integrable
    {G D : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hnonneg : ∀ t, a ≤ t → 0 ≤ G t)
    (hderiv : ∀ t, a < t → HasDerivAt G (D t) t)
    (hD : MeasureTheory.IntegrableOn D (Set.Ici a))
    (hquot : MeasureTheory.IntegrableOn (fun t => G t / t) (Set.Ici a)) :
    Filter.Tendsto G Filter.atTop (nhds 0) := by
  let L := Filter.limUnder Filter.atTop G
  have hlim : Filter.Tendsto G Filter.atTop (nhds L) :=
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      hderiv
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hD)
  have hLnonneg : 0 ≤ L := by
    apply ge_of_tendsto hlim
    filter_upwards [Filter.eventually_ge_atTop a] with t ht
    exact hnonneg t ht
  have hLzero : L = 0 := by
    by_contra hL
    have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hL)
    have htail : ∀ᶠ t in Filter.atTop, L / 2 < G t :=
      (tendsto_order.1 hlim).1 (L / 2) (by linarith)
    rcases Filter.eventually_atTop.mp htail with ⟨T, hT⟩
    have haT : a ≤ max a T := le_max_left _ _
    have htail' : ∀ t, max a T ≤ t → L / 2 < G t := by
      intro t ht
      exact hT t (le_trans (le_max_right _ _) ht)
    have hquotTail := hquot.mono_set (Set.Ici_subset_Ici.mpr haT)
    have hinv : MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ici (max a T)) := by
      apply MeasureTheory.Integrable.mono' (hquotTail.const_mul (2 / L))
        measurable_inv.aestronglyMeasurable
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      have htpos : 0 < t := lt_of_lt_of_le ha (le_trans haT ht)
      have hGt : L / 2 < G t := htail' t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
      field_simp [ne_of_gt htpos]
      nlinarith
    exact not_integrableOn_Ici_inv hinv
  simpa [L, hLzero] using hlim

/-- Theorem 2.4: pointwise speed estimates. -/
theorem avd_pointwise_speed_estimates (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ) (S : Set H) (z : H)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hS : ∀ y, y ∈ S ↔ Phi y = phiMin)
    (hSnonempty : S.Nonempty)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y, phiMin ≤ Phi y)
    (hz : z ∈ S) (x : ClassicalAVDSolution H Phi gradPhi alpha t0) :
    (alpha ≥ 3 → Bornology.IsBounded (x.x '' Set.Ici t0) ∧
      IsBigOAtTop (fun t => ‖x.velocity t‖) (fun t => t⁻¹) (t0 := t0)) ∧
    (alpha > 3 → IsLittleOAtTop (fun t => ‖x.velocity t‖) (fun t => t⁻¹) (t0 := t0)) ∧
    (1 ≤ alpha → alpha ≤ 3 → ∀ p, p < (alpha - 1) / 2 →
      IsBigOAtTop (fun t => ‖x.velocity t‖) (fun t => (t⁻¹) ^ p) (t0 := t0)) := by
  have hzmin : Phi z = phiMin := (hS z).mp hz
  have hgap : ∀ t, 0 ≤ Phi (x.x t) - phiMin := by
    intro t
    exact sub_nonneg.mpr (hmin (x.x t))
  have hsupport : ∀ t, Phi (x.x t) - phiMin ≤
      inner ℝ (gradPhi (x.x t)) (x.x t - z) := by
    intro t
    simpa [hzmin] using
      (avd4_convex_gap_le_inner_gradient Phi gradPhi hconvex hgrad
        (y := x.x t) (z := z))
  let W : ℝ → ℝ := fun t => Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2
  have hWderiv : ∀ t, t0 < t → HasDerivAt W (-(alpha / t) * ‖x.velocity t‖ ^ 2) t := by
    intro t ht
    have hphi : HasDerivAt (fun s => Phi (x.x s) - phiMin)
        (inner ℝ (gradPhi (x.x t)) (x.velocity t)) t := by
      simpa only [innerSL_apply_apply] using
        ((hgrad (x.x t)).comp_hasDerivAt t ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))).sub_const phiMin
    have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖x.velocity s‖ ^ 2)
        (inner ℝ (x.velocity t) (x.acceleration t)) t := by
      convert ((x.acceleration_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).norm_sq.const_mul (1 / 2 : ℝ) using 1 <;> ring
    have heq := congrArg (fun w => inner ℝ (x.velocity t) w) (x.equation t ht.le)
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at heq
    dsimp [W]
    convert hphi.add hkin using 1
    rw [real_inner_comm (gradPhi (x.x t)) (x.velocity t),
      real_inner_self_eq_norm_sq] at heq
    nlinarith [heq]
  have hGammaDeriv : ∀ p t, t0 < t →
      HasDerivAt (fun s => s ^ (2 * p) * W s)
        ((p - alpha) * t ^ (2 * p - 1) * ‖x.velocity t‖ ^ 2 +
          2 * p * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin)) t := by
    intro p t ht
    exact avd4_gamma_hasDerivAt Phi gradPhi phiMin alpha t0 p x W hWderiv
      (by intro s; rfl) t ht
  have hSpecialAnti : ∀ ⦃s t⦄, 3 ≤ alpha → t0 ≤ s → s ≤ t →
      t ^ 2 * (Phi (x.x t) - phiMin) +
          (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x t - z) + t • x.velocity t‖ ^ 2 +
          (alpha - 3) * ‖x.x t - z‖ ^ 2 ≤
        s ^ 2 * (Phi (x.x s) - phiMin) +
          (1 / 2 : ℝ) * ‖(2 : ℝ) • (x.x s - z) + s • x.velocity s‖ ^ 2 +
          (alpha - 3) * ‖x.x s - z‖ ^ 2 := by
    intro s t ha hs hst
    exact avd4_special_energy_antitone Phi gradPhi phiMin alpha t0 z x
      hconvex hgrad hmin hzmin ha hs hst
  have hfirst : alpha ≥ 3 → Bornology.IsBounded (x.x '' Set.Ici t0) ∧
      IsBigOAtTop (fun t => ‖x.velocity t‖) (fun t => t⁻¹) (t0 := t0) := by
    intro ha
    rcases avd4_orbit_and_speed_bound Phi gradPhi phiMin alpha t0 z x
      hconvex hgrad hmin hzmin ha with ⟨hbounded, K, hK, hKbound⟩
    refine ⟨hbounded, ?_⟩
    unfold IsBigOAtTop
    refine ⟨?_, ?_, K + 1, t0, by linarith, x.t0_pos, le_rfl, ?_⟩
    · intro t ht
      exact norm_nonneg _
    · intro t ht
      exact inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le x.t0_pos ht))
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le x.t0_pos (le_trans le_rfl ht)
      have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr htpos.le
      have hbound := hKbound t ht
      nlinarith
  -- The remaining argument is the differentiated Lyapunov calculation of
  -- Theorem 2.4.  The first conjunction is now supplied by `hfirst`; the
  -- remaining Gamma-limit assembly uses `hGammaDeriv` and the integrability
  -- helpers above on the solution ray.
  refine ⟨hfirst, ?_, ?_⟩
  · intro ha
    let Gamma : ℝ → ℝ := fun t => t ^ (2 : ℝ) * W t
    let D : ℝ → ℝ := fun t =>
      (1 - alpha) * t * ‖x.velocity t‖ ^ 2 +
        2 * t * (Phi (x.x t) - phiMin)
    have hvelInt : MeasureTheory.IntegrableOn (fun t => t * ‖x.velocity t‖ ^ 2)
        (Set.Ici t0) :=
      (avd_speed_integrable H Phi gradPhi phiMin alpha t0 S z hconvex hS hz hmin
        hgrad hgrad_cont x).1 ha
    have hgapInt : MeasureTheory.IntegrableOn
        (fun t => t * (Phi (x.x t) - phiMin)) (Set.Ici t0) := by
      exact (avd_objective_gap_integrable_regimes H Phi gradPhi phiMin alpha t0 S z
        hconvex hS (by linarith) hgrad hgrad_cont hmin hz x).1 ha
    have hDInt : MeasureTheory.IntegrableOn D (Set.Ici t0) := by
      simpa [D, mul_assoc] using
        (hvelInt.const_mul (1 - alpha)).add (hgapInt.const_mul 2)
    have hGammaDeriv1 : ∀ t, t0 < t → HasDerivAt Gamma (D t) t := by
      intro t ht
      convert hGammaDeriv 1 t ht using 1 <;> norm_num [Gamma, D, Real.rpow_one]
    have hGammaNonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t := by
      intro t ht
      simpa [Gamma, W] using
        avd4_scaled_mechanical_energy_nonneg Phi gradPhi phiMin alpha t0 1 x hgap t ht
    have hGammaQuotInt : MeasureTheory.IntegrableOn (fun t => Gamma t / t)
        (Set.Ici t0) := by
      have hsum := hgapInt.add (hvelInt.const_mul (1 / 2 : ℝ))
      refine hsum.congr_fun ?_ measurableSet_Ici
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
      dsimp [Gamma, W]
      rw [Real.rpow_two]
      field_simp [ne_of_gt htpos]
    have hGammaZero : Filter.Tendsto Gamma Filter.atTop (nhds 0) :=
      avd4_gamma_limit_zero_of_deriv_integrable x.t0_pos hGammaNonneg hGammaDeriv1
        hDInt hGammaQuotInt
    unfold IsLittleOAtTop
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      exact norm_nonneg _
    · intro t ht
      exact inv_nonneg.mpr (x.t0_pos.le.trans ht)
    · have hsandwich : ∀ t, t0 ≤ t →
          0 ≤ (1 / 2 : ℝ) * (t * ‖x.velocity t‖) ^ 2 ∧
            (1 / 2 : ℝ) * (t * ‖x.velocity t‖) ^ 2 ≤ Gamma t := by
        intro t ht
        have hg : 0 ≤ Phi (x.x t) - phiMin := hgap t
        have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
        constructor
        · exact mul_nonneg (by norm_num) (sq_nonneg _)
        · dsimp [Gamma, W]
          rw [Real.rpow_two]
          have hsq : (t * ‖x.velocity t‖) ^ 2 = t ^ 2 * ‖x.velocity t‖ ^ 2 := by ring
          rw [hsq]
          calc
            (1 / 2 : ℝ) * (t ^ 2 * ‖x.velocity t‖ ^ 2) =
                t ^ 2 * ((1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2) := by ring
            _ ≤ t ^ 2 * (Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg) ht2
      let A : ℝ → ℝ := fun t => if t0 ≤ t then
        (1 / 2 : ℝ) * (t * ‖x.velocity t‖) ^ 2 else 0
      let B : ℝ → ℝ := fun t => if t0 ≤ t then Gamma t else 0
      have hBzero : Filter.Tendsto B Filter.atTop (nhds 0) := by
        apply hGammaZero.congr'
        filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        simp [B, ht]
      have hAzero : Filter.Tendsto A Filter.atTop (nhds 0) := by
        exact squeeze_zero (f := A) (g := B) (fun t => by
          by_cases ht : t0 ≤ t
          · simp [A, ht, sq_nonneg]
          · simp [A, ht]) (fun t => by
          by_cases ht : t0 ≤ t
          · simpa [A, B, ht] using (hsandwich t ht).2
          · simp [A, B, ht]) hBzero
      have hsqZero : Filter.Tendsto (fun t => (1 / 2 : ℝ) *
          (t * ‖x.velocity t‖) ^ 2) Filter.atTop (nhds 0) := by
        apply hAzero.congr'
        filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        simp [A, ht]
      have hsqZero' : Filter.Tendsto (fun t => (t * ‖x.velocity t‖) ^ 2)
          Filter.atTop (nhds 0) := by
        convert hsqZero.const_mul 2 using 1 <;> ext t <;> ring
      have habsZero : Filter.Tendsto (fun t => |t * ‖x.velocity t‖|)
          Filter.atTop (nhds 0) := by
        simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqZero'.sqrt
      have hprodZero : Filter.Tendsto (fun t => t * ‖x.velocity t‖)
          Filter.atTop (nhds 0) := by
        apply habsZero.congr'
        filter_upwards [Filter.eventually_gt_atTop 0] with t ht
        rw [abs_of_nonneg (mul_nonneg ht.le (norm_nonneg _))]
      apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
      · apply hprodZero.congr'
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        simp [div_eq_mul_inv, mul_comm]
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        exact fun he => False.elim ((inv_ne_zero ht.ne') he)
  · intro ha1 ha3 p hpTarget
    rcases lt_or_eq_of_le ha1 with ha1' | rfl
    · have hp1 : p ≤ 1 := by linarith
      have hpA3 : p < alpha / 3 := by nlinarith [hpTarget]
      have hq : 2 * p - 1 < alpha - 2 := by linarith
      let Gamma : ℝ → ℝ := fun t => t ^ (2 * p) * W t
      let D : ℝ → ℝ := fun t =>
        (p - alpha) * t ^ (2 * p - 1) * ‖x.velocity t‖ ^ 2 +
          (2 * p) * t ^ (2 * p - 1) * (Phi (x.x t) - phiMin)
      have hgapInt : MeasureTheory.IntegrableOn
          (fun t => t ^ (2 * p - 1) * (Phi (x.x t) - phiMin)) (Set.Ici t0) :=
        (avd_objective_gap_integrable H Phi gradPhi phiMin alpha t0 p S z
          hconvex hS hSnonempty (by linarith) hgrad hgrad_cont hmin hz x hp1 hpA3).1
      have hvelInt : MeasureTheory.IntegrableOn
          (fun t => t ^ (2 * p - 1) * ‖x.velocity t‖ ^ 2) (Set.Ici t0) :=
        (avd_speed_integrable H Phi gradPhi phiMin alpha t0 S z hconvex hS hz hmin
          hgrad hgrad_cont x).2 (by linarith) ha3 (2 * p - 1) hq
      have hDInt : MeasureTheory.IntegrableOn D (Set.Ici t0) := by
        simpa [D, mul_assoc] using
          (hvelInt.const_mul (p - alpha)).add (hgapInt.const_mul (2 * p))
      have hGammaDerivP : ∀ t, t0 < t → HasDerivAt Gamma (D t) t := by
        intro t ht
        simpa [Gamma, D, mul_assoc] using hGammaDeriv p t ht
      have hGammaNonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t := by
        intro t ht
        simpa [Gamma, W] using
          avd4_scaled_mechanical_energy_nonneg Phi gradPhi phiMin alpha t0 p x hgap t ht
      have hGammaQuotInt : MeasureTheory.IntegrableOn (fun t => Gamma t / t)
          (Set.Ici t0) := by
        have hsum := hgapInt.add (hvelInt.const_mul (1 / 2 : ℝ))
        apply hsum.congr_fun
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
        have hpow : t ^ (2 * p) = t ^ (2 * p - 1) * t := by
          rw [show 2 * p = (2 * p - 1) + 1 by ring, Real.rpow_add htpos]
          simp
        dsimp [Gamma, W]
        rw [hpow]
        field_simp [ne_of_gt htpos]
        exact measurableSet_Ici
      have hGammaZero : Filter.Tendsto Gamma Filter.atTop (nhds 0) :=
        avd4_gamma_limit_zero_of_deriv_integrable x.t0_pos hGammaNonneg hGammaDerivP
          hDInt hGammaQuotInt
      have hsmall : ∀ᶠ t in Filter.atTop, Gamma t < 1 / 2 :=
        (tendsto_order.1 hGammaZero).2 _ (by norm_num)
      have htail : ∀ᶠ t in Filter.atTop, Gamma t < 1 / 2 ∧ t0 ≤ t := by
        filter_upwards [hsmall, Filter.eventually_ge_atTop t0] with t hs ht
        exact ⟨hs, ht⟩
      rcases Filter.eventually_atTop.mp htail with ⟨T, hT⟩
      unfold IsBigOAtTop
      refine ⟨?_, ?_, 1, T, by norm_num, ?_, (hT T le_rfl).2, ?_⟩
      · intro t ht
        exact norm_nonneg _
      · intro t ht
        exact Real.rpow_nonneg (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le x.t0_pos ht))) _
      · exact lt_of_lt_of_le x.t0_pos (hT T le_rfl).2
      · intro t htT
        have hsmall := (hT t htT).1
        have ht := (hT t htT).2
        have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
        have hsandwich : (1 / 2 : ℝ) * (t ^ p * ‖x.velocity t‖) ^ 2 ≤ Gamma t := by
          have hg : 0 ≤ Phi (x.x t) - phiMin := hgap t
          have hpow : (t ^ p * ‖x.velocity t‖) ^ 2 =
              t ^ (2 * p) * ‖x.velocity t‖ ^ 2 := by
            rw [mul_pow, ← Real.rpow_mul_natCast htpos.le p 2]
            ring_nf
          dsimp [Gamma, W]
          rw [hpow]
          calc
            (1 / 2 : ℝ) * (t ^ (2 * p) * ‖x.velocity t‖ ^ 2) =
                t ^ (2 * p) * ((1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2) := by ring
            _ ≤ t ^ (2 * p) *
                (Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hg)
                (Real.rpow_nonneg htpos.le _)
        have hprod : t ^ p * ‖x.velocity t‖ ≤ 1 := by
          have hnonneg : 0 ≤ t ^ p * ‖x.velocity t‖ :=
            mul_nonneg (Real.rpow_nonneg htpos.le _) (norm_nonneg _)
          nlinarith [sq_nonneg (t ^ p * ‖x.velocity t‖)]
        have hinv : t ^ p * t ^ (-p) = 1 := by
          rw [← Real.rpow_add htpos p (-p)]
          norm_num
        have hmul := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg htpos.le (-p))
        have hbase : (t⁻¹) ^ p = t ^ (-p) := by
          symm
          exact Real.rpow_neg_eq_inv_rpow t p
        change ‖x.velocity t‖ ≤ 1 * (t⁻¹) ^ p
        rw [hbase]
        calc
          ‖x.velocity t‖ = 1 * ‖x.velocity t‖ := by ring
          _ = (t ^ p * t ^ (-p)) * ‖x.velocity t‖ := by rw [hinv]
          _ = (t ^ p * ‖x.velocity t‖) * t ^ (-p) := by ring
          _ ≤ 1 * t ^ (-p) := hmul
    · have hpneg : p < 0 := by simpa using hpTarget
      have hxcont : ContinuousOn x.x (Set.Ici t0) :=
        x.twice_continuously_differentiable.continuousOn
      have hvcont : ContinuousOn x.velocity (Set.Ici t0) := by
        intro t ht
        exact (x.acceleration_is_deriv t ht).continuousWithinAt
      have hPhi : Continuous Phi := continuous_iff_continuousAt.mpr fun y =>
        (hgrad y).differentiableAt.continuousAt
      have hWcont : ContinuousOn W (Set.Ici t0) := by
        dsimp [W]
        exact ((hPhi.continuousOn.comp hxcont (fun _ _ => Set.mem_univ _)).sub
          continuousOn_const).add (continuousOn_const.mul (hvcont.norm.pow 2))
      have hWexact : ∀ t, t0 < t → HasDerivAt W (deriv W t) t := by
        intro t ht
        have hd := hWderiv t ht
        rw [hd.deriv]
        exact hd
      have hWnonpos : ∀ t, t0 < t → deriv W t ≤ 0 := by
        intro t ht
        have htpos : 0 < t := lt_trans x.t0_pos ht
        have hd := hWderiv t ht
        rw [hd.deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (show 0 ≤ (1 : ℝ) / t by positivity)) (sq_nonneg _)
      have hWanti : ∀ ⦃s t⦄, t0 ≤ s → s ≤ t → W t ≤ W s :=
        avd4_energy_antitone_of_deriv_nonpos hWcont hWexact hWnonpos
      let M : ℝ := Real.sqrt (2 * W t0)
      have hW0 : 0 ≤ W t0 := by
        dsimp [W]
        exact add_nonneg (hgap t0) (mul_nonneg (by norm_num) (sq_nonneg _))
      have hMnonneg : 0 ≤ M := Real.sqrt_nonneg _
      have hvelbound : ∀ t, t0 ≤ t → ‖x.velocity t‖ ≤ M := by
        intro t ht
        apply (sq_le_sq₀ (norm_nonneg _) hMnonneg).mp
        rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * W t0)]
        have hkin : (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2 ≤ W t := by
          dsimp [W]
          exact le_add_of_nonneg_left (hgap t)
        have hmono := hWanti le_rfl ht
        nlinarith
      let C : ℝ := (M + 1) / (t0 ^ (-p))
      have ht0pow : 0 < t0 ^ (-p) := Real.rpow_pos_of_pos x.t0_pos _
      have hCpos : 0 < C := by
        dsimp [C]
        positivity
      unfold IsBigOAtTop
      refine ⟨?_, ?_, C, t0, hCpos, x.t0_pos, le_rfl, ?_⟩
      · intro t ht
        exact norm_nonneg _
      · intro t ht
        exact Real.rpow_nonneg (inv_nonneg.mpr (le_of_lt (lt_of_lt_of_le x.t0_pos ht))) _
      · intro t ht
        have htpos : 0 < t := lt_of_lt_of_le x.t0_pos ht
        have hpow : t0 ^ (-p) ≤ t ^ (-p) :=
          Real.rpow_le_rpow x.t0_pos.le ht (by linarith)
        have hbase : (t⁻¹) ^ p = t ^ (-p) := by
          symm
          exact Real.rpow_neg_eq_inv_rpow t p
        have hmul : M + 1 ≤ C * t ^ (-p) := by
          dsimp [C]
          have hratio : (M + 1) / (t0 ^ (-p)) * t0 ^ (-p) = M + 1 := by
            field_simp [ne_of_gt ht0pow]
          calc
            M + 1 = C * t0 ^ (-p) := by simpa [C] using hratio.symm
            _ ≤ C * t ^ (-p) := mul_le_mul_of_nonneg_left hpow hCpos.le
        change ‖x.velocity t‖ ≤ C * (t⁻¹) ^ p
        rw [hbase]
        nlinarith [hvelbound t ht]
