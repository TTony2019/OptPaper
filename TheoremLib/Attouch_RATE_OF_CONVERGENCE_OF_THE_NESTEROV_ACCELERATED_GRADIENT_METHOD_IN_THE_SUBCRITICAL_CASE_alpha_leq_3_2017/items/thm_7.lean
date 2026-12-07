import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_thm_4
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3

private theorem tendsto_of_sq_bigO_rpow {H : Type*} [NormedAddCommGroup H]
    {u : ℝ → H} {z : H} {r t0 : ℝ} (hr : 0 < r)
    (h : IsBigOAtTop (fun t => ‖u t - z‖ ^ 2) (fun t => t⁻¹ ^ r) (t0 := t0)) :
    Filter.Tendsto u Filter.atTop (nhds z) := by
  rcases h with ⟨hnonneg, _, C, T, hC, hT, _, hbound⟩
  have hpow : Filter.Tendsto (fun t : ℝ => t⁻¹ ^ r) Filter.atTop (nhds 0) := by
    refine (tendsto_rpow_neg_atTop hr).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.inv_rpow ht, ← Real.rpow_neg ht]
  have hupper : Filter.Tendsto (fun t : ℝ => C * (t⁻¹ ^ r)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hpow
  have hsq : Filter.Tendsto (fun t => ‖u t - z‖ ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
      exact hnonneg t ht
    · filter_upwards [Filter.eventually_ge_atTop T] with t ht
      exact hbound t ht
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  have hev : ∀ᶠ t : ℝ in Filter.atTop, ‖u t - z‖ ^ 2 < eps ^ 2 :=
    hsq.eventually (eventually_lt_nhds (sq_pos_of_pos heps))
  rcases Filter.eventually_atTop.1 hev with ⟨N, hN⟩
  refine ⟨N, fun t ht => ?_⟩
  rw [dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt heps)).mp (hN t ht)

/-- A strong minimum transfers any nonnegative value-gap rate to the
    corresponding squared-distance rate. -/
theorem strong_minimum_sq_distance_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (xStar : H) (mu phiMin t0 : ℝ)
    {x : ℝ → H} {g : ℝ → ℝ}
    (hstrong : HasStrongMinimum H Phi xStar mu) (hmu : 0 < mu) (hphiMin : Phi xStar = phiMin)
    (hvalue : IsBigOAtTop (fun t => Phi (x t) - phiMin) g (t0 := t0)) :
    IsBigOAtTop (fun t => ‖x t - xStar‖ ^ 2) g (t0 := t0) := by
  rcases hvalue with ⟨_, hgnonneg, C, T, hC, hT, ht0T, hgap_bound⟩
  refine ⟨(fun _ _ => sq_nonneg _), hgnonneg, 2 * C / mu, T, by positivity, hT, ht0T, ?_⟩
  intro t ht
  have hcomp := hstrong (x t)
  rw [hphiMin] at hcomp
  have hbound := hgap_bound t ht
  have hscaled : (mu / 2) * ‖x t - xStar‖ ^ 2 ≤ C * g t := by
    linarith
  calc
    ‖x t - xStar‖ ^ 2 = (2 / mu) * ((mu / 2) * ‖x t - xStar‖ ^ 2) := by
      field_simp [ne_of_gt hmu]
    _ ≤ (2 / mu) * (C * g t) :=
      mul_le_mul_of_nonneg_left hscaled (by positivity)
    _ = (2 * C / mu) * g t := by ring

private theorem subcritical_convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    {y z : H} (hgrad : HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y) :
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
      simpa using hgrad
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, f] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

private noncomputable def strongMinimumEnergy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Phi : H → ℝ) (phiMin : ℝ) (x velocity : ℝ → H)
    (z : H) (lam xi : ℝ → ℝ) (p s : ℝ) : ℝ :=
  s ^ (2 * p) * (Phi (x s) - phiMin) +
    (1 / 2 : ℝ) * ‖lam s • (x s - z) + s ^ p • velocity s‖ ^ 2 +
    (xi s / 2) * ‖x s - z‖ ^ 2

set_option maxHeartbeats 800000 in
private theorem subcritical_lyapunov_derivative
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 p : ℝ) (z : H)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0) :
    ∀ t, t0 ≤ t →
      let lam : ℝ → ℝ := fun s => 2 * p * s ^ (p - 1)
      let xi : ℝ → ℝ := fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))
      let E : ℝ → ℝ := fun s => strongMinimumEnergy Phi phiMin x.x x.velocity z lam xi p s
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
    simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_eq_toDualMap_apply, InnerProductSpace.toDualMap_apply_apply] using
      ((hasGradientAt_iff_hasFDerivAt.mp (x.gradPhi_isGradient t ht)).comp_hasDerivWithinAt t (x.velocity_is_deriv t ht)).sub_const phiMin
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
  have hpow2 : t ^ (2 * (p - 1)) = t ^ (2 * p - 2) := by congr 1 <;> ring
  have hpow2' : t ^ (2 * (p - 1) - 1) = t ^ (2 * p - 3) := by congr 1 <;> ring
  have hderiv : HasDerivWithinAt
      (fun s => strongMinimumEnergy Phi phiMin x.x x.velocity z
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
    simpa [hpow2, hpow2'] using hcore'.symm
  simpa using hderiv

set_option maxHeartbeats 800000 in
/-- The Lyapunov energy controls the value gap and the weighted velocity-displacement sum. -/
private theorem subcritical_value_and_speed_rates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H) (xStar : H)
    (mu phiMin alpha t0 : ℝ) (hconvex : ConvexOn ℝ Set.univ Phi)
    (hstrong : HasStrongMinimum H Phi xStar mu) (hmu : 0 < mu) (hphiMin : Phi xStar = phiMin)
    (x : ClassicalAVDSolution H Phi gradPhi alpha t0) (ha : 0 < alpha) (ha3 : alpha ≤ 3) :
    IsBigOAtTop (fun t => Phi (x.x t) - phiMin) (fun t => t⁻¹ ^ (2 * alpha / 3)) (t0 := t0) ∧
      IsBigOAtTop (fun t => ‖x.velocity t‖) (fun t => t⁻¹ ^ (alpha / 3)) (t0 := t0) := by
  let p : ℝ := alpha / 3
  let lam : ℝ → ℝ := fun s => 2 * p * s ^ (p - 1)
  let xi : ℝ → ℝ := fun s => 2 * p * (alpha - 4 * p + 1) * s ^ (2 * (p - 1))
  let E : ℝ → ℝ := fun s => strongMinimumEnergy Phi phiMin x.x x.velocity xStar lam xi p s
  let D : ℝ → ℝ := fun s =>
    2 * p * s ^ (2 * p - 1) *
        ((Phi (x.x s) - phiMin) - inner ℝ (gradPhi (x.x s)) (x.x s - xStar)) -
      s ^ p * ((alpha - p) * s ^ (p - 1) - lam s) * ‖x.velocity s‖ ^ 2 -
        2 * p * (1 - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3) *
          ‖x.x s - xStar‖ ^ 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have hα3p_eq : alpha = 3 * p := by dsimp [p]; ring
  have hα4p : 4 * p - 1 ≤ alpha := by dsimp [p]; nlinarith
  have hmin : ∀ y : H, phiMin ≤ Phi y := by
    intro y
    have hy := hstrong y
    rw [hphiMin] at hy
    nlinarith [sq_nonneg ‖y - xStar‖]
  have hsupport : ∀ s : ℝ, t0 ≤ s → (Phi (x.x s) - phiMin) -
      inner ℝ (gradPhi (x.x s)) (x.x s - xStar) ≤ 0 := by
    intro s hs
    have hg : HasFDerivAt Phi (innerSL ℝ (gradPhi (x.x s))) (x.x s) :=
      x.gradPhi_isGradient s hs
    have h := subcritical_convex_gap_le_inner_gradient Phi gradPhi hconvex (z := xStar) hg
    rw [hphiMin] at h
    linarith
  have hEderiv : ∀ s, t0 ≤ s → HasDerivWithinAt E (D s) (Set.Ici t0) s := by
    intro s hs
    simpa [E, D, lam, xi] using
      subcritical_lyapunov_derivative Phi gradPhi phiMin alpha t0 p xStar x s hs
  have hDnonpos : ∀ s, t0 ≤ s → D s ≤ 0 := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le x.t0_pos hs
    have hfirst : 2 * p * s ^ (2 * p - 1) *
        ((Phi (x.x s) - phiMin) - inner ℝ (gradPhi (x.x s)) (x.x s - xStar)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (hsupport s hs)
    have hbracket : (alpha - p) * s ^ (p - 1) - lam s = 0 := by
      dsimp [lam]
      rw [show (alpha - p) * s ^ (p - 1) - 2 * p * s ^ (p - 1) =
        (alpha - 3 * p) * s ^ (p - 1) by ring, hα3p_eq]
      ring
    have hthird : -2 * p * (1 - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3) *
        ‖x.x s - xStar‖ ^ 2 ≤ 0 := by
      have : 0 ≤ alpha - 2 * p + 1 := by linarith [hα3p_eq, hp0]
      have : 0 ≤ 1 - p := by linarith [hp1]
      have hnonneg : 0 ≤ 2 * p * (1 - p) * (alpha - 2 * p + 1) * s ^ (2 * p - 3) *
          ‖x.x s - xStar‖ ^ 2 := by positivity
      linarith
    dsimp [D]
    rw [hbracket]
    linarith
  have hanti : AntitoneOn E (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · exact fun s hs => (hEderiv s hs).continuousWithinAt
    · intro s hs
      exact (hEderiv s (interior_subset hs)).differentiableWithinAt.mono interior_subset
    · intro s hs
      rw [((hEderiv s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
      exact hDnonpos s (interior_subset hs)
  have hxi_nonneg : ∀ s, t0 ≤ s → 0 ≤ xi s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le x.t0_pos hs
    dsimp [xi]
    have : 0 ≤ alpha - 4 * p + 1 := by linarith [hα4p]
    positivity
  have hgap_nonneg : ∀ s, t0 ≤ s → 0 ≤ Phi (x.x s) - phiMin :=
    fun s _ => sub_nonneg.mpr (hmin (x.x s))
  have hQsq : ∀ s, t0 ≤ s →
      (1 / 2 : ℝ) * ‖lam s • (x.x s - xStar) + s ^ p • x.velocity s‖ ^ 2 ≤ E t0 := by
    intro s hs
    have hextra : 0 ≤ s ^ (2 * p) * (Phi (x.x s) - phiMin) +
        (xi s / 2) * ‖x.x s - xStar‖ ^ 2 := by
      exact add_nonneg
        (mul_nonneg (Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le x.t0_pos hs)) _) (hgap_nonneg s hs))
        (mul_nonneg (div_nonneg (hxi_nonneg s hs) (by norm_num)) (sq_nonneg _))
    have hEs : E s ≤ E t0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
    dsimp only [E, strongMinimumEnergy] at hEs ⊢
    linarith
  have hvalue : IsBigOAtTop (fun t => Phi (x.x t) - phiMin)
      (fun t => t⁻¹ ^ (2 * alpha / 3)) (t0 := t0) := by
    refine ⟨hgap_nonneg, fun s hs => Real.rpow_nonneg (inv_nonneg.mpr (x.t0_pos.le.trans hs)) _,
      max 1 (E t0), t0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), x.t0_pos, le_rfl, ?_⟩
    intro s hs
    have hs0 : 0 < s := x.t0_pos.trans_le hs
    have hpow : 0 < s ^ (2 * p) := Real.rpow_pos_of_pos hs0 _
    have hEs : E s ≤ max 1 (E t0) :=
      (hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs).trans (le_max_right _ _)
    have hweighted : s ^ (2 * p) * (Phi (x.x s) - phiMin) ≤ E s := by
      unfold E strongMinimumEnergy
      have hlast : 0 ≤ xi s / 2 * ‖x.x s - xStar‖ ^ 2 :=
        mul_nonneg (by linarith [hxi_nonneg s hs]) (sq_nonneg _)
      linarith [sq_nonneg ‖lam s • (x.x s - xStar) + s ^ p • x.velocity s‖]
    have hexp : 2 * alpha / 3 = 2 * p := by dsimp [p]; ring
    change Phi (x.x s) - phiMin ≤ max 1 (E t0) * s⁻¹ ^ (2 * alpha / 3)
    rw [hexp, Real.inv_rpow hs0.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ hpow).mpr
    simpa only [mul_comm (Phi (x.x s) - phiMin)] using hweighted.trans hEs
  refine ⟨hvalue, ?_⟩
  have hdist := strong_minimum_sq_distance_rate Phi xStar mu phiMin t0 hstrong hmu hphiMin hvalue
  rcases hdist with ⟨_, _, C, T, hC, hT, _, hdist_bound⟩
  let Q : ℝ → H := fun s => lam s • (x.x s - xStar) + s ^ p • x.velocity s
  let B : ℝ := Real.sqrt (2 * E t0)
  have hE0 : 0 ≤ E t0 := by
    have h := hQsq t0 (le_refl t0)
    nlinarith [sq_nonneg ‖lam t0 • (x.x t0 - xStar) + t0 ^ p • x.velocity t0‖]
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = 2 * E t0 := by
    dsimp [B]
    exact Real.sq_sqrt (by linarith)
  have hQbound : ∀ s, t0 ≤ s → ‖Q s‖ ≤ B := by
    intro s hs
    have h := hQsq s hs
    have hsq : ‖Q s‖ ^ 2 ≤ B ^ 2 := by
      dsimp [Q]
      nlinarith [hBsq]
    exact (sq_le_sq₀ (norm_nonneg _) hB0).mp hsq
  let R : ℝ := max T (max t0 1)
  have hRpos : 0 < R := lt_of_lt_of_le x.t0_pos (le_max_of_le_right (le_max_left _ _))
  have hR_T : T ≤ R := le_max_left _ _
  have hR_t0 : t0 ≤ R := le_max_of_le_right (le_max_left _ _)
  have hR_one : (1 : ℝ) ≤ R := le_max_of_le_right (le_max_right _ _)
  have hp : 0 < p := by dsimp [p]; linarith
  have hdist_norm : ∀ s, R ≤ s → ‖x.x s - xStar‖ ≤ Real.sqrt C * (s⁻¹ ^ p) := by
    intro s hs
    have hsT : T ≤ s := le_trans hR_T hs
    have hs1 : 1 ≤ s := le_trans hR_one hs
    have hbase : 0 ≤ s⁻¹ := inv_nonneg.mpr (le_trans (by norm_num) hs1)
    have hpow : 0 ≤ s⁻¹ ^ p := Real.rpow_nonneg hbase p
    have hsq := hdist_bound s hsT
    have hpow_sq : (s⁻¹ ^ p) ^ 2 = s⁻¹ ^ (2 * p) := by
      rw [pow_two, ← Real.rpow_add (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hs1))]
      congr 1
      ring
    have hexp : 2 * alpha / 3 = 2 * p := by dsimp [p]; ring
    have hrhs : (Real.sqrt C * (s⁻¹ ^ p)) ^ 2 = C * (s⁻¹ ^ (2 * p)) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hC), hpow_sq]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hpow)).mp
    rw [hrhs, ← hexp]
    exact hsq
  have hvelocity_identity : ∀ s, R ≤ s →
      x.velocity s = (s⁻¹ ^ p) • Q s - (2 * p * s⁻¹) • (x.x s - xStar) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le x.t0_pos (le_trans hR_t0 hs)
    have hinv : s⁻¹ ^ p * s ^ p = 1 := by
      rw [Real.inv_rpow hs0.le]
      exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hs0 p))
    have hlam : s⁻¹ ^ p * (2 * p * s ^ (p - 1)) = 2 * p * s⁻¹ := by
      have hpow : s ^ p = s ^ (p - 1) * s := by
        calc
          s ^ p = s ^ ((p - 1) + 1) := by congr 1 <;> ring
          _ = s ^ (p - 1) * s ^ 1 := Real.rpow_add hs0 _ _
          _ = s ^ (p - 1) * s := by rw [Real.rpow_one]
      rw [Real.inv_rpow hs0.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hs0 p), hs0.ne']
      rw [hpow]
    dsimp [Q, lam]
    rw [smul_add, smul_smul, smul_smul]
    rw [hinv, hlam]
    module
  refine ⟨(fun s hs => norm_nonneg _), (fun s hs => ?_),
    B + 2 * p * Real.sqrt C, R, ?_, hRpos, hR_t0, ?_⟩
  · exact Real.rpow_nonneg (inv_nonneg.mpr (le_trans x.t0_pos.le hs)) p
  · have : 0 < 2 * p * Real.sqrt C := by positivity
    linarith
  · intro s hs
    have hs_t0 : t0 ≤ s := le_trans hR_t0 hs
    have hs1 : 1 ≤ s := le_trans hR_one hs
    have hs0 : 0 < s := lt_of_lt_of_le x.t0_pos hs_t0
    have hinv0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
    have hinv1 : s⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hs0]
      exact hs1
    have hpow0 : 0 ≤ s⁻¹ ^ p := Real.rpow_nonneg hinv0 p
    have hcoef0 : 0 ≤ 2 * p * s⁻¹ := by positivity
    change ‖x.velocity s‖ ≤ (B + 2 * p * Real.sqrt C) * (s⁻¹ ^ p)
    rw [hvelocity_identity s hs]
    calc
      ‖(s⁻¹ ^ p) • Q s - (2 * p * s⁻¹) • (x.x s - xStar)‖ ≤
          ‖(s⁻¹ ^ p) • Q s‖ + ‖(2 * p * s⁻¹) • (x.x s - xStar)‖ := norm_sub_le _ _
      _ = (s⁻¹ ^ p) * ‖Q s‖ + (2 * p * s⁻¹) * ‖x.x s - xStar‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hpow0, abs_of_nonneg hcoef0]
      _ ≤ (s⁻¹ ^ p) * B + (2 * p * s⁻¹) * (Real.sqrt C * (s⁻¹ ^ p)) := by
          gcongr
          · exact hQbound s hs_t0
          · exact hdist_norm s hs
      _ ≤ (B + 2 * p * Real.sqrt C) * (s⁻¹ ^ p) := by
          have htail : (2 * p * s⁻¹) * (Real.sqrt C * (s⁻¹ ^ p)) ≤
              (2 * p * Real.sqrt C) * (s⁻¹ ^ p) := by
            calc
              (2 * p * s⁻¹) * (Real.sqrt C * (s⁻¹ ^ p)) =
                  (2 * p * Real.sqrt C) * (s⁻¹ * (s⁻¹ ^ p)) := by ring
              _ ≤ (2 * p * Real.sqrt C) * (1 * (s⁻¹ ^ p)) := by gcongr
              _ = (2 * p * Real.sqrt C) * (s⁻¹ ^ p) := by ring
          linarith

private theorem positive_ray_bigO {a b : ℝ → ℝ} {t0 : ℝ} (ht0 : 0 < t0)
    (ha : ∀ t ∈ Set.Ici t0, 0 ≤ a t) (hb : ∀ t ∈ Set.Ici t0, 0 ≤ b t)
    (h : Asymptotics.IsBigO Filter.atTop a b) : IsBigOAtTop a b (t0 := t0) := by
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hbound.bound
  refine ⟨ha, hb, C, max t0 T, hC, ht0.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  intro t ht
  have ht0' := (le_max_left t0 T).trans ht
  simpa only [Real.norm_of_nonneg (ha t ht0'), Real.norm_of_nonneg (hb t ht0')] using
    hT t ((le_max_right t0 T).trans ht)

/-- Theorem 3.3: strong convergence and rates under a strong minimum. -/
theorem avd_strong_minimum_convergence (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H) (xStar : H) (mu phiMin alpha t0 : ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hstrong : HasStrongMinimum H Phi xStar mu) (hmu : 0 < mu)
    (hphiMin : Phi xStar = phiMin) (x : ClassicalAVDSolution H Phi gradPhi alpha t0) (ha : 0 < alpha) :
    Filter.Tendsto x.x Filter.atTop (nhds xStar) ∧
      IsBigOAtTop (fun t => Phi (x.x t) - phiMin) (fun t => t⁻¹ ^ (2 * alpha / 3)) (t0 := t0) ∧
      IsBigOAtTop (fun t => ‖x.x t - xStar‖ ^ 2) (fun t => t⁻¹ ^ (2 * alpha / 3)) (t0 := t0) ∧
      IsBigOAtTop (fun t => ‖x.velocity t‖) (fun t => t⁻¹ ^ (alpha / 3)) (t0 := t0) ∧
      {z : H | IsMinOn Phi Set.univ z} = {xStar} := by
  have hgrowth (y : H) : phiMin + (mu / 2) * ‖y - xStar‖ ^ 2 ≤ Phi y := by
    simpa only [← hphiMin] using hstrong y
  have hmin (y : H) : phiMin ≤ Phi y :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))).trans (hgrowth y)
  have hunique : {z : H | IsMinOn Phi Set.univ z} = {xStar} := by
    ext z
    change IsMinOn Phi Set.univ z ↔ z ∈ ({xStar} : Set H)
    rw [Set.mem_singleton_iff]
    constructor
    · intro hz
      have hzbound : Phi z ≤ phiMin := hphiMin ▸ hz (Set.mem_univ xStar)
      have hsq : ‖z - xStar‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith [hgrowth z]) (by positivity : 0 < mu / 2)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    · rintro rfl y _
      exact hphiMin.trans_le (hmin y)
  by_cases ha3 : alpha ≤ 3
  · obtain ⟨hvalue, hspeed⟩ :=
      subcritical_value_and_speed_rates Phi gradPhi xStar mu phiMin alpha t0
        hconvex hstrong hmu hphiMin x ha ha3
    have hdist := strong_minimum_sq_distance_rate Phi xStar mu phiMin t0 hstrong hmu hphiMin hvalue
    exact ⟨tendsto_of_sq_bigO_rpow (by positivity) hdist, hvalue, hdist, hspeed, hunique⟩
  · let trajectory : AVD H Phi gradPhi alpha t0 :=
      { x := x.x
        velocity := x.velocity
        acceleration := x.acceleration
        hasVelocity := fun t ht => (x.velocity_is_deriv t ht.1).mono (fun _ hs => hs.1)
        hasAcceleration := fun t ht => (x.acceleration_is_deriv t ht.1).mono (fun _ hs => hs.1)
        gradPhi_isGradient := fun t ht => x.gradPhi_isGradient t ht.1
        equation := fun t ht => x.equation t ht.1 }
    obtain ⟨hvalue, hdist, hspeed, hconv⟩ :=
      supercritical_strong_minimum_rates H Phi gradPhi xStar mu phiMin alpha t0 hconvex hstrong
        hmu hphiMin trajectory x.t0_pos (lt_of_not_ge ha3)
    have hpow (r t : ℝ) (ht : t ∈ Set.Ici t0) : 0 ≤ t⁻¹ ^ r :=
      Real.rpow_nonneg (inv_nonneg.mpr (x.t0_pos.le.trans ht)) _
    exact ⟨hconv,
      positive_ray_bigO x.t0_pos (fun t _ => sub_nonneg.mpr (hmin (x.x t))) (hpow _) hvalue,
      positive_ray_bigO x.t0_pos (fun _ _ => sq_nonneg _) (hpow _) hdist,
      positive_ray_bigO x.t0_pos (fun _ _ => norm_nonneg _) (hpow _) hspeed, hunique⟩
