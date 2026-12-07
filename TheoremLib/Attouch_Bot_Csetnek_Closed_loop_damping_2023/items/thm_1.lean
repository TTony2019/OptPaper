import Mathlib

private theorem directional_gradient_hasFDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (gradf : H → H) (hC1 : ContDiff ℝ 1 f)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (z : H) : HasFDerivAt f (innerSL ℝ (gradf z)) z := by
  have hf : HasFDerivAt f (fderiv ℝ f z) z :=
    (hC1.differentiable one_ne_zero z).hasFDerivAt
  have heq : fderiv ℝ f z = innerSL ℝ (gradf z) := by
    ext q
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • q) q 0 := by
      convert (hasDerivAt_const (x := (0 : ℝ)) z).add
        ((hasDerivAt_id 0).smul_const q) using 1
      all_goals simp
    have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • q) := by simpa using hf
    exact (hf'.comp_hasDerivAt 0 hline).unique (hgradf z q)
  rwa [heq] at hf

private theorem strong_convex_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (f : H → ℝ) (grad : H → H)
    (hconv : ConvexOn ℝ Set.univ (fun y ↦ f y - μ / 2 * ‖y‖ ^ 2))
    (hgrad : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z) (z w : H) :
    f w - f z ≥ inner ℝ (grad z) (w - z) + (μ / 2) * ‖w - z‖ ^ 2 := by
  let L : ℝ → H := AffineMap.lineMap z w
  have hline : ConvexOn ℝ Set.univ (fun r : ℝ => f (L r) - μ / 2 * ‖L r‖ ^ 2) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconv.comp_affineMap (AffineMap.lineMap z w)
  have hL : HasDerivAt L (w - z) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) z).add
      ((hasDerivAt_id 0).smul_const (w - z)) using 1
    · ext r
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hf : HasDerivAt (fun r : ℝ => f (L r)) (inner ℝ (grad z) (w - z)) 0 := by
    have hgz : HasFDerivAt f (innerSL ℝ (grad z)) (L 0) := by
      simpa [L, AffineMap.lineMap_apply_module'] using hgrad z
    simpa [L, AffineMap.lineMap_apply_module', innerSL_apply_apply] using
      hgz.comp_hasDerivAt 0 hL
  have hq : HasDerivAt (fun r : ℝ => μ / 2 * ‖L r‖ ^ 2)
      (μ * inner ℝ z (w - z)) 0 := by
    convert (hL.norm_sq.const_mul (μ / 2 : ℝ)) using 1
    · simp [L, AffineMap.lineMap_apply_module']
      ring
  have hderiv : HasDerivAt (fun r : ℝ => f (L r) - μ / 2 * ‖L r‖ ^ 2)
      (inner ℝ (grad z) (w - z) - μ * inner ℝ z (w - z)) 0 := by
    convert hf.sub hq using 1
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hderiv
  have hslope' : inner ℝ (grad z) (w - z) - μ * inner ℝ z (w - z) ≤
      (f w - μ / 2 * ‖w‖ ^ 2) - (f z - μ / 2 * ‖z‖ ^ 2) := by
    simpa [slope, L, AffineMap.lineMap_apply_module', sub_ne_zero.mpr zero_ne_one,
      div_eq_mul_inv] using hslope
  rw [inner_sub_right, inner_sub_right,
    show inner ℝ z w = inner ℝ w z by exact real_inner_comm _ _,
    real_inner_self_eq_norm_sq] at hslope'
  rw [inner_sub_right, norm_sub_sq_real]
  nlinarith

private theorem exp_decay_of_hasDerivWithinAt (E E' : ℝ → ℝ) (s t0 : ℝ)
    (hE : ∀ u ≥ t0, HasDerivWithinAt E (E' u) (Set.Ici t0) u)
    (hineq : ∀ u ≥ t0, E' u + s * E u ≤ 0) :
    ∀ u ≥ t0, E u ≤ E t0 * Real.exp (-s * (u - t0)) := by
  intro u hu
  let Q : ℝ → ℝ := fun v => Real.exp (s * (v - t0)) * E v
  have hQ : ∀ v ≥ t0, HasDerivWithinAt Q
      (Real.exp (s * (v - t0)) * (E' v + s * E v)) (Set.Ici t0) v := by
    intro v hv
    have hExp := (((hasDerivAt_id v).sub_const t0).const_mul s).exp
    have hd := hExp.hasDerivWithinAt.mul (hE v hv)
    convert hd using 1
    · simp
      ring
  have hanti : AntitoneOn Q (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · intro v hv
      exact (hQ v hv).continuousWithinAt
    · intro v hv
      have hvt : t0 < v := by simpa only [interior_Ici, Set.mem_Ioi] using hv
      exact ((hQ v hvt.le).hasDerivAt (Ici_mem_nhds hvt)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hvt : t0 < v := by simpa only [interior_Ici, Set.mem_Ioi] using hv
      rw [((hQ v hvt.le).hasDerivAt (Ici_mem_nhds hvt)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hineq v hvt.le)
  have hQle : Q u ≤ Q t0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp [Q] at hQle
  have hpos : 0 < Real.exp (-s * (u - t0)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hQle hpos.le
  have hinv : Real.exp (-s * (u - t0)) * Real.exp (s * (u - t0)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hmain : E u ≤ Real.exp (-s * (u - t0)) * E t0 := by
    calc
      E u = (Real.exp (-s * (u - t0)) * Real.exp (s * (u - t0))) * E u := by rw [hinv]; ring
      _ = Real.exp (-s * (u - t0)) * (Real.exp (s * (u - t0)) * E u) := by ring
      _ ≤ Real.exp (-s * (u - t0)) * E t0 := hmul
  simpa [mul_comm] using hmain

/-- Exponential objective decay for critically damped strongly convex gradient dynamics. -/
theorem critically_damped_strongly_convex_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (μ : ℝ) (x0 x1 xstar : H)
    (_hmin : ∀ y, f xstar ≤ f y) (hμ : 0 < μ) (hC1 : ContDiff ℝ 1 f)
    (hstrong : ConvexOn ℝ Set.univ (fun y ↦ f y - μ / 2 * ‖y‖ ^ 2))
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hODE : ∀ t ≥ 0, a t + (2 * Real.sqrt μ) • v t + gradf (x t) = 0)
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
      HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (hinit : x 0 = x0 ∧ v 0 = x1) :
    ∀ t, 0 ≤ t → f (x t) - f xstar ≤
      (f x0 - f xstar + μ * ‖x0 - xstar‖ ^ 2 + ‖x1‖ ^ 2) * Real.exp (-Real.sqrt μ * t) := by
  let s : ℝ := Real.sqrt μ
  have hs : 0 < s := by simpa [s] using Real.sqrt_pos.2 hμ
  have hs_sq : s ^ 2 = μ := by simpa [s] using Real.sq_sqrt hμ.le
  have hgrad : ∀ z : H, HasFDerivAt f (innerSL ℝ (gradf z)) z :=
    fun z => directional_gradient_hasFDerivAt f gradf hC1 hgradf z
  let E : ℝ → ℝ := fun u => f (x u) - f xstar +
    (1 / 2 : ℝ) * ‖v u + s • (x u - xstar)‖ ^ 2
  have hsupport : ∀ u, f (x u) - f xstar ≤
      inner ℝ (gradf (x u)) (x u - xstar) - (μ / 2) * ‖x u - xstar‖ ^ 2 := by
    intro u
    have h := strong_convex_support μ f gradf hstrong hgrad (x u) xstar
    rw [show xstar - x u = -(x u - xstar) by module, inner_neg_right] at h
    simp only [norm_neg] at h
    nlinarith
  let E' : ℝ → ℝ := fun u => inner ℝ (gradf (x u)) (v u) +
    inner ℝ (v u + s • (x u - xstar)) (a u + s • v u)
  have hEderiv : ∀ u ≥ 0, HasDerivWithinAt E (E' u) (Set.Ici 0) u := by
    intro u hu
    have hf := (hgrad (x u)).comp_hasDerivWithinAt u (hderiv u hu).1
    have hfx : HasDerivWithinAt (fun q => f (x q)) (inner ℝ (gradf (x u)) (v u))
        (Set.Ici 0) u := by
      simpa [innerSL_apply_apply] using hf
    have hv : HasDerivWithinAt (fun q => v q + s • (x q - xstar)) (a u + s • v u)
        (Set.Ici 0) u :=
      (hderiv u hu).2.add (((hderiv u hu).1.sub_const xstar).const_smul s)
    convert hfx.sub_const (f xstar) |>.add (hv.norm_sq.const_mul (1 / 2 : ℝ)) using 1
    simp [E']
  have hEdiss : ∀ u ≥ 0, E' u + s * E u ≤ 0 := by
    intro u hu
    have hacc : a u + s • v u = -s • v u - gradf (x u) := by
      dsimp [s]
      rw [show a u = (a u + (2 * Real.sqrt μ) • v u + gradf (x u)) -
        ((2 * Real.sqrt μ) • v u + gradf (x u)) by abel, hODE u hu]
      module
    dsimp [E']
    rw [hacc]
    have hh := hsupport u
    rw [← hs_sq, inner_sub_right] at hh
    have hvnonneg : 0 ≤ ‖v u‖ ^ 2 := sq_nonneg _
    have hnorm : ‖v u + s • (x u - xstar)‖ ^ 2 =
        ‖v u‖ ^ 2 + 2 * s * inner ℝ (v u) (x u - xstar) +
          s ^ 2 * ‖x u - xstar‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul]
      simp [Real.norm_eq_abs, abs_of_pos hs, real_inner_smul_right]
      ring
    dsimp [E]
    rw [hnorm]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]
    have hgv : inner ℝ (gradf (x u)) (v u) = inner ℝ (v u) (gradf (x u)) := real_inner_comm _ _
    have hxv : inner ℝ (x u) (v u) = inner ℝ (v u) (x u) := real_inner_comm _ _
    have hxg : inner ℝ (x u) (gradf (x u)) = inner ℝ (gradf (x u)) (x u) := real_inner_comm _ _
    have hsv : inner ℝ xstar (v u) = inner ℝ (v u) xstar := real_inner_comm _ _
    have hsg : inner ℝ xstar (gradf (x u)) = inner ℝ (gradf (x u)) xstar := real_inner_comm _ _
    nlinarith
  have hdecay := exp_decay_of_hasDerivWithinAt E E' s 0 hEderiv hEdiss
  intro t ht
  have hEbound : E t ≤ E 0 * Real.exp (-s * t) := by simpa using hdecay t ht
  have hinitbound : E 0 ≤ f x0 - f xstar + μ * ‖x0 - xstar‖ ^ 2 + ‖x1‖ ^ 2 := by
    have hnorm : ‖s • (x 0 - xstar)‖ ^ 2 = μ * ‖x0 - xstar‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, hs_sq, hinit.1]
    have hsq : ‖v 0 + s • (x 0 - xstar)‖ ^ 2 ≤ (‖v 0‖ + ‖s • (x 0 - xstar)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        (norm_add_le (v 0) (s • (x 0 - xstar)))
    have hab : 2 * ‖v 0‖ * ‖s • (x 0 - xstar)‖ ≤ ‖v 0‖ ^ 2 + ‖s • (x 0 - xstar)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v 0‖ - ‖s • (x 0 - xstar)‖)]
    rw [hinit.1] at hnorm hsq hab
    rw [hinit.2] at hsq hab
    dsimp [E]
    rw [hinit.1, hinit.2]
    nlinarith [hnorm]
  have hkin : f (x t) - f xstar ≤ E t := by
    dsimp [E]
    nlinarith [sq_nonneg ‖v t + s • (x t - xstar)‖]
  calc
    f (x t) - f xstar ≤ E t := hkin
    _ ≤ E 0 * Real.exp (-s * t) := hEbound
    _ ≤ (f x0 - f xstar + μ * ‖x0 - xstar‖ ^ 2 + ‖x1‖ ^ 2) * Real.exp (-s * t) :=
      mul_le_mul_of_nonneg_right hinitbound (Real.exp_pos _).le
    _ = _ := by simp [s]
