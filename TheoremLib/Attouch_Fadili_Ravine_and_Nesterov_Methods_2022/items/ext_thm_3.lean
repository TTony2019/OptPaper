import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_2

private theorem strong_convex_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (f : H → ℝ) (grad : H → H) (hstrong : IsStronglyConvex μ f)
    (hgrad : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z) (z w : H) :
    f w - f z ≥ inner ℝ (grad z) (w - z) +
      (μ / 2) * ‖w - z‖ ^ 2 := by
  rcases hstrong with ⟨_, hconv⟩
  let L : ℝ → H := AffineMap.lineMap z w
  have hline : ConvexOn ℝ Set.univ
      (fun r : ℝ => f (L r) - μ / 2 * ‖L r‖ ^ 2) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconv.comp_affineMap (AffineMap.lineMap z w)
  have hL : HasDerivAt L (w - z) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) z).add
      ((hasDerivAt_id 0).smul_const (w - z)) using 1
    · ext r
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hf : HasDerivAt (fun r : ℝ => f (L r))
      (inner ℝ (grad z) (w - z)) 0 := by
    have hgz : HasFDerivAt f (innerSL ℝ (grad z)) (L 0) := by
      simpa [L, AffineMap.lineMap_apply_module'] using hgrad z
    have := hgz.comp_hasDerivAt 0 hL
    simpa [L, AffineMap.lineMap_apply_module', innerSL_apply_apply] using this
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
  rw [inner_sub_right] at hslope'
  rw [inner_sub_right] at hslope'
  rw [show inner ℝ z w = inner ℝ w z by exact real_inner_comm _ _] at hslope'
  rw [real_inner_self_eq_norm_sq] at hslope'
  rw [norm_sub_sq_real]
  rw [inner_sub_right]
  nlinarith

private theorem exp_decay_of_hasDerivAt (E E' : ℝ → ℝ) (s t0 : ℝ) (_hs : 0 ≤ s)
    (hE : ∀ u ≥ t0, HasDerivAt E (E' u) u)
    (hineq : ∀ u ≥ t0, E' u + s * E u ≤ 0) :
    ∀ u ≥ t0, E u ≤ E t0 * Real.exp (-s * (u - t0)) := by
  intro u hu
  let Q : ℝ → ℝ := fun v => Real.exp (s * (v - t0)) * E v
  have hQ : ∀ v ≥ t0, HasDerivAt Q
      (Real.exp (s * (v - t0)) * (E' v + s * E v)) v := by
    intro v hv
    have hd := (((hasDerivAt_id v).sub_const t0).const_mul s).exp.mul (hE v hv)
    convert hd using 1
    · simp
      ring
  have hanti : AntitoneOn Q (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · intro v hv
      exact (hQ v hv).continuousAt.continuousWithinAt
    · intro v hv
      exact (hQ v (interior_subset hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [(hQ v (interior_subset hv)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hineq v (interior_subset hv))
  have hQle : Q u ≤ Q t0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  have hQ0 : Q t0 = E t0 := by simp [Q]
  rw [hQ0] at hQle
  have hpos : 0 < Real.exp (-s * (u - t0)) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left hQle hpos.le
  have hinv : Real.exp (-s * (u - t0)) * Real.exp (s * (u - t0)) = 1 := by
    rw [← Real.exp_add]
    ring
    exact Real.exp_zero
  dsimp [Q] at this
  have hmain : E u ≤ Real.exp (-s * (u - t0)) * E t0 := by
    calc
      E u = (Real.exp (-s * (u - t0)) * Real.exp (s * (u - t0))) * E u := by
        rw [hinv]
        ring
      _ = Real.exp (-s * (u - t0)) *
          (Real.exp (s * (u - t0)) * E u) := by ring
      _ ≤ Real.exp (-s * (u - t0)) * E t0 := this
  simpa [mul_comm] using hmain

/-- The cited exponential decay estimate for the critically damped heavy-ball flow. -/
theorem critically_damped_hbf_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ t0 : ℝ) (f : H → ℝ) (grad : H → H)
    (x vel acc : ℝ → H) (xStar : H)
    (hμ : IsStronglyConvex μ f) (hμpos : 0 < μ) (_ht0 : 0 ≤ t0)
    (_hf : ContDiff ℝ 1 f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hx : ∀ t ≥ t0, HasDerivAt x (vel t) t) (hvel : ∀ t ≥ t0, HasDerivAt vel (acc t) t)
    (_hmin : IsMinOn f Set.univ xStar)
    (htrajectory : ∀ t ≥ t0, acc t + (2 * Real.sqrt μ) • vel t + grad (x t) = 0) :
    ∀ t ≥ t0, f (x t) - f xStar ≤
      (f (x t0) - f xStar + μ * ‖x t0 - xStar‖ ^ 2 + ‖vel t0‖ ^ 2) *
        Real.exp (-Real.sqrt μ * (t - t0)) := by
  let s : ℝ := Real.sqrt μ
  have hs : 0 < s := by simpa [s] using Real.sqrt_pos.2 hμpos
  have hs_sq : s ^ 2 = μ := by
    simpa [s] using Real.sq_sqrt (le_of_lt hμpos)
  let E : ℝ → ℝ := fun u => f (x u) - f xStar +
    (1 / 2 : ℝ) * ‖vel u + s • (x u - xStar)‖ ^ 2
  have hsupport : ∀ u, f (x u) - f xStar ≤
      inner ℝ (grad (x u)) (x u - xStar) - (μ / 2) * ‖x u - xStar‖ ^ 2 := by
    intro u
    have h := strong_convex_support μ f grad hμ hgrad_is_gradient (x u) xStar
    rw [show xStar - x u = -(x u - xStar) by module, inner_neg_right] at h
    simp only [norm_neg] at h
    nlinarith
  have hEderiv : ∀ u ≥ t0, HasDerivAt E
      (inner ℝ (grad (x u)) (vel u) +
        inner ℝ (vel u + s • (x u - xStar)) (acc u + s • vel u)) u := by
    intro u hu
    have hf := (hgrad_is_gradient (x u)).comp_hasDerivAt u (hx u hu)
    have hfx : HasDerivAt (fun v => f (x v)) (inner ℝ (grad (x u)) (vel u)) u := by
      simpa [innerSL_apply_apply] using hf
    have hv : HasDerivAt (fun v => vel v + s • (x v - xStar))
        (acc u + s • vel u) u :=
      (hvel u hu).add ((hx u hu).sub_const xStar |>.const_smul s)
    convert hfx.sub_const (f xStar) |>.add (hv.norm_sq.const_mul (1 / 2 : ℝ)) using 1
    · simp
  have hEdiss : ∀ u ≥ t0, deriv E u + s * E u ≤ 0 := by
    intro u hu
    have hd := (hEderiv u hu).deriv
    have hacc : acc u + s • vel u = -s • vel u - grad (x u) := by
      dsimp [s]
      rw [show acc u = (acc u + (2 * Real.sqrt μ) • vel u + grad (x u)) -
        ((2 * Real.sqrt μ) • vel u + grad (x u)) by abel, htrajectory u hu]
      module
    rw [hd, hacc]
    have hh := hsupport u
    rw [← hs_sq] at hh
    rw [inner_sub_right] at hh
    have hvnonneg : 0 ≤ ‖vel u‖ ^ 2 := sq_nonneg _
    have hnorm : ‖vel u + s • (x u - xStar)‖ ^ 2 =
        ‖vel u‖ ^ 2 + 2 * s * inner ℝ (vel u) (x u - xStar) +
          s ^ 2 * ‖x u - xStar‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul]
      simp [Real.norm_eq_abs, abs_of_pos hs, real_inner_smul_right]
      ring
    dsimp [E]
    rw [hnorm]
    simp only [inner_add_left, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      starRingEnd_apply]
    simp only [star_trivial]
    have hgv : inner ℝ (grad (x u)) (vel u) = inner ℝ (vel u) (grad (x u)) :=
      real_inner_comm _ _
    have hxv : inner ℝ (x u) (vel u) = inner ℝ (vel u) (x u) := real_inner_comm _ _
    have hxg : inner ℝ (x u) (grad (x u)) = inner ℝ (grad (x u)) (x u) :=
      real_inner_comm _ _
    have hsv : inner ℝ xStar (vel u) = inner ℝ (vel u) xStar := real_inner_comm _ _
    have hsg : inner ℝ xStar (grad (x u)) = inner ℝ (grad (x u)) xStar :=
      real_inner_comm _ _
    nlinarith
  let E' : ℝ → ℝ := fun u => inner ℝ (grad (x u)) (vel u) +
    inner ℝ (vel u + s • (x u - xStar)) (acc u + s • vel u)
  have hEineq : ∀ u ≥ t0, E' u + s * E u ≤ 0 := by
    intro u hu
    simpa [E', (hEderiv u hu).deriv] using hEdiss u hu
  have hdecay := exp_decay_of_hasDerivAt E E' s t0 hs.le hEderiv hEineq
  intro t ht
  have hEbound : E t ≤ E t0 * Real.exp (-s * (t - t0)) := hdecay t ht
  have hinit : E t0 ≤ f (x t0) - f xStar + μ * ‖x t0 - xStar‖ ^ 2 + ‖vel t0‖ ^ 2 := by
    have htriangle := norm_add_le (vel t0) (s • (x t0 - xStar))
    have hnorm : ‖s • (x t0 - xStar)‖ ^ 2 = μ * ‖x t0 - xStar‖ ^ 2 := by
      rw [norm_smul]
      rw [Real.norm_eq_abs, abs_of_pos hs, mul_pow, hs_sq]
    have hsq : ‖vel t0 + s • (x t0 - xStar)‖ ^ 2 ≤
        (‖vel t0‖ + ‖s • (x t0 - xStar)‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2
        htriangle
    have hab : 2 * ‖vel t0‖ * ‖s • (x t0 - xStar)‖ ≤
        ‖vel t0‖ ^ 2 + ‖s • (x t0 - xStar)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖vel t0‖ - ‖s • (x t0 - xStar)‖)]
    dsimp [E]
    nlinarith [hnorm]
  have hkin : f (x t) - f xStar ≤ E t := by
    dsimp [E]
    nlinarith [sq_nonneg ‖vel t + s • (x t - xStar)‖]
  have hexp : 0 ≤ Real.exp (-s * (t - t0)) := (Real.exp_pos _).le
  calc
    f (x t) - f xStar ≤ E t := hkin
    _ ≤ E t0 * Real.exp (-s * (t - t0)) := hEbound
    _ ≤ (f (x t0) - f xStar + μ * ‖x t0 - xStar‖ ^ 2 + ‖vel t0‖ ^ 2) *
        Real.exp (-s * (t - t0)) := mul_le_mul_of_nonneg_right hinit hexp
    _ = _ := by simp [s]
