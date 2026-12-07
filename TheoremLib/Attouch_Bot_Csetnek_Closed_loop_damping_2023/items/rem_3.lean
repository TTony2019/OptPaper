import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_3

/-- Convex quadratic growth gives the gradient inequality with KL exponent one half. -/
theorem quadratic_growth_remark {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (c : ℝ) (hc : 0 < c)
    (hconv : ConvexOn ℝ Set.univ f) (hgrad : ∀ x, HasGradientAt f (g x) x)
    (hmin : {y | f y = sInf (Set.range f)}.Nonempty)
    (hquadratic : ∀ x, c * Metric.infDist x {y | f y = sInf (Set.range f)} ^ 2 ≤
      f x - sInf (Set.range f)) (x : H) :
    c * (f x - sInf (Set.range f)) ≤ ‖g x‖ ^ 2 := by
  let S := {y | f y = sInf (Set.range f)}
  let A := f x - sInf (Set.range f)
  let d := Metric.infDist x S
  have hq : c * d ^ 2 ≤ A := hquadratic x
  have hA : 0 ≤ A := (mul_nonneg hc.le (sq_nonneg _)).trans hq
  have hsupport : ∀ y ∈ S, A ≤ ‖g x‖ * dist x y := by
    intro y hy
    have hy' : f y = sInf (Set.range f) := hy
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x y
    have hl : (l : ℝ → H) = fun t => x + t • (y - x) := by
      funext t
      rw [AffineMap.lineMap_apply_module']
      abel
    have hlD : HasDerivAt l (y - x) 0 := by
      rw [hl]
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x)
    have hg : HasGradientAt f (g x) (l 0) := by simpa [l] using hgrad x
    have hd : HasDerivAt (f ∘ l) (inner ℝ (g x) (y - x)) 0 :=
      hg.hasFDerivAt.comp_hasDerivAt 0 hlD
    have hline : ConvexOn ℝ Set.univ (f ∘ l) := by simpa using hconv.comp_affineMap l
    have h := hline.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (1 : ℝ)) zero_lt_one hd
    have hinner : inner ℝ (g x) (y - x) ≤ f y - f x := by simpa [slope, l] using h
    have hCS := (neg_le_abs (inner ℝ (g x) (y - x))).trans (abs_real_inner_le_norm _ _)
    rw [← dist_eq_norm, dist_comm y x] at hCS
    dsimp [A]
    linarith only [hinner, hCS, hy']
  by_cases hg : ‖g x‖ = 0
  · obtain ⟨y, hy⟩ := hmin
    simpa [A, hg] using mul_nonpos_of_nonneg_of_nonpos hc.le
      (by simpa [hg] using hsupport y hy : A ≤ 0)
  have hgpos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
  have hdiv : A / ‖g x‖ ≤ d := by
    apply (Metric.le_infDist hmin).mpr
    intro y hy
    exact (div_le_iff₀ hgpos).mpr (by simpa [mul_comm] using hsupport y hy)
  have hbound : A ≤ ‖g x‖ * d := by
    simpa [mul_comm] using (div_le_iff₀ hgpos).mp hdiv
  rcases eq_or_lt_of_le hA with hzero | hpos
  · change c * A ≤ ‖g x‖ ^ 2
    rw [← hzero, mul_zero]
    exact sq_nonneg _
  have hsquare := pow_le_pow_left₀ hA hbound 2
  have hmul := mul_le_mul_of_nonneg_left hsquare hc.le
  have hqmul := mul_le_mul_of_nonneg_left hq (sq_nonneg ‖g x‖)
  change c * A ≤ ‖g x‖ ^ 2
  apply le_of_mul_le_mul_right _ hpos
  nlinarith only [hmul, hqmul]
