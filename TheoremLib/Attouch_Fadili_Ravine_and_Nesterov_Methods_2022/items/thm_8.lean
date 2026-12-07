import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_8
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_2
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_thm_5

/- The supporting-hyperplane inequality is proved locally because the imported
   NAG rate only records rates for its primary variables. -/
private theorem rag_convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ y : H, HasFDerivAt f (innerSL ℝ (grad y)) y) {y z : H} :
    f y - f z ≤ inner ℝ (grad y) (y - z) := by
  let g : ℝ → ℝ := fun s => f (y + s • (z - y))
  have hline : ConvexOn ℝ Set.univ g := by
    let ell : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
    have hline' : ConvexOn ℝ Set.univ (f ∘ ell) := by
      simpa [ell] using hconvex.comp_affineMap ell
    apply hline'.congr
    intro s _
    simp [g, ell, AffineMap.lineMap_apply_module', add_comm]
  have haffine : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).smul_const (z - y) |>.const_add y using 1
    all_goals simp
  have hderiv : HasDerivAt g (inner ℝ (grad y) (z - y)) 0 := by
    have hy : HasFDerivAt f (innerSL ℝ (grad y)) (y + (0 : ℝ) • (z - y)) := by
      simpa using hgrad y
    simpa only [g, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, g] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

private theorem rag_gradient_step_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) {L : ℝ}
    (hL : 0 < L) (hconvex : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hlip : LipschitzWith L.toNNReal grad) {y z : H}
    (hz : z = y - L⁻¹ • grad y) : f z ≤ f y := by
  have hd : z - y = -(L⁻¹ • grad y) := by rw [hz]; abel
  have hscale : grad y = (-L) • (z - y) := by
    rw [hd, smul_neg, smul_smul, neg_mul, mul_inv_cancel₀ hL.ne', neg_smul, one_smul, neg_neg]
  have hlip' : ‖grad z - grad y‖ ≤ L * ‖z - y‖ := by
    simpa [Real.toNNReal_of_nonneg hL.le] using hlip.norm_sub_le z y
  have hinner : inner ℝ (grad z - grad y) (z - y) ≤ L * ‖z - y‖ ^ 2 := by
    calc
      _ ≤ ‖grad z - grad y‖ * ‖z - y‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖z - y‖) * ‖z - y‖ :=
        mul_le_mul_of_nonneg_right hlip' (norm_nonneg _)
      _ = _ := by ring
  have hself : inner ℝ (grad y) (z - y) = -L * ‖z - y‖ ^ 2 := by
    rw [hscale, inner_smul_left, real_inner_self_eq_norm_sq]
    rfl
  rw [inner_sub_left] at hinner
  have hgap := rag_convex_gap_le_inner_gradient f grad hconvex hderiv (y := z) (z := y)
  linarith

/-- The strongly convex Nesterov counterexample also refutes the Ravine rate. -/
theorem strongly_convex_rag_rate :
    ∃ (μ L : ℝ) (f : ℝ → ℝ) (grad : ℝ → ℝ) (y w : ℕ → ℝ) (xStar : ℝ),
      let β := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
      0 < μ ∧ μ ≤ L ∧ ConvexOn ℝ Set.univ f ∧ IsStronglyConvex μ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z) ∧ LipschitzWith L.toNNReal grad ∧
      IsMinOn f Set.univ xStar ∧ IsStronglyConvexRAG β L f y w ∧
      ¬ Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (y k) - f xStar) (fun k => β ^ k) := by
  obtain ⟨μ, L, f, grad, x, y, xStar, hμ, hμL, hconvex, hstrong, hderiv, hlip,
    hmin, hNAG, hxrate, _⟩ := strongly_convex_nag_rate
  let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
  let w : ℕ → ℝ := fun k => x (k + 1)
  have hL : 0 < L := hμ.trans_le hμL
  have hβ : 0 ≤ β :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hμL)) (by positivity)
  have hRAG : IsStronglyConvexRAG β L f y w := by
    refine ⟨hNAG.1, fun k hk => ⟨(hNAG.2 k hk).1, (hNAG.2 k hk).2.2, ?_⟩⟩
    simpa [w, Nat.sub_add_cancel hk] using (hNAG.2 (k + 1) (by omega)).2.1
  refine ⟨μ, L, f, grad, y, w, xStar, hμ, hμL, hconvex, hstrong, hderiv, hlip,
    hmin, hRAG, ?_⟩
  change ¬ Asymptotics.IsBigO Filter.atTop
    (fun k : ℕ => f (y k) - f xStar) (fun k => β ^ k)
  intro hyrate
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hyrate
  obtain ⟨N, hC⟩ := Filter.eventually_atTop.mp hC
  apply hxrate
  have hgap (v : ℝ) : 0 ≤ f v - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ v))
  have hdesc (k : ℕ) (hk : 1 ≤ k) : f (x (k + 1)) ≤ f (y k) := by
    have hstep := (hNAG.2 k hk).2.2
    rw [(hasGradientAt_iff_hasFDerivAt.mpr (hderiv (y k))).gradient] at hstep
    exact rag_gradient_step_descent f grad hL hconvex hderiv hlip hstep
  have hbound (k : ℕ) (hk : 1 ≤ k) (hNk : N ≤ k) :
      ‖f (x (k + 1)) - f xStar‖ ≤ C * β ^ k := by
    calc
      ‖f (x (k + 1)) - f xStar‖ ≤ ‖f (y k) - f xStar‖ := by
        rw [Real.norm_of_nonneg (hgap _), Real.norm_of_nonneg (hgap _)]
        exact sub_le_sub_right (hdesc k hk) _
      _ ≤ C * β ^ k := by
        simpa only [Real.norm_of_nonneg (pow_nonneg hβ _)] using hC k hNk
  by_cases hzero : β = 0
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.eventually_atTop.mpr ⟨N + 2, ?_⟩)
    intro k hk
    have hprev := hbound (k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k), hzero,
      zero_pow (by omega : k - 1 ≠ 0), mul_zero] at hprev
    simpa only [zero_mul] using hprev
  · have hβpos := lt_of_le_of_ne hβ (Ne.symm hzero)
    refine Asymptotics.IsBigO.of_bound (C / β) (Filter.eventually_atTop.mpr ⟨N + 2, ?_⟩)
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hprev := hbound (k - 1) (by omega) (by omega)
    rw [Nat.sub_add_cancel hk1] at hprev
    change ‖f (x k) - f xStar‖ ≤ (C / β) * ‖β ^ k‖
    rw [Real.norm_of_nonneg (pow_nonneg hβ _)]
    calc
      _ ≤ C * β ^ (k - 1) := hprev
      _ = (C / β) * β ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        field_simp [hβpos.ne']
