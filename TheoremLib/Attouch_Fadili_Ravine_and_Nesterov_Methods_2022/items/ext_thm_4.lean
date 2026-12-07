import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_3
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_4
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_1
import Foundation.Hilbert.WeakConvergence
import Foundation.Convex.WeakClosed

open Filter

/-! Finiteness facts needed before an extended-real objective gap can be
converted to a real quantity. -/

/-- A minimizer of a proper composite objective has finite value. -/
theorem generalized_fista_minimizer_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H) {xStar : H}
    (hmin : IsMinOn A.theta Set.univ xStar) : A.theta xStar < ⊤ := by
  rcases A.g_proper.2 with ⟨z, hz⟩
  have htheta_z : A.theta z < ⊤ := by
    rw [A.theta_eq]
    exact EReal.add_lt_top (by simp) (ne_of_lt hz)
  exact lt_of_le_of_lt (hmin (Set.mem_univ z)) htheta_z

/-- A proper nonsmooth term prevents the composite objective from taking
the bottom extended-real value.  Together with a finite-value estimate this
is the side condition required for `EReal.toReal` calculations. -/
theorem generalized_fista_theta_ne_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H) (z : H) :
    A.theta z ≠ ⊥ := by
  rw [A.theta_eq]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, A.g_proper.1 z⟩

/-- The two defining relations of a generalized FISTA step. -/
private lemma generalized_fista_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (α s : ℝ) (x y : ℕ → H) (hs : 0 < s)
    (hFISTA : IsGeneralizedFISTA A α s x y hs) (k : ℕ) (hk : 1 ≤ k) :
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) ∧
      x (k + 1) ∈ proximalOperator A.g A.g_proper A.g_convex
        A.g_lowerSemicontinuous s hs (y k - s • A.grad (y k)) :=
  hFISTA k hk

/-- The defining minimality condition of a selected generalized-FISTA
proximal update, specialized to an arbitrary comparison point. -/
theorem generalized_fista_proximal_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    {s : ℝ} (hs : 0 < s) {y xNext z : H}
    (hx : xNext ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y)) :
    A.g xNext + ((‖xNext - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) ≤
      A.g z + ((‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) := by
  exact hx (Set.mem_univ z)

/-- A selected proximal point has finite composite-objective value whenever it
has a finite comparison point. -/
theorem generalized_fista_proximal_value_lt_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    {s : ℝ} (hs : 0 < s) {y xNext z : H}
    (hx : xNext ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y))
    (hz : A.theta z < ⊤) : A.theta xNext < ⊤ := by
  have hgz : A.g z < ⊤ := by
    rw [A.theta_eq] at hz
    by_contra h
    push_neg at h
    have htop : A.g z = ⊤ := top_unique h
    rw [htop] at hz
    simp at hz
  have hquad_z : ((‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) < ⊤ := by
    simp
  have hpz :
      A.g z + ((‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) < ⊤ :=
    EReal.add_lt_top (ne_of_lt hgz) (ne_of_lt hquad_z)
  have hpx := generalized_fista_proximal_comparison A hs (z := z) hx
  have hpx_lt :
      A.g xNext + ((‖xNext - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) < ⊤ :=
    lt_of_le_of_lt hpx hpz
  have hquad_nonneg :
      0 ≤ ((‖xNext - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) := by
    positivity
  have hgx : A.g xNext < ⊤ :=
    lt_of_le_of_lt (le_add_of_nonneg_right hquad_nonneg) hpx_lt
  rw [A.theta_eq]
  exact EReal.add_lt_top (by simp) (ne_of_lt hgx)

/-- The smooth convex component lies above each of its tangent affine
minorants.  This is the real-valued ingredient needed to combine the
proximal comparison with a forward-backward three-point inequality. -/
theorem generalized_fista_convex_supporting_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (u z : H) :
    A.f z ≥ A.f u + inner ℝ (A.grad u) (z - u) := by
  let line : ℝ → ℝ := fun t => A.f (u + t • (z - u))
  have hline_convex : ConvexOn ℝ Set.univ line := by
    simpa only [line, AffineMap.coe_lineMap, Set.preimage_univ, Function.comp_apply,
      AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_comm] using
      A.f_convex.comp_affineMap (AffineMap.lineMap u z)
  have hline_deriv : HasDerivAt line (inner ℝ (A.grad u) (z - u)) 0 := by
    have hline_map : HasFDerivAt (fun t : ℝ => u + t • (z - u))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (z - u)) 0 := by
      fun_prop
    have hu : HasFDerivAt A.f (innerSL ℝ (A.grad u))
        (u + (0 : ℝ) • (z - u)) := by
      convert A.grad_is_gradient u using 1 <;> simp
    convert (hu.comp 0 hline_map).hasDerivAt using 1 <;> simp
  have hslope := hline_convex.le_slope_of_hasDerivAt (Set.mem_univ 0)
    (Set.mem_univ 1) zero_lt_one hline_deriv
  simp [line, slope] at hslope
  linarith

private theorem generalized_fista_gradient_lipschitz {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (hL : 0 ≤ A.L) (u v : H) :
    ‖A.grad u - A.grad v‖ ≤ A.L * ‖u - v‖ := by
  simpa only [dist_eq_norm_sub, Real.coe_toNNReal A.L hL] using
    A.grad_lipschitz.dist_le_mul u v

/-- The standard descent estimate obtained by integrating the Lipschitz
gradient bound along the segment from `u` to `v`. -/
private theorem generalized_fista_smooth_upper_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (A : CompositeAssumption H)
    (hL : 0 ≤ A.L) (u v : H) :
    A.f v ≤ A.f u + inner ℝ (A.grad u) (v - u) + (A.L / 2) * ‖v - u‖ ^ 2 := by
  let d : H := v - u
  let line : ℝ → ℝ := fun t => A.f (u + t • d)
  let remainder : ℝ → ℝ := fun t => line t - t * inner ℝ (A.grad u) d -
    (A.L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hline_deriv (t : ℝ) :
      HasDerivAt line (inner ℝ (A.grad (u + t • d)) d) t := by
    have hline_map : HasFDerivAt (fun r : ℝ => u + r • d)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) t := by
      fun_prop
    convert ((A.grad_is_gradient (u + t • d)).comp t hline_map).hasDerivAt using 1 <;> simp
  have hrem_deriv (t : ℝ) : HasDerivAt remainder
      (inner ℝ (A.grad (u + t • d)) d - inner ℝ (A.grad u) d -
        A.L * t * ‖d‖ ^ 2) t := by
    change HasDerivAt (fun r => line r - r * inner ℝ (A.grad u) d -
      (A.L / 2) * r ^ 2 * ‖d‖ ^ 2) _ t
    convert ((hline_deriv t).sub ((hasDerivAt_id t).mul_const
      (inner ℝ (A.grad u) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (A.L / 2 * ‖d‖ ^ 2)) using 1
    · ext r
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp [id]
      ring
  have hrem_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv remainder t ≤ 0 := by
    intro t ht
    rw [(hrem_deriv t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have hlip := generalized_fista_gradient_lipschitz A hL (u + t • d) u
    have hdist : ‖(u + t • d) - u‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdist] at hlip
    calc
      inner ℝ (A.grad (u + t • d)) d - inner ℝ (A.grad u) d -
          A.L * t * ‖d‖ ^ 2
          ≤ ‖A.grad (u + t • d) - A.grad u‖ * ‖d‖ - A.L * t * ‖d‖ ^ 2 := by
            rw [← inner_sub_left]
            gcongr
            exact real_inner_le_norm _ _
      _ ≤ 0 := by nlinarith [norm_nonneg d]
  have hrem := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hrem_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (hrem_deriv t).differentiableAt.differentiableWithinAt)
    (fun t ht => hrem_bound t (interior_subset ht)) 0 (by simp) 1 (by simp) (by linarith)
  dsimp [remainder, line, d] at hrem
  norm_num at hrem
  linarith

/-- The guarded forward-backward estimate obtained directly from proximal
minimality.  The stronger three-point form additionally needs the usual
convex-combination argument for the proximal objective. -/
private theorem generalized_fista_three_point_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) (hL : 0 ≤ A.L)
    {y p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y))
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    (A.theta p).toReal - (A.theta z).toReal ≤
      (1 / (2 * s)) *
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 + s * A.L * ‖p - y‖ ^ 2) := by
  have hpBot : A.theta p ≠ ⊥ := generalized_fista_theta_ne_bot A p
  have hzBot : A.theta z ≠ ⊥ := generalized_fista_theta_ne_bot A z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    have htop : A.g p = ⊤ := top_unique h
    rw [htop] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    have htop : A.g z = ⊤ := top_unique h
    rw [htop] at hzTop
    simp at hzTop
  have hgpBot : A.g p ≠ ⊥ := A.g_proper.1 p
  have hgzBot : A.g z ≠ ⊥ := A.g_proper.1 z
  have hprox := generalized_fista_proximal_comparison A hs hp (z := z)
  have hqpTop : ((‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) ≠ ⊤ := by simp
  have hqzTop : ((‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) ≠ ⊤ := by simp
  have hqpBot : ((‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) ≠ ⊥ := by simp
  have hqzBot : ((‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) : ℝ) : EReal) ≠ ⊥ := by simp
  have hproxReal : (A.g p).toReal + ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) ≤
      (A.g z).toReal + ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) := by
    have := EReal.toReal_le_toReal hprox
      (EReal.add_ne_bot_iff.mpr ⟨hgpBot, by simp⟩)
      (EReal.add_ne_top (ne_of_lt hgzTop) (by simp))
    rw [EReal.toReal_add (ne_of_lt hgpTop) hgpBot hqpTop hqpBot,
      EReal.toReal_add (ne_of_lt hgzTop) hgzBot hqzTop hqzBot] at this
    simpa using this
  have hsmooth := generalized_fista_smooth_upper_local A hL y p
  have hsupport := generalized_fista_convex_supporting_gradient A y z
  have hthetaP : (A.theta p).toReal = A.f p + (A.g p).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (ne_of_lt hgpTop) hgpBot]
    simp
  have hthetaZ : (A.theta z).toReal = A.f z + (A.g z).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (ne_of_lt hgzTop) hgzBot]
    simp
  rw [hthetaP, hthetaZ]
  have hquad :
      ‖z - (y - s • A.grad y)‖ ^ 2 - ‖p - (y - s • A.grad y)‖ ^ 2 =
        ‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 +
          2 * s * inner ℝ (A.grad y) (z - p) := by
    have hzinner : inner ℝ (z - y) (s • A.grad y) =
        s * inner ℝ (A.grad y) (z - y) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    have hpinner : inner ℝ (p - y) (s • A.grad y) =
        s * inner ℝ (A.grad y) (p - y) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    rw [show z - (y - s • A.grad y) = (z - y) + s • A.grad y by abel,
      show p - (y - s • A.grad y) = (p - y) + s • A.grad y by abel,
      norm_add_sq_real, norm_add_sq_real, hzinner, hpinner]
    have hsub : inner ℝ (A.grad y) (z - y) - inner ℝ (A.grad y) (p - y) =
        inner ℝ (A.grad y) (z - p) := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [← hsub]
    ring
  have hgp : (A.g p).toReal - (A.g z).toReal ≤
      inner ℝ (A.grad y) (z - p) +
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2) / (2 * s) := by
    have hdif : (A.g p).toReal - (A.g z).toReal ≤
        (‖z - (y - s • A.grad y)‖ ^ 2 - ‖p - (y - s • A.grad y)‖ ^ 2) / (2 * s) := by
      have hdivsub : ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) -
          ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) =
          (‖z - (y - s • A.grad y)‖ ^ 2 - ‖p - (y - s • A.grad y)‖ ^ 2) / (2 * s) := by
        ring
      linarith
    have hdivide :
        (‖z - (y - s • A.grad y)‖ ^ 2 - ‖p - (y - s • A.grad y)‖ ^ 2) / (2 * s) =
          inner ℝ (A.grad y) (z - p) +
            (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2) / (2 * s) := by
      rw [hquad]
      field_simp [ne_of_gt hs]
      ring
    exact hdif.trans_eq hdivide
  have hfp : A.f p - A.f z ≤ inner ℝ (A.grad y) (p - z) +
      (A.L / 2) * ‖p - y‖ ^ 2 := by
    rw [show p - z = (p - y) - (z - y) by abel, inner_sub_right]
    linarith
  have hsne : s ≠ 0 := ne_of_gt hs
  have hinner : inner ℝ (A.grad y) (p - z) + inner ℝ (A.grad y) (z - p) = 0 := by
    rw [show z - p = -(p - z) by abel, inner_neg_right]
    ring
  have htarget :
      (1 / (2 * s)) *
          (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 + s * A.L * ‖p - y‖ ^ 2) =
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2) / (2 * s) +
          (A.L / 2) * ‖p - y‖ ^ 2 := by
    field_simp [hsne]
  rw [htarget]
  linarith [hgp, hfp, hinner]

/-- Passing the convex-combination proximal estimate to the endpoint only
uses ordered-real arithmetic.  This is kept separate from the extended-real
conversion in the strong proximal comparison. -/
private lemma strong_proximal_endpoint_of_segment_bounds {Fp Fz D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → Fp ≤ Fz - (1 - t) * D) :
    Fp + D ≤ Fz := by
  by_contra hnot
  have hlt : Fz < Fp + D := lt_of_not_ge hnot
  let δ : ℝ := Fp + D - Fz
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hden : 0 < 2 * (D + 1) := by nlinarith
  let t : ℝ := min (1 / 2) (δ / (2 * (D + 1)))
  have ht_pos : 0 < t := by
    dsimp [t]
    exact lt_min (by norm_num) (div_pos hδ hden)
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    exact le_trans (min_le_left _ _) (by norm_num)
  have ht_bound : t ≤ δ / (2 * (D + 1)) := by
    dsimp [t]
    exact min_le_right _ _
  have hratio : D / (2 * (D + 1)) < 1 := by
    apply (div_lt_one₀ hden).2
    nlinarith
  have hmul : t * D < δ := by
    have hscaled : t * D ≤ (δ / (2 * (D + 1))) * D :=
      mul_le_mul_of_nonneg_right ht_bound hD
    have hstrict : (δ / (2 * (D + 1))) * D < δ := by
      rw [div_mul_eq_mul_div]
      have := mul_lt_mul_of_pos_left hratio hδ
      field_simp [ne_of_gt hden] at this ⊢
      nlinarith
    exact lt_of_le_of_lt hscaled hstrict
  have hsegment := h t ht_pos ht_le_one
  have hcontra : Fz - (1 - t) * D < Fp := by
    dsimp [δ] at hmul
    nlinarith
  linarith

/-- The quadratic term in the proximal objective is strongly convex along a
segment.  This form matches `proximalOperator` directly. -/
private theorem generalized_fista_proximal_quadratic_interpolation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u p z : H) (t : ℝ) :
    ‖u - ((1 - t) • p + t • z)‖ ^ 2 =
      (1 - t) * ‖u - p‖ ^ 2 + t * ‖u - z‖ ^ 2 -
        t * (1 - t) * ‖p - z‖ ^ 2 := by
  have hpoint : (1 - t) • p + t • z = p + t • (z - p) := by module
  rw [hpoint]
  have hsub : u - (p + t • (z - p)) = (u - p) - t • (z - p) := by abel
  rw [hsub, norm_sub_sq_real]
  have hnormsmul : ‖t • (z - p)‖ ^ 2 = t ^ 2 * ‖z - p‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|t| * ‖z - p‖) ^ 2 = |t| ^ 2 * ‖z - p‖ ^ 2 := by ring
      _ = t ^ 2 * ‖z - p‖ ^ 2 := by rw [sq_abs]
  rw [hnormsmul, real_inner_smul_right]
  have huz : u - z = (u - p) - (z - p) := by abel
  have hnormuz : ‖u - z‖ ^ 2 = ‖u - p‖ ^ 2 -
      2 * inner ℝ (u - p) (z - p) + ‖z - p‖ ^ 2 := by
    rw [huz, norm_sub_sq_real]
  have hnormpz : ‖p - z‖ ^ 2 = ‖z - p‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnormuz, hnormpz]
  ring

/-- A convex segment between finite proximal comparison points has a finite
`g` value.  Properness rules out the lower endpoint. -/
private theorem generalized_fista_segment_g_finite {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) {u p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs u)
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    A.g ((1 - t) • p + t • z) ≠ ⊥ ∧ A.g ((1 - t) • p + t • z) ≠ ⊤ := by
  let q := (1 - t) • p + t • z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hconv := A.g_convex p z (1 - t) t (by linarith) ht.le (by ring)
  have hmul_p_top : ((1 - t : ℝ) : EReal) * A.g p ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge (by linarith : 0 ≤ 1 - t)) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgpTop) h.2
  have hmul_z_top : (t : EReal) * A.g z ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge ht.le) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgzTop) h.2
  have hqTop : A.g q ≠ ⊤ := by
    apply ne_top_of_le_ne_top (EReal.add_ne_top hmul_p_top hmul_z_top)
    simpa [q] using hconv
  exact ⟨A.g_proper.1 q, hqTop⟩

/-- Strong comparison for a finite proximal minimizer. -/
private theorem generalized_fista_proximal_strong_comparison {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) {y p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y))
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    (A.g p).toReal + ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) +
        ‖z - p‖ ^ 2 / (2 * s) ≤
      (A.g z).toReal + ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) := by
  let u := y - s • A.grad y
  let Fp : ℝ := (A.g p).toReal + ‖p - u‖ ^ 2 / (2 * s)
  let Fz : ℝ := (A.g z).toReal + ‖z - u‖ ^ 2 / (2 * s)
  let D : ℝ := ‖z - p‖ ^ 2 / (2 * s)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact div_nonneg (sq_nonneg _) (by positivity)
  apply strong_proximal_endpoint_of_segment_bounds hD
  intro t ht ht1
  have hfinite := generalized_fista_segment_g_finite A hs hp hpTop hzTop ht ht1
  let q := (1 - t) • p + t • z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hmin := hp (Set.mem_univ q)
  have hminReal := EReal.toReal_le_toReal hmin
    (EReal.add_ne_bot_iff.mpr ⟨A.g_proper.1 p, by simp⟩)
    (EReal.add_ne_top hfinite.2 (by simp))
  have hminReal' : (A.g p).toReal + ‖p - u‖ ^ 2 / (2 * s) ≤
      (A.g q).toReal + ‖q - u‖ ^ 2 / (2 * s) := by
    change (A.g p + ((‖p - u‖ ^ 2 / (2 * s) : ℝ) : EReal)).toReal ≤
      (A.g q + ((‖q - u‖ ^ 2 / (2 * s) : ℝ) : EReal)).toReal at hminReal
    rw [EReal.toReal_add (ne_of_lt hgpTop) (A.g_proper.1 p) (by simp) (by simp),
      EReal.toReal_add hfinite.2 hfinite.1 (by simp) (by simp)] at hminReal
    simpa [u] using hminReal
  have hconv := A.g_convex p z (1 - t) t (by linarith) ht.le (by ring)
  have hmul_p_top : ((1 - t : ℝ) : EReal) * A.g p ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge (by linarith : 0 ≤ 1 - t)) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgpTop) h.2
  have hmul_p_bot : ((1 - t : ℝ) : EReal) * A.g p ≠ ⊥ := by
    intro h
    rw [EReal.mul_eq_bot] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact A.g_proper.1 p h.2
    · exact EReal.coe_ne_top _ h.1
    · exact (not_lt_of_ge (by linarith : 0 ≤ 1 - t)) (by exact_mod_cast h.1)
  have hmul_z_top : (t : EReal) * A.g z ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge ht.le) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgzTop) h.2
  have hmul_z_bot : (t : EReal) * A.g z ≠ ⊥ := by
    intro h
    rw [EReal.mul_eq_bot] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact A.g_proper.1 z h.2
    · exact EReal.coe_ne_top _ h.1
    · exact (not_lt_of_ge ht.le) (by exact_mod_cast h.1)
  have hconvReal := EReal.toReal_le_toReal hconv hfinite.1
    (EReal.add_ne_top hmul_p_top hmul_z_top)
  have hconvReal' : (A.g q).toReal ≤
      (1 - t) * (A.g p).toReal + t * (A.g z).toReal := by
    change (A.g q).toReal ≤ (((1 - t : ℝ) : EReal) * A.g p +
      (t : EReal) * A.g z).toReal at hconvReal
    rw [EReal.toReal_add hmul_p_top hmul_p_bot hmul_z_top hmul_z_bot,
      EReal.toReal_mul, EReal.toReal_mul] at hconvReal
    simpa using hconvReal
  have hquad := generalized_fista_proximal_quadratic_interpolation u p z t
  have hquad' : ‖q - u‖ ^ 2 =
      (1 - t) * ‖u - p‖ ^ 2 + t * ‖u - z‖ ^ 2 -
        t * (1 - t) * ‖p - z‖ ^ 2 := by
    rw [norm_sub_rev]
    exact hquad
  have hsne : 2 * s ≠ 0 := by nlinarith
  rw [hquad'] at hminReal'
  dsimp [u] at hminReal'
  dsimp [Fp, Fz, D]
  have hconvScaled := mul_le_mul_of_nonneg_left hconvReal' (by positivity : 0 ≤ 2 * s)
  have hnorm_p : ‖p - (y - s • A.grad y)‖ ^ 2 =
      ‖y - s • A.grad y - p‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm_z : ‖z - (y - s • A.grad y)‖ ^ 2 =
      ‖y - s • A.grad y - z‖ ^ 2 := by rw [norm_sub_rev]
  have hnorm_pz : ‖p - z‖ ^ 2 = ‖z - p‖ ^ 2 := by rw [norm_sub_rev]
  rw [hnorm_p, hnorm_pz] at hminReal'
  rw [hnorm_p, hnorm_z]
  field_simp [hsne] at hminReal' ⊢
  ring_nf at hminReal' hconvScaled ⊢
  nlinarith [hconvScaled]

/-- The forward-backward three-point estimate along a generalized FISTA
trajectory, obtained from the basic proximal comparison. -/
private theorem generalized_fista_three_point_strong {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) {s : ℝ} (hs : 0 < s) (hL : 0 ≤ A.L)
    {y p z : H}
    (hp : p ∈ proximalOperator A.g A.g_proper A.g_convex
      A.g_lowerSemicontinuous s hs (y - s • A.grad y))
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    (A.theta p).toReal - (A.theta z).toReal ≤
      (‖z - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) -
        ((1 - s * A.L) / (2 * s)) * ‖p - y‖ ^ 2 := by
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hgpBot : A.g p ≠ ⊥ := A.g_proper.1 p
  have hgzBot : A.g z ≠ ⊥ := A.g_proper.1 z
  have hprox := generalized_fista_proximal_strong_comparison A hs hp hpTop hzTop
  have hproxReal : (A.g p).toReal + ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) +
      ‖z - p‖ ^ 2 / (2 * s) ≤
      (A.g z).toReal + ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) := by
    exact hprox
  have hthetaP : (A.theta p).toReal = A.f p + (A.g p).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (ne_of_lt hgpTop) hgpBot]
    simp
  have hthetaZ : (A.theta z).toReal = A.f z + (A.g z).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (ne_of_lt hgzTop) hgzBot]
    simp
  rw [hthetaP, hthetaZ]
  have hquad :
      ‖z - (y - s • A.grad y)‖ ^ 2 - ‖p - (y - s • A.grad y)‖ ^ 2 =
        ‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 +
          2 * s * inner ℝ (A.grad y) (z - p) := by
    have hzinner : inner ℝ (z - y) (s • A.grad y) =
        s * inner ℝ (A.grad y) (z - y) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    have hpinner : inner ℝ (p - y) (s • A.grad y) =
        s * inner ℝ (A.grad y) (p - y) := by
      rw [real_inner_comm, inner_smul_left]
      simp
    rw [show z - (y - s • A.grad y) = (z - y) + s • A.grad y by abel,
      show p - (y - s • A.grad y) = (p - y) + s • A.grad y by abel,
      norm_add_sq_real, norm_add_sq_real, hzinner, hpinner]
    have hsub : inner ℝ (A.grad y) (z - y) - inner ℝ (A.grad y) (p - y) =
        inner ℝ (A.grad y) (z - p) := by
      rw [← inner_sub_right]
      congr 1
      abel
    rw [← hsub]
    ring
  have hgp : (A.g p).toReal - (A.g z).toReal ≤
      inner ℝ (A.grad y) (z - p) +
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) := by
    have hbound : (A.g p).toReal - (A.g z).toReal ≤
        (‖z - (y - s • A.grad y)‖ ^ 2 -
          ‖p - (y - s • A.grad y)‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) := by
      have hdiv :
          (‖z - (y - s • A.grad y)‖ ^ 2 -
            ‖p - (y - s • A.grad y)‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) =
          ‖z - (y - s • A.grad y)‖ ^ 2 / (2 * s) -
            ‖p - (y - s • A.grad y)‖ ^ 2 / (2 * s) -
              ‖z - p‖ ^ 2 / (2 * s) := by ring
      rw [hdiv]
      linarith
    rw [hquad] at hbound
    field_simp [ne_of_gt hs] at hbound ⊢
    linarith
  have hsmooth := generalized_fista_smooth_upper_local A hL y p
  have hsupport := generalized_fista_convex_supporting_gradient A y z
  have hfp : A.f p - A.f z ≤ inner ℝ (A.grad y) (p - z) +
      (A.L / 2) * ‖p - y‖ ^ 2 := by
    rw [show p - z = (p - y) - (z - y) by abel, inner_sub_right]
    linarith
  have hinner : inner ℝ (A.grad y) (p - z) + inner ℝ (A.grad y) (z - p) = 0 := by
    rw [show z - p = -(p - z) by abel, inner_neg_right]
    ring
  have htarget :
      (‖z - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) -
          ((1 - s * A.L) / (2 * s)) * ‖p - y‖ ^ 2 =
        (‖z - y‖ ^ 2 - ‖p - y‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) +
          (A.L / 2) * ‖p - y‖ ^ 2 := by
    field_simp [ne_of_gt hs]
    ring
  rw [htarget]
  linarith [hgp, hfp, hinner]

/-- Convex combinations of finite composite-objective points again have a
finite composite value.  This isolates the extended-real side condition used
by the FISTA interpolation point. -/
private theorem generalized_fista_theta_segment_lt_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (p z : H) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hpTop : A.theta p < ⊤) (hzTop : A.theta z < ⊤) :
    A.theta (a • p + b • z) < ⊤ := by
  let q : H := a • p + b • z
  have hgpTop : A.g p < ⊤ := by
    rw [A.theta_eq] at hpTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hpTop
    simp at hpTop
  have hgzTop : A.g z < ⊤ := by
    rw [A.theta_eq] at hzTop
    by_contra h
    push_neg at h
    rw [top_unique h] at hzTop
    simp at hzTop
  have hconv := A.g_convex p z a b ha hb hab
  have hmul_p_top : (a : EReal) * A.g p ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge ha) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgpTop) h.2
  have hmul_z_top : (b : EReal) * A.g z ≠ ⊤ := by
    intro h
    rw [EReal.mul_eq_top] at h
    rcases h with h | h | h | h
    · exact EReal.coe_ne_bot _ h.1
    · exact (not_lt_of_ge hb) (by exact_mod_cast h.1)
    · exact EReal.coe_ne_top _ h.1
    · exact (ne_of_lt hgzTop) h.2
  have hgqTop : A.g q ≠ ⊤ := by
    apply ne_top_of_le_ne_top (EReal.add_ne_top hmul_p_top hmul_z_top)
    simpa [q] using hconv
  rw [A.theta_eq]
  exact EReal.add_lt_top (by simp) hgqTop

private theorem generalized_fista_theta_segment_toReal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (p z : H) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : A.theta p < ⊤) (hz : A.theta z < ⊤) :
    (A.theta (a • p + b • z)).toReal ≤ a * (A.theta p).toReal + b * (A.theta z).toReal := by
  let q := a • p + b • z
  have hq : A.theta q < ⊤ := generalized_fista_theta_segment_lt_top A p z a b ha hb hab hp hz
  have hgTop (v : H) (hv : A.theta v < ⊤) : A.g v ≠ ⊤ := by
    intro h
    rw [A.theta_eq, h] at hv
    simpa using hv
  have hgCoe (v : H) (hv : A.theta v < ⊤) : ((A.g v).toReal : EReal) = A.g v :=
    EReal.coe_toReal (hgTop v hv) (A.g_proper.1 v)
  have htheta (v : H) (hv : A.theta v < ⊤) : (A.theta v).toReal = A.f v + (A.g v).toReal := by
    rw [A.theta_eq, EReal.toReal_add (by simp) (by simp) (hgTop v hv) (A.g_proper.1 v)]
    simp
  have hg := A.g_convex p z a b ha hb hab
  change A.g q ≤ (a : EReal) * A.g p + (b : EReal) * A.g z at hg
  rw [← hgCoe q hq, ← hgCoe p hp, ← hgCoe z hz, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hg
  have hf : A.f q ≤ a * A.f p + b * A.f z :=
    A.f_convex.2 (Set.mem_univ p) (Set.mem_univ z) ha hb hab
  change (A.theta q).toReal ≤ _
  rw [htheta q hq, htheta p hp, htheta z hz]
  linarith

/-- The scalar identities for the Chambolle--Dossal time scale associated
with the momentum coefficient `1 - α / k`. -/
private theorem generalized_fista_time_scale_identities (α : ℝ) (hα : 3 ≤ α)
    (k : ℕ) (hk : 1 ≤ k) :
    let t : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (α - 1)
    0 < t (k + 1) ∧
      t (k + 1) * (1 - α / (k : ℝ)) = t k - 1 ∧
      t k ^ 2 - t (k + 1) * (t (k + 1) - 1) =
        ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 ∧
      t (k + 1) * (t (k + 1) - 1) ≤ t k ^ 2 := by
  dsimp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hden : 0 < α - 1 := by linarith
  have hden_ne : α - 1 ≠ 0 := ne_of_gt hden
  have hsucc : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by norm_num
  constructor
  · rw [hsucc]
    exact div_pos hk0 hden
  constructor
  · rw [hsucc]
    field_simp [hden_ne]
    ring
  constructor
  · rw [hsucc]
    field_simp [hden_ne]
    ring
  · rw [hsucc]
    rw [← sub_nonneg]
    have hid : (((k : ℝ) - 1) / (α - 1)) ^ 2 -
        ((k : ℝ) / (α - 1)) * ((k : ℝ) / (α - 1) - 1) =
        ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 := by
      field_simp [hden_ne]
      ring
    rw [hid]
    exact div_nonneg (by nlinarith) (sq_nonneg _)

/- The following coordinate equalities are the recurrence-specific part of
the Lyapunov calculation.  The objective interpolation and telescope remain
separate because they require finite extended-real value conversions. -/
private theorem generalized_fista_energy_coordinates {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (α s : ℝ) (x y : ℕ → H) (xStar : H)
    (hs : 0 < s) (hFISTA : IsGeneralizedFISTA A α s x y hs)
    (hα : 3 ≤ α) (k : ℕ) (hk : 1 ≤ k) :
    let t : ℝ := (((k + 1 : ℕ) : ℝ) - 1) / (α - 1)
    let r : ℝ := ((k : ℝ) - 1) / (α - 1)
    let z : H := (1 - 1 / t) • x k + (1 / t) • xStar
    let uOld : H := x (k - 1) - xStar + r • (x k - x (k - 1))
    let uNext : H := x k - xStar + t • (x (k + 1) - x k)
    t • (z - y k) = -uOld ∧ t • (z - x (k + 1)) = -uNext := by
  have htime := generalized_fista_time_scale_identities α hα k hk
  dsimp at htime
  rcases htime with ⟨ht, hmomentum, _, _⟩
  let t : ℝ := (((k + 1 : ℕ) : ℝ) - 1) / (α - 1)
  let r : ℝ := ((k : ℝ) - 1) / (α - 1)
  let uOld : H := x (k - 1) - xStar + r • (x k - x (k - 1))
  let uNext : H := x k - xStar + t • (x (k + 1) - x k)
  have htpos : 0 < t := by simpa [t] using ht
  have htne : t ≠ 0 := ne_of_gt htpos
  have hmomentum' : t * (1 - α / (k : ℝ)) = r - 1 := by
    simpa [t, r] using hmomentum
  let z : H := (1 - 1 / t) • x k + (1 / t) • xStar
  have hzOld : t • (z - y k) = -uOld := by
    rw [(generalized_fista_step A α s x y hs hFISTA k hk).1]
    dsimp [z, uOld]
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
    rw [hmomentum']
    field_simp [htne]
    module
  have hzNext : t • (z - x (k + 1)) = -uNext := by
    dsimp [z, uNext]
    rw [smul_sub, smul_add, smul_smul, smul_smul]
    field_simp [htne]
    module
  exact ⟨hzOld, hzNext⟩

/-- A nonnegative sequence with summable upward errors converges to zero
if its values divided by the index form a summable sequence. -/
private theorem generalized_fista_kinetic_tendsto_zero (N : ℕ) (F e : ℕ → ℝ)
    (hF : ∀ j, 0 ≤ F j) (he : ∀ j, 0 ≤ e j) (heSum : Summable e)
    (hstep : ∀ j, F (j + 1) ≤ F j + e j)
    (hdiv : Summable (fun j : ℕ => F j / ((N + j : ℕ) : ℝ))) :
    Tendsto F atTop (nhds 0) := by
  let S : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, e i
  let G : ℕ → ℝ := fun j => F j - S j
  have hS : Tendsto S atTop (nhds (∑' j, e j)) := heSum.hasSum.tendsto_sum_nat
  have hG : Antitone G := by
    apply antitone_nat_of_succ_le
    intro j
    dsimp [G, S]
    rw [Finset.sum_range_succ]
    linarith only [hstep j]
  have hG_bdd : BddBelow (Set.range G) := by
    refine ⟨-(∑' j, e j), ?_⟩
    rintro _ ⟨j, rfl⟩
    change -(∑' j, e j) ≤ F j - S j
    have hle := heSum.sum_le_tsum (Finset.range j) (fun i _ => he i)
    change S j ≤ ∑' i, e i at hle
    linarith only [hF j, hle]
  let ell := (⨅ j, G j) + ∑' j, e j
  have hlim : Tendsto F atTop (nhds ell) := by
    have h := (tendsto_atTop_ciInf hG hG_bdd).add hS
    have heq : (fun j => G j + S j) = F := by
      funext j
      simp [G]
    simpa only [heq, ell] using h
  have hnonneg : 0 ≤ ell := ge_of_tendsto hlim (Eventually.of_forall hF)
  suffices ell = 0 by simpa only [this] using hlim
  by_contra hne
  have hhalf : 0 < ell / 2 := div_pos (lt_of_le_of_ne hnonneg (Ne.symm hne)) (by norm_num)
  have hbelow : ∀ᶠ j in atTop, ell / 2 < F j :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hbelow
  have hdiv' : Summable (fun j : ℕ => F (j + J) / ((N + (j + J) : ℕ) : ℝ)) :=
    (summable_nat_add_iff J).2 hdiv
  have hcompare (j : ℕ) : ell / 2 * (((N + J + j : ℕ) : ℝ)⁻¹) ≤
      F (j + J) / ((N + (j + J) : ℕ) : ℝ) := by
    rw [show N + J + j = N + (j + J) by omega]
    calc
      _ ≤ F (j + J) * (((N + (j + J) : ℕ) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right (hJ _ (by omega)).le (by positivity)
      _ = _ := (div_eq_mul_inv _ _).symm
  have h : Summable (fun j : ℕ => ell / 2 * (((N + J + j : ℕ) : ℝ)⁻¹)) :=
    hdiv'.of_nonneg_of_le
      (fun j => mul_nonneg hhalf.le (inv_nonneg.mpr (Nat.cast_nonneg _))) hcompare
  have htail : Summable (fun j : ℕ => ((N + J + j : ℕ) : ℝ)⁻¹) := by
    convert h.mul_left (ell / 2)⁻¹ using 1
    funext j
    rw [← mul_assoc, inv_mul_cancel₀ hhalf.ne', one_mul]
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff (N + J)).1
  simpa only [Nat.add_comm] using htail

/-- Every weak subsequential limit with objective values tending to the
minimum is a minimizer. -/
private theorem generalized_fista_weak_cluster_is_minimizer {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : CompositeAssumption H) (x : ℕ → H) {p z : H}
    (hp : IsMinOn A.theta Set.univ p)
    (hobjective : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      A.theta (x k) ≤ A.theta p + (ε : EReal))
    (hz : IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H z)) : IsMinOn A.theta Set.univ z := by
  have hpFinite := generalized_fista_minimizer_lt_top A hp
  have hcoe (v : H) (hv : A.theta v < ⊤) : ((A.theta v).toReal : EReal) = A.theta v :=
    EReal.coe_toReal hv.ne (generalized_fista_theta_ne_bot A v)
  have hcontinuous : Continuous (fun v => (A.f v : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_iff_continuousAt.mpr
      (fun v => (A.grad_is_gradient v).continuousAt))
  have hlsc : LowerSemicontinuous A.theta := by
    rw [lowerSemicontinuous_iff_le_liminf]
    rw [show A.theta = (fun v => (A.f v : EReal)) + A.g from funext A.theta_eq]
    intro v
    exact (add_le_add (hcontinuous.lowerSemicontinuous.le_liminf v)
      (A.g_lowerSemicontinuous.le_liminf v)).trans EReal.le_liminf_add
  obtain ⟨φ, hφ, hzφ⟩ := hz
  have hz_le (ε : ℝ) (hε : 0 < ε) : A.theta z ≤ A.theta p + (ε : EReal) := by
    let C := {v : H | A.theta v ≤ A.theta p + (ε : EReal)}
    have hfinite : A.theta p + (ε : EReal) < ⊤ :=
      EReal.add_lt_top hpFinite.ne (EReal.coe_ne_top _)
    have hconv : Convex ℝ C := by
      intro a ha b hb r q hr hq hsum
      change A.theta a ≤ _ at ha
      change A.theta b ≤ _ at hb
      have haTop := ha.trans_lt hfinite
      have hbTop := hb.trans_lt hfinite
      have hcTop := generalized_fista_theta_segment_lt_top A a b r q hr hq hsum haTop hbTop
      have hc := generalized_fista_theta_segment_toReal A a b r q hr hq hsum haTop hbTop
      rw [← hcoe p hpFinite, ← EReal.coe_add, ← hcoe a haTop, EReal.coe_le_coe_iff] at ha
      rw [← hcoe p hpFinite, ← EReal.coe_add, ← hcoe b hbTop, EReal.coe_le_coe_iff] at hb
      have h := add_le_add (mul_le_mul_of_nonneg_left ha hr) (mul_le_mul_of_nonneg_left hb hq)
      rw [← add_mul, hsum, one_mul] at h
      change A.theta (r • a + q • b) ≤ _
      rw [← hcoe p hpFinite, ← EReal.coe_add, ← hcoe _ hcTop, EReal.coe_le_coe_iff]
      exact hc.trans h
    have hclosed : IsClosed C := hlsc.isClosed_preimage _
    have hweakClosed := (isClosed_iff_weak_image_isClosed_of_convex hconv).1 hclosed
    have hmem : ∀ᶠ n in atTop, toWeakSpace ℝ H (x (φ n)) ∈ toWeakSpace ℝ H '' C := by
      filter_upwards [hφ.tendsto_atTop.eventually (hobjective ε hε)] with n hn
      exact ⟨x (φ n), hn, rfl⟩
    obtain ⟨w, hw, heq⟩ := hweakClosed.mem_of_tendsto hzφ hmem
    have : w = z := (toWeakSpace ℝ H).injective heq
    subst w
    exact hw
  have hzTop : A.theta z < ⊤ :=
    (hz_le 1 zero_lt_one).trans_lt (EReal.add_lt_top hpFinite.ne (EReal.coe_ne_top _))
  have hreal : (A.theta z).toReal ≤ (A.theta p).toReal := by
    by_contra h
    push Not at h
    let ε := ((A.theta z).toReal - (A.theta p).toReal) / 2
    have hb := hz_le ε (by dsimp [ε]; linarith)
    rw [← hcoe z hzTop, ← hcoe p hpFinite, ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
    dsimp [ε] at hb
    linarith
  intro v hv
  have hle : A.theta z ≤ A.theta p := by
    rw [← hcoe z hzTop, ← hcoe p hpFinite, EReal.coe_le_coe_iff]
    exact hreal
  exact hle.trans (hp hv)

set_option maxHeartbeats 450000 in
/-- The external generalized-FISTA rate, increment, and weak-limit conclusions. -/
theorem generalized_fista_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : CompositeAssumption H) (α s : ℝ) (x y : ℕ → H) (xStar : H)
    (hs : 0 < s) (hFISTA : IsGeneralizedFISTA A α s x y hs) (hα : 3 ≤ α)
    (hsL : s * A.L ≤ 1)
    (hmin : IsMinOn A.theta Set.univ xStar) :
    (∃ C : ℝ, ∀ᶠ k in Filter.atTop,
      A.theta (x k) ≤ A.theta xStar + (C / ((k : ℝ) ^ 2) : ℝ)) ∧
    (α > 3 →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        A.theta (x k) ≤ A.theta xStar + (ε / ((k : ℝ) ^ 2) : ℝ)) ∧
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖)
        (fun k => 1 / (k : ℝ)) ∧
      ∃ xLimit : H, IsMinOn A.theta Set.univ xLimit ∧
        Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xLimit))) := by
  have hthetaStar : A.theta xStar < ⊤ :=
    generalized_fista_minimizer_lt_top A hmin
  have hstep_one := generalized_fista_step A α s x y hs hFISTA 1 (by omega)
  rcases hstep_one with ⟨hy_one, hx_two_prox⟩
  have htheta_two : A.theta (x 2) < ⊤ := by
    simpa using
      (generalized_fista_proximal_value_lt_top A hs hx_two_prox hthetaStar)
  have htheta_tail : ∀ k : ℕ, 2 ≤ k → A.theta (x k) < ⊤ := by
    intro k hk
    have hk' : 1 ≤ k - 1 := by omega
    rcases generalized_fista_step A α s x y hs hFISTA (k - 1) hk' with
      ⟨_, hxk⟩
    have hsub : k - 1 + 1 = k := by omega
    rw [← hsub]
    exact generalized_fista_proximal_value_lt_top A hs hxk hthetaStar
  have hthree_point_strong : ∀ k : ℕ, 1 ≤ k → ∀ {z : H}, A.theta z < ⊤ →
      (A.theta (x (k + 1))).toReal - (A.theta z).toReal ≤
        (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2) / (2 * s) -
          ((1 - s * A.L) / (2 * s)) * ‖x (k + 1) - y k‖ ^ 2 := by
    intro k hk z hzTop
    rcases generalized_fista_step A α s x y hs hFISTA k hk with ⟨_, hxk⟩
    have hpTop : A.theta (x (k + 1)) < ⊤ :=
      generalized_fista_proximal_value_lt_top A hs hxk hthetaStar
    exact generalized_fista_three_point_strong A hs A.L_nonneg hxk hpTop hzTop
  -- On the finite tail the extended-real minimality inequality can be read
  -- as an ordinary nonnegative real objective gap.
  let gap : ℕ → ℝ := fun k => (A.theta (x k)).toReal - (A.theta xStar).toReal
  have hgap_nonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ gap k := by
    intro k hk
    have hmin_k : A.theta xStar ≤ A.theta (x k) := hmin (Set.mem_univ _)
    have hthetaStar_bot : A.theta xStar ≠ ⊥ :=
      generalized_fista_theta_ne_bot A xStar
    have htheta_k_top : A.theta (x k) ≠ ⊤ := ne_of_lt (htheta_tail k hk)
    have hreal : (A.theta xStar).toReal ≤ (A.theta (x k)).toReal :=
      EReal.toReal_le_toReal hmin_k hthetaStar_bot htheta_k_top
    dsimp [gap]
    linarith
  let t : ℕ → ℝ := fun k => ((k : ℝ) - 1) / (α - 1)
  let u (p : H) (k : ℕ) : H := x (k - 1) - p + t k • (x k - x (k - 1))
  let energyAt (p : H) (k : ℕ) : ℝ := 2 * s * t k ^ 2 * gap k + ‖u p k‖ ^ 2
  let energy := energyAt xStar
  have hden : 0 < α - 1 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (α + 1)
  let N := max 2 M
  have htail (k : ℕ) (hk : N ≤ k) : 2 ≤ k ∧ α - 1 ≤ (k : ℝ) := by
    have hMk : M ≤ k := (le_max_right 2 M).trans hk
    exact ⟨(le_max_left 2 M).trans hk, (by linarith : α - 1 ≤ α + 1).trans
      (hM.trans (by exact_mod_cast hMk))⟩
  have henergyAt (p : H) (hp : IsMinOn A.theta Set.univ p) (k : ℕ) (hk : N ≤ k) :
      energyAt p (k + 1) + 2 * s * (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) * gap k ≤
        energyAt p k := by
    obtain ⟨hk2, hkt⟩ := htail k hk
    have hpEq : A.theta p = A.theta xStar :=
      le_antisymm (hp (Set.mem_univ xStar)) (hmin (Set.mem_univ p))
    have hpFinite : A.theta p < ⊤ := hpEq ▸ hthetaStar
    have hk1 : 1 ≤ k := by omega
    obtain ⟨ht, _, htime, _⟩ := generalized_fista_time_scale_identities α hα k hk1
    change 0 < t (k + 1) at ht
    change t k ^ 2 - t (k + 1) * (t (k + 1) - 1) =
      ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 at htime
    let z : H := (1 - 1 / t (k + 1)) • x k + (1 / t (k + 1)) • p
    have ht_eq : t (k + 1) = (k : ℝ) / (α - 1) := by simp [t]
    have htone : 1 ≤ t (k + 1) := by
      rw [ht_eq]
      exact (le_div_iff₀ hden).2 (by simpa only [one_mul] using hkt)
    have ha : 0 ≤ 1 - 1 / t (k + 1) := by
      rw [sub_nonneg]
      simpa using one_div_le_one_div_of_le zero_lt_one htone
    have hz : A.theta z < ⊤ :=
      generalized_fista_theta_segment_lt_top A (x k) p
        (1 - 1 / t (k + 1)) (1 / t (k + 1)) ha (by positivity) (by ring)
        (htheta_tail k hk2) hpFinite
    have hconv := generalized_fista_theta_segment_toReal A (x k) p
      (1 - 1 / t (k + 1)) (1 / t (k + 1)) ha (by positivity) (by ring)
      (htheta_tail k hk2) hpFinite
    change (A.theta z).toReal ≤ _ at hconv
    rw [hpEq] at hconv
    have hstep := hthree_point_strong k hk1 hz
    have hres : 0 ≤ ((1 - s * A.L) / (2 * s)) * ‖x (k + 1) - y k‖ ^ 2 :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hsL) (by positivity)) (sq_nonneg _)
    obtain ⟨hOld, hNext⟩ := generalized_fista_energy_coordinates A α s x y p
      hs hFISTA hα k hk1
    change t (k + 1) • (z - y k) = -u p k at hOld
    have hNext' : t (k + 1) • (z - x (k + 1)) = -u p (k + 1) := by
      simpa [u, t, z] using hNext
    have hsquare (v q : H) (hv : t (k + 1) • v = -q) :
        t (k + 1) ^ 2 * ‖v‖ ^ 2 = ‖q‖ ^ 2 := by
      have hn := congrArg norm hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_neg] at hn
      rw [← hn]
      ring
    have hOldSq := hsquare _ _ hOld
    have hNextSq := hsquare _ _ hNext'
    have hgapStep : gap (k + 1) - (1 - 1 / t (k + 1)) * gap k ≤
      (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2) / (2 * s) := by
      dsimp [gap]
      linarith only [hstep, hres, hconv]
    have hscaled := mul_le_mul_of_nonneg_left hgapStep
      (show 0 ≤ 2 * s * t (k + 1) ^ 2 by positivity)
    have hcancel (r : ℝ) : (2 * s * t (k + 1) ^ 2) * (r / (2 * s)) =
        t (k + 1) ^ 2 * r := by
      field_simp [hs.ne']
    rw [hcancel, mul_sub (t (k + 1) ^ 2), hOldSq, hNextSq] at hscaled
    have htweight : t (k + 1) ^ 2 * (1 - 1 / t (k + 1)) =
        t (k + 1) * (t (k + 1) - 1) := by
      field_simp [ht.ne']
    have hrewrite : 2 * s * t (k + 1) ^ 2 *
        (gap (k + 1) - (1 - 1 / t (k + 1)) * gap k) =
        2 * s * t (k + 1) ^ 2 * gap (k + 1) -
          2 * s * (t k ^ 2 - ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) * gap k := by
      rw [mul_sub, show t k ^ 2 - ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 =
        t (k + 1) * (t (k + 1) - 1) by linarith only [htime], ← htweight]
      ring
    rw [hrewrite] at hscaled
    dsimp only [energyAt]
    linarith only [hscaled]
  have hmonoAt (p : H) (hp : IsMinOn A.theta Set.univ p) (k : ℕ) (hk : N ≤ k) :
      energyAt p (k + 1) ≤ energyAt p k := by
    have hco : 0 ≤ ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 :=
      div_nonneg (by have := sub_nonneg.mpr hα; positivity) (sq_nonneg _)
    have hrem : 0 ≤ 2 * s * (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) * gap k :=
      mul_nonneg (mul_nonneg (by positivity) hco) (hgap_nonneg k (htail k hk).1)
    linarith only [henergyAt p hp k hk, hrem]
  have hbounded (k : ℕ) (hk : N ≤ k) : energy k ≤ energy N := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hmonoAt xStar hmin k hk).trans ih
  refine ⟨⟨4 * (α - 1) ^ 2 * energy N / (2 * s), ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop N] with k hk
    have hk2 : 2 ≤ k := (htail k hk).1
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hgap0 := hgap_nonneg k hk2
    have hweight : (k : ℝ) ^ 2 / 4 ≤ ((k : ℝ) - 1) ^ 2 := by
      nlinarith only [hkR, mul_nonneg (sub_nonneg.mpr hkR) (show 0 ≤ 3 * (k : ℝ) - 2 by linarith)]
    have hE : 2 * s * t k ^ 2 * gap k ≤ energy N := by
      dsimp only [energy, energyAt] at hbounded
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hbounded k hk)
    have hscaled := mul_le_mul_of_nonneg_right hE (sq_nonneg (α - 1))
    have hcancel : 2 * s * t k ^ 2 * gap k * (α - 1) ^ 2 =
        2 * s * (((k : ℝ) - 1) ^ 2 * gap k) := by
      dsimp [t]
      field_simp
    rw [hcancel] at hscaled
    have hweight' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hweight hgap0) (show 0 ≤ 2 * s by positivity)
    have hgapBound : gap k ≤
        (4 * (α - 1) ^ 2 * energy N / (2 * s)) / (k : ℝ) ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).2
      apply (le_div_iff₀ (by positivity : 0 < 2 * s)).2
      linarith only [hscaled, hweight']
    have hcoek := EReal.coe_toReal (ne_of_lt (htheta_tail k hk2))
      (generalized_fista_theta_ne_bot A (x k))
    have hcoes := EReal.coe_toReal (ne_of_lt hthetaStar)
      (generalized_fista_theta_ne_bot A xStar)
    rw [← hcoek, ← hcoes, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp [gap] at hgapBound
    linarith only [hgapBound]
  · intro hα'
    let d := 2 * s * ((α - 3) / (α - 1) ^ 2)
    have hd : 0 < d :=
      mul_pos (by positivity) (div_pos (sub_pos.mpr hα') (by positivity))
    have henergy0 (k : ℕ) (hk : N ≤ k) : 0 ≤ energy k := by
      dsimp only [energy, energyAt]
      exact add_nonneg (mul_nonneg (by positivity) (hgap_nonneg k (htail k hk).1)) (sq_nonneg _)
    have hdrop (k : ℕ) (hk : N ≤ k) :
        energy (k + 1) + d * ((k : ℝ) * gap k) ≤ energy k := by
      have hsplit : 2 * s * (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) * gap k =
          d * ((k : ℝ) * gap k) + (2 * s / (α - 1) ^ 2) * gap k := by
        dsimp [d]
        ring
      have h := henergyAt xStar hmin k hk
      change energy (k + 1) + _ ≤ energy k at h
      rw [hsplit] at h
      have hrem := mul_nonneg (show 0 ≤ 2 * s / (α - 1) ^ 2 by positivity)
        (hgap_nonneg k (htail k hk).1)
      linarith only [h, hrem]
    have hsum (n : ℕ) :
        energy (N + n) + d * (∑ j ∈ Finset.range n, ((N + j : ℕ) : ℝ) * gap (N + j)) ≤
          energy N := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hdrop (N + n) (by omega)
        rw [Finset.sum_range_succ, mul_add, Nat.add_succ]
        linarith only [ih, hstep]
    have hweighted : Summable (fun j : ℕ => ((N + j : ℕ) : ℝ) * gap (N + j)) := by
      apply summable_of_sum_range_le (c := energy N / d)
      · intro j
        exact mul_nonneg (Nat.cast_nonneg _) (hgap_nonneg _ (htail (N + j) (by omega)).1)
      · intro n
        apply (le_div_iff₀ hd).2
        have h := hsum n
        have h0 := henergy0 (N + n) (by omega)
        linarith only [h, h0]
    let v : ℕ → ℝ := fun k => ‖x k - x (k - 1)‖ ^ 2
    let F : ℕ → ℝ := fun k => ((k : ℝ) - 1) ^ 2 * (2 * s * gap k + v k)
    have hv (k : ℕ) : 0 ≤ v k := sq_nonneg _
    have hF0 (k : ℕ) (hk : N ≤ k) : 0 ≤ F k :=
      mul_nonneg (sq_nonneg _) (add_nonneg
        (mul_nonneg (by positivity) (hgap_nonneg k (htail k hk).1)) (hv k))
    have hkin (k : ℕ) (hk : N ≤ k) :
        F (k + 1) + (α - 1) * ((k : ℝ) * v k) ≤ F k + 4 * s * ((k : ℝ) * gap k) := by
      have hk2 := (htail k hk).1
      have hk1 : 1 ≤ k := by omega
      have hMk : M ≤ k := (le_max_right 2 M).trans hk
      have hαk : α + 1 ≤ (k : ℝ) := hM.trans (by exact_mod_cast hMk)
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hy := (generalized_fista_step A α s x y hs hFISTA k hk1).1
      have hnorm : ‖x k - y k‖ ^ 2 = (1 - α / (k : ℝ)) ^ 2 * v k := by
        rw [hy, show x k - (x k + (1 - α / (k : ℝ)) • (x k - x (k - 1))) =
          -((1 - α / (k : ℝ)) • (x k - x (k - 1))) by abel]
        rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hnorm' : ‖x k - x (k + 1)‖ ^ 2 = v (k + 1) := by
        dsimp only [v]
        rw [Nat.add_sub_cancel, norm_sub_rev (x k)]
      have hres : 0 ≤ ((1 - s * A.L) / (2 * s)) * ‖x (k + 1) - y k‖ ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hsL) (by positivity)) (sq_nonneg _)
      have hraw := hthree_point_strong k hk1 (htheta_tail k hk2)
      rw [hnorm, hnorm'] at hraw
      have hraw' : gap (k + 1) - gap k ≤
          ((1 - α / (k : ℝ)) ^ 2 * v k - v (k + 1)) / (2 * s) := by
        dsimp only [gap]
        linarith only [hres, hraw]
      have hcleared := (le_div_iff₀ (show 0 < 2 * s by positivity)).1 hraw'
      have hstep : 2 * s * gap (k + 1) + v (k + 1) ≤
          2 * s * gap k + (1 - α / (k : ℝ)) ^ 2 * v k := by
        linarith only [hcleared]
      have hscaled := mul_le_mul_of_nonneg_left hstep (sq_nonneg (k : ℝ))
      have hleft : (k : ℝ) ^ 2 * (2 * s * gap (k + 1) + v (k + 1)) = F (k + 1) := by
        simp [F]
      have hmomentum : (k : ℝ) ^ 2 * (1 - α / (k : ℝ)) ^ 2 = ((k : ℝ) - α) ^ 2 := by
        field_simp [hkpos.ne'] <;> ring
      rw [hleft, mul_add] at hscaled
      simp only [← mul_assoc, hmomentum] at hscaled
      have hvCoeff : ((k : ℝ) - α) ^ 2 + (α - 1) * (k : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (by linarith : 1 ≤ α))
          (show 0 ≤ (k : ℝ) - α - 1 by linarith)]
      have hvScaled := mul_le_mul_of_nonneg_right hvCoeff (hv k)
      have hgapScaled := mul_nonneg (show 0 ≤ 2 * s by positivity) (hgap_nonneg k hk2)
      dsimp only [F]
      linarith only [hscaled, hvScaled, hgapScaled]
    have hkin_sum (n : ℕ) :
        F (N + n) + (α - 1) * (∑ j ∈ Finset.range n, ((N + j : ℕ) : ℝ) * v (N + j)) ≤
          F N + 4 * s * (∑ j ∈ Finset.range n, ((N + j : ℕ) : ℝ) * gap (N + j)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := hkin (N + n) (by omega)
        simp only [Finset.sum_range_succ, mul_add, Nat.add_succ]
        linarith only [ih, hstep]
    let error : ℕ → ℝ := fun j => 4 * s * (((N + j : ℕ) : ℝ) * gap (N + j))
    have he (j : ℕ) : 0 ≤ error j := by
      dsimp [error]
      exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
        (hgap_nonneg _ (htail (N + j) (by omega)).1))
    have heSum : Summable error := hweighted.mul_left _
    have hkin_weighted : Summable (fun j : ℕ => ((N + j : ℕ) : ℝ) * v (N + j)) := by
      apply summable_of_sum_range_le (c := (F N + ∑' j, error j) / (α - 1))
      · intro j
        exact mul_nonneg (Nat.cast_nonneg _) (hv _)
      · intro n
        apply (le_div_iff₀ hden).2
        have h := hkin_sum n
        have hsum_e := heSum.sum_le_tsum (Finset.range n) (fun j _ => he j)
        simp only [error, ← Finset.mul_sum] at hsum_e
        linarith only [h, hsum_e, hF0 (N + n) (by omega)]
    have hdiv : Summable (fun j : ℕ => F (N + j) / ((N + j : ℕ) : ℝ)) := by
      have hmajor := (hweighted.mul_left (2 * s)).add hkin_weighted
      refine hmajor.of_nonneg_of_le (fun j => div_nonneg (hF0 _ (by omega)) (Nat.cast_nonneg _)) ?_
      intro j
      let k : ℕ := N + j
      have hk : N ≤ k := by dsimp [k]; omega
      have hk2 := (htail k hk).1
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      change F k / (k : ℝ) ≤ 2 * s * ((k : ℝ) * gap k) + (k : ℝ) * v k
      apply (div_le_iff₀ (show 0 < (k : ℝ) by linarith)).2
      have hcoef : ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hnonneg : 0 ≤ 2 * s * gap k + v k :=
        add_nonneg (mul_nonneg (by positivity) (hgap_nonneg k hk2)) (hv k)
      have h := mul_le_mul_of_nonneg_right hcoef hnonneg
      dsimp only [F]
      linarith only [h]
    have hF_lim : Tendsto F atTop (nhds 0) := by
      apply (tendsto_add_atTop_iff_nat N).1
      rw [show (fun j => F (j + N)) = (fun j => F (N + j)) by
        funext j; rw [Nat.add_comm]]
      apply generalized_fista_kinetic_tendsto_zero N (fun j => F (N + j)) error
        (fun j => hF0 _ (by omega)) he heSum ?_ hdiv
      intro j
      have hk : N ≤ N + j := by omega
      have h := hkin (N + j) hk
      have hinc : 0 ≤ (α - 1) * (((N + j : ℕ) : ℝ) * v (N + j)) :=
        mul_nonneg hden.le (mul_nonneg (Nat.cast_nonneg _) (hv _))
      dsimp only [error]
      rw [Nat.add_succ]
      linarith only [h, hinc]
    have hscale (k : ℕ) (hk : N ≤ k) :
        (k : ℝ) ^ 2 * gap k ≤ 4 / (2 * s) * F k ∧
          (k : ℝ) ^ 2 * v k ≤ 4 * F k := by
      have hk2 := (htail k hk).1
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hcoef : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hkR)
          (show 0 ≤ 3 * (k : ℝ) - 2 by linarith)]
      have hgap := hgap_nonneg k hk2
      have hgapScaled := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ 2 * s * gap k from mul_nonneg (by positivity) hgap)
      have hvScaled := mul_le_mul_of_nonneg_right hcoef (hv k)
      have hposV := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hv k)
      have hposGap := mul_nonneg (sq_nonneg ((k : ℝ) - 1))
        (show 0 ≤ 2 * s * gap k from mul_nonneg (by positivity) hgap)
      constructor
      · rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (show 0 < 2 * s by positivity)).2
        dsimp only [F]
        linarith only [hgapScaled, hposV]
      · dsimp only [F]
        linarith only [hvScaled, hposGap]
    have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ k in atTop,
        A.theta (x k) ≤ A.theta xStar + (ε / ((k : ℝ) ^ 2) : ℝ) := by
      filter_upwards [hF_lim.eventually (gt_mem_nhds (show 0 < ε * (2 * s) / 4 by positivity)),
        eventually_ge_atTop N] with k hFk hk
      have hk2 := (htail k hk).1
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h := (hscale k hk).1
      have hscaled := mul_lt_mul_of_pos_left hFk (show 0 < 4 / (2 * s) by positivity)
      have hcancel : 4 / (2 * s) * (ε * (2 * s) / 4) = ε := by field_simp [hs.ne']
      rw [hcancel] at hscaled
      have hgap : gap k ≤ ε / (k : ℝ) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hkpos)).2 (by linarith only [h, hscaled])
      rw [← EReal.coe_toReal (ne_of_lt (htheta_tail k hk2))
          (generalized_fista_theta_ne_bot A (x k)),
        ← EReal.coe_toReal (ne_of_lt hthetaStar) (generalized_fista_theta_ne_bot A xStar),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp only [gap] at hgap
      linarith only [hgap]
    refine ⟨hsmall, ?_, ?_⟩
    · apply Asymptotics.isLittleO_iff.2
      intro ε hε
      filter_upwards [hF_lim.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 4 by positivity)),
        eventually_ge_atTop N] with k hFk hk
      have hk2 := (htail k hk).1
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h := (hscale k hk).2
      have hsquared : ((k : ℝ) * ‖x k - x (k - 1)‖) ^ 2 ≤ ε ^ 2 := by
        rw [mul_pow]
        change (k : ℝ) ^ 2 * v k ≤ ε ^ 2
        linarith only [h, hFk]
      have hprod :=
        (sq_le_sq₀ (mul_nonneg hkpos.le (norm_nonneg _)) hε.le).1 hsquared
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
      rw [mul_one_div]
      exact (le_div_iff₀ hkpos).2 (by simpa only [mul_comm] using hprod)
    · let C := {p : H | IsMinOn A.theta Set.univ p}
      refine opial_lemma (C := C) ⟨xStar, hmin⟩ x ?_ ?_
      · intro p hp
        have hlocal : Antitone (fun j => energyAt p (N + j)) := by
          apply antitone_nat_of_succ_le
          intro j
          rw [Nat.add_succ]
          exact hmonoAt p hp _ (by omega)
        have hbelow : BddBelow (Set.range (fun j => energyAt p (N + j))) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨j, rfl⟩
          dsimp only [energyAt]
          exact add_nonneg (mul_nonneg (by positivity)
            (hgap_nonneg _ (htail (N + j) (by omega)).1)) (sq_nonneg _)
        let ℓ := ⨅ j, energyAt p (N + j)
        have hElim : Tendsto (energyAt p) atTop (nhds ℓ) := by
          apply (tendsto_add_atTop_iff_nat N).1
          rw [show (fun j => energyAt p (j + N)) = (fun j => energyAt p (N + j)) by
            funext j; rw [Nat.add_comm]]
          exact tendsto_atTop_ciInf hlocal hbelow
        have hgapLim : Tendsto (fun k => 2 * s * t k ^ 2 * gap k) atTop (nhds 0) := by
          have hupper : Tendsto (fun k => 4 * F k) atTop (nhds 0) := by
            simpa only [mul_zero] using tendsto_const_nhds.mul hF_lim
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          · filter_upwards [eventually_ge_atTop N] with k hk
            exact mul_nonneg (by positivity) (hgap_nonneg _ (htail k hk).1)
          · filter_upwards [eventually_ge_atTop N] with k hk
            have hden' : 1 ≤ α - 1 := by linarith
            have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (htail k hk).1
            have ht0 : 0 ≤ t k := div_nonneg (by linarith) hden.le
            have htk : t k ≤ (k : ℝ) - 1 := div_le_self (by linarith) hden'
            have htSq := (sq_le_sq₀ ht0 (by linarith)).2 htk
            have hg := hgap_nonneg _ (htail k hk).1
            have h := mul_le_mul_of_nonneg_right htSq
              (show 0 ≤ 2 * s * gap k by exact mul_nonneg (by positivity) hg)
            have hcomp := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hv k)
            have hFk := hF0 k hk
            dsimp only [F] at hFk ⊢
            linarith only [h, hcomp, hFk]
        have hcoordLim : Tendsto (fun k => ‖u p k‖) atTop (nhds (Real.sqrt ℓ)) := by
          have h := hElim.sub hgapLim
          have hsq : (fun k => energyAt p k - 2 * s * t k ^ 2 * gap k) =
              (fun k => ‖u p k‖ ^ 2) := by
            funext k
            simp [energyAt]
          rw [hsq, sub_zero] at h
          have hsqrt := (Real.continuous_sqrt.continuousAt (x := ℓ)).tendsto.comp h
          change Tendsto (fun k => Real.sqrt (‖u p k‖ ^ 2)) atTop (nhds (Real.sqrt ℓ)) at hsqrt
          rwa [show (fun k => Real.sqrt (‖u p k‖ ^ 2)) = (fun k => ‖u p k‖) from
            funext fun k => Real.sqrt_sq (norm_nonneg (u p k))] at hsqrt
        let δ : ℕ → ℝ := fun k => ‖u p k - (x k - p)‖
        have hδlim : Tendsto δ atTop (nhds 0) := by
          have hupper : Tendsto (fun k => 4 * F k) atTop (nhds 0) := by
            simpa only [mul_zero] using tendsto_const_nhds.mul hF_lim
          have hsquare : Tendsto (fun k => δ k ^ 2) atTop (nhds 0) := by
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
            · exact Eventually.of_forall fun k => sq_nonneg _
            · filter_upwards [eventually_ge_atTop N] with k hk
              have hMk : M ≤ k := (le_max_right 2 M).trans hk
              have hαk : α + 1 ≤ (k : ℝ) := hM.trans (by exact_mod_cast hMk)
              have hkR : (2 : ℝ) ≤ k := by exact_mod_cast (htail k hk).1
              have htlow : 1 ≤ t k := (le_div_iff₀ hden).2 (by linarith)
              have htup : t k ≤ (k : ℝ) - 1 := div_le_self (by linarith) (by linarith)
              have hcoef : (t k - 1) ^ 2 ≤ (k : ℝ) ^ 2 :=
                (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)
              have hcoord : u p k - (x k - p) = (t k - 1) • (x k - x (k - 1)) := by
                dsimp only [u]
                module
              change ‖u p k - (x k - p)‖ ^ 2 ≤ _
              rw [hcoord, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
              exact (mul_le_mul_of_nonneg_right hcoef (hv k)).trans (hscale k hk).2
          have hsqrt := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hsquare
          change Tendsto (fun k => Real.sqrt (δ k ^ 2)) atTop (nhds (Real.sqrt 0)) at hsqrt
          rwa [show (fun k => Real.sqrt (δ k ^ 2)) = δ from
            funext fun k => Real.sqrt_sq (norm_nonneg (u p k - (x k - p))),
            Real.sqrt_zero] at hsqrt
        refine ⟨Real.sqrt ℓ, ?_⟩
        have hlo : Tendsto (fun k => ‖u p k‖ - δ k) atTop (nhds (Real.sqrt ℓ)) := by
          simpa only [sub_zero] using hcoordLim.sub hδlim
        have hhi : Tendsto (fun k => ‖u p k‖ + δ k) atTop (nhds (Real.sqrt ℓ)) := by
          simpa only [add_zero] using hcoordLim.add hδlim
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        · exact Eventually.of_forall fun k => by
            have h := norm_sub_norm_le (u p k) (x k - p)
            change ‖u p k‖ - δ k ≤ ‖x k - p‖
            have h' : ‖u p k‖ - ‖x k - p‖ ≤ δ k := h
            linarith only [h']
        · exact Eventually.of_forall fun k => by
            have h := norm_sub_norm_le (x k - p) (u p k)
            rw [norm_sub_rev (x k - p)] at h
            change ‖x k - p‖ ≤ ‖u p k‖ + δ k
            have h' : ‖x k - p‖ - ‖u p k‖ ≤ δ k := h
            linarith only [h']
      · intro z hz
        apply generalized_fista_weak_cluster_is_minimizer A x hmin ?_ hz
        intro ε hε
        filter_upwards [hsmall ε hε, eventually_ge_atTop 1] with k hk hk1
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hsq : 1 ≤ (k : ℝ) ^ 2 := by nlinarith
        have hbound : ε / (k : ℝ) ^ 2 ≤ ε := div_le_self hε.le hsq
        exact hk.trans (add_le_add_right (EReal.coe_le_coe_iff.mpr hbound) _)
