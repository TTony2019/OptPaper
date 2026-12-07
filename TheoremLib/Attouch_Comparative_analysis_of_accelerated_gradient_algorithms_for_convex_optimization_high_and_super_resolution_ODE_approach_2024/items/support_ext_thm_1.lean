import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_def_3

/-! Namespaced reuse of the verified ext_thm_1 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/- EXTERNAL DEPENDENCY: Theorem 2.1
   Source: Attouch, Chbani, Peypouquet, and Redont (2018); Attouch and Peypouquet (2016); Chambolle and Dossal (2015).
   Status: proof not available — provide referenced paper MD to fill.
   To resolve: place the referenced paper in todo/ and re-run the pipeline.
-/
/-- The cited NAG Lyapunov theorem, including rates and weak convergence. -/
private theorem nag_convex_supporting_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z) (u z : H) :
    f z ≥ f u + inner ℝ (grad u) (z - u) := by
  let g : ℝ → ℝ := fun t => f (u + t • (z - u))
  have hgconvex : ConvexOn ℝ Set.univ g := by
    simpa only [g, AffineMap.coe_lineMap, Set.preimage_univ, Function.comp_apply,
      AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_comm] using
      hconvex.comp_affineMap (AffineMap.lineMap u z)
  have hgderiv : HasDerivAt g (inner ℝ (grad u) (z - u)) 0 := by
    have hline : HasFDerivAt (fun t : ℝ => u + t • (z - u))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (z - u)) 0 := by
      fun_prop
    have hu : HasFDerivAt f (innerSL ℝ (grad u))
        (u + (0 : ℝ) • (z - u)) := by
      convert hgrad_is_gradient u using 1 <;> simp
    convert (hu.comp 0 hline).hasDerivAt using 1 <;> simp
  have hslope := hgconvex.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hgderiv
  simp [g, slope] at hslope
  linarith

private theorem nag_gradient_lipschitz {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (L : ℝ) (grad : H → H)
    (hgrad : LipschitzWith (Real.toNNReal L) grad) (hL : 0 ≤ L) (u v : H) :
    ‖grad u - grad v‖ ≤ L * ‖u - v‖ := by
  simpa only [dist_eq_norm_sub, Real.coe_toNNReal L hL] using hgrad.dist_le_mul u v

private theorem nag_gradient_update {H : Type*} [AddCommGroup H] [Module ℝ H]
    (s : ℝ) (grad : H → H) (u xNext : H) (hnext : xNext = u - s • grad u) :
    s • grad u = u - xNext := by
  rw [hnext]
  abel

/-- The standard descent estimate obtained by integrating the Lipschitz
gradient bound along the segment from `a` to `b`. -/
private theorem nag_phi_descent_of_lipschitz_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hgrad : ∀ u, HasFDerivAt f (innerSL ℝ (grad u)) u)
    (hlip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖) (a b : H) :
    f b ≤ f a + inner ℝ (grad a) (b - a) + (L / 2) * ‖b - a‖ ^ 2 := by
  let d : H := b - a
  let g : ℝ → ℝ := fun t => f (a + t • d)
  let q : ℝ → ℝ := fun t => g t - t * inner ℝ (grad a) d -
    (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hgderiv (t : ℝ) : HasDerivAt g (inner ℝ (grad (a + t • d)) d) t := by
    have hline : HasFDerivAt (fun r : ℝ => a + r • d)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) t := by
      fun_prop
    convert ((hgrad (a + t • d)).comp t hline).hasDerivAt using 1 <;> simp
  have hqderiv (t : ℝ) : HasDerivAt q
      (inner ℝ (grad (a + t • d)) d - inner ℝ (grad a) d - L * t * ‖d‖ ^ 2) t := by
    change HasDerivAt (fun r => g r - r * inner ℝ (grad a) d -
      (L / 2) * r ^ 2 * ‖d‖ ^ 2) _ t
    convert ((hgderiv t).sub ((hasDerivAt_id t).mul_const (inner ℝ (grad a) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2)) using 1
    · ext r
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp [id]
      ring
  have hqbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv q t ≤ 0 := by
    intro t ht
    rw [(hqderiv t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have hnorm : 0 ≤ ‖d‖ := norm_nonneg _
    have hl := hlip (a + t • d) a
    have hdist : ‖(a + t • d) - a‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdist] at hl
    calc
      inner ℝ (grad (a + t • d)) d - inner ℝ (grad a) d - L * t * ‖d‖ ^ 2
          ≤ ‖grad (a + t • d) - grad a‖ * ‖d‖ - L * t * ‖d‖ ^ 2 := by
            rw [← inner_sub_left]
            gcongr
            exact real_inner_le_norm _ _
      _ ≤ 0 := by nlinarith
  have hq := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hqderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hqderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht => hqbound t (interior_subset ht)) 0 (by simp) 1 (by simp) (by linarith)
  dsimp [q, g, d] at hq
  norm_num at hq
  linarith

/-- A gradient step satisfies the usual three-point descent inequality. -/
private theorem nag_gradient_step_three_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L s : ℝ)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ u, HasFDerivAt f (innerSL ℝ (grad u)) u)
    (hlip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hs : 0 < s) (y xNext : H) (hnext : xNext = y - s • grad y) (z : H) :
    f xNext - f z ≤ (1 / (2 * s)) *
      (‖z - y‖ ^ 2 - ‖z - xNext‖ ^ 2 - (1 - s * L) * ‖xNext - y‖ ^ 2) := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hdesc := nag_phi_descent_of_lipschitz_gradient f grad L hgrad hlip y xNext
  have hsupport := nag_convex_supporting_gradient f grad hconvex hgrad y z
  have hmain : f xNext - f z ≤
      inner ℝ (grad y) (xNext - z) + (L / 2) * ‖xNext - y‖ ^ 2 := by
    rw [show xNext - z = (xNext - y) - (z - y) by abel, inner_sub_right]
    linarith
  have hupdate : s • grad y = y - xNext := nag_gradient_update s grad y xNext hnext
  have hgrad_eq : grad y = (1 / s) • (y - xNext) := by
    calc
      grad y = (1 / s) • (s • grad y) := by
        rw [← mul_smul]
        rw [show (1 / s : ℝ) * s = 1 by field_simp, one_smul]
      _ = (1 / s) • (y - xNext) := by rw [hupdate]
  have hid : (1 / (2 * s)) *
      (‖z - y‖ ^ 2 - ‖z - xNext‖ ^ 2 - (1 - s * L) * ‖xNext - y‖ ^ 2) =
      inner ℝ (grad y) (xNext - z) + (L / 2) * ‖xNext - y‖ ^ 2 := by
    rw [hgrad_eq]
    have hinner : inner ℝ (z - xNext) (xNext - y) =
        inner ℝ (y - xNext) (xNext - z) := by
      rw [show y - xNext = -(xNext - y) by abel,
        show xNext - z = -(z - xNext) by abel, inner_neg_left, inner_neg_right]
      rw [real_inner_comm]
      simp
    rw [show z - y = (z - xNext) + (xNext - y) by abel, norm_add_sq_real,
      inner_smul_left, hinner]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hsne]
    ring
  rw [hid]
  exact hmain

/-- Elementary identities for the time scale used by `NAG_α`.  Keeping these
separate prevents the Lyapunov calculation from repeatedly clearing the same
nonzero denominator. -/
private theorem nag_time_scale_identities (α : ℝ) (hα : 3 ≤ α) (k : ℕ)
    (hk : 1 ≤ k) :
    let t : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (α - 1)
    0 < t (k + 1) ∧
      t (k + 1) * (1 - α / (k : ℝ)) = t k - 1 ∧
      t k ^ 2 - t (k + 1) * (t (k + 1) - 1) =
        ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 ∧
      t (k + 1) * (t (k + 1) - 1) ≤ t k ^ 2 := by
  dsimp
  have hk0 : (0 : ℝ) < k := by
    exact_mod_cast (Nat.zero_lt_of_lt hk)
  have hden : 0 < α - 1 := by linarith
  have hden_ne : α - 1 ≠ 0 := ne_of_gt hden
  have hsucc : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by
    norm_num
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
    have hid : (((k : ℝ) - 1) / (α - 1)) ^ 2 -
        ((k : ℝ) / (α - 1)) * ((k : ℝ) / (α - 1) - 1) =
        ((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2 := by
      field_simp [hden_ne]
      ring
    rw [← sub_nonneg]
    rw [hid]
    have hnum : 0 ≤ (k : ℝ) * (α - 3) + 1 := by
      nlinarith
    exact div_nonneg hnum (sq_nonneg _)

/-- Squared norm is convex along a real line segment.  This is used for the
initial NAG steps, where the usual weighted objective comparison has a time
coefficient below one. -/
private theorem nag_norm_sq_convex_combo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖(1 - θ) • a + θ • b‖ ^ 2 ≤ (1 - θ) * ‖a‖ ^ 2 + θ * ‖b‖ ^ 2 := by
  have hleft : 0 ≤ 1 - θ := by linarith
  have hsum : 1 - θ + θ = 1 := by ring
  have hnorm : ‖(1 - θ) • a + θ • b‖ ≤ (1 - θ) * ‖a‖ + θ * ‖b‖ := by
    exact convexOn_univ_norm.2 (Set.mem_univ a) (Set.mem_univ b) hleft hθ0 hsum
  have hright : 0 ≤ (1 - θ) * ‖a‖ + θ * ‖b‖ := by positivity
  have hsq : ‖(1 - θ) • a + θ • b‖ ^ 2 ≤
      ((1 - θ) * ‖a‖ + θ * ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hright).2 hnorm
  calc
    ‖(1 - θ) • a + θ • b‖ ^ 2 ≤ ((1 - θ) * ‖a‖ + θ * ‖b‖) ^ 2 := hsq
    _ ≤ (1 - θ) * ‖a‖ ^ 2 + θ * ‖b‖ ^ 2 := by
      have hprod : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 hleft
      have hid : (1 - θ) * ‖a‖ ^ 2 + θ * ‖b‖ ^ 2 -
          ((1 - θ) * ‖a‖ + θ * ‖b‖) ^ 2 =
          θ * (1 - θ) * (‖a‖ - ‖b‖) ^ 2 := by ring
      rw [← sub_nonneg, hid]
      exact mul_nonneg hprod (sq_nonneg _)

/-- The exact variance identity behind the convexity estimate above.  The
residual is useful when the early NAG time weight is at most one. -/
theorem nag_norm_sq_convex_combo_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : H) (θ : ℝ) :
    (1 - θ) * ‖a‖ ^ 2 + θ * ‖b‖ ^ 2 =
      ‖(1 - θ) • a + θ • b‖ ^ 2 + θ * (1 - θ) * ‖a - b‖ ^ 2 := by
  have hnorm_smul_sq (c : ℝ) (v : H) : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [norm_add_sq_real, norm_sub_sq_real, inner_smul_left, inner_smul_right,
    hnorm_smul_sq, hnorm_smul_sq]
  simp only [starRingEnd_apply, star_trivial]
  rw [real_inner_comm b a]
  ring

/-- The NAG recurrence written in the energy-vector coordinates. -/
private theorem nag_energy_vector_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α s : ℝ) (f : H → ℝ)
    (x y : ℕ → H) (xStar : H)
    (hNAG : IsNAG α s f x y) (hα : 3 ≤ α) (k : ℕ) (hk : 1 ≤ k) :
    let t : ℕ → ℝ := fun n => ((n : ℝ) - 1) / (α - 1)
    x k - xStar + t (k + 1) • (x (k + 1) - x k) =
      x (k - 1) - xStar + t k • (x k - x (k - 1)) -
        t (k + 1) • (s • gradient f (y k)) := by
  dsimp
  have htime := nag_time_scale_identities α hα k hk
  dsimp at htime
  rcases htime with ⟨_, hmomentum, _, _⟩
  have hnag := (hNAG k hk).2
  have hy : y k - x k = (1 - α / (k : ℝ)) • (x k - x (k - 1)) := by
    rw [hnag.1]
    abel
  rw [hnag.2]
  rw [show y k - s • gradient f (y k) - x k =
    (y k - x k) - s • gradient f (y k) by abel]
  rw [hy]
  rw [smul_sub, smul_smul, hmomentum]
  module

/-- The coordinate expansion used by the finite-prefix energy calculation. -/
private theorem nag_prefix_coordinate_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (t : ℝ) (u d a : H) (ht : 0 < t)
    (hcoordinate : t • a = -u + d) :
    t ^ 2 * ‖a‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u d + ‖d‖ ^ 2 := by
  have hnorm : ‖-u + d‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u d + ‖d‖ ^ 2 := by
    rw [norm_add_sq_real, norm_neg, inner_neg_left]
    ring
  calc
    t ^ 2 * ‖a‖ ^ 2 = (|t| * ‖a‖) ^ 2 := by rw [abs_of_pos ht]; ring
    _ = ‖t • a‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖-u + d‖ ^ 2 := congrArg (fun v : H => ‖v‖ ^ 2) hcoordinate
    _ = ‖u‖ ^ 2 - 2 * inner ℝ u d + ‖d‖ ^ 2 := hnorm

/-- A three-point gradient estimate after multiplication by a positive time
coefficient.  Keeping this conversion separate makes the energy calculation
below purely scalar. -/
private theorem nag_weighted_three_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L s : ℝ)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ u, HasFDerivAt f (innerSL ℝ (grad u)) u)
    (hlip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hs : 0 < s) (y xNext z uOld uNext : H) (hnext : xNext = y - s • grad y)
    (t : ℝ) (ht : 0 < t) (hzOld : t • (z - y) = -uOld)
    (hzNext : t • (z - xNext) = -uNext) :
    t ^ 2 * (f xNext - f z) ≤ (1 / (2 * s)) *
      (‖uOld‖ ^ 2 - ‖uNext‖ ^ 2 - t ^ 2 * (1 - s * L) * ‖xNext - y‖ ^ 2) := by
  have hbase := nag_gradient_step_three_point f grad L s hconvex hgrad hlip hs
    y xNext hnext z
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hmul := mul_le_mul_of_nonneg_left hbase ht2
  have hOld : t ^ 2 * ‖z - y‖ ^ 2 = ‖uOld‖ ^ 2 := by
    have h := congrArg (fun v : H => ‖v‖ ^ 2) hzOld
    change ‖t • (z - y)‖ ^ 2 = ‖-uOld‖ ^ 2 at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_neg] at h
    nlinarith
  have hNext : t ^ 2 * ‖z - xNext‖ ^ 2 = ‖uNext‖ ^ 2 := by
    have h := congrArg (fun v : H => ‖v‖ ^ 2) hzNext
    change ‖t • (z - xNext)‖ ^ 2 = ‖-uNext‖ ^ 2 at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_neg] at h
    nlinarith
  calc
    t ^ 2 * (f xNext - f z) ≤ t ^ 2 * ((1 / (2 * s)) *
        (‖z - y‖ ^ 2 - ‖z - xNext‖ ^ 2 - (1 - s * L) * ‖xNext - y‖ ^ 2)) := hmul
    _ = (1 / (2 * s)) * (‖uOld‖ ^ 2 - ‖uNext‖ ^ 2 -
        t ^ 2 * (1 - s * L) * ‖xNext - y‖ ^ 2) := by rw [← hOld, ← hNext]; ring

/-- A summable error in scalar descent can absorb a nonnegative summable loss. -/
private theorem nag_summable_descent_loss (energy err loss : ℕ → ℝ)
    (hE : ∀ n, 0 ≤ energy n) (herr : ∀ n, 0 ≤ err n) (hloss : ∀ n, 0 ≤ loss n)
    (hsum : Summable err)
    (hstep : ∀ n, energy (n + 1) + loss n ≤ energy n + err n) : Summable loss := by
  have hpartial (n : ℕ) : (∑ i ∈ Finset.range n, loss i) + energy n ≤
      energy 0 + ∑ i ∈ Finset.range n, err i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      linarith only [ih, hstep n]
  apply summable_of_sum_range_le (c := energy 0 + ∑' n, err n) hloss
  intro n
  have hbound := hsum.sum_le_tsum (Finset.range n) (fun i _ => herr i)
  linarith only [hpartial n, hbound, hE n]

/-- A nonnegative sequence with summable upward increments and a summable
harmonic weighting tends to zero. -/
private theorem nag_scaled_limit_zero (energy err : ℕ → ℝ) (K : ℕ) (hK : 0 < K)
    (hE : ∀ n, 0 ≤ energy n) (herr : ∀ n, 0 ≤ err n) (hsum : Summable err)
    (hstep : ∀ n, energy (n + 1) ≤ energy n + err n)
    (hweighted : Summable (fun n => energy n / ((n + K : ℕ) : ℝ))) :
    Filter.Tendsto energy Filter.atTop (nhds 0) := by
  let errorSum (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, err i
  let adjusted (n : ℕ) : ℝ := energy n - errorSum n
  have hanti : Antitone adjusted := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [adjusted, errorSum]
    rw [Finset.sum_range_succ]
    linarith only [hstep n]
  have hbelow : BddBelow (Set.range adjusted) := by
    refine ⟨-(∑' n, err n), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hh := hsum.sum_le_tsum (Finset.range n) (fun i _ => herr i)
    change -(∑' n, err n) ≤ energy n - ∑ i ∈ Finset.range n, err i
    linarith only [hh, hE n]
  let l : ℝ := (⨅ n, adjusted n) + ∑' n, err n
  have hlim : Filter.Tendsto energy Filter.atTop (nhds l) := by
    have hadj := tendsto_atTop_ciInf hanti hbelow
    have hpref := hsum.hasSum.tendsto_sum_nat
    convert hadj.add hpref using 1
    funext n
    simp [adjusted, errorSum]
  have hl : 0 ≤ l := ge_of_tendsto' hlim hE
  have hlzero : l = 0 := by
    by_contra hne
    have hpos : 0 < l / 2 := half_pos (lt_of_le_of_ne hl (Ne.symm hne))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (lt_mem_nhds (show l / 2 < l by linarith)))
    have hshift := (summable_nat_add_iff N).mpr hweighted
    have hsmall : Summable (fun n : ℕ => (l / 2) * (1 / ((n + (N + K) : ℕ) : ℝ))) := by
      refine hshift.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      change l / 2 * (1 / ((n + (N + K) : ℕ) : ℝ)) ≤
        energy (n + N) / ((((n + N) + K : ℕ)) : ℝ)
      rw [← Nat.add_assoc, mul_one_div]
      exact div_le_div_of_nonneg_right (hN _ (by omega)).le (by positivity)
    have hinv := hsmall.mul_left (l / 2)⁻¹
    have htail : Summable (fun n : ℕ => 1 / ((n + (N + K) : ℕ) : ℝ)) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] using hinv
    have hharm : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) (N + K)).mp htail
    exact Real.not_summable_one_div_natCast hharm
  simpa [hlzero] using hlim

set_option maxHeartbeats 800000 in
theorem nag_lyapunov_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α s L : ℝ) (f : H → ℝ) (grad : H → H) (x y : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith (Real.toNNReal L) grad) (hL : 0 < L)
    (hmin : IsMinOn f Set.univ xStar)
    (hNAG : IsNAG α s f x y)
    (hα : 3 ≤ α) (hs : 0 < s) (hsL : s * L ≤ 1) :
    (∀ k : ℕ, 1 ≤ k → α - 1 ≤ (k : ℝ) →
      let t := (((k + 1 : ℕ) : ℝ) - 1) / (α - 1)
      t ^ 2 * (f (x (k + 1)) - f xStar) +
          (1 / (2 * s)) * ‖x k - xStar + t • (x (k + 1) - x k)‖ ^ 2 ≤
        let t := ((k : ℝ) - 1) / (α - 1)
        t ^ 2 * (f (x k) - f xStar) +
          (1 / (2 * s)) * ‖x (k - 1) - xStar + t • (x k - x (k - 1))‖ ^ 2) ∧
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (x k) - f xStar)
      (fun k => 1 / ((k : ℝ) ^ 2)) ∧
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖)
      (fun k => 1 / (k : ℝ)) ∧
    (α > 3 →
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => f (x k) - f xStar)
        (fun k => 1 / ((k : ℝ) ^ 2)) ∧
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖)
        (fun k => 1 / (k : ℝ)) ∧
      (∃ xLimit : H, IsMinOn f Set.univ xLimit ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xLimit)))) := by
  have hcanonical : gradient f = grad := by
    funext z
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hgrad_is_gradient z)).gradient
  subst grad
  have hden : 0 < α - 1 := by linarith
  have hs0 : 0 ≤ s := hs.le
  have hres : 0 ≤ 1 - s * L := by linarith
  have hgap (j : ℕ) : 0 ≤ f (x j) - f xStar := by
    exact sub_nonneg.mpr (hmin (Set.mem_univ _))
  have hlip (u v : H) : ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖ :=
    nag_gradient_lipschitz L (gradient f) hgrad hL.le u v
  let time (k : ℕ) : ℝ := ((k : ℝ) - 1) / (α - 1)
  let U (z : H) (k : ℕ) : H := x (k - 1) - z + time k • (x k - x (k - 1))
  let energy (z : H) (k : ℕ) : ℝ :=
    time k ^ 2 * (f (x k) - f z) + (1 / (2 * s)) * ‖U z k‖ ^ 2
  let u := U xStar
  let E := energy xStar
  have hdissipation (zStar : H) (k : ℕ) (hk : 1 ≤ k) (htailIndex : α - 1 ≤ (k : ℝ)) :
      energy zStar (k + 1) + (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) *
        (f (x k) - f zStar) ≤ energy zStar k := by
    have htime := nag_time_scale_identities α hα k hk
    dsimp at htime
    rcases htime with ⟨htpos, hmomentum, hdiff, hdiff_nonneg⟩
    have hnag := (hNAG k hk).2
    have hvector := nag_energy_vector_step α s f x y zStar hNAG hα k hk
    have htail : 1 ≤ (((k + 1 : ℕ) : ℝ) - 1) / (α - 1) := by
      rw [show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by norm_num]
      apply (le_div_iff₀ hden).2
      linarith
    -- On this tail the standard convex comparison point has nonnegative weights.
    all_goals
      let t : ℝ := (((k + 1 : ℕ) : ℝ) - 1) / (α - 1)
      let r : ℝ := ((k : ℝ) - 1) / (α - 1)
      let uOld : H := x (k - 1) - zStar + r • (x k - x (k - 1))
      let uNext : H := x k - zStar + t • (x (k + 1) - x k)
      have ht : 0 < t := by simpa [t] using htpos
      have htne : t ≠ 0 := ne_of_gt ht
      have hmomentum' : t * (1 - α / (k : ℝ)) = r - 1 := by
        simpa [t, r] using hmomentum
      have htle : t * (t - 1) ≤ r ^ 2 := by simpa [t, r] using hdiff_nonneg
      have hvector' : uNext = uOld - t • (s • gradient f (y k)) := by
        simpa [t, r, uOld, uNext] using hvector
      let z : H := (1 - 1 / t) • x k + (1 / t) • zStar
      have hcoeff0 : 0 ≤ 1 - 1 / t := by
        rw [sub_nonneg]
        apply (div_le_iff₀ ht).2
        simpa [t] using htail
      have hcoeff1 : 0 ≤ 1 / t := one_div_nonneg.mpr ht.le
      have hcoeffsum : (1 - 1 / t) + 1 / t = 1 := by field_simp [htne]; ring
      have hzOld : t • (z - y k) = -uOld := by
        rw [show y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) by exact hnag.1]
        dsimp [z, uOld]
        rw [smul_sub, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
        rw [hmomentum']
        field_simp [htne]
        module
      have hzNext : t • (z - x (k + 1)) = -uNext := by
        rw [show x (k + 1) = y k - s • gradient f (y k) by exact hnag.2]
        rw [show z - (y k - s • gradient f (y k)) =
            (z - y k) + s • gradient f (y k) by abel,
          smul_add, hzOld]
        calc
          -uOld + t • (s • gradient f (y k)) =
              -(uOld - t • (s • gradient f (y k))) := by module
          _ = -uNext := congrArg Neg.neg hvector'.symm
      have hweighted := nag_weighted_three_point f (gradient f) L s hconvex
        hgrad_is_gradient hlip hs
        (y k) (x (k + 1)) z uOld uNext hnag.2 t ht hzOld hzNext
      have hzconv := hconvex.2 (Set.mem_univ (x k)) (Set.mem_univ zStar)
        hcoeff0 hcoeff1 hcoeffsum
      have hzbound : t ^ 2 * (f z - f zStar) ≤ t * (t - 1) * (f (x k) - f zStar) := by
        have hzlin : f z - f zStar ≤ (1 - 1 / t) * (f (x k) - f zStar) := by
          dsimp [z] at hzconv
          linarith
        have hmul := mul_le_mul_of_nonneg_left hzlin (sq_nonneg t)
        calc
          t ^ 2 * (f z - f zStar) ≤ t ^ 2 * ((1 - 1 / t) *
              (f (x k) - f zStar)) := hmul
          _ = t * (t - 1) * (f (x k) - f zStar) := by field_simp [htne] <;> ring
      have hsum := add_le_add hweighted hzbound
      have hresidual : 0 ≤ (1 / (2 * s)) * t ^ 2 * (1 - s * L) *
          ‖x (k + 1) - y k‖ ^ 2 := by positivity
      -- Keep the two nonnegative losses: later rate arguments need more than
      -- monotonicity of the energy alone.
      have henergy_dissipative : t ^ 2 * (f (x (k + 1)) - f zStar) +
          (1 / (2 * s)) * ‖uNext‖ ^ 2 +
            (1 / (2 * s)) * t ^ 2 * (1 - s * L) * ‖x (k + 1) - y k‖ ^ 2 ≤
          t * (t - 1) * (f (x k) - f zStar) + (1 / (2 * s)) * ‖uOld‖ ^ 2 := by
        have hadd := add_le_add_right hsum
          ((1 / (2 * s)) * ‖uNext‖ ^ 2 +
            (1 / (2 * s)) * t ^ 2 * (1 - s * L) * ‖x (k + 1) - y k‖ ^ 2)
        convert hadd using 1 <;> field_simp [ne_of_gt hs] <;> ring
      have hdiff' : r ^ 2 = t * (t - 1) +
          (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) := by
        have hdiff'' : r ^ 2 - t * (t - 1) =
            (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) := by
          simpa [t, r] using hdiff
        linarith
      have hloss : 0 ≤ (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) := by
        have ha : 0 ≤ α - 3 := by linarith
        exact div_nonneg (by positivity) (sq_nonneg _)
      have henergy_with_loss : t ^ 2 * (f (x (k + 1)) - f zStar) +
          (1 / (2 * s)) * ‖uNext‖ ^ 2 +
            (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) * (f (x k) - f zStar) +
            (1 / (2 * s)) * t ^ 2 * (1 - s * L) * ‖x (k + 1) - y k‖ ^ 2 ≤
          r ^ 2 * (f (x k) - f zStar) + (1 / (2 * s)) * ‖uOld‖ ^ 2 := by
        have hadd := add_le_add_right henergy_dissipative
          ((((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) * (f (x k) - f zStar))
        rw [hdiff']
        convert hadd using 1 <;> ring
      change t ^ 2 * (f (x (k + 1)) - f zStar) + (1 / (2 * s)) * ‖uNext‖ ^ 2 +
          _ ≤ r ^ 2 * (f (x k) - f zStar) + (1 / (2 * s)) * ‖uOld‖ ^ 2
      linarith only [henergy_with_loss, hresidual]
  have henergyAt (z : H) (hz : IsMinOn f Set.univ z) (k : ℕ) (hk : 1 ≤ k)
      (htailIndex : α - 1 ≤ (k : ℝ)) : energy z (k + 1) ≤ energy z k := by
    have ha : 0 ≤ α - 3 := by linarith
    have hg : 0 ≤ f (x k) - f z := sub_nonneg.mpr (hz (Set.mem_univ _))
    have hloss : 0 ≤ (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) *
        (f (x k) - f z) := by positivity
    linarith only [hdissipation z k hk htailIndex, hloss]
  have henergy := henergyAt xStar hmin
  obtain ⟨K0, hK0⟩ := exists_nat_ge (α + 2)
  let K : ℕ := K0 + 2
  have hKtwo : 2 ≤ K := by omega
  have hKlarge : α + 2 ≤ (K : ℝ) := by
    dsimp [K]
    push_cast
    linarith
  have hEbound (n : ℕ) : E (K + n) ≤ E K := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : K ≤ K + n := Nat.le_add_right K n
      have hkr : (K : ℝ) ≤ ((K + n : ℕ) : ℝ) := by exact_mod_cast hk
      exact (henergy (K + n) (by omega) (by linarith)).trans ih
  have hbounded (k : ℕ) (hk : K ≤ k) : E k ≤ E K := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact hEbound n
  have hEnonneg (k : ℕ) : 0 ≤ E k := by
    dsimp [E, energy]
    have := hgap k
    positivity
  have htimeLower (k : ℕ) (hk : K ≤ k) : (k : ℝ) / (2 * (α - 1)) ≤ time k := by
    have hktwo : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKtwo.trans hk
    dsimp [time]
    rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right hden]
    linarith
  refine ⟨henergy, ?_, ?_, ?_⟩
  · let C : ℝ := (2 * (α - 1)) ^ 2 * E K
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop K] with k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hleft := htimeLower k hk
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (k : ℝ) / (2 * (α - 1)))
      (le_trans (by positivity) hleft)).mpr hleft
    have hmul := mul_le_mul_of_nonneg_right hsq (hgap k)
    have hfirst : time k ^ 2 * (f (x k) - f xStar) ≤ E k := by
      dsimp [E, energy]
      exact le_add_of_nonneg_right (by positivity)
    have hbound := (hmul.trans hfirst).trans (hbounded k hk)
    rw [Real.norm_of_nonneg (hgap k), Real.norm_of_nonneg (by positivity)]
    dsimp [C]
    have hden2 : 0 < (2 * (α - 1)) ^ 2 := by positivity
    rw [div_pow] at hbound
    have hscaled : (k : ℝ) ^ 2 * (f (x k) - f xStar) ≤ (2 * (α - 1)) ^ 2 * E K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden2] at hbound
      simpa [mul_comm] using hbound
    rw [mul_one_div, le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)]
    simpa [mul_comm] using hscaled
  · let B : ℝ := Real.sqrt (2 * s * E K)
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have huBound (k : ℕ) (hk : K ≤ k) : ‖u k‖ ≤ B := by
      have hterm : (1 / (2 * s)) * ‖u k‖ ^ 2 ≤ E k := by
        dsimp [E, energy]
        exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hgap k))
      have hsq : ‖u k‖ ^ 2 ≤ 2 * s * E K := by
        have h := (hterm.trans (hbounded k hk))
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 2 * s)] at h
        simpa [mul_comm] using h
      have hrad : 0 ≤ 2 * s * E K := mul_nonneg (by positivity) (hEnonneg K)
      apply (sq_le_sq₀ (norm_nonneg _) hB0).mp
      rw [show B ^ 2 = 2 * s * E K from Real.sq_sqrt hrad]
      exact hsq
    let D : ℝ := max B ‖x K - xStar‖
    have hD0 : 0 ≤ D := hB0.trans (le_max_left _ _)
    have hdistAux (n : ℕ) : ‖x (K + n) - xStar‖ ≤ D := by
      induction n with
      | zero => simpa [D] using (le_max_right B ‖x K - xStar‖)
      | succ n ih =>
        let k := K + n + 1
        have hk : K ≤ k := by dsimp [k]; omega
        have hkr : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have ht : 1 ≤ time k := by
          dsimp [time]
          exact (le_div_iff₀ hden).mpr (by linarith)
        have htpos : 0 < time k := by linarith
        have hprev : k - 1 = K + n := by simp [k]
        have hcoord : x k - xStar = (1 - (time k)⁻¹) • (x (k - 1) - xStar) +
            (time k)⁻¹ • u k := by
          have hcancel := inv_mul_cancel₀ (ne_of_gt htpos)
          simp only [u, U, smul_add, smul_smul, hcancel, one_smul]
          module
        have ha : 0 ≤ 1 - (time k)⁻¹ := by
          rw [sub_nonneg, inv_eq_one_div, div_le_iff₀ htpos, one_mul]
          exact ht
        have hb : 0 ≤ (time k)⁻¹ := by positivity
        change ‖x k - xStar‖ ≤ D
        rw [hcoord]
        calc
          _ ≤ (1 - (time k)⁻¹) * ‖x (k - 1) - xStar‖ + (time k)⁻¹ * ‖u k‖ := by
            simpa [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using
              norm_add_le ((1 - (time k)⁻¹) • (x (k - 1) - xStar)) ((time k)⁻¹ • u k)
          _ ≤ (1 - (time k)⁻¹) * D + (time k)⁻¹ * D :=
            add_le_add (mul_le_mul_of_nonneg_left (by simpa [hprev] using ih) ha)
              (mul_le_mul_of_nonneg_left ((huBound k hk).trans (le_max_left _ _)) hb)
          _ = D := by ring
    refine Asymptotics.IsBigO.of_bound ((B + D) * (2 * (α - 1))) ?_
    filter_upwards [Filter.eventually_ge_atTop (K + 1)] with k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show K ≤ k - 1 by omega)
    have hprev : ‖x (k - 1) - xStar‖ ≤ D := by rw [hn]; exact hdistAux n
    have hcoord : time k • (x k - x (k - 1)) = u k - (x (k - 1) - xStar) := by
      dsimp [u, U]
      abel
    have htlow := htimeLower k (by omega)
    have htpos : 0 < time k := lt_of_lt_of_le (by positivity) htlow
    have hnorm := norm_sub_le (u k) (x (k - 1) - xStar)
    rw [← hcoord, norm_smul, Real.norm_of_nonneg htpos.le] at hnorm
    have hmul := mul_le_mul_of_nonneg_right htlow (norm_nonneg (x k - x (k - 1)))
    have hbound := (hmul.trans hnorm).trans (add_le_add (huBound k (by omega)) hprev)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (α - 1))] at hbound
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity),
      mul_one_div, le_div_iff₀ hkpos]
    simpa [mul_comm] using hbound
  · intro hαgt
    have hgap_sum : Summable (fun k : ℕ => (k : ℝ) * (f (x k) - f xStar)) := by
      let c := (α - 3) / (α - 1) ^ 2
      have hc : 0 < c := div_pos (sub_pos.mpr hαgt) (sq_pos_of_pos hden)
      let a (n : ℕ) := ((n + K : ℕ) : ℝ) * (f (x (n + K)) - f xStar)
      have hstep (n : ℕ) : c * a n ≤ E (n + K) - E (n + K + 1) := by
        let k := n + K
        have hk : K ≤ k := Nat.le_add_left K n
        have hkr : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h := hdissipation xStar k (by omega) (by linarith)
        have hdiff : (((k : ℝ) * (α - 3) + 1) / (α - 1) ^ 2) =
            c * (k : ℝ) + 1 / (α - 1) ^ 2 := by
          dsimp [c]
          ring
        rw [hdiff] at h
        have hnonneg : 0 ≤ (1 / (α - 1) ^ 2) * (f (x k) - f xStar) := by
          have := hgap k
          positivity
        change c * ((k : ℝ) * (f (x k) - f xStar)) ≤ E k - E (k + 1)
        linarith only [h, hnonneg]
      have hsum (n : ℕ) : c * (∑ i ∈ Finset.range n, a i) ≤ E K - E (n + K) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, show n + 1 + K = n + K + 1 by omega]
          linarith only [ih, hstep n]
      apply (summable_nat_add_iff K).mp
      change Summable a
      refine summable_of_sum_range_le (c := E K / c) (fun n => ?_) (fun n => ?_)
      · exact mul_nonneg (by positivity) (hgap _)
      · apply (le_div_iff₀ hc).mpr
        rw [mul_comm]
        linarith only [hsum n, hEnonneg (n + K)]
    let gap (k : ℕ) := f (x k) - f xStar
    let velocity (k : ℕ) := ‖x k - x (k - 1)‖ ^ 2 / (2 * s)
    let scaled (n : ℕ) : ℝ :=
      (((n + K : ℕ) : ℝ) - 1) ^ 2 * (gap (n + K) + velocity (n + K))
    let err (n : ℕ) : ℝ := 2 * (((n + K : ℕ) : ℝ) * gap (n + K))
    let loss (n : ℕ) : ℝ := (α - 1) * (((n + K : ℕ) : ℝ) * velocity (n + K))
    have hv (k : ℕ) : 0 ≤ velocity k := by dsimp [velocity]; positivity
    have hE (n : ℕ) : 0 ≤ scaled n :=
      mul_nonneg (sq_nonneg _) (add_nonneg (hgap _) (hv _))
    have herr (n : ℕ) : 0 ≤ err n := mul_nonneg (by norm_num) (mul_nonneg (by positivity) (hgap _))
    have hloss (n : ℕ) : 0 ≤ loss n :=
      mul_nonneg hden.le (mul_nonneg (by positivity) (hv _))
    have herrsum : Summable err := ((summable_nat_add_iff K).mpr hgap_sum).mul_left 2
    have hstep (n : ℕ) : scaled (n + 1) + loss n ≤ scaled n + err n := by
      let k := n + K
      have hKk : K ≤ k := Nat.le_add_left K n
      have hkr : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKk
      have hknat : 1 ≤ k := by omega
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      obtain ⟨hy, hx⟩ := (hNAG k hknat).2
      have h := nag_gradient_step_three_point f (gradient f) L s hconvex
        hgrad_is_gradient hlip hs (y k) (x (k + 1)) hx (x k)
      have hmoment : x k - y k = (-(1 - α / (k : ℝ))) • (x k - x (k - 1)) := by
        rw [hy]
        module
      have hyNorm : ‖x k - y k‖ ^ 2 =
          (1 - α / (k : ℝ)) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
        rw [hmoment, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
      rw [hyNorm, norm_sub_rev (x k) (x (k + 1))] at h
      have hdrop : 0 ≤ (1 / (2 * s)) * ((1 - s * L) * ‖x (k + 1) - y k‖ ^ 2) := by
        positivity
      have hbase : gap (k + 1) + velocity (k + 1) ≤
          gap k + (1 - α / (k : ℝ)) ^ 2 * velocity k := by
        simp only [gap, velocity, Nat.add_sub_cancel]
        ring_nf at h hdrop ⊢
        linarith only [h, hdrop]
      have hweighted := mul_le_mul_of_nonneg_left hbase (sq_nonneg (k : ℝ))
      have hmoment' : (k : ℝ) ^ 2 * (1 - α / (k : ℝ)) ^ 2 = ((k : ℝ) - α) ^ 2 := by
        field_simp [ne_of_gt hkpos]
      have hweighted' : (k : ℝ) ^ 2 * (gap (k + 1) + velocity (k + 1)) ≤
          (k : ℝ) ^ 2 * gap k + ((k : ℝ) - α) ^ 2 * velocity k := by
        rw [mul_add ((k : ℝ) ^ 2) (gap k), ← mul_assoc, hmoment'] at hweighted
        exact hweighted
      have hslope : 0 ≤ (k : ℝ) - α - 1 := by linarith
      have hcoeff : ((k : ℝ) - α) ^ 2 + (α - 1) * (k : ℝ) ≤ ((k : ℝ) - 1) ^ 2 := by
        nlinarith only [mul_nonneg hden.le hslope]
      have hcoeff' := mul_le_mul_of_nonneg_right hcoeff (hv k)
      have hgap' : 0 ≤ gap k := hgap k
      change scaled (n + 1) + (α - 1) * ((k : ℝ) * velocity k) ≤
        scaled n + 2 * ((k : ℝ) * gap k)
      have hindex : n + 1 + K = k + 1 := by dsimp [k]; omega
      have hscaled : scaled (n + 1) = (k : ℝ) ^ 2 * (gap (k + 1) + velocity (k + 1)) := by
        unfold scaled
        rw [hindex]
        norm_num
      rw [hscaled]
      change _ ≤ ((k : ℝ) - 1) ^ 2 * (gap k + velocity k) + _
      linarith only [hweighted', hcoeff', hgap']
    have hlossSum := nag_summable_descent_loss scaled err loss hE herr hloss herrsum hstep
    have hvelSum : Summable (fun n : ℕ => (((n + K : ℕ) : ℝ) * velocity (n + K))) := by
      have hinv := hlossSum.mul_left (α - 1)⁻¹
      simpa only [loss, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hden), one_mul] using hinv
    have hgapShift : Summable (fun n : ℕ => (((n + K : ℕ) : ℝ) * gap (n + K))) :=
      (summable_nat_add_iff K).mpr hgap_sum
    have hweightedSum : Summable (fun n => scaled n / ((n + K : ℕ) : ℝ)) := by
      refine (hgapShift.add hvelSum).of_nonneg_of_le (fun n => div_nonneg (hE n) (by positivity))
        (fun n => ?_)
      let k := n + K
      have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hkpos : (0 : ℝ) < k := by linarith
      change ((k : ℝ) - 1) ^ 2 * (gap k + velocity k) / (k : ℝ) ≤
        (k : ℝ) * gap k + (k : ℝ) * velocity k
      rw [← mul_add, div_le_iff₀ hkpos]
      have hcoeff : ((k : ℝ) - 1) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_right hcoeff (add_nonneg (hgap k) (hv k))
      linarith only [hm]
    have hlim := nag_scaled_limit_zero scaled err K (by omega) hE herr herrsum
      (fun n => le_of_add_le_of_nonneg_left (hstep n) (hloss n)) hweightedSum
    have hscaledSmall (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k : ℕ in Filter.atTop, K ≤ k ∧
          ((k : ℝ) - 1) ^ 2 * (gap k + velocity k) ≤ ε := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hlim.eventually (gt_mem_nhds hε))
      filter_upwards [Filter.eventually_ge_atTop (N + K)] with k hk
      have hKk : K ≤ k := by omega
      refine ⟨hKk, ?_⟩
      have h := (hN (k - K) (by omega)).le
      unfold scaled at h
      rwa [Nat.sub_add_cancel hKk] at h
    have hkSq (k : ℕ) (hk : K ≤ k) : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hKtwo.trans hk
      have h := mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
        (show 0 ≤ 3 * (k : ℝ) - 2 by linarith)
      nlinarith only [h]
    refine ⟨?_, ?_, ?_⟩
    · apply Asymptotics.IsLittleO.of_bound
      intro ε hε
      filter_upwards [hscaledSmall (ε / 4) (by positivity)] with k hk
      have htemp := mul_le_mul_of_nonneg_right (hkSq k hk.1) (hgap k)
      have hnonneg := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hv k)
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [Real.norm_of_nonneg (hgap k), Real.norm_of_nonneg (by positivity),
        mul_one_div, le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)]
      change gap k * (k : ℝ) ^ 2 ≤ ε
      linarith only [htemp, hnonneg, hk.2]
    · apply Asymptotics.IsLittleO.of_bound
      intro ε hε
      filter_upwards [hscaledSmall (ε ^ 2 / (8 * s)) (by positivity)] with k hk
      have htemp := mul_le_mul_of_nonneg_right (hkSq k hk.1) (hv k)
      have hnonneg := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hgap k)
      have hscaledSq : (k : ℝ) ^ 2 * velocity k ≤ ε ^ 2 / (2 * s) := by
        have hεeq : 4 * (ε ^ 2 / (8 * s)) = ε ^ 2 / (2 * s) := by ring
        linarith only [htemp, hnonneg, hk.2, hεeq]
      dsimp [velocity] at hscaledSq
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity : 0 < 2 * s)] at hscaledSq
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity),
        mul_one_div, le_div_iff₀ hkpos]
      apply (sq_le_sq₀ (by positivity) hε.le).mp
      simpa [mul_pow, mul_comm] using hscaledSq
    · have hgapZero : Filter.Tendsto gap Filter.atTop (nhds 0) := by
        apply tendsto_order.mpr
        constructor
        · intro a ha
          exact Filter.Eventually.of_forall (fun k => lt_of_lt_of_le ha (hgap k))
        · intro a ha
          filter_upwards [hscaledSmall (a / 2) (half_pos ha)] with k hk
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hKtwo.trans hk.1
          have hweight : 1 ≤ ((k : ℝ) - 1) ^ 2 := by
            nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
              (show 0 ≤ (k : ℝ) by positivity)]
          have h1 := mul_le_mul_of_nonneg_right hweight (hgap k)
          have h2 := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hv k)
          change gap k < a
          linarith only [ha, hk.2, h1, h2]
      have hobjZero : Filter.Tendsto (fun k => time k ^ 2 * gap k) Filter.atTop (nhds 0) := by
        apply tendsto_order.mpr
        constructor
        · intro a ha
          exact Filter.Eventually.of_forall (fun k =>
            lt_of_lt_of_le ha (mul_nonneg (sq_nonneg _) (hgap k)))
        · intro a ha
          have hdenSq : 0 < (α - 1) ^ 2 := sq_pos_of_pos hden
          filter_upwards [hscaledSmall (a * (α - 1) ^ 2 / 2) (by positivity)] with k hk
          have hh := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hv k)
          change (((k : ℝ) - 1) / (α - 1)) ^ 2 * gap k < a
          rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ hdenSq]
          linarith only [hk.2, hh, mul_pos ha hdenSq]
      have hperturbation : Filter.Tendsto
          (fun k => time k • (x k - x (k - 1))) Filter.atTop (nhds 0) := by
        apply Metric.tendsto_nhds.mpr
        intro ε hε
        let c := (α - 1) ^ 2 * ε ^ 2 / (2 * s)
        have hc : 0 < c := by dsimp [c]; positivity
        filter_upwards [hscaledSmall (c / 2) (half_pos hc)] with k hk
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hKtwo.trans hk.1
        have ht0 : 0 ≤ time k := div_nonneg (by linarith) hden.le
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]
        apply (sq_lt_sq₀ (by positivity) hε.le).mp
        rw [mul_pow]
        change (((k : ℝ) - 1) / (α - 1)) ^ 2 *
          ‖x k - x (k - 1)‖ ^ 2 < ε ^ 2
        rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hden)]
        have hnonneg := mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (hgap k)
        have hscaledVel : ((k : ℝ) - 1) ^ 2 * velocity k < c := by
          linarith only [hk.2, hc, hnonneg]
        dsimp [velocity, c] at hscaledVel
        rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * s)] at hscaledVel
        simpa only [mul_comm] using hscaledVel
      let S : Set H := {z | IsMinOn f Set.univ z}
      refine opial_lemma (C := S) ⟨xStar, hmin⟩ x ?_ ?_
      · intro z hz
        have hzmin : IsMinOn f Set.univ z := hz
        have hval : f z = f xStar :=
          le_antisymm (hzmin (Set.mem_univ _)) (hmin (Set.mem_univ _))
        have hanti : Antitone (fun n => energy z (n + K)) := by
          apply antitone_nat_of_succ_le
          intro n
          have hKk : K ≤ n + K := Nat.le_add_left K n
          have hkr : (K : ℝ) ≤ ((n + K : ℕ) : ℝ) := by exact_mod_cast hKk
          rw [show n + 1 + K = n + K + 1 by omega]
          exact henergyAt z hzmin (n + K) (by omega) (by linarith)
        have hbdd : BddBelow (Set.range (fun n => energy z (n + K))) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨n, rfl⟩
          have hzGap : 0 ≤ f (x (n + K)) - f z := sub_nonneg.mpr (hzmin (Set.mem_univ _))
          dsimp [energy]
          positivity
        let e : ℝ := ⨅ n, energy z (n + K)
        have he : Filter.Tendsto (energy z) Filter.atTop (nhds e) :=
          (Filter.tendsto_add_atTop_iff_nat K).mp (tendsto_atTop_ciInf hanti hbdd)
        have hsq : Filter.Tendsto (fun k => ‖U z k‖ ^ 2) Filter.atTop (nhds (2 * s * e)) := by
          have hh := (he.sub hobjZero).const_mul (2 * s)
          rw [sub_zero] at hh
          convert hh using 1
          funext k
          dsimp [energy, gap]
          rw [hval]
          field_simp [ne_of_gt hs] <;> ring
        have hnorm : Filter.Tendsto (fun k => ‖U z (k + 1)‖) Filter.atTop
            (nhds (Real.sqrt (2 * s * e))) := by
          have hh := (Real.continuous_sqrt.tendsto _).comp (hsq.comp (Filter.tendsto_add_atTop_nat 1))
          simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hh
        have hdist : Filter.Tendsto (fun k => ‖U z (k + 1) - (x k - z)‖) Filter.atTop (nhds 0) := by
          have hh := (hperturbation.comp (Filter.tendsto_add_atTop_nat 1)).norm
          simpa [Function.comp_def, U, norm_zero] using hh
        refine ⟨Real.sqrt (2 * s * e), ?_⟩
        apply tendsto_order.mpr
        constructor
        · intro a ha
          let m := (a + Real.sqrt (2 * s * e)) / 2
          filter_upwards [hnorm.eventually (lt_mem_nhds (show m < _ by dsimp [m]; linarith)),
            hdist.eventually (gt_mem_nhds (show 0 < m - a by dsimp [m]; linarith))] with k hk hdk
          have hh := (abs_le.mp (abs_norm_sub_norm_le (U z (k + 1)) (x k - z))).2
          linarith only [hh, hk, hdk]
        · intro a ha
          let m := (a + Real.sqrt (2 * s * e)) / 2
          filter_upwards [hnorm.eventually (gt_mem_nhds (show _ < m by dsimp [m]; linarith)),
            hdist.eventually (gt_mem_nhds (show 0 < a - m by dsimp [m]; linarith))] with k hk hdk
          have hh := (abs_le.mp (abs_norm_sub_norm_le (U z (k + 1)) (x k - z))).1
          linarith only [hh, hk, hdk]
      · intro z hz
        obtain ⟨φ, hφ, hzφ⟩ := hz.exists_subseq_tendsto
        have hzφ' : Filter.Tendsto (fun n => toWeakSpace ℝ H (x (φ n))) Filter.atTop
            (nhds (toWeakSpace ℝ H z)) := hzφ
        have hinner := (weakConvergence_sequence_iff_forall_tendsto_inner_right
          (fun n => x (φ n)) z).mp hzφ' (gradient f z)
        have hfc := (hgapZero.comp hφ.tendsto_atTop)
        have hbound : ∀ n, f z - f xStar ≤
            gap (φ n) - (inner ℝ (x (φ n)) (gradient f z) - inner ℝ z (gradient f z)) := by
          intro n
          have hh := nag_convex_supporting_gradient f (gradient f) hconvex
            hgrad_is_gradient z (x (φ n))
          rw [inner_sub_right, real_inner_comm (x (φ n)) (gradient f z),
            real_inner_comm z (gradient f z)] at hh
          dsimp [gap]
          linarith only [hh]
        have hzero : Filter.Tendsto (fun n => gap (φ n) -
            (inner ℝ (x (φ n)) (gradient f z) - inner ℝ z (gradient f z)))
            Filter.atTop (nhds 0) := by
          simpa using hfc.sub (hinner.sub_const (inner ℝ z (gradient f z)))
        have hzle := ge_of_tendsto' hzero hbound
        change IsMinOn f Set.univ z
        intro w hw
        exact (sub_nonpos.mp hzle).trans (hmin hw)

end ComparativeSupport
