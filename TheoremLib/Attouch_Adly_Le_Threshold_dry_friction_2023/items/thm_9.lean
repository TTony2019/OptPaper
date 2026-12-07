import Mathlib
import Foundation.Hilbert.WeakConvergence
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Gamma0
import Foundation.Convex.MoreauEnvelope
import Foundation.Convex.ProximalOperator
import Foundation.Differentiation.MoreauGradient
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_6
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_6
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.lem_1

set_option maxHeartbeats 600000 in
private theorem ipahdd_c2_convex_supporting_gradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f) (hgrad : ∀ z, HasGradientAt f (grad z) z)
    (z u : H) : f z + inner ℝ (grad z) (u - z) ≤ f u := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap z u
  have hφconvex : ConvexOn ℝ Set.univ φ := by
    simpa [φ] using hconvex.comp_affineMap (AffineMap.lineMap z u)
  have hpath : HasDerivAt (fun t : ℝ ↦ z + t • (u - z)) (u - z) 0 := by
    convert (hasDerivAt_const (𝕜 := ℝ) 0 z).add
      ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (u - z)) using 1
    all_goals simp
  have houter : HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad z))
      ((fun t : ℝ ↦ z + t • (u - z)) 0) := by
    simpa using (hgrad z).hasFDerivAt
  have hφderiv : HasDerivAt φ (inner ℝ (grad z) (u - z)) 0 := by
    simpa [φ, Function.comp_def, AffineMap.lineMap_apply, add_comm, one_smul, add_zero,
      InnerProductSpace.toDual_apply_apply] using
      HasFDerivAt.comp_hasDerivAt 0 houter hpath
  have hslope := hφconvex.le_slope_of_hasDerivAt (by simp) (by simp) zero_lt_one hφderiv
  have : inner ℝ (grad z) (u - z) ≤ f u - f z := by
    simpa [φ, slope, Function.comp_def, AffineMap.lineMap_apply, zero_smul, one_smul,
      zero_add, add_zero] using hslope
  linarith

private theorem ipahdd_c2_smoothness_gradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H) (L : NNReal)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hlip : LipschitzWith L grad) (z u : H) :
    f u ≤ f z + inner ℝ (grad z) (u - z) + ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap z u t)
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (grad (AffineMap.lineMap z u t)) (u - z)
  let ρ : ℝ → ℝ := fun t ↦ inner ℝ (grad (AffineMap.lineMap z u t) - grad z) (u - z)
  have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t _
    simpa [φ, ψ, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      (hgrad (AffineMap.lineMap z u t)).hasFDerivAt.comp_hasDerivAt t
        (AffineMap.hasDerivAt (AffineMap.lineMap z u))
  have hgradCont : ContinuousOn (fun t : ℝ ↦ grad (AffineMap.lineMap z u t)) (Set.Icc (0 : ℝ) 1) := by
    exact hlip.continuous.continuousOn.comp AffineMap.lineMap_continuous.continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    simpa [ψ] using hgradCont.inner continuousOn_const
  have hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hψ_cont
  have hFTC : ∫ t in 0..1, ψ t = f u - f z := by
    simpa [φ, ψ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ_int
  have hρ_eq : (fun t : ℝ ↦ ψ t - ψ 0) = ρ := by
    funext t
    simp [ψ, ρ, AffineMap.lineMap_apply_zero, inner_sub_left]
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ ψ 0) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one continuousOn_const
  have hρ_int : IntervalIntegrable ρ MeasureTheory.volume 0 1 := by
    have hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := by
      simpa [ρ] using (hgradCont.sub continuousOn_const).inner continuousOn_const
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one hρ_cont
  have hrem : f u - f z - inner ℝ (grad z) (u - z) = ∫ t in 0..1, ρ t := by
    calc
      f u - f z - inner ℝ (grad z) (u - z) = (∫ t in 0..1, ψ t) - ψ 0 := by
        rw [← hFTC]
        simp [ψ, AffineMap.lineMap_apply_zero]
      _ = (∫ t in 0..1, ψ t) - ∫ t in 0..1, ψ 0 := by simp [intervalIntegral.integral_const]
      _ = ∫ t in 0..1, (ψ t - ψ 0) := by rw [intervalIntegral.integral_sub hψ_int hconst_int]
      _ = ∫ t in 0..1, ρ t := by rw [hρ_eq]
  have hρ_abs_int : IntervalIntegrable (fun t : ℝ ↦ |ρ t|) MeasureTheory.volume 0 1 := hρ_int.abs
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ (L : ℝ) * ‖u - z‖ ^ 2 * t)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    continuity
  have hbound_mono : (∫ t in 0..1, |ρ t|) ≤ ∫ t in 0..1, (L : ℝ) * ‖u - z‖ ^ 2 * t := by
    refine intervalIntegral.integral_mono_on zero_le_one hρ_abs_int hbound_int ?_
    intro t ht
    have hnorm : ‖grad (AffineMap.lineMap z u t) - grad z‖ ≤ (L : ℝ) * ‖AffineMap.lineMap z u t - z‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul (AffineMap.lineMap z u t) z
    have hline : ‖AffineMap.lineMap z u t - z‖ = t * ‖u - z‖ := by
      have hdist := dist_left_lineMap z u t
      simpa [dist_eq_norm, norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm] using hdist
    calc
      |ρ t| ≤ ‖grad (AffineMap.lineMap z u t) - grad z‖ * ‖u - z‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖AffineMap.lineMap z u t - z‖) * ‖u - z‖ := by gcongr
      _ = (L : ℝ) * ‖u - z‖ ^ 2 * t := by rw [hline]; ring
  have hbound : f u - f z - inner ℝ (grad z) (u - z) ≤ ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
    calc
      f u - f z - inner ℝ (grad z) (u - z) = ∫ t in 0..1, ρ t := hrem
      _ ≤ |∫ t in 0..1, ρ t| := le_abs_self _
      _ ≤ ∫ t in 0..1, |ρ t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in 0..1, (L : ℝ) * ‖u - z‖ ^ 2 * t := hbound_mono
      _ = ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
  linarith

private theorem ipahdd_c2_baillon_haddad_inner_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H) (L : NNReal)
    (hL : 0 < L) (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad x)) x)
    (hlip : LipschitzWith L grad) (x y : H) :
    (L : ℝ)⁻¹ * ‖grad x - grad y‖ ^ 2 ≤ inner ℝ (grad x - grad y) (x - y) := by
  have hHasGradient : ∀ z : H, HasGradientAt f (grad z) z := by
    intro z
    simpa using (hgrad z).hasGradientAt
  have hsmooth : ∀ z u : H,
      f u ≤ f z + inner ℝ (grad z) (u - z) + ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
    intro z u
    exact ipahdd_c2_smoothness_gradient_local f grad L hHasGradient hlip z u
  have hBregman : ∀ a b : H,
      (2 * (L : ℝ))⁻¹ * ‖grad a - grad b‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
    intro a b
    let d : H := grad a - grad b
    let w : H := a - ((L : ℝ)⁻¹) • d
    have hlow := ipahdd_c2_convex_supporting_gradient_local f grad hconvex hHasGradient b w
    have hupp := hsmooth a w
    have h := hlow.trans hupp
    have hwx : w - a = -((L : ℝ)⁻¹) • d := by dsimp [w]; module
    have hwy : w - b = a - b - ((L : ℝ)⁻¹) • d := by dsimp [w]; module
    have hgd : inner ℝ (grad a) d - inner ℝ (grad b) d = ‖d‖ ^ 2 := by
      dsimp [d]
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hkey : (L : ℝ)⁻¹ * ‖d‖ ^ 2 - ((L : ℝ) / 2) * ‖-((L : ℝ)⁻¹ • d)‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
      rw [hwy, hwx, inner_sub_right, real_inner_smul_right] at h
      rw [show -((L : ℝ)⁻¹) • d = -((L : ℝ)⁻¹ • d) by module] at h
      rw [inner_neg_right, real_inner_smul_right] at h
      have hscaled := congrArg (fun t : ℝ ↦ (L : ℝ)⁻¹ * t) hgd
      ring_nf at hscaled
      nlinarith [hscaled]
    have hinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hL)
    have hnorm : ‖-((L : ℝ)⁻¹ • d)‖ ^ 2 = ((L : ℝ)⁻¹) ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
      ring
    rw [hnorm] at hkey
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hL)
    have hcoef : (L : ℝ)⁻¹ * ‖d‖ ^ 2 - ((L : ℝ) / 2) * ((L : ℝ)⁻¹) ^ 2 * ‖d‖ ^ 2 =
        (2 * (L : ℝ))⁻¹ * ‖d‖ ^ 2 := by
      field_simp [hLne]
      ring
    have hkey' : (L : ℝ)⁻¹ * ‖d‖ ^ 2 - ((L : ℝ) / 2) * ((L : ℝ)⁻¹) ^ 2 * ‖d‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
      convert hkey using 1 ; ring
    rw [hcoef] at hkey'
    simpa [d] using hkey'
  have hxy := hBregman x y
  have hyx := hBregman y x
  have hsum := add_le_add hxy hyx
  have hnorm : ‖grad y - grad x‖ ^ 2 = ‖grad x - grad y‖ ^ 2 := by
    rw [show grad y - grad x = -(grad x - grad y) by abel, norm_neg]
  rw [hnorm] at hsum
  have hinner :
      (f x - f y - inner ℝ (grad y) (x - y)) +
        (f y - f x - inner ℝ (grad x) (y - x)) =
        inner ℝ (grad x - grad y) (x - y) := by
    rw [show y - x = - (x - y) by abel, inner_neg_right, inner_sub_left]
    ring
  rw [hinner] at hsum
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hL)
  have hcoef :
      (2 * (L : ℝ))⁻¹ * ‖grad x - grad y‖ ^ 2 +
          (2 * (L : ℝ))⁻¹ * ‖grad x - grad y‖ ^ 2 =
        (L : ℝ)⁻¹ * ‖grad x - grad y‖ ^ 2 := by
    field_simp [hLne]
    ring
  rw [hcoef] at hsum
  simpa [real_inner_comm] using hsum

private theorem ipahdd_c2_fejer_distances_and_residual_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (M : H → H) (x : ℕ → H) (β : ℝ) (z : H)
    (hβ : 1 / 2 < β)
    (hcoco : ∀ u v : H, β * ‖M u - M v‖ ^ 2 ≤ inner ℝ (M u - M v) (u - v))
    (hz : M z = 0) (hstep : ∀ k, x (k + 1) = x k - M (x k)) :
    (∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l)) ∧
      Filter.Tendsto (fun k => M (x k)) Filter.atTop (nhds 0) := by
  have hfejer : ∀ k, ‖x (k + 1) - z‖ ^ 2 + (2 * β - 1) * ‖M (x k)‖ ^ 2 ≤
      ‖x k - z‖ ^ 2 := by
    intro k
    have hc := hcoco (x k) z
    simp [hz] at hc
    rw [real_inner_comm] at hc
    have hupdate : x (k + 1) - z = (x k - z) - M (x k) := by
      rw [hstep k]
      abel
    rw [hupdate, norm_sub_sq_real]
    nlinarith
  have hanti : Antitone (fun k => ‖x k - z‖ ^ 2) := by
    apply antitone_nat_of_succ_le
    intro k
    have hf := hfejer k
    have hnonneg : 0 ≤ (2 * β - 1) * ‖M (x k)‖ ^ 2 := by
      apply mul_nonneg <;> nlinarith [sq_nonneg ‖M (x k)‖]
    nlinarith
  have hbdd : BddBelow (Set.range (fun k => ‖x k - z‖ ^ 2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    positivity
  have hdist : ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l) := by
    refine ⟨Real.sqrt (⨅ k, ‖x k - z‖ ^ 2), ?_⟩
    have hfun : (fun k => Real.sqrt (‖x k - z‖ ^ 2)) = fun k => ‖x k - z‖ := by
      funext k
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [Function.comp_def, hfun] using
      Real.continuous_sqrt.tendsto _ |>.comp (tendsto_atTop_ciInf hanti hbdd)
  have hsum : Summable (fun k => (2 * β - 1) * ‖M (x k)‖ ^ 2) := by
    apply summable_of_sum_range_le
    · intro k
      apply mul_nonneg <;> nlinarith [sq_nonneg ‖M (x k)‖]
    · intro n
      calc
        ∑ k ∈ Finset.range n, (2 * β - 1) * ‖M (x k)‖ ^ 2 ≤
            ∑ k ∈ Finset.range n, (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => by nlinarith [hfejer k]
        _ = ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := by rw [Finset.sum_range_sub']
        _ ≤ ‖x 0 - z‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hmargin : 0 < 2 * β - 1 := by linarith
  have hsq : Filter.Tendsto (fun k => ‖M (x k)‖ ^ 2) Filter.atTop (nhds 0) := by
    have hscaled := hsum.tendsto_atTop_zero
    have hrescaled : Filter.Tendsto
        (fun k => (2 * β - 1)⁻¹ * ((2 * β - 1) * ‖M (x k)‖ ^ 2))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hscaled)
    convert hrescaled using 1
    ext k
    field_simp [ne_of_gt hmargin]
  have hnorm : Filter.Tendsto (fun k => ‖M (x k)‖) Filter.atTop (nhds 0) := by
    have hfun : (fun k => Real.sqrt (‖M (x k)‖ ^ 2)) = fun k => ‖M (x k)‖ := by
      funext k
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [Function.comp_def, hfun] using Real.continuous_sqrt.tendsto 0 |>.comp hsq
  exact ⟨hdist, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm⟩

private lemma ipahdd_c2_inner_tendsto_zero_of_tendsto_zero_of_bounded_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℕ → H}
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hb : Bornology.IsBounded (Set.range b)) :
    Filter.Tendsto (fun n => inner ℝ (a n) (b n)) Filter.atTop (nhds 0) := by
  rcases isBounded_iff_forall_norm_le.mp hb with ⟨C, hC⟩
  have hnorm : Filter.Tendsto (fun n => ‖a n‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ha
  have hprod : Filter.Tendsto (fun n => ‖a n‖ * C) Filter.atTop (nhds 0) := by
    simpa using hnorm.mul tendsto_const_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod ?_ ?_
  · intro n
    exact norm_nonneg (inner ℝ (a n) (b n))
  · intro n
    simpa only [Real.norm_eq_abs] using
      (abs_real_inner_le_norm (a n) (b n)).trans (mul_le_mul_of_nonneg_left
        (hC _ (Set.mem_range_self n)) (norm_nonneg (a n)))

set_option maxHeartbeats 900000 in
/-- Theorem 6.1: weak convergence of IPAHDD-C-nonsmooth.
    `f : H → EReal` is closed (lsc), convex, proper (matching paper's
    `f : H → ℝ ∪ {+∞}`). Assumes `(DF)_r` with `r > 0`.

    Note on `hgen`: the paper's displayed algorithm has
    `y_k = h⁻¹(x_k - x_{k-1}) + (β/λ)(x_k - prox_{λf}(x_{k-1}))`, but its proof reduces
    to the smooth case via `∇f_λ(x_{k-1}) = λ⁻¹(x_{k-1} - prox_{λf}(x_{k-1}))`, and the
    conclusion (i) `h⁻¹(x_{k+1}-x_k) + (β/λ)(x_k - prox_{λf}(x_k)) = 0` follows exactly
    when the `y_k` term reads `(β/λ)(x_{k-1} - prox_{λf}(x_{k-1}))`.  The displayed
    `(x_k - prox_{λf}(x_{k-1}))` is an index typo in the paper; we formalize the
    coherent version, which is the one the paper's proof actually uses. -/
theorem thm_9 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (f : H → EReal) (φ : H → ℝ) (proxF proxφ : H → H) (xmin : H) (r h γ β lam : ℝ)
    (hr : 0 < r) (hclosed : LowerSemicontinuous f) (hconvex : ConvexOn ℝ Set.univ f)
    (hproper : ERealFunction.IsProper f)
    (hmin : ∀ z, f xmin ≤ f z) (hdf : DryFriction r φ)
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧
      γ / h - (γ * β + 1) / (2 * lam) ≥ 0)
    (hprox : ∀ u ξ, lam • f (proxF u) + (‖u - proxF u‖ ^ 2 / 2 : ℝ) ≤
      lam • f ξ + (‖u - ξ‖ ^ 2 / 2 : ℝ))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + (β / lam) • (x (k - 1) - proxF (x (k - 1))) ∧
      x (k + 1) = x k - (β * h / lam) • (x k - proxF (x k)) + h • proxφ
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (lam * (1 + γ * h))) •
          (x k - proxF (x k))))
    (hproxφ : ∀ x : H,
      ERealFunction.IsProxPoint
        ((⟨h / (1 + γ * h), by
          rcases hparams with ⟨hh, hγ, _, _, _⟩
          have hden : 0 < 1 + γ * h := by nlinarith [mul_pos hγ hh]
          exact div_pos hh hden⟩ : ERealFunction.PosReal) • φ.toEReal) x (proxφ x)) :
    (∃ xLim, (∀ z, f xLim ≤ f z) ∧
      Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H xLim))) ∧
    (∃ k0, ∀ k ≥ k0, h⁻¹ • (x (k + 1) - x k) + (β / lam) • (x k - proxF (x k)) = 0) ∧
    Summable (fun k : ℕ => ‖x (k + 1) - proxF (x (k + 1))‖ ^ 2) := by
  rcases hparams with ⟨hh, hγ, hβ, hlam, hγh⟩
  have hden1 : 0 < 1 + γ * h := by nlinarith [mul_pos hγ hh]
  have hlam_den : 0 < h / (1 + γ * h) := div_pos hh hden1
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  -- Finiteness: `f xmin < ⊤` and `f (proxF u) < ⊤` for every `u`.
  have hfxmin_ne_top : f xmin ≠ ⊤ := by
    rcases hproper.2 with ⟨z, hz⟩
    exact ne_of_lt (lt_of_le_of_lt (hmin z) hz)
  have hfproxF_ne_top : ∀ u, f (proxF u) ≠ ⊤ := by
    intro u
    by_contra htop
    have h := hprox u xmin
    have hsmul : lam • (⊤ : EReal) = ⊤ := by
      change (↑(lam : ℝ) * ⊤ : EReal) = ⊤
      exact EReal.coe_mul_top_of_pos hlam
    have hLHS_top : lam • f (proxF u) + ((‖u - proxF u‖ ^ 2 / 2 : ℝ) : EReal) = ⊤ := by
      rw [htop, hsmul]
      exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    have hsmul_ne_top : lam • f xmin ≠ ⊤ := by
      change (↑(lam : ℝ) * f xmin : EReal) ≠ ⊤
      exact (EReal.mul_ne_top (lam : EReal) (f xmin)).mpr
        ⟨Or.inl (EReal.coe_ne_bot lam), Or.inl (EReal.coe_nonneg.mpr hlam.le),
          Or.inl (EReal.coe_ne_top lam), Or.inr hfxmin_ne_top⟩
    have hRHS_ne_top : lam • f xmin + ((‖u - xmin‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hsmul_ne_top (EReal.coe_ne_top _)
    rw [hLHS_top] at h
    exact hRHS_ne_top (top_le_iff.mp h)
  -- Stage A: the Moreau envelope `fLam := (M_λ f).toReal` and its gradient map.
  let fIoi : H → Set.Ioi ⊥ := ERealFunction.properIoi f hproper
  have hfIoi : fIoi ∈ Γ₀(H) := by
    rw [ERealFunction.mem_gammaZero_iff]
    constructor
    · simpa [fIoi] using hclosed
    · constructor
      · exact ⟨xmin, ERealFunction.mem_effectiveDomain_iff.mpr (lt_top_iff_ne_top.mpr hfxmin_ne_top)⟩
      · constructor
        · exact subset_rfl
        · intro x hx y hy α hα0 hα1
          simpa [fIoi] using
            hconvex.2 (Set.mem_univ x) (Set.mem_univ y) hα0.le (sub_nonneg.mpr hα1.le) (by ring)
  let lamPos : ERealFunction.PosReal := ⟨lam, hlam⟩
  let fLam : H → ℝ := fun y => (({}^[lamPos] fIoi) y).toReal
  let grad : H → H := fun u => (lam : ℝ)⁻¹ • (u - proxF u)
  have hproxF_eq : ∀ u, proxF u = ERealFunction.scaledProximityOperator fIoi hfIoi lamPos u := by
    intro u
    have hp : ERealFunction.IsProxPoint (lamPos • fIoi) u (proxF u) := by
      unfold ERealFunction.IsProxPoint ERealFunction.proximalPoints
      rw [ERealFunction.mem_argmin_iff, isMinOn_univ_iff]
      intro ξ
      have h := hprox u ξ
      simpa [ERealFunction.proximalObjective, ERealFunction.posReal_smul_apply,
        fIoi, ERealFunction.properIoi_apply, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc] using h
    have hup : ERealFunction.HasUniqueProxPoint (lamPos • fIoi) := by
      exact ERealFunction.hasUniqueProxPoint_of_mem_gammaZero (f := lamPos • fIoi)
        (ERealFunction.smul_mem_gammaZero fIoi hfIoi lamPos)
    have hu := ERealFunction.eq_proximityOperator_of_isProxPoint (f := lamPos • fIoi) hup hp
    -- hu : proxF u = ERealFunction.proximityOperator (lamPos • fIoi) hup
    simpa [ERealFunction.scaledProximityOperator] using hu
  have hgradAt : ∀ u, HasGradientAt fLam (grad u) u := by
    intro u
    have h := ERealFunction.moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero
      (f := fIoi) (γ := lamPos) (hf := hfIoi) u
    simpa [fLam, grad, hproxF_eq] using h
  have hgradLipNN : LipschitzWith (lam⁻¹).toNNReal grad := by
    have h := ERealFunction.lipschitzWith_inv_of_gradient_moreauEnvelope_toReal_of_mem_gammaZero
      (f := fIoi) (γ := lamPos) (hf := hfIoi)
    have hgrad_def : gradient fLam = grad := by
      have h' := ERealFunction.gradient_moreauEnvelope_toReal_eq_inv_smul_sub_scaledProximityOperator_of_mem_gammaZero
        (f := fIoi) (γ := lamPos) (hf := hfIoi)
      simpa [fLam, grad, hproxF_eq] using h'
    simpa [fLam, hgrad_def] using h
  have hgradAt_FDeriv : ∀ x, HasFDerivAt fLam (InnerProductSpace.toDual ℝ H (grad x)) x := by
    intro x
    simpa using (hgradAt x).hasFDerivAt
  have hgrad_hdlg : HasDifferentiableLipschitzGradient fLam (lam⁻¹) grad := by
    constructor
    · exact fun x => (hgradAt x).differentiableAt
    · constructor
      · intro x v
        have hf := (hgradAt x).hasFDerivAt.fderiv
        -- hf : fderiv ℝ fLam x = InnerProductSpace.toDual ℝ H (grad x)
        have h' := congrArg (fun T : H →L[ℝ] ℝ => T v) hf
        simpa [InnerProductSpace.toDual_apply_apply] using h'
      · intro x y
        have hd := hgradLipNN.dist_le_mul x y
        have hc : ((lam⁻¹).toNNReal : ℝ) = lam⁻¹ :=
          Real.coe_toNNReal (lam⁻¹) (inv_nonneg.mpr hlam.le)
        simpa [hc] using hd
  -- Stage B: pointwise value formula, convexity and bounded-belowness of `fLam`.
  have hval : ∀ x, fLam x = (f (proxF x)).toReal + ‖x - proxF x‖ ^ 2 / (2 * lam) := by
    intro x
    have henv := ERealFunction.moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero
      (f := fIoi) (γ := lamPos) (hf := hfIoi) x
    rw [← hproxF_eq x] at henv
    have ht := congrArg EReal.toReal henv
    have hcoef : (↑(fIoi (proxF x)) : EReal) = f (proxF x) := by
      simpa [fIoi] using (ERealFunction.properIoi_apply hproper (proxF x))
    rw [hcoef] at ht
    rw [EReal.toReal_add (hfproxF_ne_top x) (hproper.1 (proxF x))
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at ht
    rw [EReal.toReal_coe] at ht
    simpa [fLam] using ht
  have hprox_toReal : ∀ u ξ, f ξ ≠ ⊤ →
      (f (proxF u)).toReal + ‖u - proxF u‖ ^ 2 / (2 * lam) ≤
      (f ξ).toReal + ‖u - ξ‖ ^ 2 / (2 * lam) := by
    intro u ξ hξ
    have h := hprox u ξ
    have hsmul_ne_top : ∀ (a : ℝ), 0 ≤ a → ∀ w, f w ≠ ⊤ → a • f w ≠ ⊤ := by
      intro a ha w hw
      change (↑(a : ℝ) * f w : EReal) ≠ ⊤
      exact (EReal.mul_ne_top (a : EReal) (f w)).mpr
        ⟨Or.inl (EReal.coe_ne_bot a), Or.inl (EReal.coe_nonneg.mpr ha),
          Or.inl (EReal.coe_ne_top a), Or.inr hw⟩
    have hsmul_ne_bot : ∀ (a : ℝ), 0 ≤ a → ∀ w, f w ≠ ⊥ → a • f w ≠ ⊥ := by
      intro a ha w hw
      change (↑(a : ℝ) * f w : EReal) ≠ ⊥
      exact (EReal.mul_ne_bot (a : EReal) (f w)).mpr
        ⟨Or.inl (EReal.coe_ne_bot a), Or.inr hw,
          Or.inl (EReal.coe_ne_top a), Or.inl (EReal.coe_nonneg.mpr ha)⟩
    have hsmul_ne_bot : ∀ w, lam • f w ≠ ⊥ := by
      intro w
      change (↑(lam : ℝ) * f w : EReal) ≠ ⊥
      exact (EReal.mul_ne_bot (lam : EReal) (f w)).mpr
        ⟨Or.inl (EReal.coe_ne_bot lam), Or.inr (hproper.1 w),
          Or.inl (EReal.coe_ne_top lam), Or.inl (EReal.coe_nonneg.mpr hlam.le)⟩
    have hL_ne_top : lam • f (proxF u) + ((‖u - proxF u‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (hsmul_ne_top lam hlam.le (proxF u) (hfproxF_ne_top u)) (EReal.coe_ne_top _)
    have hL_ne_bot : lam • f (proxF u) + ((‖u - proxF u‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊥ := by
      by_contra h
      rw [EReal.add_eq_bot_iff] at h
      rcases h with hx | hy
      · exact hsmul_ne_bot (proxF u) hx
      · exact (EReal.coe_ne_bot _) hy
    have hR_ne_top : lam • f ξ + ((‖u - ξ‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top (hsmul_ne_top lam hlam.le ξ hξ) (EReal.coe_ne_top _)
    have hR_ne_bot : lam • f ξ + ((‖u - ξ‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊥ := by
      by_contra h
      rw [EReal.add_eq_bot_iff] at h
      rcases h with hx | hy
      · exact hsmul_ne_bot ξ hx
      · exact (EReal.coe_ne_bot _) hy
    have ht := EReal.toReal_le_toReal h hL_ne_bot hR_ne_top
    have hLHS : (lam • f (proxF u) + ((‖u - proxF u‖ ^ 2 / 2 : ℝ) : EReal)).toReal =
        lam * (f (proxF u)).toReal + ‖u - proxF u‖ ^ 2 / 2 := by
      rw [EReal.toReal_add (hsmul_ne_top lam hlam.le (proxF u) (hfproxF_ne_top u)) (hsmul_ne_bot (proxF u))
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
      rw [EReal.toReal_coe]
      change (↑(lam : ℝ) * f (proxF u)).toReal + ‖u - proxF u‖ ^ 2 / 2 =
        lam * (f (proxF u)).toReal + ‖u - proxF u‖ ^ 2 / 2
      rw [EReal.toReal_mul, EReal.toReal_coe]
    have hRHS : (lam • f ξ + ((‖u - ξ‖ ^ 2 / 2 : ℝ) : EReal)).toReal =
        lam * (f ξ).toReal + ‖u - ξ‖ ^ 2 / 2 := by
      rw [EReal.toReal_add (hsmul_ne_top lam hlam.le ξ hξ) (hsmul_ne_bot ξ)
        (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
      rw [EReal.toReal_coe]
      change (↑(lam : ℝ) * f ξ).toReal + ‖u - ξ‖ ^ 2 / 2 =
        lam * (f ξ).toReal + ‖u - ξ‖ ^ 2 / 2
      rw [EReal.toReal_mul, EReal.toReal_coe]
    rw [hLHS, hRHS] at ht
    have hc1 : ‖u - proxF u‖ ^ 2 / 2 = lam * (‖u - proxF u‖ ^ 2 / (2 * lam)) := by
      field_simp [hlam0]
    have hc2 : ‖u - ξ‖ ^ 2 / 2 = lam * (‖u - ξ‖ ^ 2 / (2 * lam)) := by
      field_simp [hlam0]
    have ht' : lam * ((f (proxF u)).toReal + ‖u - proxF u‖ ^ 2 / (2 * lam)) ≤
        lam * ((f ξ).toReal + ‖u - ξ‖ ^ 2 / (2 * lam)) := by
      nlinarith [ht, hc1, hc2]
    exact (mul_le_mul_iff_of_pos_left hlam).mp ht'
  have hfLam_le_fw : ∀ w, f w ≠ ⊤ → fLam w ≤ (f w).toReal := by
    intro w hw
    have h := hprox_toReal w w hw
    have hww : ‖w - w‖ ^ 2 / (2 * lam) = 0 := by simp
    rw [hval w]
    simpa [hww] using h
  have hfLamConvex : ConvexOn ℝ Set.univ fLam := by
    constructor
    · exact convex_univ
    · intro x hx y hy a b ha hb hab
      let c : ℝ := 1 / (2 * lam)
      let q : H := a • proxF x + b • proxF y
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        positivity
      have hsmul_ne_top : ∀ (a : ℝ), 0 ≤ a → ∀ w, f w ≠ ⊤ → a • f w ≠ ⊤ := by
        intro a ha w hw
        change (↑(a : ℝ) * f w : EReal) ≠ ⊤
        exact (EReal.mul_ne_top (a : EReal) (f w)).mpr
          ⟨Or.inl (EReal.coe_ne_bot a), Or.inl (EReal.coe_nonneg.mpr ha),
            Or.inl (EReal.coe_ne_top a), Or.inr hw⟩
      have hsmul_ne_bot : ∀ (a : ℝ), 0 ≤ a → ∀ w, f w ≠ ⊥ → a • f w ≠ ⊥ := by
        intro a ha w hw
        change (↑(a : ℝ) * f w : EReal) ≠ ⊥
        exact (EReal.mul_ne_bot (a : EReal) (f w)).mpr
          ⟨Or.inl (EReal.coe_ne_bot a), Or.inr hw,
            Or.inl (EReal.coe_ne_top a), Or.inl (EReal.coe_nonneg.mpr ha)⟩
      have hq_ne_top : f q ≠ ⊤ := by
        have hJ := hconvex.2 (Set.mem_univ (proxF x)) (Set.mem_univ (proxF y)) ha hb hab
        have hR_ne_top : a • f (proxF x) + b • f (proxF y) ≠ ⊤ :=
          EReal.add_ne_top (hsmul_ne_top a ha (proxF x) (hfproxF_ne_top x))
            (hsmul_ne_top b hb (proxF y) (hfproxF_ne_top y))
        exact ne_of_lt (lt_of_le_of_lt hJ (lt_top_iff_ne_top.mpr hR_ne_top))
      have h1 : fLam (a • x + b • y) ≤ (f q).toReal + c * ‖a • x + b • y - q‖ ^ 2 := by
        have hpq := hprox_toReal (a • x + b • y) q hq_ne_top
        rw [hval (a • x + b • y)]
        simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hpq
      have h2 : (f q).toReal ≤ a * (f (proxF x)).toReal + b * (f (proxF y)).toReal := by
        have hJ := hconvex.2 (Set.mem_univ (proxF x)) (Set.mem_univ (proxF y)) ha hb hab
        have hR_ne_top : a • f (proxF x) + b • f (proxF y) ≠ ⊤ :=
          EReal.add_ne_top (hsmul_ne_top a ha (proxF x) (hfproxF_ne_top x))
            (hsmul_ne_top b hb (proxF y) (hfproxF_ne_top y))
        have ht := EReal.toReal_le_toReal hJ (hproper.1 q) hR_ne_top
        have hA : (a • f (proxF x)).toReal = a * (f (proxF x)).toReal := by
          change (↑(a : ℝ) * f (proxF x)).toReal = a * (f (proxF x)).toReal
          rw [EReal.toReal_mul, EReal.toReal_coe]
        have hB : (b • f (proxF y)).toReal = b * (f (proxF y)).toReal := by
          change (↑(b : ℝ) * f (proxF y)).toReal = b * (f (proxF y)).toReal
          rw [EReal.toReal_mul, EReal.toReal_coe]
        rw [EReal.toReal_add (hsmul_ne_top a ha (proxF x) (hfproxF_ne_top x))
          (hsmul_ne_bot a ha (proxF x) (hproper.1 (proxF x)))
          (hsmul_ne_top b hb (proxF y) (hfproxF_ne_top y))
          (hsmul_ne_bot b hb (proxF y) (hproper.1 (proxF y))), hA, hB] at ht
        exact ht
      have h3 : ‖a • x + b • y - q‖ ^ 2 ≤
          a * ‖x - proxF x‖ ^ 2 + b * ‖y - proxF y‖ ^ 2 := by
        have hJ := ERealFunction.strictConvexOn_norm_sq.convexOn.2 (Set.mem_univ (x - proxF x))
          (Set.mem_univ (y - proxF y)) ha hb hab
        have hid : a • (x - proxF x) + b • (y - proxF y) = a • x + b • y - q := by
          dsimp [q]
          module
        simpa [hid] using hJ
      calc
        fLam (a • x + b • y) ≤ (f q).toReal + c * ‖a • x + b • y - q‖ ^ 2 := h1
        _ ≤ (f q).toReal + a * c * ‖x - proxF x‖ ^ 2 + b * c * ‖y - proxF y‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left h3 hc_nonneg
          nlinarith [hm]
        _ ≤ a * (f (proxF x)).toReal + b * (f (proxF y)).toReal +
            a * c * ‖x - proxF x‖ ^ 2 + b * c * ‖y - proxF y‖ ^ 2 := by
          nlinarith [h2]
        _ = a * fLam x + b * fLam y := by
          rw [hval x, hval y]
          dsimp [c]
          ring_nf
  have hbdd : BddBelow (Set.range fLam) := by
    refine ⟨(f xmin).toReal, ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [hval w]
    have hminw : (f xmin).toReal ≤ (f (proxF w)).toReal := by
      exact EReal.toReal_le_toReal (hmin (proxF w)) (hproper.1 xmin) (hfproxF_ne_top w)
    exact hminw.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) hlam).le))
  -- Stage C: instantiate Theorem 2.2 with the envelope and its gradient.
  have hparams1 : h * lam⁻¹ ≤ 2 * γ / (γ * β + 1) := by
    have hwpos : 0 < γ * β + 1 := by positivity
    have h1 : (γ * β + 1) / (2 * lam) ≤ γ / h := le_of_sub_nonneg hγh
    have h2 : (γ * β + 1) * h ≤ 2 * γ * lam := by
      have h2lam : 0 < 2 * lam := by nlinarith [hlam]
      have hcross := (mul_le_mul_iff_of_pos_left h2lam).mpr h1
      have hm := mul_le_mul_of_nonneg_right hcross hh.le
      field_simp [hlam0, hh0] at hm
      simpa [mul_assoc, mul_comm, mul_left_comm] using hm
    rw [le_div_iff₀ hwpos]
    calc
      h * lam⁻¹ * (γ * β + 1) = (γ * β + 1) * h * lam⁻¹ := by ring
      _ ≤ (2 * γ * lam) * lam⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hlam.le)
      _ = 2 * γ := by
        rw [mul_assoc, mul_inv_cancel₀ hlam0, mul_one]
  have hgen1 : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • proxφ
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) := by
    intro k hk
    rcases hgen k hk with ⟨hy, hx⟩
    have hterm1 : (β / lam) • (x (k - 1) - proxF (x (k - 1))) = β • grad (x (k - 1)) := by
      dsimp [grad]
      rw [smul_smul]
      congr 1
    have hterm2 : (β * h / lam) • (x k - proxF (x k)) = (β * h) • grad (x k) := by
      dsimp [grad]
      rw [smul_smul]
      congr 1
    have hterm3 : (((γ * β - 1) * h) / (lam * (1 + γ * h))) • (x k - proxF (x k)) =
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) := by
      dsimp [grad]
      rw [smul_smul]
      congr 1
      field_simp [hlam0]
    constructor
    · rw [hy, hterm1]
    · rw [hx, hterm2, ← hterm3]
  have hres1 := thm_1 x y fLam φ grad proxφ lam⁻¹ r h γ β hgrad_hdlg hdf hr hbdd
    ⟨hh, hγ, hβ⟩ hparams1 hlam_den hproxφ hgen1
  rcases hres1 with ⟨_, hgradTail, hxTail⟩
  have hgradSum : Summable (fun k => ‖grad (x k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hgradTail
  have hxSum : Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hxTail
  -- Stage D: square-summability of the residual and finite identification.
  have hproxF_norm_eq : ∀ k, ‖x k - proxF (x k)‖ = lam * ‖grad (x k)‖ := by
    intro k
    have hgrad_id : x k - proxF (x k) = lam • grad (x k) := by
      dsimp [grad]
      rw [smul_smul, mul_inv_cancel₀ hlam0, one_smul]
    rw [hgrad_id]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
  have hsum9 : Summable (fun k => ‖x k - proxF (x k)‖ ^ 2) := by
    convert hgradSum.mul_left (lam ^ 2) using 1
    funext k
    rw [hproxF_norm_eq k]
    ring
  have hgrad0norm : Filter.Tendsto (fun k => ‖grad (x k)‖) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun k => ‖grad (x k)‖ ^ 2) Filter.atTop (nhds 0) :=
      hgradSum.tendsto_atTop_zero
    have hfun : (fun k => Real.sqrt (‖grad (x k)‖ ^ 2)) = fun k => ‖grad (x k)‖ := by
      funext k
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [Function.comp_def, hfun] using Real.continuous_sqrt.tendsto 0 |>.comp hsq
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hgrad0norm
  have hxdiff0norm : Filter.Tendsto (fun k => ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun k => ‖x (k + 1) - x k‖ ^ 2) Filter.atTop (nhds 0) :=
      hxSum.tendsto_atTop_zero
    have hfun : (fun k => Real.sqrt (‖x (k + 1) - x k‖ ^ 2)) =
        fun k => ‖x (k + 1) - x k‖ := by
      funext k
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [Function.comp_def, hfun] using Real.continuous_sqrt.tendsto 0 |>.comp hsq
  have hproxF0norm : Filter.Tendsto (fun k => ‖x k - proxF (x k)‖) Filter.atTop (nhds 0) := by
    have hscaled : Filter.Tendsto (fun k => lam * ‖grad (x k)‖) Filter.atTop (nhds 0) := by
      simpa using hgrad0norm.const_mul lam
    exact hscaled.congr' (Filter.Eventually.of_forall fun k => (hproxF_norm_eq k).symm)
  have hy0norm : Filter.Tendsto (fun k => ‖y (k + 1)‖) Filter.atTop (nhds 0) := by
    have hbound : ∀ k, ‖y (k + 1)‖ ≤
        (h⁻¹ + β / lam) * ‖x (k + 1) - x k‖ + (β / lam) * ‖x k - proxF (x k)‖ := by
      intro k
      rcases hgen (k + 1) (by omega) with ⟨hy, _⟩
      simp only [Nat.add_sub_cancel] at hy
      rw [hy]
      calc
        ‖h⁻¹ • (x (k + 1) - x k) + (β / lam) • (x k - proxF (x k))‖ ≤
            ‖h⁻¹ • (x (k + 1) - x k)‖ + ‖(β / lam) • (x k - proxF (x k))‖ :=
          norm_add_le _ _
        _ = h⁻¹ * ‖x (k + 1) - x k‖ + (β / lam) * ‖x k - proxF (x k)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hh), abs_of_pos (div_pos hβ hlam)]
        _ ≤ (h⁻¹ + β / lam) * ‖x (k + 1) - x k‖ + (β / lam) * ‖x k - proxF (x k)‖ := by
          nlinarith [mul_nonneg (div_pos hβ hlam).le (norm_nonneg (x (k + 1) - x k))]
    have hlin : Filter.Tendsto (fun k =>
        (h⁻¹ + β / lam) * ‖x (k + 1) - x k‖ + (β / lam) * ‖x k - proxF (x k)‖)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k => (h⁻¹ + β / lam) * ‖x (k + 1) - x k‖)
          Filter.atTop (nhds 0) := by
        simpa using hxdiff0norm.const_mul (h⁻¹ + β / lam)
      have h2 : Filter.Tendsto (fun k => (β / lam) * ‖x k - proxF (x k)‖)
          Filter.atTop (nhds 0) := by
        simpa using hproxF0norm.const_mul (β / lam)
      simpa [add_assoc] using h1.add h2
    exact squeeze_zero (fun k => norm_nonneg _) hbound hlin
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      ((Filter.tendsto_add_atTop_iff_nat (f := fun k => ‖y k‖) 1).mp hy0norm)
  let w : ℕ → H := fun k => (1 + γ * h)⁻¹ • y k +
    (((γ * β - 1) * h) / (lam * (1 + γ * h))) • (x k - proxF (x k))
  have hw0 : Filter.Tendsto w Filter.atTop (nhds 0) := by
    have hbound : ∀ k, ‖w k‖ ≤
        (1 + γ * h)⁻¹ * ‖y k‖ +
          |((γ * β - 1) * h) / (lam * (1 + γ * h))| * ‖x k - proxF (x k)‖ := by
      intro k
      dsimp [w]
      calc
        ‖(1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (lam * (1 + γ * h))) •
            (x k - proxF (x k))‖ ≤
            ‖(1 + γ * h)⁻¹ • y k‖ +
              ‖(((γ * β - 1) * h) / (lam * (1 + γ * h))) • (x k - proxF (x k))‖ :=
          norm_add_le _ _
        _ = (1 + γ * h)⁻¹ * ‖y k‖ +
            |((γ * β - 1) * h) / (lam * (1 + γ * h))| * ‖x k - proxF (x k)‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hden1)]
    have h1 : Filter.Tendsto (fun k => (1 + γ * h)⁻¹ * ‖y k‖) Filter.atTop (nhds 0) := by
      have hyn : Filter.Tendsto (fun k => ‖y k‖) Filter.atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp hy0
      simpa using hyn.const_mul (1 + γ * h)⁻¹
    have h2 : Filter.Tendsto (fun k =>
        |((γ * β - 1) * h) / (lam * (1 + γ * h))| * ‖x k - proxF (x k)‖)
        Filter.atTop (nhds 0) := by
      simpa using hproxF0norm.const_mul |((γ * β - 1) * h) / (lam * (1 + γ * h))|
    have hlin : Filter.Tendsto (fun k =>
        (1 + γ * h)⁻¹ * ‖y k‖ +
          |((γ * β - 1) * h) / (lam * (1 + γ * h))| * ‖x k - proxF (x k)‖)
        Filter.atTop (nhds 0) := by
      simpa [add_assoc] using h1.add h2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun k => norm_nonneg _) hbound hlin)
  have hthreshold : 0 < (h / (1 + γ * h)) * r := mul_pos hlam_den hr
  have hsmall : ∀ᶠ k in Filter.atTop, ‖w k‖ < (h / (1 + γ * h)) * r := by
    have hwn : Filter.Tendsto (fun k => ‖w k‖) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hw0
    simpa using hwn.eventually (Metric.ball_mem_nhds (0 : ℝ) hthreshold)
  rcases (Filter.eventually_atTop.1 hsmall) with ⟨N, hN⟩
  let k0 := max 1 N
  have hlem1 := lem_1 r (h / (1 + γ * h)) φ proxφ hdf hlam_den (def_2_of_isProxPoint hproxφ)
  have hident : ∀ k, k0 ≤ k → h⁻¹ • (x (k + 1) - x k) + (β / lam) • (x k - proxF (x k)) = 0 := by
    intro k hk
    rcases hgen k (le_trans (le_max_left 1 N) hk) with ⟨_, hx⟩
    have hp0 : proxφ (w k) = 0 := hlem1.2 (w k)
      (le_of_lt (hN k (le_trans (le_max_right 1 N) hk)))
    have hxstep : x (k + 1) = x k - (β * h / lam) • (x k - proxF (x k)) := by
      rw [hx, hp0, smul_zero, add_zero]
    rw [hxstep]
    rw [show x k - (β * h / lam) • (x k - proxF (x k)) - x k =
        -((β * h / lam) • (x k - proxF (x k))) by abel]
    rw [smul_neg, smul_smul]
    have hcoef : h⁻¹ * (β * h / lam) = β / lam := by field_simp [hh0]
    rw [hcoef]
    simp [neg_add_cancel]
  -- Stage E: tail Fejér monotonicity, cluster points, weak convergence.
  let s : ℝ := β * h
  have hs_pos : 0 < s := by
    dsimp [s]
    positivity
  have hs_lt : s < 2 * lam := by
    have hwpos : 0 < γ * β + 1 := by positivity
    have h1 : (γ * β + 1) / (2 * lam) ≤ γ / h := le_of_sub_nonneg hγh
    have h2 : (γ * β + 1) * h ≤ 2 * γ * lam := by
      have h2lam : 0 < 2 * lam := by nlinarith [hlam]
      have hcross := (mul_le_mul_iff_of_pos_left h2lam).mpr h1
      have hm := mul_le_mul_of_nonneg_right hcross hh.le
      field_simp [hlam0, hh0] at hm
      simpa [mul_comm, mul_assoc, mul_left_comm] using hm
    have hb1 : β * h < (γ * β + 1) * h / γ := by
      calc
        β * h = (γ * β) * h / γ := by field_simp [ne_of_gt hγ]
        _ < (γ * β + 1) * h / γ := by
          exact ((div_lt_div_iff₀ hγ) hγ).mpr (by nlinarith)
    have hb2 : (γ * β + 1) * h / γ ≤ 2 * lam := by
      exact (div_le_iff₀ hγ).mpr (by simpa [mul_comm, mul_assoc, mul_left_comm] using h2)
    dsimp [s]
    nlinarith
  have hβ2 : 1 / 2 < lam / s := by
    exact (lt_div_iff₀ hs_pos).mpr (by nlinarith [hs_lt])
  have hcoco : ∀ u v : H, lam * ‖grad u - grad v‖ ^ 2 ≤ inner ℝ (grad u - grad v) (u - v) := by
    intro u v
    let Lnn : NNReal := (lam⁻¹).toNNReal
    have hLnn : 0 < Lnn := by
      dsimp [Lnn]
      have hc : ((lam⁻¹).toNNReal : ℝ) = lam⁻¹ :=
        Real.coe_toNNReal (lam⁻¹) (inv_nonneg.mpr hlam.le)
      rw [← NNReal.coe_pos, hc]
      exact inv_pos.mpr hlam
    have hbh := ipahdd_c2_baillon_haddad_inner_local fLam grad Lnn hLnn hfLamConvex
      hgradAt_FDeriv hgradLipNN u v
    have hc2 : ((Lnn : NNReal) : ℝ)⁻¹ = lam := by
      have hco : ((Lnn : NNReal) : ℝ) = lam⁻¹ := by
        dsimp [Lnn]
        exact Real.coe_toNNReal (lam⁻¹) (inv_nonneg.mpr hlam.le)
      rw [hco]
      exact inv_inv (a := lam)
    rw [hc2] at hbh
    exact hbh
  let M : H → H := fun u => s • grad u
  have hcocoM : ∀ u v : H, (lam / s) * ‖M u - M v‖ ^ 2 ≤ inner ℝ (M u - M v) (u - v) := by
    intro u v
    have h := hcoco u v
    dsimp [M]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, inner_smul_left]
    rw [starRingEnd_apply, star_trivial]
    have h' := mul_le_mul_of_nonneg_left h hs_pos.le
    have hid : (lam / s) * (s * ‖grad u - grad v‖) ^ 2 =
        s * (lam * ‖grad u - grad v‖ ^ 2) := by
      field_simp [ne_of_gt hs_pos]
    rw [hid]
    exact h'
  have hgrad0_of_min : ∀ z : H, (∀ w, f z ≤ f w) → grad z = 0 := by
    intro z hzC
    have hfz_ne_top : f z ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (hzC xmin) (lt_top_iff_ne_top.mpr hfxmin_ne_top))
    have hproxZ : proxF z = z := by
      have h := hprox_toReal z z hfz_ne_top
      have hww : ‖z - z‖ ^ 2 / (2 * lam) = 0 := by simp
      rw [hww] at h
      have hzle : (f z).toReal ≤ (f (proxF z)).toReal := by
        exact EReal.toReal_le_toReal (hzC (proxF z)) (hproper.1 z) (hfproxF_ne_top z)
      have hden : 0 < 2 * lam := by nlinarith [hlam]
      have hb : ‖z - proxF z‖ ^ 2 / (2 * lam) ≤ (f z).toReal - (f (proxF z)).toReal := by
        nlinarith [h, hzle]
      have hb' : ‖z - proxF z‖ ^ 2 / (2 * lam) ≤ 0 := by nlinarith [hb, hzle]
      have hb'' : ‖z - proxF z‖ ^ 2 ≤ 0 := by
        simpa using (div_le_iff₀ hden).mp hb'
      have hnorm0 : ‖z - proxF z‖ = 0 := by nlinarith [hb'', sq_nonneg ‖z - proxF z‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    rw [show grad z = lam⁻¹ • (z - proxF z) by rfl, hproxZ]
    simp
  let C : Set H := {z | ∀ w, f z ≤ f w}
  have hfejer : ∀ z : H, M z = 0 →
      (∃ l : ℝ, Filter.Tendsto (fun k => ‖x (k0 + k) - z‖) Filter.atTop (nhds l)) ∧
      Filter.Tendsto (fun k => M (x (k0 + k))) Filter.atTop (nhds 0) := by
    intro z hz
    have hstep : ∀ k, x (k0 + (k + 1)) = x (k0 + k) - M (x (k0 + k)) := by
      intro k
      have hid := hident (k0 + k) (by omega)
      have hscaled := congrArg (fun t : H => h • t) hid
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hh0, one_smul, smul_zero] at hscaled
      have hcoef : h * (β / lam) = (β * h) / lam := by ring
      have hgradv : (β * h) • grad (x (k0 + k)) =
          (h * (β / lam)) • (x (k0 + k) - proxF (x (k0 + k))) := by
        dsimp [grad]
        rw [smul_smul]
        congr 1
        ring
      rw [← hgradv] at hscaled
      have hΔ : x (k0 + k + 1) - x (k0 + k) = -((β * h) • grad (x (k0 + k))) :=
        eq_neg_of_add_eq_zero_left hscaled
      calc
        x (k0 + (k + 1)) = x (k0 + k + 1) := by simpa [Nat.add_assoc]
        _ = (x (k0 + k + 1) - x (k0 + k)) + x (k0 + k) := by abel
        _ = -((β * h) • grad (x (k0 + k))) + x (k0 + k) := by rw [hΔ]
        _ = x (k0 + k) - (β * h) • grad (x (k0 + k)) := by abel
        _ = x (k0 + k) - M (x (k0 + k)) := by dsimp [M, s]
    exact ipahdd_c2_fejer_distances_and_residual_tendsto_zero M (fun k => x (k0 + k))
      (lam / s) z hβ2 hcocoM hz hstep
  have hdist : ∀ z ∈ C, ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l) := by
    intro z hz
    have hgz : grad z = 0 := hgrad0_of_min z hz
    have hMz : M z = 0 := by
      dsimp [M]
      rw [hgz, smul_zero]
    rcases (hfejer z hMz).1 with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    have hshift : Filter.Tendsto (fun k => ‖x (k + k0) - z‖) Filter.atTop (nhds l) := by
      simpa [add_comm] using hl
    exact (Filter.tendsto_add_atTop_iff_nat (f := fun n => ‖x n - z‖) k0).mp hshift
  have hcluster : ∀ z : H, IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H z) → z ∈ C := by
    intro z hz
    rcases hz.exists_subseq_tendsto with ⟨phi, hphi, hphiweak⟩
    have hphiBound : Bornology.IsBounded (Set.range fun j => x (phi j)) :=
      bounded_range_of_tendsto_weakly hphiweak
    have hphiGrad0 : Filter.Tendsto (fun j => grad (x (phi j))) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using hgrad0.comp hphi.tendsto_atTop
    have hmono : ∀ a b : H, 0 ≤ inner ℝ (grad a - grad b) (a - b) := by
      intro a b
      have hab := ipahdd_c2_convex_supporting_gradient_local fLam grad hfLamConvex
        (fun u => by simpa using (hgradAt_FDeriv u).hasGradientAt) a b
      have hba := ipahdd_c2_convex_supporting_gradient_local fLam grad hfLamConvex
        (fun u => by simpa using (hgradAt_FDeriv u).hasGradientAt) b a
      rw [show b - a = -(a - b) by abel, inner_neg_right] at hab
      rw [inner_sub_left]
      linarith
    have hlimit : ∀ y : H, 0 ≤ inner ℝ (grad y) (y - z) := by
      intro y
      have hrightBound : Bornology.IsBounded (Set.range fun j => y - x (phi j)) := by
        rcases isBounded_iff_forall_norm_le.mp hphiBound with ⟨B, hB⟩
        rw [isBounded_iff_forall_norm_le]
        refine ⟨‖y‖ + B, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact (norm_sub_le _ _).trans (add_le_add_right (hB _ (Set.mem_range_self j)) _)
      have hinner0 : Filter.Tendsto
          (fun j => inner ℝ (grad (x (phi j))) (y - x (phi j))) Filter.atTop (nhds 0) :=
        ipahdd_c2_inner_tendsto_zero_of_tendsto_zero_of_bounded_right hphiGrad0 hrightBound
      have hcoord : Filter.Tendsto (fun j => inner ℝ (x (phi j)) (grad y)) Filter.atTop
          (nhds (inner ℝ z (grad y))) := by
        simpa [Function.comp_def] using
          ((weakSpace_continuous_inner_right (grad y)).tendsto (toWeakSpace ℝ H z)).comp hphiweak
      have hleft : Filter.Tendsto (fun j => inner ℝ (grad y) (y - x (phi j))) Filter.atTop
          (nhds (inner ℝ (grad y) (y - z))) := by
        simpa [inner_sub_right, real_inner_comm] using tendsto_const_nhds.sub hcoord
      have hscalar : Filter.Tendsto (fun j =>
          inner ℝ (grad y) (y - x (phi j)) -
            inner ℝ (grad (x (phi j))) (y - x (phi j))) Filter.atTop
          (nhds (inner ℝ (grad y) (y - z))) := by
        simpa using hleft.sub hinner0
      have hnonneg : ∀ j, 0 ≤
          inner ℝ (grad y) (y - x (phi j)) -
            inner ℝ (grad (x (phi j))) (y - x (phi j)) := by
        intro j
        simpa [inner_sub_left] using hmono y (x (phi j))
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hscalar
        (Filter.Eventually.of_forall hnonneg)
    have hgradz : grad z = 0 := by
      let c : ℝ := (2 * lam⁻¹)⁻¹
      let y : H := z - c • grad z
      have hc : 0 < c := by
        dsimp [c]
        positivity
      have hy : 0 ≤ inner ℝ (grad y) (y - z) := hlimit y
      have hygrad : inner ℝ (grad y) (grad z) ≤ 0 := by
        rw [show y - z = -c • grad z by dsimp [y]; module,
          real_inner_smul_right] at hy
        nlinarith
      have hdiff : ‖grad z - grad y‖ ≤ (1 / 2 : ℝ) * ‖grad z‖ := by
        have hl : ‖grad z - grad y‖ ≤ lam⁻¹ * ‖z - y‖ := by
          have hd := hgradLipNN.dist_le_mul z y
          have hc0 : ((lam⁻¹).toNNReal : ℝ) = lam⁻¹ :=
            Real.coe_toNNReal (lam⁻¹) (inv_nonneg.mpr hlam.le)
          simpa [dist_eq_norm, hc0] using hd
        have hzy : ‖z - y‖ = c * ‖grad z‖ := by
          rw [show z - y = c • grad z by dsimp [y]; module, norm_smul,
            Real.norm_eq_abs, abs_of_pos hc]
        rw [hzy] at hl
        calc
          ‖grad z - grad y‖ ≤ lam⁻¹ * ((2 * lam⁻¹)⁻¹ * ‖grad z‖) := by
            simpa [c] using hl
          _ = (1 / 2 : ℝ) * ‖grad z‖ := by
            field_simp [hlam0]
      have hinner : inner ℝ (grad z - grad y) (grad z) ≤
          (1 / 2 : ℝ) * ‖grad z‖ ^ 2 := by
        calc
          inner ℝ (grad z - grad y) (grad z) ≤ |inner ℝ (grad z - grad y) (grad z)| :=
            le_abs_self _
          _ ≤ ‖grad z - grad y‖ * ‖grad z‖ := abs_real_inner_le_norm _ _
          _ ≤ ((1 / 2 : ℝ) * ‖grad z‖) * ‖grad z‖ := by gcongr
          _ = (1 / 2 : ℝ) * ‖grad z‖ ^ 2 := by ring
      have hsq : ‖grad z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖grad z‖ ^ 2 := by
        have hid : ‖grad z‖ ^ 2 =
            inner ℝ (grad z - grad y) (grad z) + inner ℝ (grad y) (grad z) := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq]
          ring
        linarith
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖grad z‖]
    have hzLam : ∀ w, fLam z ≤ fLam w := by
      intro w
      simpa [hgradz] using
        (ipahdd_c2_convex_supporting_gradient_local fLam grad hfLamConvex
          (fun u => hgradAt u) z w)
    have hproxZ : proxF z = z := by
      have hsmul : lam⁻¹ • (z - proxF z) = 0 := by
        simpa [grad] using hgradz
      have hm := congrArg (fun t : H => lam • t) hsmul
      have hdiff : z - proxF z = 0 := by
        simpa [smul_smul, mul_inv_cancel₀ hlam0] using hm
      exact (sub_eq_zero.mp hdiff).symm
    have hfz_ne_top : f z ≠ ⊤ := by
      by_contra htop
      have h := hprox z xmin
      rw [hproxZ] at h
      have hzz : (‖z - z‖ ^ 2 / 2 : ℝ) = 0 := by simp
      rw [hzz] at h
      have hsmul : lam • (⊤ : EReal) = ⊤ := by
        change (↑(lam : ℝ) * ⊤ : EReal) = ⊤
        exact EReal.coe_mul_top_of_pos hlam
      rw [htop, hsmul] at h
      have hLHS_top : (⊤ : EReal) + ((0 : ℝ) : EReal) = ⊤ :=
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot 0)
      rw [hLHS_top] at h
      have hsmul_ne_top : lam • f xmin ≠ ⊤ := by
        change (↑(lam : ℝ) * f xmin : EReal) ≠ ⊤
        exact (EReal.mul_ne_top (lam : EReal) (f xmin)).mpr
          ⟨Or.inl (EReal.coe_ne_bot lam), Or.inl (EReal.coe_nonneg.mpr hlam.le),
            Or.inl (EReal.coe_ne_top lam), Or.inr hfxmin_ne_top⟩
      have hRHS_ne_top : lam • f xmin + ((‖z - xmin‖ ^ 2 / 2 : ℝ) : EReal) ≠ ⊤ :=
        EReal.add_ne_top hsmul_ne_top (EReal.coe_ne_top _)
      exact hRHS_ne_top (top_le_iff.mp h)
    intro w
    by_cases hw : f w = ⊤
    · rw [hw]
      exact le_top
    · calc
        f z = ↑(fLam z) := by
          rw [← EReal.coe_toReal hfz_ne_top (hproper.1 z)]
          congr 1
          rw [hval z, hproxZ]
          simp
        _ ≤ ↑(fLam w) := EReal.coe_le_coe (hzLam w)
        _ ≤ ↑((f w).toReal) := EReal.coe_le_coe (hfLam_le_fw w hw)
        _ = f w := EReal.coe_toReal hw (hproper.1 w)
  have hCnonempty : C.Nonempty := ⟨xmin, hmin⟩
  rcases (opial_lemma hCnonempty x hdist hcluster) with ⟨xLim, hxLimC, hweak⟩
  constructor
  · exact ⟨xLim, hxLimC, hweak⟩
  · constructor
    · exact ⟨k0, hident⟩
    · exact (summable_nat_add_iff 1).mpr hsum9
