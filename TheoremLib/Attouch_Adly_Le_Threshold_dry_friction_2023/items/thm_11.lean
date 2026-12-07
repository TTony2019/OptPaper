import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_8
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1

private lemma thm_11_tendsto_zero_of_summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    (u : ℕ → H) (hsq : Summable (fun k => ‖u k‖ ^ 2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt


private theorem thm_11_convex_supporting_gradient {H : Type*} [NormedAddCommGroup H]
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

private theorem thm_11_smoothness_gradient {H : Type*} [NormedAddCommGroup H]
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

private theorem thm_11_baillon_haddad_inner {H : Type*} [NormedAddCommGroup H]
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
    exact thm_11_smoothness_gradient f grad L hHasGradient hlip z u
  have hBregman : ∀ a b : H,
      (2 * (L : ℝ))⁻¹ * ‖grad a - grad b‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
    intro a b
    let d : H := grad a - grad b
    let w : H := a - ((L : ℝ)⁻¹) • d
    have hlow := thm_11_convex_supporting_gradient f grad hconvex hHasGradient b w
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

private theorem thm_11_fejer_distances_and_residual_tendsto_zero {H : Type*} [NormedAddCommGroup H]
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

private lemma thm_11_gradient_eq_zero_of_global_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    (hgrad : ∀ x, HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad x)) x)
    {x0 : H} (hmin : ∀ y, f x0 ≤ f y) : grad x0 = 0 := by
  have hminOn : IsMinOn f Set.univ x0 := by
    intro y _
    exact hmin y
  have hderiv_zero :=
    (hminOn.isLocalMin (by simp)).hasFDerivAt_eq_zero (hgrad x0)
  exact (InnerProductSpace.toDualMap ℝ H).injective (by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hderiv_zero)

private lemma thm_11_inner_tendsto_zero_of_tendsto_zero_of_bounded_right {H : Type*}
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

/-- External result: weak convergence of fixed-step gradient descent. -/
private theorem thm_11_fixed_step_gradient_descent_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (L s : ℝ) (x : ℕ → H) (xmin : H)
    (hconvex : ConvexOn ℝ Set.univ f) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hs : 0 < s ∧ s < 2 / L) (hmin : ∀ z, f xmin ≤ f z)
    (hiter : ∀ k, x (k + 1) = x k - s • grad (x k)) :
    ∃ xLim, (∀ z, f xLim ≤ f z) ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H xLim)) := by
  rcases hL with ⟨hdiff, hgrad, hgradLip⟩
  have hxmin0 : grad xmin = 0 :=
    thm_11_gradient_eq_zero_of_global_min f grad (fun u ↦ by
      convert (hdiff u).hasFDerivAt using 1
      ext v
      simpa [InnerProductSpace.toDual_apply_apply] using (hgrad u v).symm) hmin
  have hLpos : 0 < L := by
    by_contra hnot
    have hLnonpos : L ≤ 0 := le_of_not_gt hnot
    have hupper : 2 / L ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hLnonpos
    linarith [hs.1, hs.2]
  let Lnn : NNReal := ⟨L, hLpos.le⟩
  have hgradAt : ∀ u, HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad u)) u := by
    intro u
    convert (hdiff u).hasFDerivAt using 1
    ext v
    simpa [InnerProductSpace.toDual_apply_apply] using (hgrad u v).symm
  have hLip : LipschitzWith Lnn grad := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    simpa [Lnn] using hgradLip u v
  have hcoco : ∀ u v : H,
      L⁻¹ * ‖grad u - grad v‖ ^ 2 ≤ inner ℝ (grad u - grad v) (u - v) := by
    intro u v
    simpa [Lnn] using thm_11_baillon_haddad_inner f grad Lnn hLpos hconvex hgradAt hLip u v
  let M : H → H := fun u ↦ s • grad u
  have hsL : s * L < 2 := (lt_div_iff₀ hLpos).mp hs.2
  have hsLpos : 0 < s * L := mul_pos hs.1 hLpos
  let β : ℝ := (s * L)⁻¹
  have hβ : 1 / 2 < β := by
    have hinv := (inv_lt_inv₀ (by norm_num : 0 < (2 : ℝ)) hsLpos).mpr hsL
    simpa [β, div_eq_mul_inv] using hinv
  have hcocoM : ∀ u v : H,
      β * ‖M u - M v‖ ^ 2 ≤ inner ℝ (M u - M v) (u - v) := by
    intro u v
    have h := hcoco u v
    dsimp [M, β]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, inner_smul_left]
    have hLne : L ≠ 0 := ne_of_gt hLpos
    have hsne : s ≠ 0 := ne_of_gt hs.1
    have h' : ‖grad u - grad v‖ ^ 2 ≤
        L * inner ℝ (grad u - grad v) (u - v) := by
      calc
        ‖grad u - grad v‖ ^ 2 = L * (L⁻¹ * ‖grad u - grad v‖ ^ 2) := by
          field_simp [hLne]
        _ ≤ L * inner ℝ (grad u - grad v) (u - v) :=
          mul_le_mul_of_nonneg_left h hLpos.le
    have hscaled := mul_le_mul_of_nonneg_left h' hs.1.le
    field_simp [hLne, hsne]
    rw [starRingEnd_apply, star_trivial]
    nlinarith [hscaled]
  have hMmin : M xmin = 0 := by simp [M, hxmin0]
  have hMstep : ∀ k, x (k + 1) = x k - M (x k) := by
    intro k
    simpa [M] using hiter k
  have hdistres := thm_11_fejer_distances_and_residual_tendsto_zero M x β xmin hβ hcocoM hMmin hMstep
  rcases hdistres with ⟨hdistxmin, hM0⟩
  have hsne : s ≠ 0 := ne_of_gt hs.1
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) := by
    have hscaled := (tendsto_const_nhds.smul hM0 : Filter.Tendsto
      (fun k => s⁻¹ • M (x k)) Filter.atTop (nhds (s⁻¹ • (0 : H))) )
    simpa [M, smul_smul, inv_mul_cancel₀ hsne] using hscaled
  let C : Set H := {z | ∀ w, f z ≤ f w}
  have hcluster : ∀ z, IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H z) → z ∈ C := by
    intro z hz
    rcases hz.exists_subseq_tendsto with ⟨phi, hphi, hphiweak⟩
    have hphiBound : Bornology.IsBounded (Set.range fun j => x (phi j)) :=
      bounded_range_of_tendsto_weakly hphiweak
    have hphiGrad0 : Filter.Tendsto (fun j => grad (x (phi j))) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using hgrad0.comp hphi.tendsto_atTop
    have hmono : ∀ a b : H, 0 ≤ inner ℝ (grad a - grad b) (a - b) := by
      intro a b
      have hab := thm_11_convex_supporting_gradient f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) a b
      have hba := thm_11_convex_supporting_gradient f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) b a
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
        thm_11_inner_tendsto_zero_of_tendsto_zero_of_bounded_right hphiGrad0 hrightBound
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
      let c : ℝ := (2 * L)⁻¹
      let y : H := z - c • grad z
      have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hLpos)
      have hy : 0 ≤ inner ℝ (grad y) (y - z) := hlimit y
      have hygrad : inner ℝ (grad y) (grad z) ≤ 0 := by
        rw [show y - z = -c • grad z by dsimp [y]; module,
          real_inner_smul_right] at hy
        nlinarith
      have hdiff : ‖grad z - grad y‖ ≤ (1 / 2 : ℝ) * ‖grad z‖ := by
        have hl : ‖grad z - grad y‖ ≤ L * ‖z - y‖ := by
          simpa only [dist_eq_norm] using hgradLip z y
        have hzy : ‖z - y‖ = c * ‖grad z‖ := by
          rw [show z - y = c • grad z by dsimp [y]; module, norm_smul,
            Real.norm_eq_abs, abs_of_pos hc]
        rw [hzy] at hl
        calc
          ‖grad z - grad y‖ ≤ L * ((2 * L)⁻¹ * ‖grad z‖) := by
            simpa [c] using hl
          _ = (1 / 2 : ℝ) * ‖grad z‖ := by
            field_simp [ne_of_gt hLpos]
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
    simpa [C, hgradz] using
      (thm_11_convex_supporting_gradient f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) z)
  have hCnonempty : C.Nonempty := ⟨xmin, hmin⟩
  have hdist : ∀ z ∈ C, ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l) := by
    intro z hz
    have hgradz : grad z = 0 := thm_11_gradient_eq_zero_of_global_min f grad hgradAt hz
    have hMz : M z = 0 := by simp [M, hgradz]
    exact (thm_11_fejer_distances_and_residual_tendsto_zero M x β z hβ hcocoM hMz hMstep).1
  rcases opial_lemma hCnonempty x hdist hcluster with ⟨xLim, hxLimC, hxLim⟩
  exact ⟨xLim, hxLimC, hxLim⟩
private lemma thm_11_weak_symm_continuous_of_finiteDimensional
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H] :
    Continuous ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) := by
  let b := Module.Basis.ofVectorSpace ℝ H
  -- Each basis coordinate is a continuous linear functional, hence weakly continuous.
  have hcoords : Continuous fun x : WeakSpace ℝ H ↦ b.equivFun ((toWeakSpace ℝ H).symm x) := by
    rw [continuous_pi_iff]
    intro i
    let l : StrongDual ℝ H :=
      ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
    simpa [Module.Basis.equivFun_apply, l] using
      (WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) l)
  -- The inverse coordinate map on the finite product is continuous.
  have hsymm : Continuous b.equivFun.symm := b.equivFunL.symm.continuous
  -- Composing the weakly continuous coordinate map with the inverse basis map recovers the
  -- identity from `WeakSpace ℝ H` to `H`.
  have hcomp :
      (fun x : WeakSpace ℝ H ↦ b.equivFun.symm (b.equivFun ((toWeakSpace ℝ H).symm x))) =
        ((toWeakSpace ℝ H).symm : WeakSpace ℝ H → H) := by
    funext x
    exact b.equivFun.symm_apply_apply _
  rw [← hcomp]
  exact hsymm.comp hcoords
private theorem thm_11_finite_identification {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y : ℕ → H) (f φ : H → ℝ) (grad prox : H → H)
    (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hpos : 0 < h ∧ 0 < γ ∧ 0 < β)
    (hparams : h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = 0 := by
  rcases thm_1 x y f φ grad prox L r h γ β hL hdf hr hbdd hpos hparams hlam hprox hgen with
    ⟨_, hgrad_sq, hstep_sq⟩
  have hgrad_sq' : Summable (fun k : ℕ => ‖grad (x k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hgrad_sq
  have hstep_sq' : Summable (fun k : ℕ => ‖x (k + 1) - x k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hstep_sq
  have hgrad0 := thm_11_tendsto_zero_of_summable_norm_sq (fun k => grad (x k)) hgrad_sq'
  have hstep0 := thm_11_tendsto_zero_of_summable_norm_sq (fun k => x (k + 1) - x k) hstep_sq'
  have hy_succ_rhs : Filter.Tendsto
      (fun k => h⁻¹ • (x (k + 1) - x k) + β • grad (x k))
      Filter.atTop (nhds 0) := by
    simpa using (hstep0.const_smul h⁻¹).add (hgrad0.const_smul β)
  have hy_succ : Filter.Tendsto (fun k => y (k + 1)) Filter.atTop (nhds 0) := by
    convert hy_succ_rhs using 1
    ext k
    simpa only [Nat.add_sub_cancel] using (hgen (k + 1) (by omega)).1
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hy_succ
  let w : ℕ → H := fun k =>
    (1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)
  have hw0 : Filter.Tendsto w Filter.atTop (nhds 0) := by
    dsimp [w]
    simpa using
      (hy0.const_smul ((1 + γ * h)⁻¹)).add
        (hgrad0.const_smul (((γ * β - 1) * h) / (1 + γ * h)))
  have hrad : 0 < (h / (1 + γ * h)) * r := mul_pos hlam hr
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hw0 ((h / (1 + γ * h)) * r) hrad
  have hthreshold := (lem_1 r (h / (1 + γ * h)) φ prox hdf hlam (def_2_of_isProxPoint hprox)).2
  refine ⟨max 1 k₀, fun k hk => ?_⟩
  have hk₀' : k₀ ≤ k := (le_max_right 1 k₀).trans hk
  have hk1 : 1 ≤ k := (le_max_left 1 k₀).trans hk
  have hwk : ‖w k‖ ≤ (h / (1 + γ * h)) * r := by
    simpa [dist_zero_right] using le_of_lt (hk₀ k hk₀')
  have hprox0 : prox (w k) = 0 := hthreshold (w k) hwk
  have hyprox : y (k + 1) = prox (w k) := by
    rcases hpos with ⟨hh, _, _⟩
    rcases hgen k hk1 with ⟨_, hx⟩
    rcases hgen (k + 1) (by omega) with ⟨hy, _⟩
    simp only [Nat.add_sub_cancel] at hy
    rw [hx] at hy
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    have hinv_bh : h⁻¹ * (β * h) = β := by
      field_simp
    calc
      y (k + 1) = h⁻¹ • (x k - (β * h) • grad (x k) + h • prox (w k) - x k) +
          β • grad (x k) := hy
      _ = prox (w k) := by
        simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
        abel
  have hyzero : y (k + 1) = 0 := hyprox.trans hprox0
  simpa only [Nat.add_sub_cancel] using ((hgen (k + 1) (by omega)).1).symm.trans hyzero


private theorem thm_11_smooth_of_quadratic_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    {l : ℝ} (hl : 0 < l)
    (hlo : ∀ x y, f x + inner ℝ (grad x) (y - x) ≤ f y)
    (hhi : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + ‖y - x‖ ^ 2 / (2 * l)) :
    ConvexOn ℝ Set.univ f ∧ HasDifferentiableLipschitzGradient f l⁻¹ grad := by
  have hderiv (x : H) : HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad x)) x := by
    apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    refine (Asymptotics.IsBigO.of_bound (1 / (2 * l)) ?_).trans_isLittleO
      (Asymptotics.isLittleO_norm_pow_id (n := 2) (by norm_num))
    filter_upwards with v
    have h1 := hlo x (x + v)
    have h2 := hhi x (x + v)
    rw [add_sub_cancel_left] at h1 h2
    simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg ‖v‖)]
    linarith [show ‖v‖ ^ 2 / (2 * l) = 1 / (2 * l) * ‖v‖ ^ 2 by ring]
  refine ⟨⟨convex_univ, ?_⟩, (fun x => (hderiv x).differentiableAt), ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    let p := a • x + b • y
    have hx := mul_le_mul_of_nonneg_left (hlo p x) ha
    have hy := mul_le_mul_of_nonneg_left (hlo p y) hb
    have hv : a • (x - p) + b • (y - p) = 0 := by
      rw [smul_sub, smul_sub]
      rw [show a • x - a • p + (b • y - b • p) = p - (a + b) • p by
        rw [add_smul]; dsimp [p]; abel, hab, one_smul, sub_self]
    have hi : a * inner ℝ (grad p) (x - p) + b * inner ℝ (grad p) (y - p) = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hv, inner_zero_right]
    change f p ≤ a * f x + b * f y
    nlinarith [congrArg (fun t : ℝ => t * f p) hab]
  · intro x v
    rw [(hderiv x).fderiv, InnerProductSpace.toDual_apply_apply]
  · intro x y
    let d : H := grad x - grad y
    let w : H := x - l • d
    have hw : w - x = -(l • d) := by dsimp [w]; abel
    have hwy : w - y = (x - y) - l • d := by dsimp [w]; abel
    have hnorm : ‖w - x‖ ^ 2 / (2 * l) = (l / 2) * ‖d‖ ^ 2 := by
      rw [hw, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hl]
      field_simp
    have hinner : inner ℝ (grad x) d - inner ℝ (grad y) d = ‖d‖ ^ 2 := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_sq d
    have h := (hlo y w).trans (hhi x w)
    rw [hnorm, hwy, hw, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_smul_right] at h
    have hsq : (l / 2) * ‖d‖ ^ 2 ≤ ‖x - y‖ ^ 2 / (2 * l) := by
      nlinarith [hhi y x, congrArg (fun t : ℝ => l * t) hinner]
    have hscaled := (le_div_iff₀ (show 0 < 2 * l by positivity)).mp hsq
    have hnormle : l * ‖d‖ ≤ ‖x - y‖ := by
      by_contra! Hlt
      have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
      have hsum : 0 < l * ‖d‖ + ‖x - y‖ :=
        add_pos_of_pos_of_nonneg (hn.trans_lt Hlt) hn
      nlinarith [mul_pos (sub_pos.mpr Hlt) hsum]
    simpa [dist_eq_norm, d, div_eq_inv_mul] using (le_div_iff₀ hl).2 (by simpa [mul_comm] using hnormle)

private theorem thm_11_metric_properties {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] (A : H →L[ℝ] G) {lam : ℝ}
    (hlam : 0 < lam) (hstep : lam * ‖A‖ ^ 2 < 1) :
    let M := ContinuousLinearMap.id ℝ H - lam • (A.adjoint ∘L A)
    (∀ u v, inner ℝ (M u) v = inner ℝ u (M v)) ∧
      (∀ u, u ≠ 0 → 0 < inner ℝ (M u) u) := by
  intro M
  have hm (u : H) : M u = u - lam • A.adjoint (A u) := rfl
  constructor
  · intro u v
    rw [hm, hm, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      A.adjoint_inner_left, A.adjoint_inner_right]
  · intro u hu
    have hsq := pow_le_pow_left₀ (norm_nonneg (A u)) (A.le_opNorm u) 2
    have hn : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hmul := mul_le_mul_of_nonneg_left hsq hlam.le
    have hp := mul_pos (sub_pos.mpr hstep) hn
    rw [hm, inner_sub_left, real_inner_smul_left, A.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith only [hmul, hp]

private theorem thm_11_prox_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H))
    (lam : ERealFunction.PosReal) (s : H) :
    let p := ERealFunction.scaledProximityOperator g hg lam s
    (g p).val ≠ ⊤ ∧ ∀ v, (↑((lam : ℝ)⁻¹ * inner ℝ (s - p) (v - p)) : EReal) +
      (g p).val ≤ (g v).val := by
  intro p
  let f := lam • g
  have hf := ERealFunction.smul_mem_gammaZero g hg lam
  have hp : ERealFunction.IsProxPoint f s p :=
    ERealFunction.proximityOperator_isProxPoint f
      (ERealFunction.hasUniqueProxPoint_of_mem_gammaZero hf) s
  have hv := (ERealFunction.isProxPoint_iff_forall_inner_add_le f hf.2 s p).mp hp
  have hscale (v : H) : (f v).val = ((lam : ℝ) : EReal) * (g v).val := rfl
  have hpfin : (g p).val ≠ ⊤ := by
    obtain ⟨w, hw⟩ := (ERealFunction.isProper_of_mem_gammaZero hg).2
    change (g w).val < ⊤ at hw
    intro htop
    have hh := hv w
    rw [hscale, hscale, htop, EReal.mul_top_of_pos (by exact_mod_cast lam.property),
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hh
    have hwc := EReal.coe_toReal (ne_of_lt hw) (ne_of_gt (g w).property)
    rw [← hwc, ← EReal.coe_mul] at hh
    exact (EReal.coe_ne_top _) (top_le_iff.mp hh)
  refine ⟨hpfin, fun v => ?_⟩
  by_cases htop : (g v).val = ⊤
  · rw [htop]
    exact le_top
  have hpc := EReal.coe_toReal hpfin (ne_of_gt (g p).property)
  have hvc := EReal.coe_toReal htop (ne_of_gt (g v).property)
  have hh := hv v
  rw [hscale, hscale, ← hpc, ← hvc, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm] at hh
  rw [← hpc, ← hvc, ← EReal.coe_add, EReal.coe_le_coe_iff]
  apply (le_of_mul_le_mul_left _ lam.property)
  calc
    (lam : ℝ) * ((lam : ℝ)⁻¹ * inner ℝ (s - p) (v - p) + ((g p).val).toReal) =
        inner ℝ (s - p) (v - p) + (lam : ℝ) * ((g p).val).toReal := by
      field_simp [ne_of_gt lam.property]
    _ ≤ (lam : ℝ) * ((g v).val).toReal := hh

private theorem thm_11_real_mem_gammaZero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f : H → ℝ) (hc : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) : f.toEReal ∈ Γ₀(H) := by
  apply ERealFunction.toEReal_mem_gammaZero_of_mem_gamma
  refine (ERealFunction.mem_gamma_iff _).2 ⟨?_, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  intro x y a ha ha'
  change (↑(f (a • x + (1 - a) • y)) : EReal) ≤
    (a : EReal) * (f x : EReal) + (1 - (a : EReal)) * (f y : EReal)
  rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  simpa only [smul_eq_mul] using hc.2 (Set.mem_univ x) (Set.mem_univ y)
    ha (sub_nonneg.mpr ha') (add_sub_cancel a 1)

private theorem thm_11_lasso_proper {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : H →L[ℝ] G) (b : G) (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H)) :
    IsProperClosedConvex (fun u : H => ((‖A u - b‖ ^ 2 / 2 : ℝ) : EReal) + (g u).val) := by
  let C (u : H) : ℝ := ‖A u - b‖ ^ 2 / 2
  have hnorm : ConvexOn ℝ (Set.univ : Set G) (fun v : G => ‖v‖ ^ 2) := by
    simpa only [Pi.pow_apply] using (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set G))).pow
      (fun _ _ => norm_nonneg _) 2
  have hc : ConvexOn ℝ Set.univ C := by
    refine ⟨convex_univ, fun x _ y _ a d ha hd had => ?_⟩
    have hA : A (a • x + d • y) - b = a • (A x - b) + d • (A y - b) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      rw [show a • A x - a • b + (d • A y - d • b) =
        a • A x + d • A y - (a + d) • b by rw [add_smul]; abel, had, one_smul]
    have hb := hnorm.2 (Set.mem_univ (A x - b)) (Set.mem_univ (A y - b)) ha hd had
    change ‖a • (A x - b) + d • (A y - b)‖ ^ 2 ≤
      a * ‖A x - b‖ ^ 2 + d * ‖A y - b‖ ^ 2 at hb
    dsimp [C]
    rw [hA]
    linarith
  have hC : C.toEReal ∈ Γ₀(H) := thm_11_real_mem_gammaZero C hc (by
    exact ((A.continuous.sub continuous_const).norm.pow 2).div_const 2)
  have hdom : (ERealFunction.effectiveDomain C.toEReal ∩ ERealFunction.effectiveDomain g).Nonempty := by
    obtain ⟨u, hu⟩ := hg.2.nonempty
    exact ⟨u, by simp [Function.effectiveDomain_toEReal], hu⟩
  have hadd := ERealFunction.pointwiseAdd_mem_gammaZero C.toEReal g hC hg hdom
  have hproper := ERealFunction.isProper_of_mem_gammaZero hadd
  obtain ⟨hconv, hlsc⟩ := (ERealFunction.mem_gamma_iff _).mp
    (ERealFunction.asEReal_mem_gamma_of_mem_gammaZero hadd)
  exact ⟨hproper, hlsc, hconv⟩

/-- The ratio of largest to smallest eigenvalue of the metric operator. -/
private noncomputable def thm_11_spectral_ratio {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
    (M : H →L[ℝ] H) (hs : M.toLinearMap.IsSymmetric) : ℝ :=
  let hn : 0 < Module.finrank ℝ H := Module.finrank_pos
  hs.eigenvalues rfl ⟨0, hn⟩ / hs.eigenvalues rfl ⟨Module.finrank ℝ H - 1, by omega⟩

private theorem thm_11_one_le_spectral_ratio {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Nontrivial H]
    (M : H →L[ℝ] H) (hs : M.toLinearMap.IsSymmetric)
    (hp : ∀ u, u ≠ 0 → 0 < inner ℝ (M u) u) :
    1 ≤ thm_11_spectral_ratio M hs := by
  unfold thm_11_spectral_ratio
  have hn : 0 < Module.finrank ℝ H := Module.finrank_pos
  let i : Fin (Module.finrank ℝ H) := ⟨Module.finrank ℝ H - 1, by omega⟩
  let v := hs.eigenvectorBasis rfl i
  have hv : ‖v‖ = 1 := (hs.eigenvectorBasis rfl).norm_eq_one i
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  have heq : M v = (hs.eigenvalues rfl i) • v := hs.apply_eigenvectorBasis rfl i
  have hpos := hp v hv0
  rw [heq, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hpos
  apply (le_div_iff₀ hpos).2
  rw [one_mul]
  exact hs.eigenvalues_antitone rfl (show (⟨0, hn⟩ : Fin (Module.finrank ℝ H)) ≤ i by
    exact Nat.zero_le _)

private theorem thm_11_lasso_envelope {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A : H →L[ℝ] G) (b : G) (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H))
    (lam : ERealFunction.PosReal) (hm : (lam : ℝ) * ‖A‖ ^ 2 < 1)
    (hf : IsProperClosedConvex (fun u : H =>
      ((‖A u - b‖ ^ 2 / 2 : ℝ) : EReal) + (g u).val)) :
    let M := ContinuousLinearMap.id ℝ H - (lam : ℝ) • (A.adjoint ∘L A)
    let grad := fun x => (lam : ℝ)⁻¹ • M
      (x - ERealFunction.scaledProximityOperator g hg lam (x - (lam : ℝ) • A.adjoint (A x - b)))
    ∃ env : H → ℝ, ConvexOn ℝ Set.univ env ∧
      HasDifferentiableLipschitzGradient env (lam : ℝ)⁻¹ grad ∧
      ∀ x, def_5 M (fun u => ((‖A u - b‖ ^ 2 / 2 : ℝ) : EReal) + (g u).val)
        (lam : ℝ) x (env x) hf lam.property (thm_11_metric_properties A lam.property hm).1
        (thm_11_metric_properties A lam.property hm).2 := by
  intro M grad
  let l : ℝ := lam
  have hl : 0 < l := lam.property
  have hl0 : l ≠ 0 := ne_of_gt hl
  have hs : ∀ u v, inner ℝ (M u) v = inner ℝ u (M v) :=
    (thm_11_metric_properties A hl hm).1
  have hpd : ∀ u, u ≠ 0 → 0 < inner ℝ (M u) u :=
    (thm_11_metric_properties A hl hm).2
  let Q (u : H) : ℝ := inner ℝ (M u) u / (2 * l)
  have hQ0 (u : H) : 0 ≤ Q u := by
    by_cases hu : u = 0
    · simp [Q, hu]
    · exact div_nonneg (hpd u hu).le (by positivity)
  have hQbound (u : H) : Q u ≤ ‖u‖ ^ 2 / (2 * l) := by
    have hmul : 0 ≤ l * ‖A u‖ ^ 2 := by positivity
    change inner ℝ (u - l • A.adjoint (A u)) u / (2 * l) ≤ _
    rw [inner_sub_left, real_inner_smul_left, A.adjoint_inner_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    gcongr
    linarith
  have hQmetric (u : H) : metricNorm M u ^ 2 / (2 * l) = Q u := by
    have hnonneg : 0 ≤ inner ℝ (M u) u := by
      by_cases hu : u = 0
      · simp [hu]
      · exact (hpd u hu).le
    simp [Q, metricNorm, Real.sq_sqrt hnonneg]
  have hQexpand (u v : H) :
      Q (u + v) = Q u + l⁻¹ * inner ℝ (M u) v + Q v := by
    have hcross : inner ℝ (M v) u = inner ℝ (M u) v := (hs v u).trans (real_inner_comm _ _)
    simp only [Q, map_add, inner_add_right, inner_add_left, hcross]
    field_simp
    <;> ring
  let S (x : H) := x - l • A.adjoint (A x - b)
  let P (x : H) := ERealFunction.scaledProximityOperator g hg lam (S x)
  let C (u : H) : ℝ := ‖A u - b‖ ^ 2 / 2
  let F (u : H) : EReal := (C u : EReal) + (g u).val
  let env (x : H) : ℝ := C (P x) + ((g (P x)).val).toReal + Q (x - P x)
  have hP (x : H) := (thm_11_prox_support g hg lam (S x)).1
  have hPcoe (x : H) : (((g (P x)).val).toReal : EReal) = (g (P x)).val :=
    EReal.coe_toReal (hP x) (ne_of_gt (g (P x)).property)
  have hval (x : H) : (env x : EReal) = F (P x) + (Q (x - P x) : EReal) := by
    simp only [env, F, EReal.coe_add, hPcoe]
  have hCexpand (p v : H) :
      C v = C p + inner ℝ (A p - b) (A (v - p)) + ‖A (v - p)‖ ^ 2 / 2 := by
    dsimp [C]
    rw [show A v - b = (A p - b) + A (v - p) by rw [map_sub]; abel, norm_add_sq_real]
    ring
  have hlow (x y v : H) :
      (↑(env x + inner ℝ (grad x) (y - x)) : EReal) ≤ F v + (Q (y - v) : EReal) := by
    by_cases hv : (g v).val = ⊤
    · simp [F, hv]
    have hvcoe := EReal.coe_toReal hv (ne_of_gt (g v).property)
    have hsupport := (thm_11_prox_support g hg lam (S x)).2 v
    change (↑(l⁻¹ * inner ℝ (S x - P x) (v - P x)) : EReal) +
      (g (P x)).val ≤ (g v).val at hsupport
    rw [← hPcoe x, ← hvcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsupport
    have hsx : S x - P x =
        M (x - P x) - l • A.adjoint (A (P x) - b) := by
      change x - l • A.adjoint (A x - b) - P x =
        x - P x - l • A.adjoint (A (x - P x)) - l • A.adjoint (A (P x) - b)
      have hA : A (x - P x) + (A (P x) - b) = A x - b := by
        rw [map_sub]
        abel
      rw [← hA, map_add, smul_add]
      abel
    have hgrad (v : H) : inner ℝ (grad x) v = l⁻¹ * inner ℝ (M (x - P x)) v := by
      change inner ℝ (l⁻¹ • M (x - P x)) v = _
      rw [real_inner_smul_left]
    have hkey : l⁻¹ * inner ℝ (S x - P x) (v - P x) =
        inner ℝ (grad x) (v - P x) - inner ℝ (A (P x) - b) (A (v - P x)) := by
      rw [hsx, inner_sub_left, real_inner_smul_left, A.adjoint_inner_left, hgrad]
      field_simp
    rw [hkey] at hsupport
    have hq := hQexpand (x - P x) ((y - x) - (v - P x))
    rw [show x - P x + (y - x - (v - P x)) = y - v by abel, ← hgrad,
      inner_sub_right] at hq
    change (↑(env x + inner ℝ (grad x) (y - x)) : EReal) ≤
      (C v : EReal) + (g v).val + (Q (y - v) : EReal)
    rw [← hvcoe, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      hCexpand (P x) v, hq]
    dsimp [env]
    linarith [hQ0 ((y - x) - (v - P x)), sq_nonneg ‖A (v - P x)‖]
  have hlo (x y : H) : env x + inner ℝ (grad x) (y - x) ≤ env y :=
    EReal.coe_le_coe_iff.mp ((hlow x y (P y)).trans_eq (hval y).symm)
  have hhi (x y : H) : env y ≤ env x + inner ℝ (grad x) (y - x) + ‖y - x‖ ^ 2 / (2 * l) := by
    have hb := hlow y y (P x)
    rw [sub_self, inner_zero_right, add_zero] at hb
    have hq := hQexpand (x - P x) (y - x)
    rw [show x - P x + (y - x) = y - P x by abel] at hq
    change (env y : EReal) ≤ (C (P x) : EReal) + (g (P x)).val + (Q (y - P x) : EReal) at hb
    rw [← hPcoe x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hq] at hb
    change env y ≤ env x + inner ℝ (l⁻¹ • M (x - P x)) (y - x) + _
    rw [real_inner_smul_left]
    dsimp [env]
    linarith [hQbound (y - x)]
  obtain ⟨hconv, hsmooth⟩ := thm_11_smooth_of_quadratic_bounds env grad hl hlo hhi
  refine ⟨env, hconv, hsmooth, fun x => ⟨?_, ?_⟩⟩
  · refine ⟨P x, ?_⟩
    change F (P x) + (↑(metricNorm M (x - P x) ^ 2 / (2 * l) : ℝ) : EReal) = _
    rw [hQmetric]
    exact (hval x).symm
  · rintro _ ⟨v, rfl⟩
    change (env x : EReal) ≤ F v + (↑(metricNorm M (x - v) ^ 2 / (2 * l) : ℝ) : EReal)
    rw [hQmetric]
    have hb := hlow x x v
    simpa only [sub_self, inner_zero_right, add_zero] using hb

private theorem thm_11_metric_minimizers {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (F : H → EReal) (env : H → ℝ) (M : H →L[ℝ] H) (lam : ℝ)
    (hlam : 0 < lam) (hsymm : ∀ u v, inner ℝ (M u) v = inner ℝ u (M v))
    (hpos : ∀ u, u ≠ 0 → 0 < inner ℝ (M u) u) (hf : IsProperClosedConvex F)
    (henv : ∀ p, def_5 M F lam p (env p) hf hlam hsymm hpos)
    (xmin : H) (hmin : ∀ u, F xmin ≤ F u) :
    (∀ u, env xmin ≤ env u) ∧ ∀ p, (∀ u, env p ≤ env u) → ∀ u, F p ≤ F u := by
  let Q (p v : H) : ℝ := metricNorm M (p-v) ^ 2 / (2*lam)
  have hQ0 (p v : H) : 0 ≤ Q p v := by dsimp [Q]; positivity
  have hself (p : H) : Q p p = 0 := by simp [Q, metricNorm]
  have hupper (p : H) : (env p : EReal) ≤ F p := by
    have he := (henv p).2 (Set.mem_range_self p)
    change (env p : EReal) ≤ F p + (Q p p : EReal) at he
    simpa [hself] using he
  have hlower (p : H) : F xmin ≤ (env p : EReal) := by
    obtain ⟨v, hv⟩ := (henv p).1
    change F v + (Q p v : EReal) = (env p : EReal) at hv
    have hq : F v + (0 : EReal) ≤ F v + (Q p v : EReal) := by
      apply add_le_add le_rfl
      exact_mod_cast hQ0 p v
    exact (hmin v).trans (by simpa only [add_zero, hv] using hq)
  have hsame := le_antisymm (hlower xmin) (hupper xmin)
  refine ⟨fun u => EReal.coe_le_coe_iff.mp (hsame ▸ hlower u), ?_⟩
  intro p hp u
  have heq : (env p : EReal) = F xmin :=
    le_antisymm ((EReal.coe_le_coe (hp xmin)).trans (hupper xmin)) (hlower p)
  obtain ⟨v, hv⟩ := (henv p).1
  change F v + (Q p v : EReal) = (env p : EReal) at hv
  have hvle : F v ≤ (env p : EReal) := by
    have hq : F v + (0 : EReal) ≤ F v + (Q p v : EReal) := by
      apply add_le_add le_rfl
      exact_mod_cast hQ0 p v
    simpa only [add_zero, hv] using hq
  have hvF : F v = (env p : EReal) := le_antisymm hvle (heq ▸ hmin v)
  have hq : Q p v = 0 := by
    rw [hvF, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hv
    linarith
  have hsamepv : p = v := by
    by_contra hne
    have hquad := hpos (p-v) (sub_ne_zero.mpr hne)
    have hnorm : 0 < metricNorm M (p-v) := Real.sqrt_pos.2 hquad
    exact (ne_of_gt (div_pos (sq_pos_of_pos hnorm) (by positivity))) hq
  simpa [hsamepv] using (show F v ≤ F u from hvF.le.trans (heq ▸ hmin u))

/-- The author version's Theorem 8.1, with the canonical IPAHDD-C-lasso recurrence. -/
theorem thm_11 {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H] [Nontrivial H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G]
    (x y z : ℕ → H) (A : H →L[ℝ] G) (b : G)
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H))
    (φ : H → ℝ) (xmin : H) (lam : ERealFunction.PosReal) (r h γ β : ℝ)
    (hMetric : (lam : ℝ) * ‖A‖ ^ 2 < 1)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hFMin : ∀ u, ((‖A xmin - b‖ ^ 2 / 2 : ℝ) : EReal) + (g xmin).val ≤
      ((‖A u - b‖ ^ 2 / 2 : ℝ) : EReal) + (g u).val)
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β)
    (hstep : 0 < h / (1 + γ * h))
    (halgo : algo_8 x y z A b g hg φ r hdf lam h γ β hstep)
    (hSpectral :
      let M := ContinuousLinearMap.id ℝ H - (lam : ℝ) • (A.adjoint ∘L A)
      0 ≤ γ / h - (1 / (2 * (lam : ℝ))) *
        Real.sqrt (thm_11_spectral_ratio M (thm_11_metric_properties A lam.property hMetric).1) *
          (γ * β + 1)) :
    (∃ xLim, (∀ u, ((‖A xLim - b‖ ^ 2 / 2 : ℝ) : EReal) + (g xLim).val ≤
        ((‖A u - b‖ ^ 2 / 2 : ℝ) : EReal) + (g u).val) ∧
      Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
    (∃ k0, ∀ k ≥ k0, h⁻¹ • (x (k + 1) - x k) + β • z k = 0) ∧
    Summable (fun k => ‖z (k + 1)‖ ^ 2) := by
  let M := ContinuousLinearMap.id ℝ H - (lam : ℝ) • (A.adjoint ∘L A)
  let L := (lam : ℝ)⁻¹
  have hLpos : 0 < L := inv_pos.mpr lam.property
  have hmetric := thm_11_metric_properties A lam.property hMetric
  have hRatio : 1 ≤ thm_11_spectral_ratio M hmetric.1 :=
    thm_11_one_le_spectral_ratio M hmetric.1 hmetric.2
  have hSqrt : 1 ≤ Real.sqrt (thm_11_spectral_ratio M hmetric.1) := by
    simpa using Real.sqrt_le_sqrt hRatio
  have hden : 0 < γ * β + 1 := by linarith [mul_pos hparams.2.1 hparams.2.2]
  have hCFL : h * L ≤ 2 * γ / (γ * β + 1) := by
    have hbase : 1 / (2 * (lam : ℝ)) * (γ * β + 1) ≤ γ / h := calc
      _ ≤ 1 / (2 * (lam : ℝ)) * Real.sqrt (thm_11_spectral_ratio M hmetric.1) *
          (γ * β + 1) := by
        apply mul_le_mul_of_nonneg_right _ hden.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hSqrt
          (one_div_nonneg.mpr (mul_nonneg (by norm_num) lam.property.le))
      _ ≤ γ / h := sub_nonneg.mp hSpectral
    have hbase' := (le_div_iff₀ hparams.1).mp hbase
    apply (le_div_iff₀ hden).mpr
    have hcoef : 1 / (2 * (lam : ℝ)) = L / 2 := by
      dsimp [L]
      field_simp [ne_of_gt lam.property]
    rw [hcoef] at hbase'
    nlinarith only [hbase']
  let grad (v : H) : H := (lam : ℝ)⁻¹ • M
    (v - ERealFunction.scaledProximityOperator g hg lam (v - (lam : ℝ) • A.adjoint (A v - b)))
  have hFProper := thm_11_lasso_proper A b g hg
  obtain ⟨env, hEnvConvex, hEnvSmooth, hEnvelope⟩ :=
    thm_11_lasso_envelope A b g hg lam hMetric hFProper
  have hφ := thm_11_real_mem_gammaZero φ hdf.1 hdf.2.1
  let proxφ := ERealFunction.scaledProximityOperator φ.toEReal hφ ⟨h / (1 + γ * h), hstep⟩
  have hproxφ : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hstep⟩ : ERealFunction.PosReal) • φ.toEReal) x (proxφ x) := by
    intro x
    let t : ERealFunction.PosReal := ⟨h / (1 + γ * h), hstep⟩
    simpa [proxφ, t, ERealFunction.scaledProximityOperator] using
      ERealFunction.proximityOperator_isProxPoint (t • φ.toEReal)
        (ERealFunction.hasUniqueProxPoint_of_mem_gammaZero
          (ERealFunction.smul_mem_gammaZero φ.toEReal hφ t)) x
  have hz (k : ℕ) : z k = grad (x k) := by
    exact halgo.1 k
  have hgen (k : ℕ) (hk : 1 ≤ k) :
      y k = h⁻¹ • (x k - x (k - 1)) + β • z (k - 1) ∧
      x (k + 1) = x k - (β * h) • z k + h • proxφ
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • z k) := by
    cases k with
    | zero => omega
    | succ k => simpa only [Nat.add_sub_cancel] using halgo.2 k
  obtain ⟨hEnvMin, hArgminBridge⟩ := thm_11_metric_minimizers
    (fun u => ((‖A u - b‖ ^ 2 / 2 : ℝ) : EReal) + (g u).val) env
    (ContinuousLinearMap.id ℝ H - (lam : ℝ) • (A.adjoint ∘L A)) (lam : ℝ)
    lam.property hmetric.1 hmetric.2 hFProper hEnvelope xmin hFMin
  have hbdd : BddBelow (Set.range env) := by
    refine ⟨env xmin, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hEnvMin u
  have hgenC1 : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • proxφ
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) := by
    intro k hk
    simpa [hz] using hgen k hk
  have hsumGrad := (thm_1 x y env φ grad proxφ L r h γ β hEnvSmooth hdf hr hbdd
    hparams hCFL hstep hproxφ hgenC1).2.1
  have hfiniteGrad := thm_11_finite_identification x y env φ grad proxφ L r h γ β
    hEnvSmooth hdf hr hbdd hparams hCFL hstep hproxφ hgenC1
  have hsumZ : Summable (fun k => ‖z (k + 1)‖ ^ 2) := by
    simpa [hz] using hsumGrad
  have hfinite : ∃ k0, ∀ k ≥ k0,
      h⁻¹ • (x (k + 1) - x k) + β • z k = 0 := by
    rcases hfiniteGrad with ⟨k0, hk0⟩
    refine ⟨k0, fun k hk => ?_⟩
    simpa [hz] using hk0 k hk
  refine ⟨?_, hfinite, hsumZ⟩
  rcases hfinite with ⟨k0, hk0⟩
  let X : ℕ → H := fun n => x (k0 + n)
  have hiter : ∀ n, X (n + 1) = X n - (h * β) • grad (X n) := by
    intro n
    have hzero := hk0 (k0 + n) (Nat.le_add_right _ _)
    rw [hz] at hzero
    have hh0 : h ≠ 0 := ne_of_gt hparams.1
    have hinv : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    have hmul_inv : h * h⁻¹ = 1 := mul_inv_cancel₀ hh0
    have hscaled := congrArg (fun v : H => h • v) hzero
    change h • (h⁻¹ • (x (k0 + n + 1) - x (k0 + n)) +
      β • grad (x (k0 + n))) = h • 0 at hscaled
    rw [show k0 + n + 1 = k0 + (n + 1) by omega] at hscaled
    have hscaled' : x (k0 + (n + 1)) - x (k0 + n) +
        (h * β) • grad (x (k0 + n)) = 0 := by
      simpa [smul_sub, smul_add, smul_smul, hinv, hmul_inv] using hscaled
    calc
      X (n + 1) = x (k0 + (n + 1)) := rfl
      _ = x (k0 + n) - (h * β) • grad (x (k0 + n)) := by
        rw [show x (k0 + (n + 1)) =
          (x (k0 + (n + 1)) - x (k0 + n) +
            (h * β) • grad (x (k0 + n))) + x (k0 + n) -
              (h * β) • grad (x (k0 + n)) by abel]
        rw [hscaled']
        simp
      _ = X n - (h * β) • grad (X n) := rfl
  let s : ℝ := h * β
  have hs : 0 < s ∧ s < 2 / L := by
    constructor
    · exact mul_pos hparams.1 hparams.2.2
    · apply (lt_div_iff₀ hLpos).2
      have hden : 0 < γ * β + 1 := by
        nlinarith [mul_pos hparams.2.1 hparams.2.2]
      have hbound : h * L * β ≤ (2 * γ / (γ * β + 1)) * β :=
        mul_le_mul_of_nonneg_right hCFL hparams.2.2.le
      have hstrict : (2 * γ / (γ * β + 1)) * β < 2 := by
        rw [show (2 * γ / (γ * β + 1)) * β = (2 * γ * β) / (γ * β + 1) by ring]
        apply (div_lt_iff₀ hden).2
        nlinarith [mul_pos hparams.2.1 hparams.2.2]
      dsimp [s]
      calc
        h * β * L = h * L * β := by ring
        _ ≤ (2 * γ / (γ * β + 1)) * β := hbound
        _ < 2 := hstrict
  rcases thm_11_fixed_step_gradient_descent_weak env grad L s X xmin hEnvConvex hEnvSmooth hs
    hEnvMin hiter with ⟨xLim, hEnvLim, hweakX⟩
  have hstrongX : Filter.Tendsto X Filter.atTop (nhds xLim) := by
    simpa using
      ((thm_11_weak_symm_continuous_of_finiteDimensional (H := H)).tendsto xLim).comp hweakX
  have hstrong : Filter.Tendsto x Filter.atTop (nhds xLim) := by
    have hstrongX' : Filter.Tendsto (fun n => x (n + k0)) Filter.atTop (nhds xLim) := by
      simpa [X, Nat.add_comm] using hstrongX
    exact (Filter.tendsto_add_atTop_iff_nat k0).mp hstrongX'
  exact ⟨xLim, hArgminBridge xLim hEnvLim, hstrong⟩
