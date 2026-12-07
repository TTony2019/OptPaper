import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2

private theorem convex_supporting_gradient_local {H : Type*} [NormedAddCommGroup H]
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

private theorem smoothness_gradient_local {H : Type*} [NormedAddCommGroup H]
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

private theorem baillon_haddad_inner_local {H : Type*} [NormedAddCommGroup H]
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
    exact smoothness_gradient_local f grad L hHasGradient hlip z u
  have hBregman : ∀ a b : H,
      (2 * (L : ℝ))⁻¹ * ‖grad a - grad b‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
    intro a b
    let d : H := grad a - grad b
    let w : H := a - ((L : ℝ)⁻¹) • d
    have hlow := convex_supporting_gradient_local f grad hconvex hHasGradient b w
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

private theorem fejer_distances_and_residual_tendsto_zero {H : Type*} [NormedAddCommGroup H]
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

private lemma gradient_eq_zero_of_global_min {H : Type*} [NormedAddCommGroup H]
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

private lemma inner_tendsto_zero_of_tendsto_zero_of_bounded_right {H : Type*}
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
theorem ext_thm_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (L s : ℝ) (x : ℕ → H) (xmin : H)
    (hconvex : ConvexOn ℝ Set.univ f) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hs : 0 < s ∧ s < 2 / L) (hmin : ∀ z, f xmin ≤ f z)
    (hiter : ∀ k, x (k + 1) = x k - s • grad (x k)) :
    ∃ xLim, (∀ z, f xLim ≤ f z) ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H xLim)) := by
  rcases hL with ⟨hdiff, hgrad, hgradLip⟩
  have hxmin0 : grad xmin = 0 :=
    gradient_eq_zero_of_global_min f grad (fun u ↦ by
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
    simpa [Lnn] using baillon_haddad_inner_local f grad Lnn hLpos hconvex hgradAt hLip u v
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
  have hdistres := fejer_distances_and_residual_tendsto_zero M x β xmin hβ hcocoM hMmin hMstep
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
      have hab := convex_supporting_gradient_local f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) a b
      have hba := convex_supporting_gradient_local f grad hconvex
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
        inner_tendsto_zero_of_tendsto_zero_of_bounded_right hphiGrad0 hrightBound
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
      (convex_supporting_gradient_local f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) z)
  have hCnonempty : C.Nonempty := ⟨xmin, hmin⟩
  have hdist : ∀ z ∈ C, ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l) := by
    intro z hz
    have hgradz : grad z = 0 := gradient_eq_zero_of_global_min f grad hgradAt hz
    have hMz : M z = 0 := by simp [M, hgradz]
    exact (fejer_distances_and_residual_tendsto_zero M x β z hβ hcocoM hMz hMstep).1
  rcases opial_lemma hCnonempty x hdist hcluster with ⟨xLim, hxLimC, hxLim⟩
  exact ⟨xLim, hxLimC, hxLim⟩
