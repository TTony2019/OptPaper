import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_3
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

/-- A differentiable convex function lies above each of its tangent hyperplanes. -/
private theorem convex_gradient_support {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H}
    (hconv : ConvexOn ℝ Set.univ f)
    (hdir : ∀ z v : H, HasDerivAt (fun s : ℝ => f (z + s • v))
      (inner ℝ (gradf z) v) 0) (x y : H) :
    f x - f y ≤ inner ℝ (gradf x) (x - y) := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x y
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (x + s • (y - x))) := by
    simpa [line, Function.comp_def, AffineMap.lineMap_apply_module, sub_eq_add_neg,
      add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hconv.comp_affineMap line
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hdir x (y - x))
  rw [slope] at hslope
  norm_num [vsub_eq_sub, sub_eq_add_neg, add_smul] at hslope
  simp only [inner_add_right, inner_neg_right] at hslope
  rw [inner_sub_right]
  linarith

/-- Gradients of a convex differentiable function are monotone. -/
private theorem explicit_convex_gradient_monotone {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H}
    (hconv : ConvexOn ℝ Set.univ f)
    (hdir : ∀ z v : H, HasDerivAt (fun s : ℝ => f (z + s • v))
      (inner ℝ (gradf z) v) 0) (p q : H) :
    0 ≤ inner ℝ (gradf p - gradf q) (p - q) := by
  have hp := convex_gradient_support hconv hdir p q
  have hq := convex_gradient_support hconv hdir q p
  have hq' : f q - f p ≤ -inner ℝ (gradf q) (p - q) := by
    calc
      f q - f p ≤ inner ℝ (gradf q) (q - p) := hq
      _ = -inner ℝ (gradf q) (p - q) := by
        rw [inner_sub_right, inner_sub_right]
        ring
  rw [inner_sub_left]
  linarith

/-- At a global minimizer, the supplied gradient vanishes. -/
private theorem explicit_minimizer_gradient_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {y : H}
    (hmin : ∀ z : H, f y ≤ f z) (hgrad : HasGradientAt f (gradf y) y) :
    gradf y = 0 := by
  have hminOn : IsMinOn f Set.univ y := by
    intro z _
    exact hmin z
  have hderiv_zero :=
    (hminOn.isLocalMin (by simp)).hasFDerivAt_eq_zero hgrad.hasFDerivAt
  exact (InnerProductSpace.toDualMap ℝ H).injective (by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hderiv_zero)

/-- Chain rule for the objective along a differentiable trajectory. -/
private theorem explicit_objective_path_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H}
    {x dx : ℝ → H} {u : ℝ} (hgrad : HasGradientAt f (gradf (x u)) (x u))
    (hx : HasDerivAt x (dx u) u) :
    HasDerivAt (fun s : ℝ => f (x s)) (inner ℝ (gradf (x u)) (dx u)) u := by
  simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply] using
    HasFDerivAt.comp_hasDerivAt (l := f) (f := x) u hgrad.hasFDerivAt hx

/-- Derivative of the auxiliary variable used in the Lyapunov energy. -/
private theorem explicit_v_deriv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (α β t : ℝ) (gradf : H → H) (e de x dx ddx dgradf : ℝ → H)
    (xstar : H) (hx : HasDerivAt x (dx t) t)
    (hdx : HasDerivAt dx (ddx t) t)
    (hgrad : HasDerivAt (fun s => gradf (x s)) (dgradf t) t)
    (hdyn : ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (ht : 0 < t) :
    HasDerivAt
      (fun s => (α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
      (-t • (1 - β / t) • gradf (x t) - t • explicitPerturbation β e de t) t := by
  have hq : HasDerivAt (fun s => dx s + β • gradf (x s))
      (ddx t + β • dgradf t) t := hdx.add (hgrad.const_smul β)
  have hv := ((hx.sub_const xstar).const_smul (α - 1)).add
    ((hasDerivAt_id t).smul hq)
  have hddx : ddx t + β • dgradf t =
      -(α / t) • dx t - β • de t - gradf (x t) - e t := by
    calc
      ddx t + β • dgradf t =
          (ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t) -
            ((α / t) • dx t + β • de t + gradf (x t) + e t) := by module
      _ = -(α / t) • dx t - β • de t - gradf (x t) - e t := by rw [hdyn]; module
  convert hv using 1
  simp only [id_eq]
  rw [hddx]
  simp only [explicitPerturbation, smul_sub, smul_add, smul_smul]
  have hα : t * (α / t) = α := by field_simp [ht.ne']
  have hαneg : t * -(α / t) = -α := by rw [mul_neg, hα]
  have hgrad_coeff : -t * (1 - β / t) = β - t := by
    field_simp [ht.ne']
    ring
  rw [hαneg, hgrad_coeff]
  module

/-- Derivative of the squared norm of a differentiable Hilbert-valued path. -/
private theorem explicit_v_norm_sq_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (V : ℝ → H) (V' : H) (u : ℝ)
    (hV : HasDerivAt V V' u) :
    HasDerivAt (fun s : ℝ => ‖V s‖ ^ 2) (2 * inner ℝ (V u) V') u := by
  simpa using hV.norm_sq

/-- The combined perturbation is controlled by the two error components. -/
private theorem norm_explicitPerturbation_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (β : ℝ) (e de : ℝ → H) (hβ : 0 ≤ β) (t : ℝ) :
    ‖explicitPerturbation β e de t‖ ≤ ‖e t‖ + β * ‖de t‖ := by
  calc
    ‖explicitPerturbation β e de t‖ = ‖e t + β • de t‖ := rfl
    _ ≤ ‖e t‖ + ‖β • de t‖ := norm_add_le _ _
    _ = ‖e t‖ + β * ‖de t‖ := by rw [norm_smul, Real.norm_of_nonneg hβ]

/-- Positivity estimates for the tail coefficients in the Lyapunov energy. -/
private theorem explicit_tail_coefficients (α β a t : ℝ)
    (hα : 3 < α) (hβ : 0 < β) (ha : 0 < a)
    (hthreshold : β * (α - 2) / (α - 3) < a) (hat : a ≤ t) :
    0 < (α - 3) - β * (α - 2) / a ∧
      (α - 3) * t - β * (α - 2) ≥
        ((α - 3) - β * (α - 2) / a) * t ∧
      t ^ 2 / (α - 2) ≤ t ^ 2 - β * t := by
  have hα3 : 0 < α - 3 := by linarith
  have hα2 : 0 < α - 2 := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have ht : 0 < t := ha.trans_le hat
  have hba : β * (α - 2) < a * (α - 3) := by
    apply (div_lt_iff₀ hα3).mp
    simpa [mul_comm, mul_left_comm, mul_assoc] using hthreshold
  have hc : 0 < (α - 3) - β * (α - 2) / a := by
    apply (sub_pos).mpr
    exact (div_lt_iff₀ ha).mpr (by simpa [mul_comm] using hba)
  refine ⟨hc, ?_, ?_⟩
  · have hrewrite : ((α - 3) - β * (α - 2) / a) * t =
        (α - 3) * t - β * (α - 2) * (t / a) := by field_simp [ha_ne]
    rw [hrewrite]
    have hta : t / a ≥ 1 := (one_le_div₀ ha).mpr hat
    nlinarith [mul_le_mul_of_nonneg_left hta (mul_nonneg hβ.le hα2.le)]
  · have hratio : β / t ≤ 1 - 1 / (α - 2) := by
      have hβt : β / t ≤ β / a := by
        exact div_le_div_of_nonneg_left hβ.le ha hat
      have hβa : β / a < (α - 3) / (α - 2) := by
        exact (div_lt_div_iff₀ ha hα2).mpr (by nlinarith [hba])
      calc
        β / t ≤ β / a := hβt
        _ ≤ (α - 3) / (α - 2) := hβa.le
        _ = 1 - 1 / (α - 2) := by field_simp [ne_of_gt hα2]; ring
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hfactor : 1 / (α - 2) ≤ 1 - β / t := by linarith
    calc
      t ^ 2 / (α - 2) = t ^ 2 * (1 / (α - 2)) := by ring
      _ ≤ t ^ 2 * (1 - β / t) := mul_le_mul_of_nonneg_left hfactor ht2
      _ = t ^ 2 - β * t := by field_simp [ne_of_gt ht]

/-- The trajectory components used in the finite-horizon energy are continuous. -/
private theorem explicit_energy_ingredients_continuous {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (β : ℝ) (e de x dx gradpath : ℝ → H)
    (hx : ∀ t, HasDerivAt x (dx t) t) (hdx : ∀ t, HasDerivAt dx (gradpath t) t)
    (he : ∀ t, HasDerivAt e (de t) t) (hde : Continuous de) :
    Continuous x ∧ Continuous dx ∧ Continuous e ∧ Continuous de ∧
      Continuous (explicitPerturbation β e de) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hdx_cont : Continuous dx := continuous_iff_continuousAt.2 fun t => (hdx t).continuousAt
  have he_cont : Continuous e := continuous_iff_continuousAt.2 fun t => (he t).continuousAt
  refine ⟨hx_cont, hdx_cont, he_cont, hde, ?_⟩
  simpa [explicitPerturbation] using he_cont.add (hde.const_smul β)

/-- The finite-horizon Lyapunov energy has the cancellation identity (25). -/
private theorem explicit_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β T u : ℝ) (f : H → ℝ) (gradf : H → H) (e de x dx : ℝ → H)
    (xstar : H) (hu : 0 < u)
    (hobj : HasDerivAt (fun s : ℝ => f (x s))
      (inner ℝ (gradf (x u)) (dx u)) u)
    (hv : HasDerivAt
      (fun s => (α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
      (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u) u)
    (hqcont : Continuous (fun s => s * inner ℝ
      ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
      (explicitPerturbation β e de s))) :
    HasDerivAt
      (fun s => (s ^ 2 - β * s) * (f (x s) - f xstar) +
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ ^ 2 / 2 -
          ∫ r in s..T, r * inner ℝ
            ((α - 1) • (x r - xstar) + r • (dx r + β • gradf (x r)))
            (explicitPerturbation β e de r))
      ((2 * u - β) * (f (x u) - f xstar) -
        (α - 1) * u * (1 - β / u) * inner ℝ (gradf (x u)) (x u - xstar) -
        β * (u ^ 2 - β * u) * ‖gradf (x u)‖ ^ 2) u := by
  let V : ℝ → H := fun s => (α - 1) • (x s - xstar) +
    s • (dx s + β • gradf (x s))
  let q : ℝ → ℝ := fun s => s * inner ℝ (V s) (explicitPerturbation β e de s)
  have hdelta : HasDerivAt (fun s : ℝ => s ^ 2 - β * s) (2 * u - β) u := by
    convert ((hasDerivAt_pow 2 u).sub ((hasDerivAt_const (x := u) (c := β)).mul
      (hasDerivAt_id u))) using 1 <;> ring
  have hgap : HasDerivAt (fun s : ℝ => f (x s) - f xstar)
      (inner ℝ (gradf (x u)) (dx u)) u := hobj.sub_const _
  have hfirst := hdelta.mul hgap
  have hv' : HasDerivAt V
      (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u) u := by
    simpa [V] using hv
  have hsecond := (explicit_v_norm_sq_deriv V
      (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u) u hv').div_const 2
  have hq : Continuous q := by simpa [q, V] using hqcont
  have hthird : HasDerivAt (fun s : ℝ => - ∫ r in s..T, q r) (q u) u := by
    simpa using (intervalIntegral.integral_hasDerivAt_left
      (hq.intervalIntegrable u T) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).neg
  convert hfirst.add hsecond |>.add hthird using 1
  simp only [V, q, explicitPerturbation, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hu.ne']
  simp only [starRingEnd_apply, star_trivial]
  rw [real_inner_comm (x u) (gradf (x u)), real_inner_comm xstar (gradf (x u)),
    real_inner_comm (dx u) (gradf (x u))]
  ring

/-- Convex support and the tail coefficients turn (25) into the descent inequality (26). -/
private theorem explicit_energy_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β u c : ℝ) (E : ℝ → ℝ) (gap support : ℝ) (g : H)
    (hα : 3 < α) (hu : 0 < u)
    (hgap : 0 ≤ gap) (hsupport : gap ≤ support)
    (hcoeff : c * u ≤ (α - 3) * u - β * (α - 2))
    (hdelta : u ^ 2 / (α - 2) ≤ u ^ 2 - β * u)
    (hE : HasDerivAt E ((2 * u - β) * gap -
      (α - 1) * u * (1 - β / u) * support -
      β * (u ^ 2 - β * u) * ‖g‖ ^ 2) u) :
    deriv E u + β * (u ^ 2 - β * u) * ‖g‖ ^ 2 + c * u * gap ≤ 0 := by
  have hα2 : 0 < α - 2 := by linarith
  have hweight : 0 ≤ 1 - β / u := by
    have hsq : 0 < u ^ 2 := sq_pos_of_pos hu
    have hmul : u ^ 2 / (α - 2) ≤ u ^ 2 * (1 - β / u) := by
      convert hdelta using 1 <;> field_simp [hu.ne']
    have : 0 < 1 / (α - 2) := one_div_pos.mpr hα2
    have hfactor : 1 / (α - 2) ≤ 1 - β / u := by
      apply le_of_mul_le_mul_left (a := u ^ 2) ?_ hsq
      simpa [div_eq_mul_inv, mul_comm] using hmul
    linarith
  have hA : 0 ≤ (α - 1) * u * (1 - β / u) := by
    have hα1 : 0 ≤ α - 1 := by linarith [hα2]
    positivity
  have hsuppmul : (α - 1) * u * (1 - β / u) * gap ≤
      (α - 1) * u * (1 - β / u) * support := mul_le_mul_of_nonneg_left hsupport hA
  have halgebra : (α - 1) * u * (1 - β / u) - (2 * u - β) =
      (α - 3) * u - β * (α - 2) := by field_simp [hu.ne']; ring
  rw [hE.deriv]
  nlinarith

/-- A bounded nonnegative continuous prefix integral is integrable on a tail. -/
private theorem explicit_integrableOn_Ici_of_nonneg_prefix_bound (a K : ℝ) (q : ℝ → ℝ)
    (hcont : ContinuousOn q (Set.Ici a))
    (hnonneg : ∀ t ∈ Set.Ici a, 0 ≤ q t)
    (hprefix : ∀ T, a ≤ T → ∫ s in a..T, q s ≤ K) :
    MeasureTheory.IntegrableOn q (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
    K a (b := fun n : ℕ => a + n)
  · intro n
    have han : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le]
    · exact (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc han
    · exact han
  · simpa [add_comm] using Filter.tendsto_atTop_add_const_right Filter.atTop a
      tendsto_natCast_atTop_atTop
  · filter_upwards [] with n
    have han : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hnorm : (∫ s : ℝ in a..a + (n : ℝ), ‖q s‖) =
        ∫ s : ℝ in a..a + (n : ℝ), q s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [Set.uIoc_of_le han] at hs
      exact Real.norm_of_nonneg (hnonneg s hs.1.le)
    rw [hnorm]
    exact hprefix _ han

/-- Join a compact initial interval to an integrable tail. -/
private theorem explicit_integrableOn_Ici_join_compact (t₀ a : ℝ) (h : t₀ ≤ a)
    (q : ℝ → ℝ) (hcompact : MeasureTheory.IntegrableOn q (Set.Icc t₀ a))
    (htail : MeasureTheory.IntegrableOn q (Set.Ici a)) :
    MeasureTheory.IntegrableOn q (Set.Ici t₀) := by
  have hcover : Set.Ici t₀ = Set.Icc t₀ a ∪ Set.Ici a := by
    ext t
    constructor
    · intro ht
      by_cases hat : a ≤ t
      · exact Or.inr hat
      · exact Or.inl ⟨ht, le_of_not_ge hat⟩
    · intro ht
      rcases ht with ht | ht
      · exact ht.1
      · exact h.trans ht
  rw [hcover]
  exact MeasureTheory.integrableOn_union.mpr ⟨hcompact, htail⟩

/-- Monotonicity of a gradient also gives positivity of its derivative along a path. -/
private theorem explicit_monotone_path_derivative_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (g : H → H) (x dg dx : ℝ → H) (t : ℝ)
    (hmono : ∀ p q : H, 0 ≤ inner ℝ (g p - g q) (p - q))
    (hx : HasDerivAt x (dx t) t) (hg : HasDerivAt (fun s => g (x s)) (dg t) t) :
    0 ≤ inner ℝ (dx t) (dg t) := by
  have hquot : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ inner ℝ (r⁻¹ • (g (x (t + r)) - g (x t)))
        (r⁻¹ • (x (t + r) - x t)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : 0 < r := hr
    have hm := hmono (x (t + r)) (x t)
    have hr2 : 0 ≤ r⁻¹ * r⁻¹ := mul_nonneg (inv_nonneg.mpr hr0.le) (inv_nonneg.mpr hr0.le)
    rw [inner_smul_left, inner_smul_right]
    have hscale : (r⁻¹ * r⁻¹) * inner ℝ (g (x (t + r)) - g (x t))
        (x (t + r) - x t) ≥ 0 := mul_nonneg hr2 hm
    simpa [starRingEnd_apply, mul_assoc] using hscale
  have hgt : Filter.Tendsto (fun r : ℝ => r⁻¹ • (g (x (t + r)) - g (x t)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dg t)) := by
    simpa [add_comm] using hg.tendsto_slope_zero_right
  have hxt : Filter.Tendsto (fun r : ℝ => r⁻¹ • (x (t + r) - x t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (dx t)) := by
    simpa [add_comm] using hx.tendsto_slope_zero_right
  have hlim := Filter.Tendsto.inner (𝕜 := ℝ) hgt hxt
  have hnonneg : 0 ≤ inner ℝ (dg t) (dx t) :=
    ge_of_tendsto hlim hquot
  simpa [real_inner_comm] using hnonneg

set_option maxHeartbeats 800000 in
private theorem explicit_convergence_of_continuous_extensions {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (gradf : H → H) (e de x dx : ℝ → H)
    (hα : 3 < α) (hβ : 0 < β) (hf_C2 : ContDiff ℝ 2 f) (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hconvex : ConvexOn ℝ Set.univ f) (hmin : (minimizers f).Nonempty)
    (hminimizer : ∀ xstar, xstar ∈ minimizers f → ∀ z, f xstar ≤ f z) (ht₀ : 0 < t₀)
    (ddx dgradf : ℝ → H)
    (hx_cont : Continuous x) (hdx_cont : Continuous dx) (he_cont : Continuous e)
    (hde_cont' : Continuous de)
    (hx_deriv : ∀ t, t₀ < t → HasDerivAt x (dx t) t)
    (hdx_deriv : ∀ t, t₀ < t → HasDerivAt dx (ddx t) t)
    (hgrad_path_deriv : ∀ t, t₀ < t → HasDerivAt (fun s => gradf (x s)) (dgradf t) t)
    (hdyn : ∀ t, t₀ < t →
      ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (hgrad_path_cont : Continuous (fun s => gradf (x s)))
    (he : MeasureTheory.IntegrableOn (fun t => t * ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => t * ‖de t‖) (Set.Ici t₀)) :
    (∀ ε > 0, ∃ T, ∀ t, T ≤ t → |t^2 * (f (x t) - sInf (Set.range f))| ≤ ε) ∧
    MeasureTheory.IntegrableOn (fun t => t^2 * ‖gradf (x t)‖^2) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => t * (f (x t) - sInf (Set.range f))) (Set.Ici t₀) ∧
    (∀ xstar, xstar ∈ minimizers f → MeasureTheory.IntegrableOn
      (fun t => t * inner ℝ (gradf (x t)) (x t - xstar)) (Set.Ici t₀)) ∧
    MeasureTheory.IntegrableOn (fun t => t * ‖dx t‖^2) (Set.Ici t₀) ∧
    Filter.Tendsto (fun t => t * ‖dx t‖) Filter.atTop (nhds 0) := by
  rcases hmin with ⟨xstar, hxstar⟩
  rw [minimizers] at hxstar
  have hmin_eq : f xstar = sInf (Set.range f) := hxstar
  have hmin_le : ∀ z : H, f xstar ≤ f z := hminimizer xstar (by simpa [minimizers] using hxstar)
  have hgap_nonneg : ∀ t : ℝ, 0 ≤ f (x t) - f xstar := fun t => sub_nonneg.mpr (hmin_le _)
  have hgradf_xstar : gradf xstar = 0 :=
    explicit_minimizer_gradient_eq_zero hmin_le (hgradf xstar)
  have htail_start : ∃ a : ℝ, t₀ < a ∧ β * (α - 2) / (α - 3) < a := by
    obtain ⟨a, ha⟩ := exists_gt (max t₀ (β * (α - 2) / (α - 3)))
    exact ⟨a, lt_of_le_of_lt (le_max_left _ _) ha,
      lt_of_le_of_lt (le_max_right _ _) ha⟩
  rcases htail_start with ⟨a, ht₀a, ha_threshold⟩
  have ha_pos : 0 < a := ht₀.trans ht₀a
  have htail_coefficients : ∀ t, a ≤ t →
      0 < (α - 3) - β * (α - 2) / a ∧
        (α - 3) * t - β * (α - 2) ≥
          ((α - 3) - β * (α - 2) / a) * t ∧
        t ^ 2 / (α - 2) ≤ t ^ 2 - β * t := by
    intro t hat
    exact explicit_tail_coefficients α β a t hα hβ ha_pos ha_threshold hat
  have hobjective_deriv : ∀ u : ℝ, t₀ < u →
      HasDerivAt (fun s : ℝ => f (x s))
        (inner ℝ (gradf (x u)) (dx u)) u := by
    intro u hu
    exact explicit_objective_path_deriv (hgradf (x u)) (hx_deriv u hu)
  have hdirectional : ∀ z v : H,
      HasDerivAt (fun s : ℝ => f (z + s • v)) (inner ℝ (gradf z) v) 0 := by
    intro z v
    have hline : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
      convert (hasDerivAt_const (x := (0 : ℝ)) (c := z)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> simp
    convert explicit_objective_path_deriv (x := fun s : ℝ => z + s • v)
      (dx := fun _ => v) (hgradf (z + (0 : ℝ) • v)) hline using 1 <;> simp
  have hsupport : ∀ t : ℝ,
      f (x t) - f xstar ≤ inner ℝ (gradf (x t)) (x t - xstar) := by
    intro t
    exact convex_gradient_support hconvex hdirectional (x t) xstar
  have hgradf_eq_gradient : gradf = gradient f := by
    funext z
    exact (hgradf z).unique ((hgradf z).differentiableAt.hasGradientAt)
  have hgradient_monotone : ∀ p q : H,
      0 ≤ inner ℝ (gradf p - gradf q) (p - q) := by
    intro p q
    exact explicit_convex_gradient_monotone hconvex hdirectional p q
  have hg_cont : Continuous (explicitPerturbation β e de) :=
    he_cont.add (hde_cont'.const_smul β)
  have hV_cont : Continuous (fun s => (α - 1) • (x s - xstar) +
      s • (dx s + β • gradf (x s))) := by
    exact ((hx_cont.sub continuous_const).const_smul (α - 1)).add
      (continuous_id.smul (hdx_cont.add (hgrad_path_cont.const_smul β)))
  have hq_cont : Continuous (fun s => s * inner ℝ
      ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
      (explicitPerturbation β e de s)) := by
    exact continuous_id.mul (hV_cont.inner hg_cont)
  let E : ℝ → ℝ → ℝ := fun T s =>
    (s ^ 2 - β * s) * (f (x s) - f xstar) +
      ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ ^ 2 / 2 -
        ∫ r in s..T, r * inner ℝ
          ((α - 1) • (x r - xstar) + r • (dx r + β • gradf (x r)))
          (explicitPerturbation β e de r)
  have hE_deriv : ∀ T u : ℝ, t₀ < u →
      HasDerivAt (E T)
        ((2 * u - β) * (f (x u) - f xstar) -
          (α - 1) * u * (1 - β / u) * inner ℝ (gradf (x u)) (x u - xstar) -
          β * (u ^ 2 - β * u) * ‖gradf (x u)‖ ^ 2) u := by
    intro T u hu
    simpa [E] using explicit_energy_deriv α β T u f gradf e de x dx xstar (ht₀.trans hu)
      (hobjective_deriv u hu)
      (explicit_v_deriv α β u gradf e de x dx ddx dgradf xstar
        (hx_deriv u hu) (hdx_deriv u hu) (hgrad_path_deriv u hu) (hdyn u hu) (ht₀.trans hu))
      hq_cont
  let c : ℝ := (α - 3) - β * (α - 2) / a
  have hc_pos : 0 < c := by
    simpa [c] using (htail_coefficients a le_rfl).1
  have hE_descent : ∀ T u : ℝ, a ≤ u →
      deriv (E T) u + β * (u ^ 2 - β * u) * ‖gradf (x u)‖ ^ 2 +
        c * u * (f (x u) - f xstar) ≤ 0 := by
    intro T u hau
    rcases htail_coefficients u hau with ⟨_, hcoefficient, hdelta⟩
    exact explicit_energy_descent α β u c (E T) (f (x u) - f xstar)
      (inner ℝ (gradf (x u)) (x u - xstar)) (gradf (x u)) hα
      (ha_pos.trans_le hau) (hgap_nonneg u) (hsupport u) hcoefficient hdelta
      (hE_deriv T u (ht₀a.trans_le hau))
  have hv_deriv : ∀ u : ℝ, t₀ < u →
      HasDerivAt
        (fun s => (α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
        (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u) u := by
    intro u hu
    exact explicit_v_deriv α β u gradf e de x dx ddx dgradf xstar
      (hx_deriv u hu) (hdx_deriv u hu) (hgrad_path_deriv u hu) (hdyn u hu) (ht₀.trans hu)
  have hv_norm_sq_deriv : ∀ u : ℝ, t₀ < u →
      HasDerivAt
        (fun s => ‖(α - 1) • (x s - xstar) +
          s • (dx s + β • gradf (x s))‖ ^ 2)
        (2 * inner ℝ ((α - 1) • (x u - xstar) +
          u • (dx u + β • gradf (x u)))
          (-u • (1 - β / u) • gradf (x u) -
            u • explicitPerturbation β e de u)) u := by
    intro u hu
    exact explicit_v_norm_sq_deriv
      (fun s => (α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
      (-u • (1 - β / u) • gradf (x u) - u • explicitPerturbation β e de u) u
      (hv_deriv u hu)
  -- The scalar majorant used in the finite-horizon Gronwall estimate.
  let m : ℝ → ℝ := fun s => s * (‖e s‖ + β * ‖de s‖)
  have hm_cont : Continuous m := by
    dsimp [m]
    exact continuous_id.mul (he_cont.norm.add (hde_cont'.norm.const_mul β))
  have hm_nonneg : ∀ s, a ≤ s → 0 ≤ m s := by
    intro s has
    dsimp [m]
    exact mul_nonneg (ha_pos.trans_le has).le
      (add_nonneg (norm_nonneg _) (mul_nonneg hβ.le (norm_nonneg _)))
  have he_tail : MeasureTheory.IntegrableOn (fun s => s * ‖e s‖) (Set.Ici a) :=
    he.mono_set (Set.Ici_subset_Ici.mpr ht₀a.le)
  have hde_tail : MeasureTheory.IntegrableOn (fun s => s * ‖de s‖) (Set.Ici a) :=
    hde.mono_set (Set.Ici_subset_Ici.mpr ht₀a.le)
  have hm_int : MeasureTheory.IntegrableOn m (Set.Ici a) := by
    convert he_tail.add (hde_tail.const_mul β) using 1 <;> ext s <;> simp [m] <;> ring
  have hE_noninc : ∀ T u : ℝ, a ≤ u → E T u ≤ E T a := by
    intro T u hau
    let r : ℝ → ℝ := fun s =>
      (2 * s - β) * (f (x s) - f xstar) -
        (α - 1) * s * (1 - β / s) * inner ℝ (gradf (x s)) (x s - xstar) -
        β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2
    have hgap_cont : Continuous (fun s => f (x s) - f xstar) :=
      (hf_C2.continuous.comp hx_cont).sub continuous_const
    have hsupport_cont : Continuous (fun s =>
        inner ℝ (gradf (x s)) (x s - xstar)) :=
      hgrad_path_cont.inner (hx_cont.sub continuous_const)
    have hquot_cont : ContinuousOn (fun s : ℝ => β / s) (Set.Icc a u) := by
      exact continuousOn_const.div continuousOn_id (by
        intro s hs
        exact ne_of_gt (ha_pos.trans_le hs.1))
    have hr_cont : ContinuousOn r (Set.Icc a u) := by
      dsimp [r]
      have hfirst : ContinuousOn (fun s : ℝ => (2 * s - β) *
          (f (x s) - f xstar)) (Set.Icc a u) :=
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul
          hgap_cont.continuousOn
      have hsecond : ContinuousOn (fun s : ℝ =>
          (α - 1) * s * (1 - β / s) * inner ℝ (gradf (x s)) (x s - xstar))
          (Set.Icc a u) :=
        (((continuousOn_const.mul continuousOn_id).mul
          (continuousOn_const.sub hquot_cont)).mul hsupport_cont.continuousOn)
      have hthird : ContinuousOn (fun s : ℝ =>
          β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2) (Set.Icc a u) :=
        ((continuousOn_const.mul
          ((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id))).mul
            (hgrad_path_cont.norm.pow 2).continuousOn)
      exact (hfirst.sub hsecond).sub hthird
    have hr_int : IntervalIntegrable r MeasureTheory.volume a u :=
      hr_cont.intervalIntegrable_of_Icc hau
    have hderiv_int : IntervalIntegrable (deriv (E T)) MeasureTheory.volume a u := by
      apply hr_int.congr
      intro s hs
      rw [Set.uIoc_of_le hau] at hs
      symm
      simpa [r] using (hE_deriv T s (ht₀a.trans hs.1)).deriv
    have hderiv_le : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a u),
        deriv (E T) s ≤ 0 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      have hd := hE_descent T s hs.1
      have hfirst : 0 ≤ β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2 := by
        have hcoef := (htail_coefficients s hs.1).2.2
        have : 0 ≤ s ^ 2 - β * s := by
          have hα2 : 0 < α - 2 := by linarith
          exact (div_nonneg (sq_nonneg s) hα2.le).trans hcoef
        positivity
      have hsecond : 0 ≤ c * s * (f (x s) - f xstar) :=
        mul_nonneg (mul_nonneg hc_pos.le (ha_pos.trans_le hs.1).le) (hgap_nonneg s)
      linarith
    have hle := intervalIntegral.integral_mono_ae_restrict hau hderiv_int
      (Continuous.intervalIntegrable (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))) a u)
      hderiv_le
    rw [intervalIntegral.integral_deriv_eq_sub (fun s hs =>
      by
        rw [Set.uIcc_of_le hau] at hs
        exact (hE_deriv T s (ht₀a.trans_le hs.1)).differentiableAt) hderiv_int] at hle
    simpa using hle
  have hE_endpoint : ∀ T u : ℝ, a ≤ u → u ≤ T →
      (u ^ 2 - β * u) * (f (x u) - f xstar) +
        ‖(α - 1) • (x u - xstar) + u • (dx u + β • gradf (x u))‖ ^ 2 / 2 ≤
      (a ^ 2 - β * a) * (f (x a) - f xstar) +
        ‖(α - 1) • (x a - xstar) + a • (dx a + β • gradf (x a))‖ ^ 2 / 2 +
          ∫ s in a..u, s * ‖(α - 1) • (x s - xstar) +
            s • (dx s + β • gradf (x s))‖ * ‖explicitPerturbation β e de s‖ := by
    intro T u hau huT
    have hq_au : IntervalIntegrable (fun s : ℝ => s * inner ℝ
        ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
        (explicitPerturbation β e de s)) MeasureTheory.volume a u :=
      hq_cont.intervalIntegrable a u
    have hq_uT : IntervalIntegrable (fun s : ℝ => s * inner ℝ
        ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
        (explicitPerturbation β e de s)) MeasureTheory.volume u T :=
      hq_cont.intervalIntegrable u T
    have hadd := intervalIntegral.integral_add_adjacent_intervals hq_au hq_uT
    have hbase := hE_noninc T u hau
    dsimp [E] at hbase
    rw [← hadd] at hbase
    have hscalar_cont : Continuous (fun s : ℝ => s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
          ‖explicitPerturbation β e de s‖) :=
      (continuous_id.mul hV_cont.norm).mul hg_cont.norm
    have hscalar_int : IntervalIntegrable (fun s : ℝ => s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
          ‖explicitPerturbation β e de s‖) MeasureTheory.volume a u :=
      hscalar_cont.intervalIntegrable a u
    have hpoint : ∀ s ∈ Set.Icc a u,
        -(s * ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
            ‖explicitPerturbation β e de s‖) ≤
          s * inner ℝ ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
            (explicitPerturbation β e de s) := by
      intro s hs
      have hinner : -(
          ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
            ‖explicitPerturbation β e de s‖) ≤ inner ℝ
          ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
          (explicitPerturbation β e de s) :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      simpa [mul_assoc, mul_neg] using
        mul_le_mul_of_nonneg_left hinner (ha_pos.trans_le hs.1).le
    have hneg_int : IntervalIntegrable (fun s : ℝ => -(s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
          ‖explicitPerturbation β e de s‖)) MeasureTheory.volume a u :=
      hscalar_int.neg
    have hint := intervalIntegral.integral_mono_on hau hneg_int hq_au hpoint
    have hbase' :
        (u ^ 2 - β * u) * (f (x u) - f xstar) +
          ‖(α - 1) • (x u - xstar) + u • (dx u + β • gradf (x u))‖ ^ 2 / 2 ≤
        (a ^ 2 - β * a) * (f (x a) - f xstar) +
          ‖(α - 1) • (x a - xstar) + a • (dx a + β • gradf (x a))‖ ^ 2 / 2 -
            ∫ s in a..u, s * inner ℝ
              ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
              (explicitPerturbation β e de s) := by
      linarith
    have hint' : -(∫ s in a..u, s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
          ‖explicitPerturbation β e de s‖) ≤
        ∫ s in a..u, s * inner ℝ
          ((α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s)))
          (explicitPerturbation β e de s) := by
      simpa only [intervalIntegral.integral_neg] using hint
    linarith
  let C : ℝ := max 0 ((a ^ 2 - β * a) * (f (x a) - f xstar) +
    ‖(α - 1) • (x a - xstar) + a • (dx a + β • gradf (x a))‖ ^ 2 / 2)
  have hC_nonneg : 0 ≤ C := by dsimp [C]; exact le_max_left _ _
  have hV_sq_bound : ∀ u : ℝ, a ≤ u →
      ‖(α - 1) • (x u - xstar) + u • (dx u + β • gradf (x u))‖ ^ 2 / 2 ≤ C +
        ∫ s in a..u, m s * ‖(α - 1) • (x s - xstar) +
          s • (dx s + β • gradf (x s))‖ := by
    intro u hau
    have hendpoint := hE_endpoint u u hau le_rfl
    have hcoef_nonneg : 0 ≤ u ^ 2 - β * u := by
      have hα2 : 0 < α - 2 := by linarith
      exact (div_nonneg (sq_nonneg u) hα2.le).trans (htail_coefficients u hau).2.2
    have hgap_term : 0 ≤ (u ^ 2 - β * u) * (f (x u) - f xstar) :=
      mul_nonneg hcoef_nonneg (hgap_nonneg u)
    have hmajorant_cont : Continuous (fun s : ℝ => m s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖) :=
      hm_cont.mul hV_cont.norm
    have hmajorant_int : IntervalIntegrable (fun s : ℝ => m s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖)
        MeasureTheory.volume a u := hmajorant_cont.intervalIntegrable a u
    have hperturb_int : IntervalIntegrable (fun s : ℝ => s *
        ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
          ‖explicitPerturbation β e de s‖) MeasureTheory.volume a u :=
      (continuous_id.mul hV_cont.norm).mul hg_cont.norm |>.intervalIntegrable a u
    have hpoint : ∀ s ∈ Set.Icc a u,
        s * ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ *
            ‖explicitPerturbation β e de s‖ ≤
          m s * ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖ := by
      intro s hs
      have hg : s * ‖explicitPerturbation β e de s‖ ≤ m s := by
        dsimp [m]
        exact mul_le_mul_of_nonneg_left (norm_explicitPerturbation_le β e de hβ.le s)
          (ha_pos.trans_le hs.1).le
      nlinarith [norm_nonneg ((α - 1) • (x s - xstar) +
        s • (dx s + β • gradf (x s)))]
    have hint := intervalIntegral.integral_mono_on hau hperturb_int hmajorant_int hpoint
    dsimp [C] at hC_nonneg ⊢
    linarith [le_max_right 0 ((a ^ 2 - β * a) * (f (x a) - f xstar) +
      ‖(α - 1) • (x a - xstar) + a • (dx a + β • gradf (x a))‖ ^ 2 / 2)]
  have hV_finite_bound : ∀ T : ℝ, a ≤ T →
      ‖(α - 1) • (x T - xstar) + T • (dx T + β • gradf (x T))‖ ≤
        Real.sqrt (2 * C) + ∫ s in a..T, m s := by
    intro T haT
    rcases haT.eq_or_lt with rfl | haT'
    · rw [intervalIntegral.integral_same, add_zero]
      have hzero := hV_sq_bound a le_rfl
      rw [intervalIntegral.integral_same, add_zero] at hzero
      have hroot_sq : (Real.sqrt (2 * C)) ^ 2 = 2 * C :=
        Real.sq_sqrt (mul_nonneg (by norm_num) hC_nonneg)
      have hroot_nonneg : 0 ≤ Real.sqrt (2 * C) := Real.sqrt_nonneg _
      nlinarith [sq_nonneg (‖(α - 1) • (x a - xstar) +
        a • (dx a + β • gradf (x a))‖ - Real.sqrt (2 * C))]
    · have hm_interval : IntervalIntegrable m MeasureTheory.volume a T := by
        apply (intervalIntegrable_iff_integrableOn_Icc_of_le haT'.le).mpr
        exact hm_int.mono_set Set.Icc_subset_Ici_self
      have hscalar : ∀ u, a ≤ u → u ≤ T →
          ‖(α - 1) • (x u - xstar) + u • (dx u + β • gradf (x u))‖ ^ 2 / 2 ≤
            (Real.sqrt (2 * C)) ^ 2 / 2 +
              ∫ s in a..u, m s * ‖(α - 1) • (x s - xstar) +
                s • (dx s + β • gradf (x s))‖ := by
        intro u hau _
        have h := hV_sq_bound u hau
        rw [Real.sq_sqrt (mul_nonneg (by norm_num) hC_nonneg)]
        linarith
      have hG := gronwall_lemma a T (Real.sqrt (2 * C)) m
        (fun s => ‖(α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))‖)
        (Real.sqrt_nonneg _) (fun s hs _ => hm_nonneg s hs) hm_interval
        hV_cont.norm.continuousOn hscalar T haT'.le le_rfl
      simpa using hG
  -- Convert the finite-horizon Gronwall estimate into one tail-uniform bound.
  let Km : ℝ := ∫ s in Set.Ici a, m s
  have hmprefix : ∀ u : ℝ, a ≤ u → ∫ s in a..u, m s ≤ Km := by
    intro u hau
    have hmI : MeasureTheory.Integrable m (MeasureTheory.volume.restrict (Set.Ici a)) := hm_int
    have hmpos : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ici a)] m := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact hm_nonneg s hs
    calc
      ∫ s in a..u, m s = ∫ s in Set.Ioc a u, m s :=
        intervalIntegral.integral_of_le hau
      _ ≤ ∫ s in Set.Ici a, m s := by
        apply MeasureTheory.integral_mono_measure
          (MeasureTheory.Measure.restrict_mono_set MeasureTheory.volume (by
            intro s hs
            exact hs.1.le)) hmpos hmI
      _ = Km := rfl
  let B : ℝ := Real.sqrt (2 * C) + Km
  have hV_bound : ∀ u : ℝ, a ≤ u →
      ‖(α - 1) • (x u - xstar) + u • (dx u + β • gradf (x u))‖ ≤ B := by
    intro u hau
    calc
      _ ≤ Real.sqrt (2 * C) + ∫ s in a..u, m s := hV_finite_bound u hau
      _ ≤ B := by
        dsimp [B]
        linarith [hmprefix u hau]
  -- Integrating the pointwise Lyapunov descent retains both dissipations.
  have hD_prefix_raw : ∀ T : ℝ, a ≤ T →
      ∫ s in a..T, (β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2 +
        c * s * (f (x s) - f xstar)) ≤ E T a - E T T := by
    intro T haT
    let D : ℝ → ℝ := fun s => β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2 +
      c * s * (f (x s) - f xstar)
    let r : ℝ → ℝ := fun s =>
      (2 * s - β) * (f (x s) - f xstar) -
        (α - 1) * s * (1 - β / s) * inner ℝ (gradf (x s)) (x s - xstar) -
        β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2
    have hgap_cont : Continuous (fun s => f (x s) - f xstar) :=
      (hf_C2.continuous.comp hx_cont).sub continuous_const
    have hsupport_cont : Continuous (fun s =>
        inner ℝ (gradf (x s)) (x s - xstar)) :=
      hgrad_path_cont.inner (hx_cont.sub continuous_const)
    have hquot_cont : ContinuousOn (fun s : ℝ => β / s) (Set.Icc a T) :=
      continuousOn_const.div continuousOn_id (by
        intro s hs
        exact ne_of_gt (ha_pos.trans_le hs.1))
    have hr_cont : ContinuousOn r (Set.Icc a T) := by
      dsimp [r]
      exact (((((continuousOn_const.mul continuousOn_id).sub continuousOn_const).mul
        hgap_cont.continuousOn).sub
        (((continuousOn_const.mul continuousOn_id).mul
          (continuousOn_const.sub hquot_cont)).mul hsupport_cont.continuousOn)).sub
        ((continuousOn_const.mul
          ((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id))).mul
          (hgrad_path_cont.norm.pow 2).continuousOn))
    have hr_int : IntervalIntegrable r MeasureTheory.volume a T :=
      hr_cont.intervalIntegrable_of_Icc haT
    have hderiv_int : IntervalIntegrable (deriv (E T)) MeasureTheory.volume a T := by
      apply hr_int.congr
      intro s hs
      rw [Set.uIoc_of_le haT] at hs
      symm
      simpa [r] using (hE_deriv T s (ht₀a.trans hs.1)).deriv
    have hD_cont : ContinuousOn D (Set.Icc a T) := by
      dsimp [D]
      exact ((continuousOn_const.mul
        ((continuousOn_id.pow 2).sub (continuousOn_const.mul continuousOn_id))).mul
          (hgrad_path_cont.norm.pow 2).continuousOn).add
        (((continuousOn_const.mul continuousOn_id).mul hgap_cont.continuousOn))
    have hD_int : IntervalIntegrable D MeasureTheory.volume a T :=
      hD_cont.intervalIntegrable_of_Icc haT
    have hpoint : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc a T),
        D s ≤ -deriv (E T) s := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      have hd := hE_descent T s hs.1
      dsimp [D]
      linarith
    have hint := intervalIntegral.integral_mono_ae_restrict haT hD_int hderiv_int.neg hpoint
    change (∫ s in a..T, D s) ≤ ∫ s in a..T, -(deriv (E T) s) at hint
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
      (fun s hs => by
        rw [Set.uIcc_of_le haT] at hs
        exact (hE_deriv T s (ht₀a.trans_le hs.1)).differentiableAt) hderiv_int] at hint
    simpa [D] using hint
  have hHessian_nonneg : ∀ t : ℝ, t₀ < t → 0 ≤ inner ℝ (dx t) (dgradf t) := by
    intro t ht
    exact explicit_monotone_path_derivative_nonneg gradf x dgradf dx t
      hgradient_monotone (hx_deriv t ht) (hgrad_path_deriv t ht)
  let V : ℝ → H := fun s => (α - 1) • (x s - xstar) + s • (dx s + β • gradf (x s))
  let g : ℝ → H := explicitPerturbation β e de
  let D : ℝ → ℝ := fun s => β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2 +
    c * s * (f (x s) - f xstar)
  have hα2 : 0 < α - 2 := by linarith
  have hδ_nonneg : ∀ s, a ≤ s → 0 ≤ s ^ 2 - β * s :=
    fun s hs => (div_nonneg (sq_nonneg s) hα2.le).trans (htail_coefficients s hs).2.2
  have hE_terminal : ∀ T, a ≤ T → 0 ≤ E T T := by
    intro T hT
    dsimp [E]
    rw [intervalIntegral.integral_same, sub_zero]
    exact add_nonneg (mul_nonneg (hδ_nonneg T hT) (hgap_nonneg T))
      (div_nonneg (sq_nonneg _) (by norm_num))
  have hE_initial : ∀ T, a ≤ T → E T a ≤ C + B * Km := by
    intro T hT
    have hpoint : ∀ s ∈ Set.Icc a T, -(s * inner ℝ (V s) (g s)) ≤ B * m s := by
      intro s hs
      have hnonneg := (ha_pos.trans_le hs.1).le
      have hinner := neg_le_of_abs_le (abs_real_inner_le_norm (V s) (g s))
      have hg := norm_explicitPerturbation_le β e de hβ.le s
      calc
        -(s * inner ℝ (V s) (g s)) ≤ s * (‖V s‖ * ‖g s‖) := by
          have hi := mul_le_mul_of_nonneg_left hinner hnonneg
          linarith
        _ ≤ ‖V s‖ * m s := by
          have h := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hg hnonneg) (norm_nonneg (V s))
          convert h using 1 <;> dsimp [g, m] <;> ring
        _ ≤ B * m s := mul_le_mul_of_nonneg_right (hV_bound s hs.1) (hm_nonneg s hs.1)
    have h := intervalIntegral.integral_mono_on hT
      (hq_cont.intervalIntegrable (μ := MeasureTheory.volume) a T).neg
      ((hm_cont.const_mul B).intervalIntegrable a T) hpoint
    change (∫ s in a..T, -(s * inner ℝ (V s) (g s))) ≤
      ∫ s in a..T, B * m s at h
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
    have hB : 0 ≤ B := (norm_nonneg (V a)).trans (hV_bound a le_rfl)
    have hb := mul_le_mul_of_nonneg_left (hmprefix T hT) hB
    have hC := le_max_right 0
      ((a ^ 2 - β * a) * (f (x a) - f xstar) + ‖V a‖ ^ 2 / 2)
    change _ ≤ C at hC
    change -(∫ s in a..T, s * inner ℝ (V s) (g s)) ≤ _ at h
    change (a ^ 2 - β * a) * (f (x a) - f xstar) + ‖V a‖ ^ 2 / 2 -
      (∫ s in a..T, s * inner ℝ (V s) (g s)) ≤ _
    linarith
  have hD_cont : Continuous D := by
    dsimp [D]
    exact ((continuous_const.mul ((continuous_id.pow 2).sub
      (continuous_const.mul continuous_id))).mul (hgrad_path_cont.norm.pow 2)).add
      ((continuous_const.mul continuous_id).mul
        ((hf_C2.continuous.comp hx_cont).sub continuous_const))
  have hD_int : MeasureTheory.IntegrableOn D (Set.Ici a) := by
    apply explicit_integrableOn_Ici_of_nonneg_prefix_bound a (C + B * Km) D hD_cont.continuousOn
    · intro s hs
      exact add_nonneg (mul_nonneg (mul_nonneg hβ.le (hδ_nonneg s hs)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg hc_pos.le (ha_pos.trans_le hs).le) (hgap_nonneg s))
    · intro T hT
      exact (hD_prefix_raw T hT).trans (by linarith [hE_initial T hT, hE_terminal T hT])
  have hgrad_int : MeasureTheory.IntegrableOn
      (fun s => s ^ 2 * ‖gradf (x s)‖ ^ 2) (Set.Ici t₀) := by
    have hcont := (continuous_id.pow 2).mul (hgrad_path_cont.norm.pow 2)
    apply explicit_integrableOn_Ici_join_compact t₀ a ht₀a.le _
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    refine (hD_int.const_mul ((α - 2) / β)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
    change ‖s ^ 2 * ‖gradf (x s)‖ ^ 2‖ ≤ (α - 2) / β * D s
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hdrop := mul_nonneg (mul_nonneg hc_pos.le (ha_pos.trans_le hs).le) (hgap_nonneg s)
    change s ^ 2 * ‖gradf (x s)‖ ^ 2 ≤ (α - 2) / β * D s
    rw [show (α - 2) / β * D s = ((α - 2) * D s) / β by ring]
    apply (le_div_iff₀ hβ).mpr
    dsimp [D]
    have hcoef := (div_le_iff₀ hα2).mp (htail_coefficients s hs).2.2
    have hgrad := mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg hβ.le (sq_nonneg ‖gradf (x s)‖))
    nlinarith only [hgrad, mul_nonneg hα2.le hdrop]
  have hgap_int : MeasureTheory.IntegrableOn
      (fun s => s * (f (x s) - f xstar)) (Set.Ici t₀) := by
    have hcont : Continuous (fun s => s * (f (x s) - f xstar)) :=
      continuous_id.mul ((hf_C2.continuous.comp hx_cont).sub continuous_const)
    apply explicit_integrableOn_Ici_join_compact t₀ a ht₀a.le _
      (hcont.continuousOn.integrableOn_compact isCompact_Icc)
    refine (hD_int.const_mul c⁻¹).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
    change ‖s * (f (x s) - f xstar)‖ ≤ c⁻¹ * D s
    rw [Real.norm_of_nonneg (mul_nonneg (ha_pos.trans_le hs).le (hgap_nonneg s))]
    change s * (f (x s) - f xstar) ≤ c⁻¹ * D s
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ hc_pos).mpr
    dsimp [D]
    linarith [mul_nonneg (mul_nonneg hβ.le (hδ_nonneg s hs))
      (sq_nonneg ‖gradf (x s)‖)]
  let F : ℝ → ℝ := fun s => s ^ 2 * (‖dx s‖ ^ 2 / 2 + (f (x s) - f xstar))
  let U : ℝ → ℝ := fun s => s * ‖dx s‖
  let J : ℝ → ℝ := fun s => s * (f (x s) - f xstar)
  let K : ℝ → ℝ := fun s => s * ‖dx s‖ ^ 2
  have hF0 : ∀ s, 0 ≤ F s := fun s => mul_nonneg (sq_nonneg s)
    (add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hgap_nonneg s))
  have hU_cont : Continuous U := continuous_id.mul hdx_cont.norm
  have hJ_cont : Continuous J :=
    continuous_id.mul ((hf_C2.continuous.comp hx_cont).sub continuous_const)
  have hK_cont : Continuous K := continuous_id.mul (hdx_cont.norm.pow 2)
  have hJ_tail : MeasureTheory.IntegrableOn J (Set.Ici a) :=
    hgap_int.mono_set fun s (hs : a ≤ s) => show t₀ ≤ s from ht₀a.le.trans hs
  have hF_deriv : ∀ s, t₀ < s → HasDerivAt F
      (2 * s * (‖dx s‖ ^ 2 / 2 + (f (x s) - f xstar)) +
        s ^ 2 * (inner ℝ (dx s) (ddx s) + inner ℝ (gradf (x s)) (dx s))) s := by
    intro s hs
    have hkin : HasDerivAt (fun u => ‖dx u‖ ^ 2 / 2)
        (inner ℝ (dx s) (ddx s)) s := by
      convert (hdx_deriv s hs).norm_sq.div_const (2 : ℝ) using 1 <;>
        simp [real_inner_comm, mul_div_cancel_left₀]
    convert ((hasDerivAt_id s).pow 2).mul
      (hkin.add ((hobjective_deriv s hs).sub_const (f xstar))) using 1
    simp
  have hF_cont : Continuous F :=
    (continuous_id.pow 2).mul ((hdx_cont.norm.pow 2).div_const 2 |>.add
      ((hf_C2.continuous.comp hx_cont).sub continuous_const))
  have hF_diff : ∀ s, a ≤ s → deriv F s + (α - 1) * K s ≤ 2 * J s + U s * m s := by
    intro s hs
    have hs0 : 0 < s := ha_pos.trans_le hs
    have h₀ := ht₀a.trans_le hs
    have hd := hdyn s h₀
    have hd' : ddx s + (α / s) • dx s + β • dgradf s + gradf (x s) + g s = 0 := by
      rw [smul_add] at hd
      calc
        _ = ddx s + (α / s) • dx s + (β • dgradf s + β • de s) + gradf (x s) + e s := by
          dsimp [g, explicitPerturbation]
          abel
        _ = 0 := hd
    have hacc : ddx s = -(α / s) • dx s - β • dgradf s - gradf (x s) - g s := by
      calc
        ddx s = (ddx s + (α / s) • dx s + β • dgradf s + gradf (x s) + g s) -
            (α / s) • dx s - β • dgradf s - gradf (x s) - g s := by abel
        _ = _ := by rw [hd']; module
    have he := neg_le_of_abs_le (abs_real_inner_le_norm (dx s) (g s))
    have hgm := norm_explicitPerturbation_le β e de hβ.le s
    have hforce : -inner ℝ (dx s) (g s) ≤ ‖dx s‖ * (‖e s‖ + β * ‖de s‖) :=
      (by linarith only [he] : -inner ℝ (dx s) (g s) ≤ ‖dx s‖ * ‖g s‖).trans
        (mul_le_mul_of_nonneg_left hgm (norm_nonneg _))
    have hfriction : (α / s) * s = α := div_mul_cancel₀ _ hs0.ne'
    have hD := mul_le_mul_of_nonneg_left hforce (sq_nonneg s)
    have hH := mul_nonneg (mul_nonneg (sq_nonneg s) hβ.le) (hHessian_nonneg s h₀)
    rw [(hF_deriv s h₀).deriv, hacc]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      neg_smul, inner_neg_right, real_inner_comm (dx s) (gradf (x s))]
    dsimp [J, K, U, m]
    nlinarith only [hD, hH, congrArg (fun q : ℝ => s * ‖dx s‖ ^ 2 * q) hfriction]
  have hF_step : ∀ u v : ℝ, a ≤ u → u ≤ v →
      F v - F u ≤ ∫ s in u..v, (2 * J s + U s * m s - (α - 1) * K s) := by
    intro u v hu huv
    have hcont : Continuous (fun s => 2 * J s + U s * m s - (α - 1) * K s) :=
      ((hJ_cont.const_mul 2).add (hU_cont.mul hm_cont)).sub (hK_cont.const_mul _)
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le huv hF_cont.continuousOn
      (fun s hs => (hF_deriv s ((ht₀a.trans_le hu).trans hs.1)).hasDerivWithinAt) hcont.continuousOn.integrableOn_Icc
    intro s hs
    rw [← (hF_deriv s ((ht₀a.trans_le hu).trans hs.1)).deriv]
    linarith only [hF_diff s (hu.trans hs.1.le)]
  let Jtotal : ℝ := ∫ s in Set.Ici a, J s
  have hJ0 : ∀ s, a ≤ s → 0 ≤ J s :=
    fun s hs => mul_nonneg (ha_pos.trans_le hs).le (hgap_nonneg s)
  have hJ_prefix : ∀ t, a ≤ t → (∫ s in a..t, J s) ≤ Jtotal := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set hJ_tail
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact hJ0 s hs
    · exact Filter.Eventually.of_forall fun s hs => hs.1.le
  have hJtotal : 0 ≤ Jtotal := by
    simpa using hJ_prefix a le_rfl
  have hFa : 0 ≤ F a := hF0 a
  let C₀ : ℝ := F a + 2 * Jtotal
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hStep_expand : ∀ t, a ≤ t →
      F t + (α - 1) * (∫ s in a..t, K s) ≤
        C₀ + (∫ s in a..t, m s * U s) := by
    intro t ht
    have h := hF_step a t le_rfl ht
    have hJ := (hJ_cont.const_mul 2).intervalIntegrable (μ := MeasureTheory.volume) a t
    have hUm : IntervalIntegrable (fun s => U s * m s) MeasureTheory.volume a t :=
      (hU_cont.mul hm_cont).intervalIntegrable a t
    have hK := (hK_cont.const_mul (α - 1)).intervalIntegrable (μ := MeasureTheory.volume) a t
    rw [intervalIntegral.integral_sub (hJ.add hUm) hK,
      intervalIntegral.integral_add hJ hUm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    have hc := hJ_prefix t ht
    simp only [mul_comm (U _) (m _)] at h
    dsimp only [C₀]
    linarith only [h, hc]
  have hK_prefix0 : ∀ t, a ≤ t → 0 ≤ ∫ s in a..t, K s := by
    intro t ht
    exact intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (ha_pos.trans_le hs.1).le (sq_nonneg _)
  have hUF : ∀ s, U s ^ 2 / 2 ≤ F s := by
    intro s
    dsimp [U, F]
    rw [mul_pow]
    nlinarith only [mul_nonneg (sq_nonneg s) (hgap_nonneg s)]
  let A : ℝ := Real.sqrt (2 * C₀) + Km
  have hU_bound : ∀ t, a ≤ t → U t ≤ A := by
    intro t ht
    have hsq := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC₀)
    have hG := gronwall_lemma a t (Real.sqrt (2 * C₀)) m U (Real.sqrt_nonneg _)
      (fun s hs _ => hm_nonneg s hs) (hm_cont.intervalIntegrable a t)
      hU_cont.continuousOn (by
        intro s hs _
        have hcoe : 0 ≤ α - 1 := by linarith
        rw [hsq]
        linarith only [hStep_expand s hs, hUF s, mul_nonneg hcoe (hK_prefix0 s hs)])
      t ht le_rfl
    exact (le_abs_self _).trans (hG.trans (add_le_add le_rfl (hmprefix t ht)))
  have hA0 : 0 ≤ A := (mul_nonneg ha_pos.le (norm_nonneg (dx a))).trans (hU_bound a le_rfl)
  have hK_int : MeasureTheory.IntegrableOn K (Set.Ici t₀) := by
    have hα₁ : 0 < α - 1 := by linarith
    apply explicit_integrableOn_Ici_join_compact t₀ a ht₀a.le K
      (hK_cont.continuousOn.integrableOn_compact isCompact_Icc)
    apply explicit_integrableOn_Ici_of_nonneg_prefix_bound a ((C₀ + A * Km) / (α - 1))
      K hK_cont.continuousOn
    · intro s hs
      exact mul_nonneg (ha_pos.trans_le hs).le (sq_nonneg _)
    · intro t ht
      have hmU : IntervalIntegrable (fun s => m s * U s) MeasureTheory.volume a t :=
        (hm_cont.mul hU_cont).intervalIntegrable a t
      have hAm := (hm_cont.const_mul A).intervalIntegrable (μ := MeasureTheory.volume) a t
      have h := intervalIntegral.integral_mono_on ht hmU hAm (fun s hs => by
        rw [mul_comm (m s)]
        exact mul_le_mul_of_nonneg_right (hU_bound s hs.1) (hm_nonneg s hs.1))
      rw [intervalIntegral.integral_const_mul] at h
      apply (le_div_iff₀ hα₁).mpr
      linarith only [h, hStep_expand t ht, hF0 t,
        mul_le_mul_of_nonneg_left (hmprefix t ht) hA0]
  let Q : ℝ → ℝ := fun s => 2 * J s + A * m s
  have hQ_cont : Continuous Q := (hJ_cont.const_mul 2).add (hm_cont.const_mul A)
  have hQ_int : MeasureTheory.IntegrableOn Q (Set.Ici a) :=
    (hJ_tail.const_mul 2).add (hm_int.const_mul A)
  have hQ0 : ∀ s, a ≤ s → 0 ≤ Q s := fun s hs =>
    add_nonneg (mul_nonneg (by norm_num) (hJ0 s hs)) (mul_nonneg hA0 (hm_nonneg s hs))
  have hQ_step : ∀ u v, a ≤ u → u ≤ v → F v - F u ≤ ∫ s in u..v, Q s := by
    intro u v hu huv
    refine (hF_step u v hu huv).trans
      (intervalIntegral.integral_mono_on huv ?_ (hQ_cont.intervalIntegrable u v) ?_)
    · exact (((hJ_cont.const_mul 2).add (hU_cont.mul hm_cont)).sub
        (hK_cont.const_mul _)).intervalIntegrable u v
    · intro s hs
      have hsa := hu.trans hs.1
      have h := mul_le_mul_of_nonneg_right (hU_bound s hsa) (hm_nonneg s hsa)
      have hdrop : 0 ≤ (α - 1) * K s :=
        mul_nonneg (by linarith) (mul_nonneg (ha_pos.trans_le hsa).le (sq_nonneg _))
      dsimp [Q]
      linarith only [h, hdrop]
  let G : ℝ → ℝ := fun t => F (max a t) - ∫ s in a..max a t, Q s
  have hG_anti : Antitone G := by
    intro u v huv
    have huv' : max a u ≤ max a v := max_le_max_left a huv
    have h := hQ_step (max a u) (max a v) (le_max_left _ _) huv'
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hQ_cont.intervalIntegrable (μ := MeasureTheory.volume) a (max a u))
      (hQ_cont.intervalIntegrable (μ := MeasureTheory.volume) (max a u) (max a v))
    dsimp [G]
    linarith only [h, hadd]
  have hG_lower : BddBelow (Set.range G) := by
    refine ⟨-(∫ s in Set.Ici a, Q s), ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht : a ≤ max a t := le_max_left _ _
    have hprefix : (∫ s in a..max a t, Q s) ≤ ∫ s in Set.Ici a, Q s := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.setIntegral_mono_set hQ_int
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        exact hQ0 s hs
      · exact Filter.Eventually.of_forall fun s hs => hs.1.le
    change -(∫ s in Set.Ici a, Q s) ≤ G t
    dsimp [G]
    linarith only [hprefix, hF0 (max a t)]
  let L : ℝ := (⨅ t, G t) + ∫ s in Set.Ioi a, Q s
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds L) := by
    have h := (tendsto_atTop_ciInf hG_anti hG_lower).add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
        (hQ_int.mono_set Set.Ioi_subset_Ici_self) Filter.tendsto_id)
    apply h.congr'
    filter_upwards [Filter.eventually_ge_atTop a] with t ht
    simp [G, max_eq_right ht]
  have hL0 : 0 ≤ L := ge_of_tendsto hF_lim (Filter.Eventually.of_forall hF0)
  have hL : L = 0 := by
    by_contra hn
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hn)
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
      (hF_lim.eventually_const_lt (show L / 2 < L by linarith))
    let b := max a S
    have hb0 : 0 < b := ha_pos.trans_le (le_max_left _ _)
    have hJK : MeasureTheory.IntegrableOn (fun s => K s / 2 + J s) (Set.Ici t₀) :=
      (hK_int.div_const 2).add hgap_int
    have hint : MeasureTheory.IntegrableOn (fun s => K s / 2 + J s) (Set.Ioi b) :=
      hJK.mono_set fun s (hs : b < s) =>
        show t₀ ≤ s from (ht₀a.le.trans (le_max_left a S)).trans hs.le
    have hinv : MeasureTheory.IntegrableOn (fun s : ℝ => (L / 2) * s⁻¹) (Set.Ioi b) := by
      have hcont : ContinuousOn (fun s : ℝ => (L / 2) * s⁻¹) (Set.Ioi b) :=
        continuousOn_const.mul (continuousOn_id.inv₀ fun s (hs : b < s) => (hb0.trans hs).ne')
      refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s (hs : b < s)
      have hs0 : 0 < s := hb0.trans hs
      have hfs := hS s ((le_max_right a S).trans hs.le)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hs0.le))]
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ hs0).mpr
      dsimp [K, J, F] at hfs ⊢
      nlinarith only [hfs]
    apply not_integrableOn_Ioi_inv (a := b)
    have h := hinv.const_mul (L / 2)⁻¹
    have heq : (fun s : ℝ => (L / 2)⁻¹ * ((L / 2) * s⁻¹)) = fun s => s⁻¹ := by
      funext s
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (L / 2) ≠ 0), one_mul]
    rw [heq] at h
    exact h
  rw [hL] at hF_lim
  refine ⟨?_, hgrad_int, ?_, ?_, hK_int, ?_⟩
  · intro ε hε
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hF_lim.eventually_lt_const hε)
    refine ⟨T, fun t ht => ?_⟩
    rw [← hmin_eq, abs_of_nonneg (mul_nonneg (sq_nonneg t) (hgap_nonneg t))]
    have h := hT t ht
    dsimp [F] at h
    nlinarith only [h, mul_nonneg (sq_nonneg t)
      (div_nonneg (sq_nonneg ‖dx t‖) (by norm_num : (0 : ℝ) ≤ 2))]
  · simpa only [hmin_eq] using hgap_int
  · intro z hz
    have hzeq : f z = f xstar := (show f z = sInf (Set.range f) from hz).trans hmin_eq.symm
    let Vz : ℝ → H := fun s => (α - 1) • (x s - z) + s • (dx s + β • gradf (x s))
    let R : ℝ → ℝ := fun s => s * inner ℝ (gradf (x s)) (x s - z)
    let Az : ℝ := B + ‖(α - 1) • (xstar - z)‖
    have hVz_cont : Continuous Vz :=
      ((hx_cont.sub continuous_const).const_smul (α - 1)).add
        (continuous_id.smul (hdx_cont.add (hgrad_path_cont.const_smul β)))
    have hR_cont : Continuous R :=
      continuous_id.mul (hgrad_path_cont.inner (hx_cont.sub continuous_const))
    have hVz_bound : ∀ s, a ≤ s → ‖Vz s‖ ≤ Az := by
      intro s hs
      have heq : Vz s = V s + (α - 1) • (xstar - z) := by
        dsimp [Vz, V]
        module
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (hV_bound s hs) le_rfl)
    have hAz0 : 0 ≤ Az := (norm_nonneg (Vz a)).trans (hVz_bound a le_rfl)
    have hsupport : ∀ s, f (x s) - f z ≤ inner ℝ (gradf (x s)) (x s - z) :=
      fun s => convex_gradient_support hconvex hdirectional (x s) z
    have hR0 : ∀ s, a ≤ s → 0 ≤ R s := by
      intro s hs
      exact mul_nonneg (ha_pos.trans_le hs).le (by
        have h := hsupport s
        rw [hzeq] at h
        exact (hgap_nonneg s).trans h)
    let P : ℝ → ℝ := fun s => s * inner ℝ (Vz s) (g s)
    have hP_cont : Continuous P := continuous_id.mul (hVz_cont.inner hg_cont)
    let Ez : ℝ → ℝ → ℝ := fun T s =>
      (s ^ 2 - β * s) * (f (x s) - f z) + ‖Vz s‖ ^ 2 / 2 - ∫ r in s..T, P r
    have hEz_deriv : ∀ T s, t₀ < s → HasDerivAt (Ez T)
        ((2 * s - β) * (f (x s) - f z) -
          (α - 1) * s * (1 - β / s) * inner ℝ (gradf (x s)) (x s - z) -
          β * (s ^ 2 - β * s) * ‖gradf (x s)‖ ^ 2) s := by
      intro T s hs
      exact explicit_energy_deriv α β T s f gradf e de x dx z (ht₀.trans hs) (hobjective_deriv s hs)
        (explicit_v_deriv α β s gradf e de x dx ddx dgradf z
          (hx_deriv s hs) (hdx_deriv s hs) (hgrad_path_deriv s hs) (hdyn s hs) (ht₀.trans hs)) hP_cont
    have hEz_desc : ∀ T s, a ≤ s → deriv (Ez T) s ≤ -(c * R s) := by
      intro T s hs
      have hs0 := ha_pos.trans_le hs
      have hcoef : 0 ≤ 2 * s - β := by
        have hβs : β ≤ s := by
          apply (mul_le_mul_iff_right₀ hs0).mp
          nlinarith only [hδ_nonneg s hs]
        linarith
      have hA' : (α - 1) * s * (1 - β / s) = (α - 1) * (s - β) := by
        field_simp [hs0.ne'] <;> ring
      have hinner : 0 ≤ inner ℝ (gradf (x s)) (x s - z) :=
        (by rw [hzeq]; exact hgap_nonneg s : 0 ≤ f (x s) - f z).trans (hsupport s)
      have hcoef' : c * s ≤ (α - 1) * (s - β) - (2 * s - β) := by
        nlinarith only [(htail_coefficients s hs).2.1]
      rw [(hEz_deriv T s (ht₀a.trans_le hs)).deriv, hA']
      dsimp [R]
      nlinarith only [mul_le_mul_of_nonneg_left (hsupport s) hcoef,
        mul_le_mul_of_nonneg_right hcoef' hinner,
        mul_nonneg (mul_nonneg hβ.le (hδ_nonneg s hs)) (sq_nonneg ‖gradf (x s)‖)]
    let Cz : ℝ := (a ^ 2 - β * a) * (f (x a) - f z) + ‖Vz a‖ ^ 2 / 2
    apply explicit_integrableOn_Ici_join_compact t₀ a ht₀a.le R
      (hR_cont.continuousOn.integrableOn_compact isCompact_Icc)
    apply explicit_integrableOn_Ici_of_nonneg_prefix_bound a ((Cz + Az * Km) / c) R
      hR_cont.continuousOn hR0
    intro T hT
    have hcont : ContinuousOn (Ez T) (Set.Icc a T) := by
      intro s hs
      exact (hEz_deriv T s (ht₀a.trans_le hs.1)).continuousAt.continuousWithinAt
    have hnegcont : Continuous (fun s => -(c * R s)) := (hR_cont.const_mul c).neg
    have hstep := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hT hcont
      (fun s hs => (hEz_deriv T s (ht₀a.trans hs.1)).hasDerivWithinAt)
      hnegcont.continuousOn.integrableOn_Icc (fun s hs => by
        rw [← (hEz_deriv T s (ht₀a.trans hs.1)).deriv]
        exact hEz_desc T s hs.1.le)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hstep
    have hterm : 0 ≤ Ez T T := by
      dsimp [Ez]
      rw [intervalIntegral.integral_same, sub_zero, hzeq]
      exact add_nonneg (mul_nonneg (hδ_nonneg T hT) (hgap_nonneg T))
        (div_nonneg (sq_nonneg _) (by norm_num))
    have hinit : Ez T a ≤ Cz + Az * Km := by
      have hp : ∀ s ∈ Set.Icc a T, -P s ≤ Az * m s := by
        intro s hs
        have hs0 := (ha_pos.trans_le hs.1).le
        have hi := neg_le_of_abs_le (abs_real_inner_le_norm (Vz s) (g s))
        have hg' := norm_explicitPerturbation_le β e de hβ.le s
        calc
          -P s ≤ s * (‖Vz s‖ * ‖g s‖) := by
            dsimp [P]
            linarith only [mul_le_mul_of_nonneg_left hi hs0]
          _ ≤ ‖Vz s‖ * m s := by
            have h := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hg' hs0) (norm_nonneg (Vz s))
            convert h using 1 <;> dsimp [g, m] <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hVz_bound s hs.1) (hm_nonneg s hs.1)
      have hi := intervalIntegral.integral_mono_on hT
        (hP_cont.intervalIntegrable (μ := MeasureTheory.volume) a T).neg
        ((hm_cont.const_mul Az).intervalIntegrable a T) hp
      change (∫ s in a..T, -P s) ≤ ∫ s in a..T, Az * m s at hi
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hi
      change Cz - (∫ s in a..T, P s) ≤ _
      linarith only [hi, mul_le_mul_of_nonneg_left (hmprefix T hT) hAz0]
    apply (le_div_iff₀ hc_pos).mpr
    linarith only [hstep, hterm, hinit]
  · have h := (hF_lim.const_mul 2).sqrt
    simp only [mul_zero, Real.sqrt_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards [Filter.eventually_ge_atTop a] with t ht
      exact mul_nonneg (ha_pos.trans_le ht).le (norm_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop a] with t ht
      apply (Real.le_sqrt (mul_nonneg (ha_pos.trans_le ht).le (norm_nonneg _))
        (by positivity [hF0 t])).mpr
      have hu := hUF t
      change U t ^ 2 ≤ 2 * F t
      linarith only [hu]
/-- Theorem 3.2 on the initial-time half-line. -/
theorem theorem_3_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (gradf : H → H) (e de x dx : ℝ → H)
    (hα : 3 < α) (hβ : 0 < β) (hf_C2 : ContDiff ℝ 2 f) (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hconvex : ConvexOn ℝ Set.univ f) (hmin : ∃ z, ∀ w, f z ≤ f w) (ht₀ : 0 < t₀)
    (htrajectory : ∃ (ddx dgradf : ℝ → H), ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
      HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t ∧
      HasDerivWithinAt (fun s => gradf (x s)) (dgradf t) (Set.Ici t₀) t ∧
      ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (heDeriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt e (de t) (Set.Ici t₀) t)
    (hde_cont : ContinuousOn de (Set.Ici t₀))
    (he : MeasureTheory.IntegrableOn (fun t => t * ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => t * ‖de t‖) (Set.Ici t₀)) :
    (∀ ε > 0, ∃ T, ∀ t, T ≤ t → |t^2 * (f (x t) - sInf (Set.range f))| ≤ ε) ∧
    MeasureTheory.IntegrableOn (fun t => t^2 * ‖gradf (x t)‖^2) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => t * (f (x t) - sInf (Set.range f))) (Set.Ici t₀) ∧
    (∀ xstar, xstar ∈ minimizers f → MeasureTheory.IntegrableOn
      (fun t => t * inner ℝ (gradf (x t)) (x t - xstar)) (Set.Ici t₀)) ∧
    MeasureTheory.IntegrableOn (fun t => t * ‖dx t‖^2) (Set.Ici t₀) ∧
    Filter.Tendsto (fun t => t * ‖dx t‖) Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hmin
  have hebdd : BddBelow (Set.range f) := ⟨f z, by rintro _ ⟨w, rfl⟩; exact hz w⟩
  have hargmin : (minimizers f).Nonempty := ⟨z, le_antisymm
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hz w))
    (csInf_le hebdd (Set.mem_range_self _))⟩
  have hminimizer : ∀ z ∈ minimizers f, ∀ w, f z ≤ f w := by
    intro z hz w
    exact (show f z = sInf (Set.range f) from hz).le.trans
      (csInf_le hebdd (Set.mem_range_self w))
  obtain ⟨ddx, dgradf, hpath⟩ := htrajectory
  let clip (u : ℝ) : ℝ := max t₀ u
  have hclip_mem (t : ℝ) : clip t ∈ Set.Ici t₀ := by
    change t₀ ≤ max t₀ t
    exact le_max_left _ _
  have hclip_eq {t : ℝ} (ht : t₀ ≤ t) : clip t = t := max_eq_right ht
  have hclip_cont : Continuous clip := continuous_const.max continuous_id
  have hclip_deriv {F : ℝ → H} {v : H} {t : ℝ} (ht : t₀ < t)
      (hF : HasDerivWithinAt F v (Set.Ici t₀) t) :
      HasDerivAt (fun u => F (clip u)) v t := by
    apply (hF.hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [Ici_mem_nhds ht] with u hu
    rw [hclip_eq hu]
  have hx_cont : Continuous (fun u => x (clip u)) :=
    (show ContinuousOn x (Set.Ici t₀) from
      fun u hu => (hpath u hu).1.continuousWithinAt).comp_continuous hclip_cont hclip_mem
  have hdx_cont : Continuous (fun u => dx (clip u)) :=
    (show ContinuousOn dx (Set.Ici t₀) from
      fun u hu => (hpath u hu).2.1.continuousWithinAt).comp_continuous hclip_cont hclip_mem
  have he_cont : Continuous (fun u => e (clip u)) :=
    (show ContinuousOn e (Set.Ici t₀) from
      fun u hu => (heDeriv u hu).continuousWithinAt).comp_continuous hclip_cont hclip_mem
  have hg_cont : Continuous (fun u => gradf (x (clip u))) :=
    (show ContinuousOn (fun u => gradf (x u)) (Set.Ici t₀) from
      fun u hu => (hpath u hu).2.2.1.continuousWithinAt).comp_continuous hclip_cont hclip_mem
  have he' : MeasureTheory.IntegrableOn (fun u => u * ‖e (clip u)‖) (Set.Ici t₀) :=
    he.congr_fun (fun u hu => by rw [hclip_eq hu]) measurableSet_Ici
  have hde' : MeasureTheory.IntegrableOn (fun u => u * ‖de (clip u)‖) (Set.Ici t₀) :=
    hde.congr_fun (fun u hu => by rw [hclip_eq hu]) measurableSet_Ici
  obtain ⟨hvalue, hgrad, hgap, hsupport, hvel, hspeed⟩ :=
    explicit_convergence_of_continuous_extensions t₀ α β f gradf
      (fun u => e (clip u)) (fun u => de (clip u)) (fun u => x (clip u)) (fun u => dx (clip u))
      hα hβ hf_C2 hgradf hconvex hargmin hminimizer ht₀ ddx dgradf
      hx_cont hdx_cont he_cont (hde_cont.comp_continuous hclip_cont hclip_mem)
      (fun u hu => by simpa only [hclip_eq hu.le] using hclip_deriv hu (hpath u hu.le).1)
      (fun u hu => hclip_deriv hu (hpath u hu.le).2.1)
      (fun u hu => hclip_deriv hu (hpath u hu.le).2.2.1)
      (fun u hu => by simpa only [hclip_eq hu.le] using (hpath u hu.le).2.2.2)
      hg_cont he' hde'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨T, hT⟩ := hvalue ε hε
    refine ⟨max t₀ T, fun u hu => ?_⟩
    simpa only [hclip_eq ((le_max_left t₀ T).trans hu)] using hT u ((le_max_right t₀ T).trans hu)
  · exact hgrad.congr_fun (fun u hu => by rw [hclip_eq hu]) measurableSet_Ici
  · exact hgap.congr_fun (fun u hu => by rw [hclip_eq hu]) measurableSet_Ici
  · intro w hw
    exact (hsupport w hw).congr_fun (fun u hu => by rw [hclip_eq hu]) measurableSet_Ici
  · exact hvel.congr_fun (fun u hu => by rw [hclip_eq hu]) measurableSet_Ici
  · refine hspeed.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with u hu
    rw [hclip_eq hu]

end AttouchFadiliKungurtsevHessianDamping2023
