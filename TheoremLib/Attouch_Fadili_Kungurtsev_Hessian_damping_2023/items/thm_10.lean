import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_3
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_3
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

/-- A gradient witness can be used directly as a Fréchet derivative. -/
theorem gradient_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {z : H}
    (hgrad : HasGradientAt f (gradf z) z) :
    HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf z)) z :=
  hgrad.hasFDerivAt

/-- The implicit equation with `α(t) = 2 √μ t` has constant critical damping. -/
theorem implicit_critical_acceleration {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ β : ℝ) (α : ℝ → ℝ) (gradf : H → H) (e x dx ddx : ℝ → H)
    (hα : ∀ t, α t = 2 * Real.sqrt μ * t)
    (htrajectory : IsImplicitPerturbedDynamics α (fun _ => β) gradf e x dx ddx)
    {t : ℝ} (ht : 0 < t) :
    ddx t = -(2 * Real.sqrt μ) • dx t - gradf (x t + β • dx t) - e t := by
  rcases htrajectory with ⟨_, _, hODE⟩
  have h := (hODE t ht).1
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hratio : α t / t = 2 * Real.sqrt μ := by
    rw [hα t]
    field_simp
  rw [hratio] at h
  calc
    ddx t = (ddx t + (2 * Real.sqrt μ) • dx t +
        gradf (x t + β • dx t) + e t) -
        ((2 * Real.sqrt μ) • dx t + gradf (x t + β • dx t) + e t) := by abel
    _ = -(2 * Real.sqrt μ) • dx t - gradf (x t + β • dx t) - e t := by rw [h]; module

/-- Derivative of the shifted position in the implicit dynamics. -/
theorem implicit_shifted_position_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (α β : ℝ → ℝ) (gradf : H → H) (e x dx ddx : ℝ → H)
    (htrajectory : IsImplicitPerturbedDynamics α β gradf e x dx ddx) (t : ℝ) :
    HasDerivAt (fun s => x s + β t • dx s) (dx t + β t • ddx t) t := by
  exact (htrajectory.1 t).add ((htrajectory.2.1 t).const_smul (β t))

/-- Critical damping gives the explicit derivative of the shifted position. -/
theorem implicit_shifted_position_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ β : ℝ) (α : ℝ → ℝ) (gradf : H → H) (e x dx ddx : ℝ → H)
    (hα : ∀ t, α t = 2 * Real.sqrt μ * t)
    (htrajectory : IsImplicitPerturbedDynamics α (fun _ => β) gradf e x dx ddx)
    {t : ℝ} (ht : 0 < t) :
    dx t + β • ddx t =
      (1 - 2 * β * Real.sqrt μ) • dx t - β • gradf (x t + β • dx t) - β • e t := by
  rw [implicit_critical_acceleration μ β α gradf e x dx ddx hα htrajectory ht]
  module

/-- Differentiability of the Lyapunov velocity. -/
theorem implicit_lyapunov_velocity_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (μ : ℝ) (x dx ddx : ℝ → H) (xstar : H)
    {α β : ℝ → ℝ} {gradf : H → H} {e : ℝ → H}
    (htrajectory : IsImplicitPerturbedDynamics α β gradf e x dx ddx) (t : ℝ) :
    HasDerivAt (fun s => Real.sqrt μ • (x s - xstar) + dx s)
      (Real.sqrt μ • dx t + ddx t) t := by
  exact (((htrajectory.1 t).sub_const xstar).const_smul (Real.sqrt μ)).add (htrajectory.2.1 t)

/-- Derivative of the Lyapunov velocity used in Theorem 4.2. -/
theorem implicit_lyapunov_velocity_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ β : ℝ) (α : ℝ → ℝ) (gradf : H → H) (e x dx ddx : ℝ → H)
    (hα : ∀ t, α t = 2 * Real.sqrt μ * t)
    (htrajectory : IsImplicitPerturbedDynamics α (fun _ => β) gradf e x dx ddx)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt μ • dx t + ddx t =
      -Real.sqrt μ • dx t - gradf (x t + β • dx t) - e t := by
  rw [implicit_critical_acceleration μ β α gradf e x dx ddx hα htrajectory ht]
  module

/-- Removing the strong quadratic term leaves a convex function. -/
private theorem strongConvex_shift_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {μ : ℝ} (h : IsStronglyConvex f μ) :
    ConvexOn ℝ Set.univ (fun x => f x - μ / 2 * ‖x‖ ^ 2) := by
  constructor
  · exact convex_univ
  intro x _ y _ a b ha hb hab
  have hs := h.2 x y a b ha hb hab
  have hnorm : a * b * ‖x - y‖ ^ 2 + ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    simp only [real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  calc
    f (a • x + b • y) - μ / 2 * ‖a • x + b • y‖ ^ 2 ≤
        a * f x + b * f y - μ / 2 *
          (a * b * ‖x - y‖ ^ 2 + ‖a • x + b • y‖ ^ 2) := by
      linarith
    _ = a * (f x - μ / 2 * ‖x‖ ^ 2) + b * (f y - μ / 2 * ‖y‖ ^ 2) := by
      rw [hnorm]
      ring

/-- First-order lower bound associated with strong convexity. -/
private theorem strong_convex_gradient_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H}
    {μ : ℝ} {z xstar : H} (hstrong : IsStronglyConvex f μ)
    (hgrad : HasGradientAt f (gradf z) z) :
    f z - f xstar + μ / 2 * ‖z - xstar‖ ^ 2 ≤
      inner ℝ (gradf z) (z - xstar) := by
  let g : H → ℝ := fun y => f y - μ / 2 * ‖y‖ ^ 2
  have hgconv : ConvexOn ℝ Set.univ g := strongConvex_shift_convex hstrong
  have hline : ∀ v : H, HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    intro v
    convert (hasDerivAt_const (x := (0 : ℝ)) (c := z)).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> simp
  have hdir : ∀ v : H, HasDerivAt (fun s : ℝ => g (z + s • v))
      (inner ℝ (gradf z - μ • z) v) 0 := by
    intro v
    have hgrad' : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf z))
        ((fun s : ℝ => z + s • v) 0) := by
      simpa using hgrad.hasFDerivAt
    have hf := hgrad'.comp_hasDerivAt 0 (hline v)
    have hf' : HasDerivAt (fun s : ℝ => f (z + s • v)) (inner ℝ (gradf z) v) 0 := by
      simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hf
    have hq := (hline v).norm_sq
    change HasDerivAt (fun s : ℝ => f (z + s • v) - μ / 2 * ‖z + s • v‖ ^ 2)
      (inner ℝ (gradf z - μ • z) v) 0
    convert hf'.sub (HasDerivAt.const_mul (μ / 2) hq) using 1 <;>
      simp only [inner_sub_left, real_inner_smul_left, zero_smul, add_zero] <;> ring
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z xstar
  have hlineconv : ConvexOn ℝ Set.univ (fun s : ℝ => g (z + s • (xstar - z))) := by
    simpa [line, Function.comp_def, AffineMap.lineMap_apply_module, sub_eq_add_neg,
      add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hgconv.comp_affineMap line
  have hslope := hlineconv.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hdir (xstar - z))
  rw [slope] at hslope
  norm_num [g, vsub_eq_sub, sub_eq_add_neg, add_smul] at hslope
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hslope
  rw [inner_sub_right, norm_sub_sq_real]
  nlinarith

/-- A minimizer of a strongly convex function has a quadratic growth bound. -/
theorem strongly_convex_midpoint_growth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {μ : ℝ} {xstar z : H}
    (hstrong : IsStronglyConvex f μ) (hmin : ∀ u, f xstar ≤ f u) :
    μ / 4 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
  have hconv := hstrong.2 xstar z (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have hmin_mid : f xstar ≤ f ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • z) :=
    hmin _
  rw [show xstar - z = -(z - xstar) by module, norm_neg] at hconv
  nlinarith

/-- Positivity of the scalar residual in the critical-damping energy identity. -/
private theorem implicit_energy_residual_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ β : ℝ} {u d q : H} (hμ : 0 < μ) (hβ : 0 ≤ β)
    (hβupper : β ≤ 1 / (2 * Real.sqrt μ)) :
    0 ≤ β * ‖q‖^2 + β * Real.sqrt μ * inner ℝ q d +
      Real.sqrt μ / 2 * (β^2 * μ + 1) * ‖d‖^2 +
      β * μ * Real.sqrt μ * inner ℝ u d +
      μ * Real.sqrt μ / 4 * ‖u + β • d‖^2 := by
  let s : ℝ := Real.sqrt μ
  have hs : 0 < s := by simpa [s] using Real.sqrt_pos.2 hμ
  have hs0 : 0 ≤ s := hs.le
  have hsq : s ^ 2 = μ := by simpa [s] using Real.sq_sqrt hμ.le
  change 0 ≤ β * ‖q‖^2 + β * s * inner ℝ q d +
    s / 2 * (β^2 * μ + 1) * ‖d‖^2 + β * μ * s * inner ℝ u d +
    μ * s / 4 * ‖u + β • d‖^2
  have hβs : β * s ≤ 1 / 2 := by
    calc
      β * s ≤ (1 / (2 * s)) * s := mul_le_mul_of_nonneg_right hβupper hs0
      _ = 1 / 2 := by field_simp [hs.ne']
  have hz0 : 0 ≤ β * s := mul_nonneg hβ hs0
  have hcoef : 0 ≤ (1 / 2 - β * s / 4 - (β * s)^2 / 2) - β^2 * μ := by
    have hfac : 0 ≤ (1 / 2 - β * s) * (3 / 2 * (β * s) + 1) :=
      mul_nonneg (by linarith) (by positivity)
    rw [← hsq]
    nlinarith
  have hyoung : 0 ≤ β * ‖q + (s / 2) • d‖^2 :=
    mul_nonneg hβ (sq_nonneg _)
  have hsquare : 0 ≤ μ * s / 4 * ‖(u + β • d) + (2 * β) • d‖^2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hrest : 0 ≤ s * ((1 / 2 - β * s / 4 - (β * s)^2 / 2) - β^2 * μ) * ‖d‖^2 :=
    mul_nonneg (mul_nonneg hs0 hcoef) (sq_nonneg _)
  have hhalf : 0 ≤ s / 2 := by positivity
  have htwobeta : 0 ≤ 2 * β := by positivity
  rw [norm_add_sq_real] at hyoung hsquare
  simp only [real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hhalf, abs_of_nonneg htwobeta] at hyoung hsquare
  have hrewrite : inner ℝ u d = inner ℝ (u + β • d) d - β * ‖d‖^2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  rw [hrewrite]
  rw [← hsq] at hsquare hrest ⊢
  ring_nf at hyoung hsquare hrest ⊢
  nlinarith

/-- A differentiable global minimizer has vanishing gradient. -/
private theorem gradient_zero_at_global_minimum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {xstar : H}
    (hmin : ∀ y, f xstar ≤ f y) (hgrad : HasGradientAt f (gradf xstar) xstar) :
    gradf xstar = 0 := by
  have hlocal : IsLocalMin f xstar := by
    change ∀ᶠ y in nhds xstar, f xstar ≤ f y
    filter_upwards with y
    exact hmin y
  have hderiv : InnerProductSpace.toDual ℝ H (gradf xstar) = 0 :=
    hlocal.hasFDerivAt_eq_zero hgrad.hasFDerivAt
  have hsq : ‖gradf xstar‖ ^ 2 = 0 := by
    have hvalue := congrArg (fun g : H →L[ℝ] ℝ => g (gradf xstar)) hderiv
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq] using hvalue
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private theorem implicit_integrating_factor_bound
    {a t₀ t : ℝ} {E q : ℝ → ℝ} (ha : 0 < a) (ht : t₀ ≤ t)
    (hderiv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt E (derivWithin E (Set.Ici t₀) s) (Set.Ici t₀) s)
    (hq : IntervalIntegrable q MeasureTheory.volume t₀ t)
    (hineq : ∀ s ∈ Set.Icc t₀ t, derivWithin E (Set.Ici t₀) s + a * E s ≤ q s) :
    E t ≤ E t₀ * Real.exp (-a * (t - t₀)) +
      Real.exp (-a * t) * ∫ s in t₀..t, Real.exp (a * s) * q s := by
  let W : ℝ → ℝ := fun s => Real.exp (a * s) * E s
  let Q : ℝ → ℝ := fun s => Real.exp (a * s) * q s
  have hWderiv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt W
      (Real.exp (a * s) * (derivWithin E (Set.Ici t₀) s + a * E s)) (Set.Ici t₀) s := by
    intro s hs
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (a * u))
        (a * Real.exp (a * s)) s := by
      convert (Real.hasDerivAt_exp (a * s)).comp s
        ((hasDerivAt_id s).const_mul a) using 1 <;> ring
    convert hexp.hasDerivWithinAt.mul (hderiv s hs) using 1 <;> ring
  have hWcont : ContinuousOn W (Set.Icc t₀ t) := by
    intro s hs
    exact (hWderiv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hQint : MeasureTheory.IntegrableOn Q (Set.Icc t₀ t) := by
    have hbound : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₀ t),
        ‖Real.exp (a * s)‖ ≤ Real.exp (a * t) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha.le)
    have hweighted : MeasureTheory.IntegrableOn
        (fun s => Real.exp (a * s) * q s) (Set.Icc t₀ t) := by
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hq).bdd_mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable hbound
    exact hweighted
  have hWle : ∀ s ∈ Set.Ioo t₀ t,
      Real.exp (a * s) * (derivWithin E (Set.Ici t₀) s + a * E s) ≤ Q s := by
    intro s hs
    dsimp [Q]
    exact mul_le_mul_of_nonneg_left (hineq s ⟨hs.1.le, hs.2.le⟩) (Real.exp_pos _).le
  have hIntegrated : W t - W t₀ ≤ ∫ s in t₀..t, Q s := by
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hWcont
      (fun s hs => (hWderiv s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le)) hQint hWle
  have hmain : Real.exp (a * t) * E t ≤
      Real.exp (a * t₀) * E t₀ + ∫ s in t₀..t, Q s := by
    linarith [hIntegrated]
  calc
    E t ≤ (Real.exp (a * t₀) * E t₀ + ∫ s in t₀..t, Q s) /
        Real.exp (a * t) := by
      apply (le_div_iff₀ (Real.exp_pos (a * t))).mpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmain
    _ = E t₀ * Real.exp (-a * (t - t₀)) +
        Real.exp (-a * t) * ∫ s in t₀..t, Real.exp (a * s) * q s := by
      dsimp [Q]
      rw [add_div]
      have hfirst : Real.exp (a * t₀) * E t₀ / Real.exp (a * t) =
          E t₀ * Real.exp (-a * (t - t₀)) := by
        have hexp : Real.exp (a * t) * Real.exp (-a * (t - t₀)) =
            Real.exp (a * t₀) := by
          rw [← Real.exp_add]
          congr 1
          ring
        field_simp [Real.exp_ne_zero]
        rw [← hexp]
        ring
      have hsecond : (∫ s in t₀..t, Real.exp (a * s) * q s) / Real.exp (a * t) =
        Real.exp (-a * t) * ∫ s in t₀..t, Real.exp (a * s) * q s := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
        ring
      rw [hfirst, hsecond]

private theorem implicit_convolution_tendsto_zero {a t₀ : ℝ} {q : ℝ → ℝ}
    (ha : 0 < a) (hq : MeasureTheory.IntegrableOn q (Set.Ici t₀)) :
    Filter.Tendsto (fun t => Real.exp (-a * t) *
      ∫ s in t₀..t, Real.exp (a * s) * q s) Filter.atTop (nhds 0) := by
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ici t₀)
  let F : ℝ → ℝ → ℝ := fun t =>
    (Set.Ioc t₀ t).indicator (fun s => Real.exp (a * s - a * t) * q s)
  have hqν : MeasureTheory.Integrable q ν := hq
  have hmeas : ∀ t, MeasureTheory.AEStronglyMeasurable (F t) ν := by
    intro t
    apply MeasureTheory.AEStronglyMeasurable.indicator _ measurableSet_Ioc
    exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).aestronglyMeasurable.mul
        hqν.aestronglyMeasurable
  have hdom : ∀ t s, ‖F t s‖ ≤ ‖q s‖ := by
    intro t s
    by_cases hs : s ∈ Set.Ioc t₀ t
    · rw [show F t s = Real.exp (a * s - a * t) * q s by
          exact Set.indicator_of_mem hs _,
        norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hs.2 ha.le)))
    · rw [show F t s = 0 by exact Set.indicator_of_notMem hs _, norm_zero]
      exact norm_nonneg _
  have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr ha)).mpr Filter.tendsto_id)
  have hpoint : ∀ s, Filter.Tendsto (fun t => F t s) Filter.atTop (nhds 0) := by
    intro s
    by_cases hs : t₀ < s
    · have h := (hexp.const_mul (Real.exp (a * s))).mul_const (q s)
      simp only [mul_zero, zero_mul] at h
      apply h.congr'
      filter_upwards [Filter.eventually_ge_atTop s] with t ht
      rw [show F t s = Real.exp (a * s - a * t) * q s by
        exact Set.indicator_of_mem (show s ∈ Set.Ioc t₀ t from ⟨hs, ht⟩) _]
      rw [show a * s - a * t = a * s + (-a * t) by ring, Real.exp_add]
    · have hzero : (fun t => F t s) = fun _ => 0 := by
        funext t
        exact Set.indicator_of_notMem (fun ht : s ∈ Set.Ioc t₀ t => hs ht.1) _
      rw [hzero]
      exact tendsto_const_nhds
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (F := F) (f := fun _ => (0 : ℝ)) (fun s => ‖q s‖)
    (Filter.Eventually.of_forall hmeas)
    (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall (hdom t))
    hqν.norm (Filter.Eventually.of_forall hpoint)
  rw [MeasureTheory.integral_zero] at hlim
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  change (∫ s, (Set.Ioc t₀ t).indicator
      (fun s => Real.exp (a * s - a * t) * q s) s ∂ν) = _
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (fun _ hs => hs.1.le), intervalIntegral.integral_of_le ht,
    ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with s
  rw [show a * s - a * t = a * s + (-a * t) by ring, Real.exp_add]
  ring

private theorem implicit_exp_le_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ∀ᶠ t : ℝ in Filter.atTop, Real.exp (-a * t) ≤ 1 / t ^ p := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (-p)).def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, Filter.eventually_ge_atTop (0 : ℝ)] with t ht ht0
  change ‖Real.exp (-a * t)‖ ≤ 1 * ‖t ^ (-p)‖ at ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.rpow_neg ht0, one_mul] at ht
  simpa [one_div] using ht

private theorem implicit_convolution_rate {a t₀ p : ℝ} {q : ℝ → ℝ}
    (ha : 0 < a) (hp : 0 < p)
    (hq : MeasureTheory.IntegrableOn q (Set.Ici t₀)) (hq0 : ∀ s, 0 ≤ q s)
    (hdecay : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, q t ≤ C / t ^ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop,
      Real.exp (-a * t) * (∫ s in t₀..t, Real.exp (a * s) * q s) ≤ C / t ^ p := by
  obtain ⟨C, hC, hrate⟩ := hdecay
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hrate
  let I := ∫ s in Set.Ici t₀, q s
  have hI0 : 0 ≤ I := MeasureTheory.integral_nonneg hq0
  refine ⟨I + C * (2 : ℝ) ^ p / a, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * max (max t₀ S) 1),
    implicit_exp_le_rpow (show 0 < a / 2 by positivity) p] with t ht hfast
  have hbase : t₀ ≤ t / 2 := by linarith [le_max_left t₀ S, le_max_left (max t₀ S) (1 : ℝ)]
  have hS' : S ≤ t / 2 := by linarith [le_max_right t₀ S, le_max_left (max t₀ S) (1 : ℝ)]
  have htpos : 0 < t / 2 := by linarith [le_max_right (max t₀ S) (1 : ℝ)]
  have htt : t / 2 ≤ t := by linarith
  have hqI (u v : ℝ) (hu : t₀ ≤ u) (huv : u ≤ v) :
      IntervalIntegrable q MeasureTheory.volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (hq.mono_set fun _ hs => hu.trans hs.1)
  have hExp : Continuous (fun s : ℝ => Real.exp (a * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hprod (u v : ℝ) (hu : t₀ ≤ u) (huv : u ≤ v) :
      IntervalIntegrable (fun s => Real.exp (a * s) * q s) MeasureTheory.volume u v := by
    simpa only [mul_comm] using (hqI u v hu huv).mul_continuousOn hExp.continuousOn
  have hI : (∫ s in t₀..t / 2, q s) ≤ I := by
    rw [intervalIntegral.integral_of_le hbase]
    exact MeasureTheory.setIntegral_mono_set hq (Filter.Eventually.of_forall hq0)
      (Filter.Eventually.of_forall fun s hs => hs.1.le)
  have hearly : (∫ s in t₀..t / 2, Real.exp (a * s) * q s) ≤
      Real.exp (a * (t / 2)) * I := by
    calc
      _ ≤ ∫ s in t₀..t / 2, Real.exp (a * (t / 2)) * q s :=
        intervalIntegral.integral_mono_on hbase (hprod t₀ _ le_rfl hbase)
          ((hqI t₀ _ le_rfl hbase).const_mul _) fun s hs =>
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha.le)) (hq0 s)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
  have hpow2 : (t / 2) ^ p = t ^ p / (2 : ℝ) ^ p := by
    rw [div_eq_mul_inv, Real.mul_rpow (by linarith : 0 ≤ t) (by norm_num),
      Real.inv_rpow (by norm_num)]
    ring
  let B := C * (2 : ℝ) ^ p / t ^ p
  have hB : 0 ≤ B := by
    exact div_nonneg (mul_nonneg hC (by positivity))
      (Real.rpow_nonneg (by linarith) _)
  have hlate : (∫ s in t / 2..t, Real.exp (a * s) * q s) ≤
      B * (Real.exp (a * t) / a) := by
    have hcompare : ∀ s ∈ Set.Icc (t / 2) t, q s ≤ B := by
      intro s hs
      calc
        q s ≤ C / s ^ p := hS s (hS'.trans hs.1)
        _ ≤ C / (t / 2) ^ p :=
          div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos htpos _)
            (Real.rpow_le_rpow htpos.le hs.1 hp.le)
        _ = B := by
          rw [hpow2, div_div_eq_mul_div]
    have hprimitive : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Real.exp (a * u) / a)
        (Real.exp (a * s)) s := by
      intro s
      have h := ((Real.hasDerivAt_exp (a * s)).comp s
        ((hasDerivAt_id s).const_mul a)).div_const a
      convert h using 1
      simp [ha.ne']
    have hexp_int := hExp.intervalIntegrable (μ := MeasureTheory.volume) (t / 2) t
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hprimitive s) hexp_int
    calc
      _ ≤ ∫ s in t / 2..t, Real.exp (a * s) * B :=
        intervalIntegral.integral_mono_on htt (hprod _ _ hbase htt)
          (hexp_int.mul_const _) fun s hs =>
            mul_le_mul_of_nonneg_left (hcompare s hs) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [intervalIntegral.integral_mul_const, hFTC]
        have hpos : 0 ≤ Real.exp (a * (t / 2)) / a := by positivity
        nlinarith only [mul_nonneg hB hpos]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hprod _ _ le_rfl hbase) (hprod _ _ hbase htt)]
  calc
    _ ≤ Real.exp (-a * t) *
        (Real.exp (a * (t / 2)) * I + B * (Real.exp (a * t) / a)) :=
      mul_le_mul_of_nonneg_left (add_le_add hearly hlate) (Real.exp_pos _).le
    _ = Real.exp (-(a / 2) * t) * I + B / a := by
      have hhalf : Real.exp (-a * t) * Real.exp (a * (t / 2)) =
          Real.exp (-(a / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
      have hone : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
        rw [← Real.exp_add, show -a * t + a * t = 0 by ring, Real.exp_zero]
      calc
        _ = (Real.exp (-a * t) * Real.exp (a * (t / 2))) * I +
            (Real.exp (-a * t) * Real.exp (a * t)) * (B / a) := by ring
        _ = _ := by rw [hhalf, hone, one_mul]
    _ ≤ (I + C * 2 ^ p / a) / t ^ p := by
      calc
        _ ≤ (1 / t ^ p) * I + B / a :=
          add_le_add (mul_le_mul_of_nonneg_right hfast hI0) le_rfl
        _ = _ := by dsimp [B]; ring

set_option maxHeartbeats 800000 in
/-- Theorem 4.2: strong-convexity estimates for the implicit dynamics. -/
theorem theorem_4_2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t₀ μ β : ℝ) (f : H → ℝ)
    (gradf : H → H) (x dx : ℝ → H) (xstar : H) (e : ℝ → H)
    (hstrong : IsStronglyConvex f μ) (hmin : ∀ z, f xstar ≤ f z)
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (htrajectory : ∃ ddx : ℝ → H, ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
      HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t ∧
      ddx t + (2 * Real.sqrt μ) • dx t +
        gradf (implicitFirstOrderVariable x dx (fun _ => β) t) + e t = 0)
    (hβ : 0 ≤ β ∧ β ≤ 1 / (2 * Real.sqrt μ))
    (he : MeasureTheory.IntegrableOn (fun t => ‖e t‖) (Set.Ici t₀)) :
    let E : ℝ → ℝ := fun t => f (x t + β • dx t) - f xstar +
      (1 / 2 : ℝ) * ‖Real.sqrt μ • (x t - xstar) + dx t‖ ^ 2
    (let c := min μ 1 / (4 * max (β ^ 2 * L ^ 2) 1)
     let M := Real.sqrt (E t₀ / c) + (2 * c)⁻¹ * ∫ s in Set.Ici t₀, ‖e s‖
     0 ≤ M ∧ ∀ t, t₀ ≤ t → E t ≤ E t₀ * Real.exp (-Real.sqrt μ / 2 * (t - t₀)) +
      M * Real.exp (-Real.sqrt μ / 2 * t) * ∫ τ in t₀..t, Real.exp (Real.sqrt μ / 2 * τ) * ‖e τ‖) ∧
    Filter.Tendsto E Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f xstar)) ∧
    Filter.Tendsto (fun t => ‖x t - xstar‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖gradf (x t)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖dx t‖) Filter.atTop (nhds 0) ∧
    (∀ p : ℝ, 0 < p →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖e t‖ ≤ C / t^p) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, E t ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, f (x t) - f xstar ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖x t - xstar‖^2 ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖dx t‖^2 ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖gradf (x t)‖^2 ≤ C / t^p)) := by
  intro E
  have henergy : ∀ t, E t = f (x t + β • dx t) - f xstar +
      (1 / 2 : ℝ) * ‖Real.sqrt μ • (x t - xstar) + dx t‖ ^ 2 := fun _ => rfl
  have hμ := hstrong.1
  rcases htrajectory with ⟨ddx, htrajectory⟩
  have hacc : ∀ ⦃t : ℝ⦄, t₀ ≤ t →
      ddx t = -(2 * Real.sqrt μ) • dx t - gradf (x t + β • dx t) - e t := by
    intro t ht
    have hODE := (htrajectory t ht).2.2
    change ddx t + (2 * Real.sqrt μ) • dx t + gradf (x t + β • dx t) + e t = 0 at hODE
    calc
      ddx t = (ddx t + (2 * Real.sqrt μ) • dx t + gradf (x t + β • dx t) + e t) -
          (2 * Real.sqrt μ) • dx t - gradf (x t + β • dx t) - e t := by module
      _ = _ := by rw [hODE]; module
  have hshift_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt (fun s => x s + β • dx s)
      (dx t + β • ddx t) (Set.Ici t₀) t := by
    intro t ht
    exact (htrajectory t ht).1.add ((htrajectory t ht).2.1.const_smul β)
  have hvelocity_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt
      (fun s => Real.sqrt μ • (x s - xstar) + dx s)
      (Real.sqrt μ • dx t + ddx t) (Set.Ici t₀) t := by
    intro t ht
    exact (((htrajectory t ht).1.sub_const xstar).const_smul _).add (htrajectory t ht).2.1
  have hquadratic_growth : ∀ z, μ / 4 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
    intro z
    exact strongly_convex_midpoint_growth hstrong hmin
  have hgradient_gap : ∀ z, f z - f xstar + μ / 2 * ‖z - xstar‖ ^ 2 ≤
      inner ℝ (gradf z) (z - xstar) := by
    intro z
    exact strong_convex_gradient_gap hstrong (hgradf z)
  have hgrad_xstar : gradf xstar = 0 :=
    gradient_zero_at_global_minimum hmin (hgradf xstar)
  have hfull_quadratic_growth : ∀ z, μ / 2 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
    intro z
    have hgap_xstar := strong_convex_gradient_gap (z := xstar) (xstar := z)
      hstrong (hgradf xstar)
    rw [hgrad_xstar] at hgap_xstar
    simp only [inner_zero_left] at hgap_xstar
    rw [show xstar - z = -(z - xstar) by module, norm_neg] at hgap_xstar
    nlinarith
  have hshift_energy_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt
      (fun s => f (x s + β • dx s))
      (inner ℝ (gradf (x t + β • dx t)) (dx t + β • ddx t)) (Set.Ici t₀) t := by
    intro t ht
    have hf := gradient_hasFDerivAt (hgradf (x t + β • dx t))
    have hcomp := hf.comp_hasDerivWithinAt t (hshift_deriv t ht)
    simpa [InnerProductSpace.toDual_apply_apply] using hcomp
  have henergy_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt E
      (inner ℝ (gradf (x t + β • dx t)) (dx t + β • ddx t) +
        inner ℝ (Real.sqrt μ • (x t - xstar) + dx t)
          (Real.sqrt μ • dx t + ddx t)) (Set.Ici t₀) t := by
    intro t ht
    rw [show E = fun s => f (x s + β • dx s) - f xstar +
        (1 / 2 : ℝ) * ‖Real.sqrt μ • (x s - xstar) + dx s‖ ^ 2 by
      funext s
      exact henergy s]
    convert ((hshift_energy_deriv t ht).sub_const (f xstar)).add
      ((hvelocity_deriv t ht).norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> simp
  have henergy_identity : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + 2 * β * Real.sqrt μ *
          inner ℝ (gradf (x t + β • dx t)) (dx t) +
          Real.sqrt μ * inner ℝ (gradf (x t + β • dx t)) (x t - xstar) +
          β * ‖gradf (x t + β • dx t)‖ ^ 2 +
          Real.sqrt μ * ‖dx t‖ ^ 2 +
          μ * inner ℝ (x t - xstar) (dx t) =
        -inner ℝ (Real.sqrt μ • (x t - xstar) + dx t +
          β • gradf (x t + β • dx t)) (e t) := by
    intro t ht
    have hy : dx t + β • ddx t =
        (1 - 2 * β * Real.sqrt μ) • dx t - β • gradf (x t + β • dx t) - β • e t := by
      rw [hacc ht]
      module
    have hv : Real.sqrt μ • dx t + ddx t =
        -Real.sqrt μ • dx t - gradf (x t + β • dx t) - e t := by
      rw [hacc ht]
      module
    rw [(henergy_deriv t ht).derivWithin (uniqueDiffOn_Ici _ _ ht), hy, hv]
    have hsq : (Real.sqrt μ) ^ 2 = μ := Real.sq_sqrt hμ.le
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hcomm : inner ℝ (dx t) (gradf (x t + β • dx t)) =
        inner ℝ (gradf (x t + β • dx t)) (dx t) := real_inner_comm _ _
    rw [hcomm]
    ring_nf
    rw [hsq]
    rw [real_inner_comm (gradf (x t + β • dx t)) (x t),
      real_inner_comm (gradf (x t + β • dx t)) xstar]
    ring
  have hdecay : ∀ t, t₀ ≤ t → derivWithin E (Set.Ici t₀) t + Real.sqrt μ / 2 * E t ≤
      ‖Real.sqrt μ • (x t - xstar) + dx t +
        β • gradf (x t + β • dx t)‖ * ‖e t‖ := by
    intro t ht
    have hident := henergy_identity t ht
    have hgap := hgradient_gap (x t + β • dx t)
    have hs : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg _
    have hgap' := mul_le_mul_of_nonneg_left hgap hs
    have hcs : -inner ℝ (Real.sqrt μ • (x t - xstar) + dx t +
        β • gradf (x t + β • dx t)) (e t) ≤
        ‖Real.sqrt μ • (x t - xstar) + dx t +
          β • gradf (x t + β • dx t)‖ * ‖e t‖ := by
      exact (neg_le_abs _).trans
        (abs_real_inner_le_norm _ _)
    have hres := implicit_energy_residual_nonneg (u := x t - xstar) (d := dx t)
      (q := gradf (x t + β • dx t)) hμ hβ.1 hβ.2
    have hnorm : ‖Real.sqrt μ • (x t - xstar) + dx t‖ ^ 2 =
        μ * ‖x t - xstar‖ ^ 2 + ‖dx t‖ ^ 2 +
          2 * Real.sqrt μ * inner ℝ (x t - xstar) (dx t) := by
      rw [norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
        real_inner_smul_left]
      ring_nf
      rw [Real.sq_sqrt hμ.le]
      ring
    have henergy_t := henergy t
    rw [hnorm] at henergy_t
    have hshift : x t + β • dx t - xstar =
        (x t - xstar) + β • dx t := by module
    rw [hshift] at hgap'
    rw [inner_add_right, real_inner_smul_right] at hgap'
    have hquad := hquadratic_growth (x t + β • dx t)
    rw [hshift] at hquad
    have hfullquad := hfull_quadratic_growth (x t + β • dx t)
    rw [hshift] at hfullquad
    have hE_coercive : μ / 2 * ‖(x t - xstar) + β • dx t‖ ^ 2 ≤ E t := by
      rw [henergy t, hnorm]
      nlinarith [sq_nonneg ‖Real.sqrt μ • (x t - xstar) + dx t‖]
    have hsurplus : 0 ≤ Real.sqrt μ / 2 *
        (E t - μ / 2 * ‖(x t - xstar) + β • dx t‖ ^ 2) := by
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hE_coercive)
    have hsq : (Real.sqrt μ) ^ 2 = μ := Real.sq_sqrt hμ.le
    have hcertificate :
        derivWithin E (Set.Ici t₀) t + Real.sqrt μ / 2 * E t +
            (β * ‖gradf (x t + β • dx t)‖ ^ 2 +
              β * Real.sqrt μ * inner ℝ (gradf (x t + β • dx t)) (dx t) +
              Real.sqrt μ / 2 * (β ^ 2 * μ + 1) * ‖dx t‖ ^ 2 +
              β * μ * Real.sqrt μ * inner ℝ (x t - xstar) (dx t) +
              μ * Real.sqrt μ / 4 * ‖(x t - xstar) + β • dx t‖ ^ 2) +
            Real.sqrt μ / 2 *
              (E t - μ / 2 * ‖(x t - xstar) + β • dx t‖ ^ 2) =
          derivWithin E (Set.Ici t₀) t + β * Real.sqrt μ *
              inner ℝ (gradf (x t + β • dx t)) (dx t) +
            Real.sqrt μ * (f (x t + β • dx t) - f xstar +
              μ / 2 * ‖(x t - xstar) + β • dx t‖ ^ 2) +
            β * ‖gradf (x t + β • dx t)‖ ^ 2 + Real.sqrt μ * ‖dx t‖ ^ 2 +
            μ * inner ℝ (x t - xstar) (dx t) := by
      rw [henergy t, hnorm]
      rw [norm_add_sq_real]
      simp only [real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.1]
      ring_nf
      rw [hsq]
    linarith [hident, hgap', hres, hcs, hsurplus, hcertificate]
  -- The energy is nonnegative; this is used both to discard damping and to
  -- normalize the Gronwall estimate below.
  have hE_nonneg : ∀ t, 0 ≤ E t := by
    intro t
    have hgap : 0 ≤ f (x t + β • dx t) - f xstar := sub_nonneg.mpr (hmin _)
    have hsq : 0 ≤ ‖Real.sqrt μ • (x t - xstar) + dx t‖ ^ 2 := sq_nonneg _
    rw [henergy t]
    nlinarith
  let V : ℝ → H := fun t => Real.sqrt μ • (x t - xstar) + dx t
  let W : ℝ → H := fun t => V t + β • gradf (x t + β • dx t)
  have hspos : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hW_norm : ∀ t, ‖W t‖ ≤ ‖V t‖ + β * ‖gradf (x t + β • dx t)‖ := by
    intro t
    dsimp [W]
    calc
      ‖V t + β • gradf (x t + β • dx t)‖ ≤
          ‖V t‖ + ‖β • gradf (x t + β • dx t)‖ := norm_add_le _ _
      _ = ‖V t‖ + β * ‖gradf (x t + β • dx t)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ.1]
  have hgrad_bound : ∀ t, ‖gradf (x t + β • dx t)‖ ≤
      L * ‖x t + β • dx t - xstar‖ := by
    intro t
    have h := hL (x t + β • dx t) xstar
    rw [hgrad_xstar] at h
    simpa using h
  have hV_energy : ∀ t, ‖V t‖ ^ 2 / 2 ≤ E t := by
    intro t
    have hgap : 0 ≤ f (x t + β • dx t) - f xstar := sub_nonneg.mpr (hmin _)
    rw [henergy t]
    dsimp [V]
    linarith
  have hshift_energy : ∀ t, μ / 2 * ‖x t + β • dx t - xstar‖ ^ 2 ≤ E t := by
    intro t
    have hquad := hfull_quadratic_growth (x t + β • dx t)
    have hsq : 0 ≤ ‖V t‖ ^ 2 := sq_nonneg _
    rw [henergy t]
    dsimp [V] at hsq
    linarith
  have hgrad_cont : Continuous gradf := by
    let K : NNReal := ⟨L, hL0⟩
    have hLip : LipschitzWith K gradf := by
      rw [lipschitzWith_iff_norm_sub_le]
      intro u v
      simpa [K] using hL u v
    exact hLip.continuous
  have hx_cont : ContinuousOn x (Set.Ici t₀) :=
    fun t ht => (htrajectory t ht).1.continuousWithinAt
  have hdx_cont : ContinuousOn dx (Set.Ici t₀) :=
    fun t ht => (htrajectory t ht).2.1.continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Ici t₀) := by
    apply ContinuousOn.add
    · dsimp [V]
      exact (continuousOn_const.smul (hx_cont.sub continuousOn_const)).add hdx_cont
    · dsimp [W]
      exact continuousOn_const.smul (hgrad_cont.comp_continuousOn
        (hx_cont.add (continuousOn_const.smul hdx_cont)))
  have hW_sq_bound : ∀ t, ‖W t‖ ^ 2 ≤
      2 * ‖V t‖ ^ 2 + 2 * β ^ 2 * L ^ 2 * ‖x t + β • dx t - xstar‖ ^ 2 := by
    intro t
    have hnorm : ‖W t‖ ≤ ‖V t‖ + β * L * ‖x t + β • dx t - xstar‖ := by
      calc
        ‖W t‖ ≤ ‖V t‖ + β * ‖gradf (x t + β • dx t)‖ := hW_norm t
        _ ≤ ‖V t‖ + β * (L * ‖x t + β • dx t - xstar‖) :=
          (add_le_add_iff_left _).2 (mul_le_mul_of_nonneg_left (hgrad_bound t) hβ.1)
        _ = ‖V t‖ + β * L * ‖x t + β • dx t - xstar‖ := by ring
    have hleft : 0 ≤ ‖V t‖ := norm_nonneg _
    have hright : 0 ≤ β * L * ‖x t + β • dx t - xstar‖ := by
      exact mul_nonneg (mul_nonneg hβ.1 hL0) (norm_nonneg _)
    have hsquare : (‖V t‖ + β * L * ‖x t + β • dx t - xstar‖) ^ 2 ≤
        2 * ‖V t‖ ^ 2 + 2 * (β * L * ‖x t + β • dx t - xstar‖) ^ 2 := by
      nlinarith [sq_nonneg (‖V t‖ - β * L * ‖x t + β • dx t - xstar‖)]
    have hsqnorm : ‖W t‖ ^ 2 ≤
        (‖V t‖ + β * L * ‖x t + β • dx t - xstar‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg hleft hright)).2 hnorm
    calc
      ‖W t‖ ^ 2 ≤ (‖V t‖ + β * L * ‖x t + β • dx t - xstar‖) ^ 2 := hsqnorm
      _ ≤ 2 * ‖V t‖ ^ 2 + 2 * (β * L * ‖x t + β • dx t - xstar‖) ^ 2 := hsquare
      _ = 2 * ‖V t‖ ^ 2 + 2 * β ^ 2 * L ^ 2 * ‖x t + β • dx t - xstar‖ ^ 2 := by ring
  let D : ℝ := max (β ^ 2 * L ^ 2) 1
  let c : ℝ := min μ 1 / (4 * D)
  have hD : 1 ≤ D := le_max_right _ _
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hc_pos : 0 < c := div_pos (lt_min hμ zero_lt_one) (mul_pos (by norm_num) hDpos)
  have hcD : c * (2 * D) = min μ 1 / 2 := by
    dsimp [c]
    field_simp [hDpos.ne']
    <;> ring
  have hW_energy : ∀ t, c * ‖W t‖ ^ 2 ≤ E t := by
    intro t
    have hsq := hW_sq_bound t
    have hcVcoeff : 2 * c ≤ 1 / 2 := by
      calc
        2 * c ≤ c * (2 * D) := by nlinarith [mul_nonneg hc_pos.le (sub_nonneg.mpr hD)]
        _ = min μ 1 / 2 := hcD
        _ ≤ 1 / 2 := by linarith [min_le_right μ (1 : ℝ)]
    have hcZcoeff : c * (2 * β ^ 2 * L ^ 2) ≤ μ / 2 := by
      calc
        c * (2 * β ^ 2 * L ^ 2) ≤ c * (2 * D) := by
          apply mul_le_mul_of_nonneg_left _ hc_pos.le
          have hle : β ^ 2 * L ^ 2 ≤ D := le_max_left _ _
          linarith
        _ = min μ 1 / 2 := hcD
        _ ≤ μ / 2 := by linarith [min_le_left μ (1 : ℝ)]
    have hcV := mul_le_mul_of_nonneg_right hcVcoeff (sq_nonneg ‖V t‖)
    have hcZ := mul_le_mul_of_nonneg_right hcZcoeff (sq_nonneg ‖x t + β • dx t - xstar‖)
    have hcombined : ‖V t‖ ^ 2 / 2 +
        μ / 2 * ‖x t + β • dx t - xstar‖ ^ 2 ≤ E t := by
      have hquad := hfull_quadratic_growth (x t + β • dx t)
      rw [henergy t]
      dsimp [V]
      linarith
    have hsum : c * (2 * ‖V t‖ ^ 2 +
        2 * β ^ 2 * L ^ 2 * ‖x t + β • dx t - xstar‖ ^ 2) ≤ E t := by
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsq hc_pos.le).trans hsum
  have hE_unweighted : ∀ u, t₀ ≤ u →
      E u ≤ E t₀ + ∫ s in t₀..u, ‖W s‖ * ‖e s‖ := by
    intro u hu
    have he_interval : IntervalIntegrable (fun s => ‖e s‖)
        MeasureTheory.volume t₀ u := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr
      exact he.mono_set Set.Icc_subset_Ici_self
    have hWe_interval : IntervalIntegrable (fun s => ‖W s‖ * ‖e s‖)
        MeasureTheory.volume t₀ u := by
      simpa [mul_comm] using he_interval.mul_continuousOn
        (hW_cont.norm.mono (by rw [Set.uIcc_of_le hu]; exact Set.Icc_subset_Ici_self))
    have hint := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hu
      (fun s hs => (henergy_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (g' := derivWithin E (Set.Ici t₀))
      (fun s hs => ((henergy_deriv s hs.1.le).derivWithin (uniqueDiffOn_Ici _ _ hs.1.le) ▸
        henergy_deriv s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mp hWe_interval)
      (fun s hs => by
        have hd := hdecay s hs.1.le
        have hdrop : 0 ≤ Real.sqrt μ / 2 * E s :=
          mul_nonneg (by positivity) (hE_nonneg s)
        linarith)
    linarith
  let M : ℝ := Real.sqrt (E t₀ / c) + (2 * c)⁻¹ * ∫ s in Set.Ici t₀, ‖e s‖
  have hc2 : 0 < 2 * c := by positivity
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hc2.le)
        (MeasureTheory.integral_nonneg fun s => norm_nonneg (e s)))
  have hW_bound : ∀ t, t₀ ≤ t → ‖W t‖ ≤ M := by
    intro t ht
    have he_interval : IntervalIntegrable (fun s => ‖e s‖)
        MeasureTheory.volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (he.mono_set Set.Icc_subset_Ici_self)
    have hsq : Real.sqrt (E t₀ / c) ^ 2 = E t₀ / c :=
      Real.sq_sqrt (div_nonneg (hE_nonneg t₀) hc_pos.le)
    have hG := gronwall_lemma t₀ t (Real.sqrt (E t₀ / c))
      (fun s => (2 * c)⁻¹ * ‖e s‖) (fun s => ‖W s‖) (Real.sqrt_nonneg _)
      (fun s _ _ => mul_nonneg (inv_nonneg.mpr hc2.le) (norm_nonneg _))
      (he_interval.const_mul _) (hW_cont.norm.mono Set.Icc_subset_Ici_self) (by
        intro s hs _
        rw [hsq, show (fun u => (2 * c)⁻¹ * ‖e u‖ * ‖W u‖) =
          (fun u => (2 * c)⁻¹ * (‖W u‖ * ‖e u‖)) by
            funext u
            ring, intervalIntegral.integral_const_mul]
        have h := (hW_energy s).trans (hE_unweighted s hs)
        calc
          ‖W s‖ ^ 2 / 2 = (c * ‖W s‖ ^ 2) / (2 * c) := by
            field_simp [hc_pos.ne']
          _ ≤ (E t₀ + ∫ u in t₀..s, ‖W u‖ * ‖e u‖) / (2 * c) :=
            div_le_div_of_nonneg_right h hc2.le
          _ = _ := by field_simp [hc_pos.ne'] <;> ring) t ht le_rfl
    rw [abs_of_nonneg (norm_nonneg _), intervalIntegral.integral_const_mul] at hG
    have hp : (∫ s in t₀..t, ‖e s‖) ≤ ∫ s in Set.Ici t₀, ‖e s‖ := by
      rw [intervalIntegral.integral_of_le ht]
      apply MeasureTheory.setIntegral_mono_set he
      · exact Filter.Eventually.of_forall fun s => norm_nonneg _
      · exact Filter.Eventually.of_forall fun s hs => hs.1.le
    have hp' := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hc2.le)
    dsimp [M]
    linarith only [hG, hp']
  have hscalar : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + Real.sqrt μ / 2 * E t ≤ M * ‖e t‖ := by
    intro t ht
    exact (hdecay t ht).trans
      (mul_le_mul_of_nonneg_right (hW_bound t ht) (norm_nonneg _))
  let a : ℝ := Real.sqrt μ / 2
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 hμ) (by norm_num)
  have hdisplay : ∀ t, t₀ ≤ t → E t ≤
      E t₀ * Real.exp (-a * (t - t₀)) + M * Real.exp (-a * t) *
        ∫ s in t₀..t, Real.exp (a * s) * ‖e s‖ := by
    intro t ht
    have he_interval : IntervalIntegrable (fun s => ‖e s‖) MeasureTheory.volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (he.mono_set Set.Icc_subset_Ici_self)
    have h := implicit_integrating_factor_bound ha ht
      (fun s hs => (henergy_deriv s hs).derivWithin (uniqueDiffOn_Ici _ _ hs) ▸ henergy_deriv s hs) (he_interval.const_mul M)
      (fun s hs => hscalar s hs.1)
    have hfactor : (∫ s in t₀..t, Real.exp (a * s) * (M * ‖e s‖)) =
        M * ∫ s in t₀..t, Real.exp (a * s) * ‖e s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [hfactor] at h
    simpa only [mul_left_comm, mul_assoc] using h
  have hhomogeneous : Filter.Tendsto (fun t : ℝ => Real.exp (-a * (t - t₀)))
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-a * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        ((Filter.tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr ha)).mpr Filter.tendsto_id)
    have h := hexp.mul_const (Real.exp (a * t₀))
    rw [zero_mul] at h
    apply h.congr
    intro t
    rw [← Real.exp_add]
    congr 1
    ring
  have hupper := (hhomogeneous.const_mul (E t₀)).add
    ((implicit_convolution_tendsto_zero ha he).const_mul M)
  simp only [mul_zero, add_zero] at hupper
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall hE_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    simpa [mul_assoc] using hdisplay t ht
  let Y : ℝ → H := fun t => x t + β • dx t - xstar
  have hY_bound : ∀ t, ‖Y t‖ ≤ Real.sqrt (E t / (μ / 2)) := by
    intro t
    apply (Real.le_sqrt (norm_nonneg _)
      (div_nonneg (hE_nonneg t) (div_nonneg hμ.le (by norm_num)))).mpr
    apply (le_div_iff₀ (show 0 < μ / 2 from by positivity)).mpr
    rw [mul_comm]
    exact hshift_energy t
  have hY_lim : Filter.Tendsto Y Filter.atTop (nhds 0) := by
    have h := (hE_lim.div_const (μ / 2)).sqrt
    simp only [zero_div, Real.sqrt_zero] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => norm_nonneg _) hY_bound)
  have hV_bound : ∀ t, ‖V t‖ ≤ Real.sqrt (2 * E t) := by
    intro t
    apply (Real.le_sqrt (norm_nonneg _) (by positivity [hE_nonneg t])).mpr
    linarith [hV_energy t]
  have hV_lim : Filter.Tendsto V Filter.atTop (nhds 0) := by
    have h := (hE_lim.const_mul 2).sqrt
    simp only [mul_zero, Real.sqrt_zero] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun _ => norm_nonneg _) hV_bound)
  let k : ℝ := 1 - β * Real.sqrt μ
  have hk : 0 < k := by
    have h := (le_div_iff₀ (show 0 < 2 * Real.sqrt μ by positivity)).mp hβ.2
    dsimp [k]
    nlinarith only [h]
  have hdx_eq : ∀ t, dx t = k⁻¹ • (V t - Real.sqrt μ • Y t) := by
    intro t
    have h : V t - Real.sqrt μ • Y t = k • dx t := by
      dsimp [V, Y, k]
      module
    rw [h, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have hdx_lim : Filter.Tendsto dx Filter.atTop (nhds 0) := by
    have h := (hV_lim.sub (hY_lim.const_smul (Real.sqrt μ))).const_smul k⁻¹
    simp only [smul_zero, sub_zero] at h
    exact h.congr (fun t => (hdx_eq t).symm)
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds xstar) := by
    have h := (hY_lim.sub (hdx_lim.const_smul β)).add_const xstar
    simp only [smul_zero, sub_zero, zero_add] at h
    apply h.congr
    intro t
    dsimp [Y]
    abel
  have hf_lim : Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f xstar)) :=
    (hgradf xstar).hasFDerivAt.continuousAt.tendsto.comp hx_lim
  have hgrad_lim : Filter.Tendsto (fun t => gradf (x t)) Filter.atTop (nhds 0) := by
    rw [← hgrad_xstar]
    exact (hgrad_cont.continuousAt (x := xstar)).tendsto.comp hx_lim
  refine ⟨⟨hM_nonneg, ?_⟩, hE_lim, hf_lim,
    tendsto_iff_norm_sub_tendsto_zero.mp hx_lim, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [a, neg_div] using hdisplay t ht
  · simpa using hgrad_lim.norm
  · simpa using hdx_lim.norm
  · intro p hp hrate
    obtain ⟨C₁, hC₁, hb₁⟩ := implicit_convolution_rate ha hp he
      (fun s => norm_nonneg (e s)) hrate
    let C := E t₀ * Real.exp (a * t₀) + M * C₁
    have hC : 0 ≤ C := by
      exact add_nonneg (mul_nonneg (hE_nonneg t₀) (Real.exp_pos _).le)
        (mul_nonneg hM_nonneg hC₁)
    have hE_rate : ∀ᶠ t in Filter.atTop, E t ≤ C / t ^ p := by
      filter_upwards [hb₁, implicit_exp_le_rpow ha p, Filter.eventually_ge_atTop t₀]
        with t hb hExp ht
      have hsplit : Real.exp (-a * (t - t₀)) = Real.exp (a * t₀) * Real.exp (-a * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h := hdisplay t ht
      rw [hsplit] at h
      calc
        _ ≤ (E t₀ * Real.exp (a * t₀)) * Real.exp (-a * t) +
            M * (Real.exp (-a * t) * ∫ s in t₀..t, Real.exp (a * s) * ‖e s‖) := by
          simpa only [mul_assoc] using h
        _ ≤ (E t₀ * Real.exp (a * t₀)) * (1 / t ^ p) + M * (C₁ / t ^ p) :=
          add_le_add (mul_le_mul_of_nonneg_left hExp (by positivity [hE_nonneg t₀]))
            (mul_le_mul_of_nonneg_left hb hM_nonneg)
        _ = _ := by dsimp [C]; ring
    have hY_sq : ∀ t, ‖Y t‖ ^ 2 ≤ (2 / μ) * E t := by
      intro t
      have h := hshift_energy t
      change μ / 2 * ‖Y t‖ ^ 2 ≤ E t at h
      rw [show 2 / μ * E t = E t / (μ / 2) by ring]
      exact (le_div_iff₀ (by positivity : 0 < μ / 2)).mpr (by linarith only [h])
    have hsquare_add (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le u v)).trans
        (by nlinarith only [sq_nonneg (‖u‖ - ‖v‖)])
    let Kd := k⁻¹ ^ 2 * 8
    have hKd : 0 ≤ Kd := by dsimp [Kd]; positivity
    have hdx_sq : ∀ t, ‖dx t‖ ^ 2 ≤ Kd * E t := by
      intro t
      have h := hsquare_add (V t) (-(Real.sqrt μ • Y t))
      rw [← sub_eq_add_neg, norm_neg, norm_smul] at h
      have h' : ‖V t - Real.sqrt μ • Y t‖ ^ 2 ≤ 8 * E t := by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg μ), mul_pow, Real.sq_sqrt hμ.le] at h
        have hY := hshift_energy t
        change μ / 2 * ‖Y t‖ ^ 2 ≤ E t at hY
        nlinarith only [h, hY, hV_energy t]
      rw [hdx_eq t, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
      calc
        _ ≤ k⁻¹ ^ 2 * (8 * E t) := mul_le_mul_of_nonneg_left h' (sq_nonneg _)
        _ = _ := by dsimp [Kd]; ring
    let Kx := 2 * (2 / μ) + 2 * β ^ 2 * Kd
    have hKx : 0 ≤ Kx := by dsimp [Kx]; positivity
    have hx_sq : ∀ t, ‖x t - xstar‖ ^ 2 ≤ Kx * E t := by
      intro t
      have heq : x t - xstar = Y t + -(β • dx t) := by dsimp [Y]; abel
      have h := hsquare_add (Y t) (-(β • dx t))
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hβ.1, mul_pow, ← heq] at h
      have hscaled := mul_le_mul_of_nonneg_left (hdx_sq t) (sq_nonneg β)
      dsimp [Kx]
      nlinarith only [h, hY_sq t, hscaled]
    have hgrad_sq : ∀ t, ‖gradf (x t)‖ ^ 2 ≤ L ^ 2 * Kx * E t := by
      intro t
      have h := hL (x t) xstar
      rw [hgrad_xstar, sub_zero] at h
      have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
      rw [mul_pow] at hs
      exact hs.trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hx_sq t) (sq_nonneg L))
    have hgap_sq : ∀ t, f (x t) - f xstar ≤ L * Kx * E t := by
      intro t
      have h := hgradient_gap (x t)
      have hi := (le_abs_self _).trans (abs_real_inner_le_norm (gradf (x t)) (x t - xstar))
      have hg := hL (x t) xstar
      rw [hgrad_xstar, sub_zero] at hg
      have hprod := mul_le_mul_of_nonneg_right hg (norm_nonneg (x t - xstar))
      have hcoercive : 0 ≤ μ / 2 * ‖x t - xstar‖ ^ 2 := by positivity
      have hscaled := mul_le_mul_of_nonneg_left (hx_sq t) hL0
      nlinarith only [h, hi, hprod, hcoercive, hscaled]
    have htransfer (q : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ t, q t ≤ B * E t) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, q t ≤ C / t ^ p := by
      refine ⟨B * C, mul_nonneg hB hC, hE_rate.mono ?_⟩
      intro t ht
      calc
        q t ≤ B * E t := h t
        _ ≤ B * (C / t ^ p) := mul_le_mul_of_nonneg_left ht hB
        _ = _ := by ring
    exact ⟨⟨C, hC, hE_rate⟩,
      htransfer _ _ (mul_nonneg hL0 hKx) hgap_sq,
      htransfer _ _ hKx hx_sq, htransfer _ _ hKd hdx_sq,
      htransfer _ _ (mul_nonneg (sq_nonneg L) hKx) hgrad_sq⟩
end AttouchFadiliKungurtsevHessianDamping2023
