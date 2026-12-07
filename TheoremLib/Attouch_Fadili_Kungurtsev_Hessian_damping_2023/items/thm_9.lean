import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_3
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

/-- The combined perturbation in Theorem 4.1 is integrable whenever both
components of the perturbation are integrable. -/
private theorem explicitPerturbation_integrableOn {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {t₀ β : ℝ} {e de : ℝ → H}
    (he : MeasureTheory.IntegrableOn (fun t => ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => ‖de t‖) (Set.Ici t₀))
    (hmeas : MeasureTheory.AEStronglyMeasurable (fun t => ‖e t + β • de t‖)
      (MeasureTheory.volume.restrict (Set.Ici t₀))) :
    MeasureTheory.IntegrableOn (fun t => ‖e t + β • de t‖) (Set.Ici t₀) := by
  change MeasureTheory.Integrable (fun t => ‖e t + β • de t‖)
    (MeasureTheory.volume.restrict (Set.Ici t₀))
  apply MeasureTheory.Integrable.mono'
    (he.add (hde.const_mul |β|)) hmeas
  filter_upwards with t
  simpa [norm_smul] using norm_add_le (e t) (β • de t)

/-- A minimizer of a strongly convex function has quadratic growth. -/
private theorem strong_convex_quadratic_growth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {μ : ℝ} {xstar z : H}
    (hstrong : IsStronglyConvex f μ) (hmin : ∀ u, f xstar ≤ f u) :
    μ / 4 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
  have hconv := hstrong.2 xstar z (1 / 2 : ℝ) (1 / 2 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
  have hmin_mid : f xstar ≤ f ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • z) := hmin _
  rw [show xstar - z = -(z - xstar) by module, norm_neg] at hconv
  nlinarith

/-- The sharp quadratic growth bound follows by sending the interpolation
parameter to zero, rather than fixing it at the midpoint. -/
private theorem strong_convex_sharp_quadratic_growth {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {μ : ℝ} {xstar z : H} (hstrong : IsStronglyConvex f μ)
    (hmin : ∀ u, f xstar ≤ f u) :
    μ / 2 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
  have hquot : ∀ a : ℝ, 0 < a → a ≤ 1 →
      μ / 2 * (1 - a) * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
    intro a ha ha1
    have hsc := hstrong.2 xstar z (1 - a) a (sub_nonneg.mpr ha1) ha.le (by ring)
    have hminpath : f xstar ≤ f ((1 - a) • xstar + a • z) := hmin _
    rw [show xstar - z = -(z - xstar) by module, norm_neg] at hsc
    nlinarith
  have hleft : Filter.Tendsto (fun a : ℝ => μ / 2 * (1 - a) * ‖z - xstar‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ / 2 * ‖z - xstar‖ ^ 2)) := by
    have hid : Filter.Tendsto (fun a : ℝ => a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      nhdsWithin_le_nhds
    convert ((tendsto_const_nhds.sub hid).const_mul (μ / 2)).mul_const
      (‖z - xstar‖ ^ 2) using 1 <;> ring
  apply le_of_tendsto_of_tendsto hleft tendsto_const_nhds
  have hlt_one : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt_one] with a ha ha1
  exact hquot a ha ha1.le

/-- The first-order lower support inequality supplied by strong convexity. -/
private theorem strong_convex_gradient_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {μ : ℝ} {z xstar : H}
    (hstrong : IsStronglyConvex f μ) (hgrad : HasGradientAt f (gradf z) z) :
    f z - f xstar + μ / 2 * ‖z - xstar‖ ^ 2 ≤
      inner ℝ (gradf z) (z - xstar) := by
  have hμ : 0 < μ := hstrong.1
  have hsecant : ∀ a : ℝ, 0 < a → a ≤ 1 →
      f ((1 - a) • z + a • xstar) ≤
        (1 - a) * f z + a * f xstar - μ / 2 * (1 - a) * a * ‖z - xstar‖ ^ 2 := by
    intro a ha ha1
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hstrong.2 z xstar (1 - a) a (sub_nonneg.mpr ha1) ha.le (by ring)
  have hsegment : HasDerivAt (fun a : ℝ => f (z + a • (xstar - z)))
      (inner ℝ (gradf z) (xstar - z)) 0 := by
    have hpath : HasDerivAt (fun a : ℝ => z + a • (xstar - z)) (xstar - z) 0 := by
      simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const (xstar - z)).const_add z
    have hgf : HasFDerivAt f ((InnerProductSpace.toDual ℝ H) (gradf z))
        (z + (0 : ℝ) • (xstar - z)) := by
      simpa using hgrad.hasFDerivAt
    have hcomp := hgf.comp_hasDerivAt 0 hpath
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  -- Dividing the secant inequality by its positive interpolation parameter and
  -- sending that parameter to zero is the standard strong-convex support proof.
  let q : ℝ → ℝ := fun a => f (z + a • (xstar - z))
  have hquot : ∀ a : ℝ, 0 < a → a ≤ 1 →
      f z - f xstar + μ / 2 * (1 - a) * ‖z - xstar‖ ^ 2 ≤
        (q 0 - q a) / a := by
    intro a ha ha1
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hs := hsecant a ha ha1
    have hrewrite : (1 - a) • z + a • xstar = z + a • (xstar - z) := by
      module
    rw [hrewrite] at hs
    simp only [q, zero_smul, add_zero]
    change f z - f xstar + μ / 2 * (1 - a) * ‖z - xstar‖ ^ 2 ≤
      (f z - f (z + a • (xstar - z))) / a
    rw [le_div_iff₀ ha]
    nlinarith
  have hq_deriv : HasDerivAt q (inner ℝ (gradf z) (xstar - z)) 0 := by
    simpa [q] using hsegment
  have hq_limit : Filter.Tendsto (fun a : ℝ => (q 0 - q a) / a)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (inner ℝ (gradf z) (z - xstar))) := by
    have hslope := hq_deriv.tendsto_slope_zero_right
    have hneg := hslope.neg
    have hsign : -(inner ℝ (gradf z) (xstar - z)) =
        inner ℝ (gradf z) (z - xstar) := by
      rw [show z - xstar = -(xstar - z) by module, inner_neg_right]
    rw [hsign] at hneg
    convert hneg using 1
    funext a
    simp only [div_eq_mul_inv, add_zero]
    ring
  have ha_limit : Filter.Tendsto
      (fun a : ℝ => f z - f xstar + μ / 2 * (1 - a) * ‖z - xstar‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (f z - f xstar + μ / 2 * ‖z - xstar‖ ^ 2)) := by
    have hid : Filter.Tendsto (fun a : ℝ => a) (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0) := by
      simpa only [id] using (nhdsWithin_le_nhds :
        nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
    have hlin : Filter.Tendsto (fun a : ℝ => μ / 2 * (1 - a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ / 2)) := by
      convert (tendsto_const_nhds.sub hid).const_mul (μ / 2) using 1 <;> ring
    have hterm : Filter.Tendsto
        (fun a : ℝ => μ / 2 * (1 - a) * ‖z - xstar‖ ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (μ / 2 * ‖z - xstar‖ ^ 2)) :=
      hlin.mul_const (‖z - xstar‖ ^ 2)
    simpa [sub_eq_add_neg] using (tendsto_const_nhds.add hterm)
  apply le_of_tendsto_of_tendsto ha_limit hq_limit
  have hlt_one : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), a < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hlt_one] with a ha ha1
  exact hquot a ha ha1.le

/-- The differentiated Lyapunov velocity for the explicit dynamics. -/
private theorem explicit_velocity_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (μ β : ℝ) (x dx ddx dgradf : ℝ → H) (gradf : H → H)
    (xstar : H) (hx : ∀ t, HasDerivAt x (dx t) t)
    (hdx : ∀ t, HasDerivAt dx (ddx t) t)
    (hgrad : ∀ t, HasDerivAt (fun s => gradf (x s)) (dgradf t) t) (t : ℝ) :
    HasDerivAt
      (fun s => Real.sqrt μ • (x s - xstar) + dx s + β • gradf (x s))
      (Real.sqrt μ • dx t + ddx t + β • dgradf t) t := by
  simpa only [Pi.add_apply, Pi.smul_apply, add_assoc] using
    (((hx t).sub_const xstar).const_smul (Real.sqrt μ)).add
      ((hdx t).add ((hgrad t).const_smul β))

/-- The constant-damping equation written as the velocity derivative. -/
private theorem explicit_velocity_deriv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ β t₀ t : ℝ} {x dx ddx dgradf e de : ℝ → H}
    {gradf : H → H} (hODE : ∀ t, t₀ ≤ t →
      ddx t + (2 * Real.sqrt μ) • dx t + β • (dgradf t + de t) +
        gradf (x t) + e t = 0) (ht : t₀ ≤ t) :
    Real.sqrt μ • dx t + ddx t + β • dgradf t =
      -Real.sqrt μ • dx t - gradf (x t) - (e t + β • de t) := by
  have h := hODE t ht
  calc
    Real.sqrt μ • dx t + ddx t + β • dgradf t =
        (ddx t + (2 * Real.sqrt μ) • dx t + β • (dgradf t + de t) +
          gradf (x t) + e t) +
          (-Real.sqrt μ • dx t - gradf (x t) - (e t + β • de t)) := by module
    _ = -Real.sqrt μ • dx t - gradf (x t) - (e t + β • de t) := by rw [h]; module

/-- Scalar normalization of the explicit energy expansion.  Keeping this
calculation outside the Hilbert-space proof avoids rewriting under `sqrt`. -/
private theorem explicit_energy_scalar_identity
    {r μ β F A B C D P Q : ℝ} (hr : r ≠ 0) (hrsquare : r ^ 2 = μ) :
    r * (F + μ / 2 * A) + μ * D + r * B + β * r * Q + β * C =
      r * (F + (1 / 2 : ℝ) *
        (r ^ 2 * A + B + β ^ 2 * C + 2 * r * D + 2 * r * β * P + 2 * β * Q) +
        B / 2 + (β / r - β ^ 2 / 2) * C - β * r * P) := by
  subst μ
  field_simp [hr]
  ring

/-- Completion of squares for the residual in the explicit energy estimate. -/
private theorem explicit_residual_square {r μ β X Y : ℝ}
    (hr : r ≠ 0) (hsq : r ^ 2 = μ) :
    μ / 4 * X ^ 2 + β / (2 * r) * Y ^ 2 - β * r * X * Y =
      (r / 2 * X - β * Y) ^ 2 + (β / (2 * r) - β ^ 2) * Y ^ 2 := by
  subst μ
  field_simp [hr]
  ring

/-- Pointwise differentiability is enough for the elementary integrating-factor
estimate used below. -/
private theorem explicit_integrating_factor_bound
    {a base t₀ t : ℝ} {E q : ℝ → ℝ} (hbase : base ≤ t₀) (ha : 0 < a) (ht : t₀ ≤ t)
    (hderiv : ∀ s ∈ Set.Ici base, HasDerivWithinAt E (derivWithin E (Set.Ici base) s) (Set.Ici base) s)
    (hq : IntervalIntegrable q MeasureTheory.volume t₀ t)
    (hineq : ∀ s ∈ Set.Ioo t₀ t, derivWithin E (Set.Ici base) s + a * E s ≤ q s) :
    E t ≤ E t₀ * Real.exp (-a * (t - t₀)) +
      Real.exp (-a * t) * ∫ s in t₀..t, Real.exp (a * s) * q s := by
  let W : ℝ → ℝ := fun s => Real.exp (a * s) * E s
  let Q : ℝ → ℝ := fun s => Real.exp (a * s) * q s
  have hWderiv : ∀ s ∈ Set.Ici base, HasDerivWithinAt W
      (Real.exp (a * s) * (derivWithin E (Set.Ici base) s + a * E s)) (Set.Ici base) s := by
    intro s hs
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (a * u))
        (a * Real.exp (a * s)) s := by
      convert (Real.hasDerivAt_exp (a * s)).comp s
        ((hasDerivAt_id s).const_mul a) using 1 <;> ring
    convert hexp.hasDerivWithinAt.mul (hderiv s hs) using 1 <;> ring
  have hWcont : ContinuousOn W (Set.Icc t₀ t) := by
    intro s hs
    exact (hWderiv s (hbase.trans hs.1)).continuousWithinAt.mono (fun u hu => hbase.trans hu.1)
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
      Real.exp (a * s) * (derivWithin E (Set.Ici base) s + a * E s) ≤ Q s := by
    intro s hs
    dsimp [Q]
    exact mul_le_mul_of_nonneg_left (hineq s hs) (Real.exp_pos _).le
  have hIntegrated : W t - W t₀ ≤ ∫ s in t₀..t, Q s := by
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hWcont
      (fun s hs => (hWderiv s (hbase.trans hs.1.le)).mono (fun u hu => hbase.trans (hs.1.le.trans hu.le))) hQint hWle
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

private theorem explicit_convolution_tendsto_zero {a t₀ : ℝ} {q : ℝ → ℝ}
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

private theorem explicit_exp_le_rpow {a : ℝ} (ha : 0 < a) (p : ℝ) :
    ∀ᶠ t : ℝ in Filter.atTop, Real.exp (-a * t) ≤ 1 / t ^ p := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (-p)).def (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, Filter.eventually_ge_atTop (0 : ℝ)] with t ht ht0
  change ‖Real.exp (-a * t)‖ ≤ 1 * ‖t ^ (-p)‖ at ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), Real.rpow_neg ht0, one_mul] at ht
  simpa [one_div] using ht

private theorem explicit_convolution_rate {a t₀ p : ℝ} {q : ℝ → ℝ}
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
    explicit_exp_le_rpow (show 0 < a / 2 by positivity) p] with t ht hfast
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

private theorem critical_monotone_path_derivative_nonneg {H : Type*}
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
/-- Theorem 4.1: exponential-type minimizing estimates under strong convexity. -/
theorem theorem_4_1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t₀ μ β : ℝ) (f : H → ℝ) (gradf : H → H) (x dx : ℝ → H) (xstar : H)
    (e de : ℝ → H) (hstrong : IsStronglyConvex f μ)
    (hminimizer : ∀ z, f xstar ≤ f z)
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hgrad_cont : Continuous gradf)
    (htrajectory : ∃ (ddx dgradf : ℝ → H),
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (dx t) (Set.Ici t₀) t) ∧
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t) ∧
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt (fun s => gradf (x s)) (dgradf t) (Set.Ici t₀) t) ∧
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt e (de t) (Set.Ici t₀) t) ∧
      ∀ t, t₀ ≤ t →
        ddx t + (2 * Real.sqrt μ) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (hβ : 0 ≤ β ∧ β ≤ 1 / (2 * Real.sqrt μ))
    (he : MeasureTheory.IntegrableOn (fun t => ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => ‖de t‖) (Set.Ici t₀)) :
    let E : ℝ → ℝ := fun t => f (x t) - f xstar + (1 / 2 : ℝ) *
      ‖Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t)‖ ^ 2
    (let M := Real.sqrt (2 * E t₀) + ∫ s in Set.Ici t₀, ‖explicitPerturbation β e de s‖
     ∀ t, t₀ ≤ t → E t ≤ E t₀ * Real.exp (-Real.sqrt μ / 2 * (t - t₀)) +
      M * Real.exp (-Real.sqrt μ / 2 * t) * ∫ τ in t₀..t, Real.exp (Real.sqrt μ / 2 * τ) * ‖e τ + β • de τ‖) ∧
    Filter.Tendsto E Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f xstar)) ∧
    Filter.Tendsto (fun t => ‖x t - xstar‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖gradf (x t)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖dx t‖) Filter.atTop (nhds 0) ∧
    (∀ p : ℝ, 0 < p →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖e t + β • de t‖ ≤ C / t^p) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, E t ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, f (x t) - f xstar ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖x t - xstar‖^2 ≤ C / t^p) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop, ‖dx t‖^2 ≤ C / t^p) ∧
      (0 < β → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in Filter.atTop,
        Real.exp (-Real.sqrt μ * t) * ∫ s in t₀..t,
          Real.exp (Real.sqrt μ * s) * ‖gradf (x s)‖^2 ≤ C / t^p)) := by
  intro E
  have henergy : ∀ t, E t = f (x t) - f xstar + (1 / 2 : ℝ) *
      ‖Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t)‖ ^ 2 := fun _ => rfl
  rcases htrajectory with ⟨ddx, dgradf, hx, hdx, hgradPath, heDeriv, hODE⟩
  have hquadratic_growth : ∀ z, μ / 4 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
    intro z
    exact strong_convex_quadratic_growth hstrong hminimizer
  have hsharp_quadratic_growth : ∀ z, μ / 2 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
    intro z
    exact strong_convex_sharp_quadratic_growth hstrong hminimizer
  have hgradient_gap : ∀ z, f z - f xstar + μ / 2 * ‖z - xstar‖ ^ 2 ≤
      inner ℝ (gradf z) (z - xstar) := by
    intro z
    exact strong_convex_gradient_gap hstrong (hgradf z)
  have hvelocity_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt
      (fun s => Real.sqrt μ • (x s - xstar) + dx s + β • gradf (x s))
      (Real.sqrt μ • dx t + ddx t + β • dgradf t) (Set.Ici t₀) t := by
    intro t ht
    exact ((((hx t ht).sub_const xstar).const_smul _).add (hdx t ht)).add
      ((hgradPath t ht).const_smul β)
  have hvelocity_ode : ∀ t, t₀ ≤ t →
      Real.sqrt μ • dx t + ddx t + β • dgradf t =
        -Real.sqrt μ • dx t - gradf (x t) - (e t + β • de t) := by
    intro t ht
    exact explicit_velocity_deriv hODE ht
  have hf_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt (fun s => f (x s))
      (inner ℝ (gradf (x t)) (dx t)) (Set.Ici t₀) t := by
    intro t ht
    have hf := (hgradf (x t)).hasFDerivAt
    have hcomp := hf.comp_hasDerivWithinAt t (hx t ht)
    simpa [InnerProductSpace.toDual_apply_apply] using hcomp
  have hE_deriv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt E
      (inner ℝ (gradf (x t)) (dx t) +
        inner ℝ (Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t))
          (Real.sqrt μ • dx t + ddx t + β • dgradf t)) (Set.Ici t₀) t := by
    intro t ht
    rw [show E = fun s => f (x s) - f xstar + (1 / 2 : ℝ) *
        ‖Real.sqrt μ • (x s - xstar) + dx s + β • gradf (x s)‖ ^ 2 by
      funext s
      exact henergy s]
    have hvnorm := (hvelocity_deriv t ht).norm_sq
    convert ((hf_deriv t ht).sub_const (f xstar)).add
      (hvnorm.const_mul (1 / 2 : ℝ)) using 1 <;>
      simp [add_assoc]
  have hE_nonneg : ∀ t, 0 ≤ E t := by
    intro t
    rw [henergy t]
    have hgap : 0 ≤ f (x t) - f xstar := sub_nonneg.mpr (hminimizer _)
    positivity
  have hg_meas : MeasureTheory.AEStronglyMeasurable (fun t => ‖e t + β • de t‖)
      (MeasureTheory.volume.restrict (Set.Ici t₀)) := by
    have he_cont : ContinuousOn e (Set.Ici t₀) := fun t ht => (heDeriv t ht).continuousWithinAt
    have hclip : Continuous (fun t : ℝ => e (max t₀ t)) :=
      he_cont.comp_continuous (continuous_const.max continuous_id)
        (fun t => Set.mem_Ici.mpr (le_max_left t₀ t))
    have hdm := aestronglyMeasurable_derivWithin_Ici e
      (MeasureTheory.volume.restrict (Set.Ici t₀))
    have hmeas := (hclip.stronglyMeasurable.aestronglyMeasurable.add (hdm.const_smul β)).norm
    refine hmeas.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    change ‖e (max t₀ t) + β • derivWithin e (Set.Ici t) t‖ = ‖e t + β • de t‖
    have ht₀t : t₀ ≤ t := Set.mem_Ici.mp ht
    have hright := (heDeriv t ht).mono (Set.Ici_subset_Ici.mpr ht₀t)
    rw [max_eq_right ht₀t, hright.derivWithin (uniqueDiffWithinAt_Ici t)]
  have hg_integrable : MeasureTheory.IntegrableOn (fun t => ‖e t + β • de t‖)
      (Set.Ici t₀) :=
    explicitPerturbation_integrableOn he hde hg_meas
  have hE_cont : ContinuousOn E (Set.Ici t₀) := fun t ht => (hE_deriv t ht).continuousWithinAt
  have hE_derivative : ∀ t ∈ Set.Ici t₀,
      HasDerivWithinAt E (derivWithin E (Set.Ici t₀) t) (Set.Ici t₀) t := by
    intro t ht
    exact (hE_deriv t ht).derivWithin (uniqueDiffOn_Ici _ _ ht) ▸ hE_deriv t ht
  have hE_deriv_eq : ∀ t, t₀ ≤ t → derivWithin E (Set.Ici t₀) t =
      inner ℝ (gradf (x t)) (dx t) +
        inner ℝ (Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t))
          (-Real.sqrt μ • dx t - gradf (x t) - (e t + β • de t)) := by
    intro t ht
    rw [(hE_deriv t ht).derivWithin (uniqueDiffOn_Ici _ _ ht), hvelocity_ode t ht]
  let v : ℝ → H := fun t =>
    Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t)
  let g : ℝ → H := fun t => e t + β • de t
  have hpointwise_identity : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + Real.sqrt μ * inner ℝ (gradf (x t)) (x t - xstar) +
          μ * inner ℝ (x t - xstar) (dx t) + Real.sqrt μ * ‖dx t‖ ^ 2 +
          β * Real.sqrt μ * inner ℝ (gradf (x t)) (dx t) +
          β * ‖gradf (x t)‖ ^ 2 = -inner ℝ (v t) (g t) := by
    intro t ht
    rw [hE_deriv_eq t ht]
    dsimp [v, g]
    simp only [inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (dx t) (gradf (x t)),
      real_inner_comm (gradf (x t)) (x t - xstar), inner_sub_right]
    have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hstrong.1.le
    ring_nf
    rw [hsq]
    ring
  have hr : 0 < Real.sqrt μ := Real.sqrt_pos.2 hstrong.1
  have hr_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hstrong.1.le
  have hβr : 2 * β * Real.sqrt μ ≤ 1 := by
    have hden : 0 < 2 * Real.sqrt μ := by positivity
    have h := (le_div_iff₀ hden).mp hβ.2
    nlinarith
  have hcoef : β / Real.sqrt μ - β ^ 2 / 2 ≥ β / (2 * Real.sqrt μ) := by
    have hβr' : β * Real.sqrt μ ≤ 1 / 2 := by nlinarith
    have hnonneg : 0 ≤ β * (1 - β * Real.sqrt μ) :=
      mul_nonneg hβ.1 (by linarith)
    field_simp [hr.ne']
    nlinarith
  have hpointwise_bound : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + Real.sqrt μ *
          (f (x t) - f xstar + μ / 2 * ‖x t - xstar‖ ^ 2) +
          μ * inner ℝ (x t - xstar) (dx t) + Real.sqrt μ * ‖dx t‖ ^ 2 +
          β * Real.sqrt μ * inner ℝ (gradf (x t)) (dx t) +
          β * ‖gradf (x t)‖ ^ 2 ≤ ‖v t‖ * ‖g t‖ := by
    intro t ht
    have hgap := hgradient_gap (x t)
    have hgap' := mul_le_mul_of_nonneg_left hgap hr.le
    have habs : |inner ℝ (v t) (g t)| ≤ ‖v t‖ * ‖g t‖ :=
      abs_real_inner_le_norm (v t) (g t)
    have hcs : -inner ℝ (v t) (g t) ≤ ‖v t‖ * ‖g t‖ := by
      exact (neg_le_abs _).trans habs
    nlinarith [hpointwise_identity t ht]
  have hnorm : ∀ t,
      ‖Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t)‖ ^ 2 =
        Real.sqrt μ ^ 2 * ‖x t - xstar‖ ^ 2 + ‖dx t‖ ^ 2 + β ^ 2 * ‖gradf (x t)‖ ^ 2 +
          2 * Real.sqrt μ * inner ℝ (x t - xstar) (dx t) +
          2 * Real.sqrt μ * β * inner ℝ (x t - xstar) (gradf (x t)) +
          2 * β * inner ℝ (gradf (x t)) (dx t) := by
    intro t
    rw [show Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t) =
      Real.sqrt μ • (x t - xstar) + (dx t + β • gradf (x t)) by module]
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, abs_of_nonneg hβ.1,
      inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (dx t) (gradf (x t))]
    ring
  have hbound_rewritten : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + Real.sqrt μ *
          (E t + ‖dx t‖ ^ 2 / 2 +
            (β / Real.sqrt μ - β ^ 2 / 2) * ‖gradf (x t)‖ ^ 2 -
              β * Real.sqrt μ * inner ℝ (x t - xstar) (gradf (x t))) ≤
        ‖v t‖ * ‖g t‖ := by
    intro t ht
    have hscalar := explicit_energy_scalar_identity (r := Real.sqrt μ) (μ := μ)
      (β := β) (F := f (x t) - f xstar) (A := ‖x t - xstar‖ ^ 2)
      (B := ‖dx t‖ ^ 2) (C := ‖gradf (x t)‖ ^ 2)
      (D := inner ℝ (x t - xstar) (dx t))
      (P := inner ℝ (x t - xstar) (gradf (x t)))
      (Q := inner ℝ (gradf (x t)) (dx t)) hr.ne' hr_sq
    rw [henergy t, hnorm t]
    nlinarith [hpointwise_bound t ht, hscalar]
  have hdecay : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + Real.sqrt μ / 2 * E t + Real.sqrt μ / 2 * ‖dx t‖ ^ 2 ≤
        ‖v t‖ * ‖g t‖ := by
    intro t ht
    have hF : f (x t) - f xstar ≤ E t := by
      rw [henergy t]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    have hhalf : E t / 2 + μ / 4 * ‖x t - xstar‖ ^ 2 ≤ E t := by
      have hsharp := hsharp_quadratic_growth (x t)
      rw [henergy t]
      nlinarith [sq_nonneg (‖Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t)‖)]
    have hinter : inner ℝ (x t - xstar) (gradf (x t)) ≤
        ‖x t - xstar‖ * ‖gradf (x t)‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hcoefC : β / (2 * Real.sqrt μ) * ‖gradf (x t)‖ ^ 2 ≤
        (β / Real.sqrt μ - β ^ 2 / 2) * ‖gradf (x t)‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    have hinnerneg : -β * Real.sqrt μ * inner ℝ (x t - xstar) (gradf (x t)) ≥
        -β * Real.sqrt μ * (‖x t - xstar‖ * ‖gradf (x t)‖) := by
      have hmul := mul_le_mul_of_nonneg_left hinter (mul_nonneg hβ.1 hr.le)
      nlinarith
    have hcoef_nonneg : 0 ≤ β / (2 * Real.sqrt μ) - β ^ 2 := by
      have hfac : β / (2 * Real.sqrt μ) - β ^ 2 =
          β * (1 / (2 * Real.sqrt μ) - β) := by ring
      rw [hfac]
      exact mul_nonneg hβ.1 (sub_nonneg.mpr hβ.2)
    have hB : 0 ≤ μ / 4 * ‖x t - xstar‖ ^ 2 +
        β / (2 * Real.sqrt μ) * ‖gradf (x t)‖ ^ 2 -
          β * Real.sqrt μ * ‖x t - xstar‖ * ‖gradf (x t)‖ := by
      rw [explicit_residual_square hr.ne' hr_sq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hcoef_nonneg (sq_nonneg _))
    have hres : 0 ≤ E t / 2 +
        (β / Real.sqrt μ - β ^ 2 / 2) * ‖gradf (x t)‖ ^ 2 -
          β * Real.sqrt μ * inner ℝ (x t - xstar) (gradf (x t)) := by
      nlinarith
    have hrres := mul_nonneg hr.le hres
    nlinarith [hbound_rewritten t ht]
  have hv_cont : ContinuousOn (fun t => ‖v t‖) (Set.Ici t₀) :=
    fun t ht => (hvelocity_deriv t ht).continuousWithinAt.norm
  have hE_unweighted : ∀ u, t₀ ≤ u →
      E u ≤ E t₀ + ∫ s in t₀..u, ‖v s‖ * ‖g s‖ := by
    intro u hu
    have hg_interval : IntervalIntegrable (fun s => ‖g s‖) MeasureTheory.volume t₀ u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr
        (hg_integrable.mono_set Set.Icc_subset_Ici_self)
    have hvg_interval : IntervalIntegrable (fun s => ‖v s‖ * ‖g s‖)
        MeasureTheory.volume t₀ u := by
      simpa [mul_comm] using hg_interval.mul_continuousOn
        (hv_cont.mono (by rw [Set.uIcc_of_le hu]; exact Set.Icc_subset_Ici_self))
    have hint := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hu
      (hE_cont.mono Set.Icc_subset_Ici_self)
      (fun s hs => (hE_derivative s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mp hvg_interval)
      (fun s hs => by
        have hmain := hdecay s hs.1.le
        have hdrop : 0 ≤ Real.sqrt μ / 2 * E s + Real.sqrt μ / 2 * ‖dx s‖ ^ 2 := by
          have hcoef : 0 ≤ Real.sqrt μ / 2 := by positivity
          exact add_nonneg (mul_nonneg hcoef (hE_nonneg s)) (mul_nonneg hcoef (sq_nonneg _))
        linarith)
    linarith
  have hvelocity_sq : ∀ u, t₀ ≤ u →
      ‖v u‖ ^ 2 / 2 ≤ E t₀ + ∫ s in t₀..u, ‖g s‖ * ‖v s‖ := by
    intro u hu
    have hgap : 0 ≤ f (x u) - f xstar := sub_nonneg.mpr (hminimizer _)
    have hE := hE_unweighted u hu
    rw [show (fun s => ‖v s‖ * ‖g s‖) = fun s => ‖g s‖ * ‖v s‖ by
      funext s
      ring] at hE
    rw [henergy u] at hE
    change ‖Real.sqrt μ • (x u - xstar) + dx u + β • gradf (x u)‖ ^ 2 / 2 ≤ _
    dsimp [v, g] at hE ⊢
    norm_num at hE
    nlinarith
  have hv_bound : ∀ t, t₀ ≤ t →
      ‖v t‖ ≤ Real.sqrt (2 * E t₀) + ∫ s in t₀..t, ‖g s‖ := by
    intro t ht
    have hg_interval : IntervalIntegrable (fun s => ‖g s‖)
        MeasureTheory.volume t₀ t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      exact hg_integrable.mono_set Set.Icc_subset_Ici_self
    have hsq : (Real.sqrt (2 * E t₀)) ^ 2 = 2 * E t₀ :=
      Real.sq_sqrt (by positivity [hE_nonneg t₀])
    have hG := gronwall_lemma t₀ t (Real.sqrt (2 * E t₀))
      (fun s => ‖g s‖) (fun s => ‖v s‖) (Real.sqrt_nonneg _)
      (by
        intro s _ _
        exact norm_nonneg _)
      hg_interval
      (hv_cont.mono Set.Icc_subset_Ici_self)
      (by
        intro s hs0 hst
        have hs := hvelocity_sq s hs0
        rw [hsq]
        nlinarith)
      t ht le_rfl
    simpa [abs_of_nonneg (norm_nonneg _)] using hG
  let M : ℝ := Real.sqrt (2 * E t₀) + ∫ s in Set.Ici t₀, ‖g s‖
  have htotal_nonneg : 0 ≤ ∫ s in Set.Ici t₀, ‖g s‖ := by
    apply MeasureTheory.integral_nonneg
    intro s
    exact norm_nonneg _
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg (Real.sqrt_nonneg _) htotal_nonneg
  have hpartial : ∀ t, t₀ ≤ t →
      (∫ s in t₀..t, ‖g s‖) ≤ ∫ s in Set.Ici t₀, ‖g s‖ := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht]
    apply MeasureTheory.setIntegral_mono_set hg_integrable
    · filter_upwards with s
      exact norm_nonneg _
    · exact Filter.Eventually.of_forall (fun s hs => le_of_lt hs.1)
  have hvM : ∀ t, t₀ ≤ t → ‖v t‖ ≤ M := by
    intro t ht
    have hv := hv_bound t ht
    have hp := hpartial t ht
    dsimp [M]
    linarith
  have hscalar : ∀ t, t₀ ≤ t →
      derivWithin E (Set.Ici t₀) t + Real.sqrt μ / 2 * E t ≤ M * ‖g t‖ := by
    intro t ht
    have hd := hdecay t ht
    have hv := hvM t ht
    have hmul : ‖v t‖ * ‖g t‖ ≤ M * ‖g t‖ :=
      mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    have hdrop : 0 ≤ Real.sqrt μ / 2 * ‖dx t‖ ^ 2 := by positivity
    linarith
  have hdisplay : ∀ t, t₀ ≤ t → E t ≤
      E t₀ * Real.exp (-Real.sqrt μ / 2 * (t - t₀)) +
        M * Real.exp (-Real.sqrt μ / 2 * t) *
          ∫ τ in t₀..t, Real.exp (Real.sqrt μ / 2 * τ) * ‖g τ‖ := by
    intro t ht
    have hg_interval : IntervalIntegrable (fun s => ‖g s‖)
        MeasureTheory.volume t₀ t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      exact hg_integrable.mono_set Set.Icc_subset_Ici_self
    have hq : IntervalIntegrable (fun s => M * ‖g s‖)
        MeasureTheory.volume t₀ t := hg_interval.const_mul M
    have h := explicit_integrating_factor_bound
      (a := Real.sqrt μ / 2) (E := E) (q := fun s => M * ‖g s‖)
      le_rfl (by linarith [hr]) ht hE_derivative hq (by
        intro s hs
        exact hscalar s hs.1.le)
    have hfactor : (∫ s in t₀..t,
        Real.exp (Real.sqrt μ / 2 * s) * (M * ‖g s‖)) =
        M * ∫ s in t₀..t, Real.exp (Real.sqrt μ / 2 * s) * ‖g s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    have hneg : -(Real.sqrt μ / 2) = -Real.sqrt μ / 2 := by ring
    rw [hfactor, hneg] at h
    simpa only [mul_assoc, mul_left_comm] using h
  have ha : 0 < Real.sqrt μ / 2 := by linarith
  have hhomogeneous : Filter.Tendsto
      (fun t : ℝ => Real.exp (-(Real.sqrt μ / 2) * (t - t₀)))
      Filter.atTop (nhds 0) :=
    by
      have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(Real.sqrt μ / 2) * t))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr ha)).mpr Filter.tendsto_id)
      have h := hexp.mul_const (Real.exp (Real.sqrt μ / 2 * t₀))
      rw [zero_mul] at h
      apply h.congr
      intro t
      rw [← Real.exp_add]
      congr 1
      ring
  have hconvolution := explicit_convolution_tendsto_zero ha hg_integrable
  have hupper := (hhomogeneous.const_mul (E t₀)).add (hconvolution.const_mul M)
  simp only [mul_zero, add_zero] at hupper
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall hE_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    simpa [g, neg_div, mul_assoc] using hdisplay t ht
  have hgap_energy : ∀ t, f (x t) - f xstar ≤ E t := by
    intro t
    rw [henergy]
    linarith [sq_nonneg ‖v t‖]
  have hgap_lim : Filter.Tendsto (fun t => f (x t) - f xstar) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_lim
      (fun t => sub_nonneg.mpr (hminimizer (x t))) hgap_energy
  have hf_lim : Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f xstar)) := by
    simpa using hgap_lim.add_const (f xstar)
  have hdist_bound : ∀ t, ‖x t - xstar‖ ≤ Real.sqrt (E t / (μ / 2)) := by
    intro t
    apply (Real.le_sqrt (norm_nonneg _)
      (div_nonneg (hE_nonneg t) (div_nonneg hstrong.1.le (by norm_num)))).mpr
    apply (le_div_iff₀ (show 0 < μ / 2 from by linarith [hstrong.1])).mpr
    rw [mul_comm]
    exact (hsharp_quadratic_growth (x t)).trans (hgap_energy t)
  have hdist_lim : Filter.Tendsto (fun t => ‖x t - xstar‖) Filter.atTop (nhds 0) := by
    have h := (hE_lim.div_const (μ / 2)).sqrt
    simp only [zero_div, Real.sqrt_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) hdist_bound
  have hvel_bound : ∀ t, ‖v t‖ ≤ Real.sqrt (2 * E t) := by
    intro t
    apply (Real.le_sqrt (norm_nonneg _) (by positivity [hE_nonneg t])).mpr
    have h := sub_nonneg.mpr (hminimizer (x t))
    rw [henergy]
    change ‖v t‖ ^ 2 ≤ 2 * (f (x t) - f xstar + 1 / 2 * ‖v t‖ ^ 2)
    linarith
  have hvel_lim : Filter.Tendsto (fun t => ‖v t‖) Filter.atTop (nhds 0) := by
    have h := (hE_lim.const_mul 2).sqrt
    simp only [mul_zero, Real.sqrt_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => norm_nonneg _) hvel_bound
  have hx_lim : Filter.Tendsto x Filter.atTop (nhds xstar) := by
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdist_lim
  have hgrad_zero : gradf xstar = 0 := by
    have hlocal : IsLocalMin f xstar := Filter.Eventually.of_forall hminimizer
    have hzero := hlocal.hasFDerivAt_eq_zero (hgradf xstar).hasFDerivAt
    exact (InnerProductSpace.toDualMap ℝ H).injective (by
      simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hzero)
  have hgrad_lim : Filter.Tendsto (fun t => gradf (x t)) Filter.atTop (nhds 0) := by
    rw [← hgrad_zero]
    exact (hgrad_cont.continuousAt (x := xstar)).tendsto.comp hx_lim
  have hvel_vec : Filter.Tendsto v Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hvel_lim
  have hxsub : Filter.Tendsto (fun t => x t - xstar) Filter.atTop (nhds 0) := by
    simpa using hx_lim.sub_const xstar
  have hdx_lim : Filter.Tendsto dx Filter.atTop (nhds 0) := by
    have h := (hvel_vec.sub (hxsub.const_smul (Real.sqrt μ))).sub
      (hgrad_lim.const_smul β)
    simp only [smul_zero, sub_zero] at h
    apply h.congr
    intro t
    dsimp [v]
    abel
  refine ⟨hdisplay, hE_lim, hf_lim, hdist_lim, ?_, ?_, ?_⟩
  · simpa using hgrad_lim.norm
  · simpa using hdx_lim.norm
  · let a : ℝ := Real.sqrt μ / 2
    intro p hp hrate
    obtain ⟨C₁, hC₁, hb₁⟩ := explicit_convolution_rate ha hp hg_integrable
      (fun s => norm_nonneg (g s)) hrate
    let C := E t₀ * Real.exp (a * t₀) + M * C₁
    have hC : 0 ≤ C := by
      exact add_nonneg (mul_nonneg (hE_nonneg t₀) (Real.exp_pos _).le)
        (mul_nonneg hM_nonneg hC₁)
    have hE_rate : ∀ᶠ t in Filter.atTop, E t ≤ C / t ^ p := by
      filter_upwards [hb₁, explicit_exp_le_rpow ha p, Filter.eventually_ge_atTop t₀]
        with t hb hExp ht
      have hsplit : Real.exp (-a * (t - t₀)) = Real.exp (a * t₀) * Real.exp (-a * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h := hdisplay t ht
      rw [show -Real.sqrt μ / 2 = -a by simp [a, neg_div], hsplit] at h
      calc
        _ ≤ (E t₀ * Real.exp (a * t₀)) * Real.exp (-a * t) +
            M * (Real.exp (-a * t) * ∫ s in t₀..t, Real.exp (a * s) * ‖g s‖) := by
          simpa only [mul_assoc, a, neg_div] using h
        _ ≤ (E t₀ * Real.exp (a * t₀)) * (1 / t ^ p) + M * (C₁ / t ^ p) :=
          add_le_add (mul_le_mul_of_nonneg_left hExp (by positivity [hE_nonneg t₀]))
            (mul_le_mul_of_nonneg_left hb hM_nonneg)
        _ = _ := by dsimp [C]; ring
    have hdist_sq : ∀ t, ‖x t - xstar‖ ^ 2 ≤ (2 / μ) * E t := by
      intro t
      rw [show 2 / μ * E t = E t / (μ / 2) by ring]
      apply (le_div_iff₀ (show 0 < μ / 2 by linarith [hstrong.1])).mpr
      rw [mul_comm]
      exact (hsharp_quadratic_growth (x t)).trans (hgap_energy t)
    refine ⟨⟨C, hC, hE_rate⟩,
      ⟨C, hC, hE_rate.mono (fun t ht => (hgap_energy t).trans ht)⟩,
      ⟨(2 / μ) * C, mul_nonneg (by positivity [hstrong.1]) hC, hE_rate.mono ?_⟩,
      ?_, ?_⟩
    · intro t ht
      calc
        _ ≤ (2 / μ) * E t := hdist_sq t
        _ ≤ (2 / μ) * (C / t ^ p) :=
          mul_le_mul_of_nonneg_left ht (by positivity [hstrong.1])
        _ = _ := by ring
    · let r := Real.sqrt μ
      let P : ℝ → ℝ := fun t => E t + (f (x t) - f xstar) + ‖dx t‖ ^ 2 / 2
      have hmono : ∀ u w : H, 0 ≤ inner ℝ (gradf u - gradf w) (u - w) := by
        intro u w
        have h₃ := strong_convex_gradient_gap (z := u) (xstar := w) hstrong (hgradf u)
        have h₄ := strong_convex_gradient_gap (z := w) (xstar := u) hstrong (hgradf w)
        simp only [inner_sub_left]
        rw [show w - u = -(u - w) by abel, norm_neg, inner_neg_right] at h₄
        have hn : 0 ≤ μ / 2 * ‖u - w‖ ^ 2 := by positivity [hstrong.1]
        linarith only [h₃, h₄, hn]
      have hkin : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt (fun s => ‖dx s‖ ^ 2 / 2)
          (inner ℝ (dx t) (ddx t)) (Set.Ici t₀) t := by
        intro t ht
        convert (hdx t ht).norm_sq.div_const (2 : ℝ) using 1 <;>
          simp [real_inner_comm, mul_div_cancel_left₀]
      have hPderiv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt P
          (derivWithin P (Set.Ici t₀) t) (Set.Ici t₀) t := by
        intro t ht
        have h := ((hE_deriv t ht).add ((hf_deriv t ht).sub_const (f xstar))).add (hkin t ht)
        exact h.derivWithin (uniqueDiffOn_Ici _ _ ht) ▸ h
      have hK : ∀ t, t₀ < t →
          inner ℝ (gradf (x t)) (dx t) + inner ℝ (dx t) (ddx t) + 2 * r * ‖dx t‖ ^ 2
            ≤ ‖dx t‖ * ‖g t‖ := by
        intro t ht
        have hacc : ddx t = -(2 * r) • dx t - β • dgradf t - gradf (x t) - g t := by
          have h := hODE t ht.le
          dsimp [r, g]
          rw [smul_add] at h
          calc
            ddx t = (ddx t + (2 * Real.sqrt μ) • dx t +
                (β • dgradf t + β • de t) + gradf (x t) + e t) -
                (2 * Real.sqrt μ) • dx t - β • dgradf t - gradf (x t) -
                  (e t + β • de t) := by abel
            _ = _ := by rw [h]; module
        have hessian := critical_monotone_path_derivative_nonneg gradf x dgradf dx t
          hmono ((hx t ht.le).hasDerivAt (Ici_mem_nhds ht))
            ((hgradPath t ht.le).hasDerivAt (Ici_mem_nhds ht))
        have he := neg_le_of_abs_le (abs_real_inner_le_norm (dx t) (g t))
        rw [hacc]
        simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          neg_smul, inner_neg_right, real_inner_comm (dx t) (gradf (x t))]
        nlinarith only [he, mul_nonneg hβ.1 hessian]
      obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
        ((hrate.choose_spec.2).and (Filter.eventually_ge_atTop (1 : ℝ)))
      let S := max t₀ T
      let Q := M + hrate.choose / (4 * r)
      have hQ : 0 ≤ Q := add_nonneg hM_nonneg (by positivity [hrate.choose_spec.1, hr])
      have hPineq : ∀ t, S < t → derivWithin P (Set.Ici t₀) t + (r / 4) * P t ≤ Q * ‖g t‖ := by
        intro t ht
        have h₀' : t₀ < t := (le_max_left _ _).trans_lt ht
        have h₀ := h₀'.le
        have hq := hT t ((le_max_right _ _).trans ht.le)
        have hpow : 1 ≤ t ^ p := by
          simpa using Real.rpow_le_rpow (show (0 : ℝ) ≤ 1 by norm_num) hq.2 hp.le
        have hq' : ‖g t‖ ≤ hrate.choose :=
          hq.1.trans (div_le_self hrate.choose_spec.1 hpow)
        have hyoung : ‖dx t‖ * ‖g t‖ ≤ r * ‖dx t‖ ^ 2 +
            (hrate.choose / (4 * r)) * ‖g t‖ := by
          have h := sq_nonneg (2 * r * ‖dx t‖ - ‖g t‖)
          have hs := mul_le_mul_of_nonneg_right hq' (norm_nonneg (g t))
          rw [show r * ‖dx t‖ ^ 2 + hrate.choose / (4 * r) * ‖g t‖ =
              (4 * r ^ 2 * ‖dx t‖ ^ 2 + hrate.choose * ‖g t‖) / (4 * r) by
            field_simp [hr.ne'] <;> ring]
          apply (le_div_iff₀ (show 0 < 4 * r by positivity)).mpr
          nlinarith only [h, hs]
        have huniq := uniqueDiffOn_Ici t₀ t h₀
        have hp' := (((hE_deriv t h₀).add ((hf_deriv t h₀).sub_const (f xstar))).add
          (hkin t h₀)).derivWithin huniq
        change derivWithin P (Set.Ici t₀) t = _ at hp'
        rw [← (hE_deriv t h₀).derivWithin huniq] at hp'
        have hd := hdecay t h₀
        have hforce := mul_le_mul_of_nonneg_right (hvM t h₀) (norm_nonneg (g t))
        have hgap := mul_le_mul_of_nonneg_left (hgap_energy t) (show 0 ≤ r / 4 by positivity)
        have hsq : 0 ≤ r * ‖dx t‖ ^ 2 := by positivity
        dsimp [P, Q]
        nlinarith only [hp', hK t h₀', hyoung, hd, hforce, hgap, hsq]
      have hq_int : MeasureTheory.IntegrableOn (fun t => ‖g t‖) (Set.Ici S) :=
        hg_integrable.mono_set fun t (h : S ≤ t) =>
          show t₀ ≤ t from (le_max_left t₀ T).trans h
      have hlambda : 0 < r / 4 := by positivity
      obtain ⟨Cp, hCp, hconv⟩ := explicit_convolution_rate hlambda hp hq_int
        (fun s => norm_nonneg (g s)) hrate
      have hP0 : 0 ≤ P S :=
        add_nonneg (add_nonneg (hE_nonneg S) (sub_nonneg.mpr (hminimizer _))) (by positivity)
      have hCp' : 0 ≤ P S * Real.exp (r / 4 * S) + Q * Cp := by positivity
      refine ⟨2 * (P S * Real.exp (r / 4 * S) + Q * Cp), by positivity, ?_⟩
      filter_upwards [hconv, explicit_exp_le_rpow hlambda p, Filter.eventually_ge_atTop S]
        with t htconv htexp ht
      have hI : IntervalIntegrable (fun s => ‖g s‖) MeasureTheory.volume S t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
          (hq_int.mono_set Set.Icc_subset_Ici_self)
      have hdisplayP := explicit_integrating_factor_bound (le_max_left t₀ T) hlambda ht hPderiv (hI.const_mul Q)
        (fun s hs => hPineq s hs.1)
      have hfactor : (∫ s in S..t, Real.exp (r / 4 * s) * (Q * ‖g s‖)) =
          Q * ∫ s in S..t, Real.exp (r / 4 * s) * ‖g s‖ := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        ring
      have hexp : Real.exp (-(r / 4) * (t - S)) =
          Real.exp (r / 4 * S) * Real.exp (-(r / 4) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hfactor, hexp] at hdisplayP
      have hp_bound : P t ≤ (P S * Real.exp (r / 4 * S) + Q * Cp) / t ^ p := by
        calc
          _ ≤ (P S * Real.exp (r / 4 * S)) * Real.exp (-(r / 4) * t) +
              Q * (Real.exp (-(r / 4) * t) * ∫ s in S..t, Real.exp (r / 4 * s) * ‖g s‖) := by
            simpa only [mul_assoc, mul_left_comm] using hdisplayP
          _ ≤ (P S * Real.exp (r / 4 * S)) * (1 / t ^ p) + Q * (Cp / t ^ p) :=
            add_le_add (mul_le_mul_of_nonneg_left htexp (by positivity))
              (mul_le_mul_of_nonneg_left htconv hQ)
          _ = _ := by ring
      have hk_bound : ‖dx t‖ ^ 2 ≤ 2 * P t := by
        dsimp [P]
        linarith only [hE_nonneg t, sub_nonneg.mpr (hminimizer (x t))]
      exact hk_bound.trans (by
        convert mul_le_mul_of_nonneg_left hp_bound (by norm_num : (0 : ℝ) ≤ 2) using 1 <;> ring)
    · intro hβpos
      let r := Real.sqrt μ
      let Z : ℝ → ℝ := fun t => 2 * β * (f (x t) - f xstar) + r * ‖x t - xstar‖ ^ 2
      have hZ0 : ∀ t, 0 ≤ Z t := by
        intro t
        dsimp [Z]
        exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hminimizer _)))
          (mul_nonneg hr.le (sq_nonneg _))
      have hZderiv : ∀ t ∈ Set.Ici t₀, HasDerivWithinAt Z
          (2 * β * inner ℝ (gradf (x t)) (dx t) +
            2 * r * inner ℝ (x t - xstar) (dx t)) (Set.Ici t₀) t := by
        intro t ht
        convert (((hf_deriv t ht).sub_const (f xstar)).const_mul (2 * β)).add
          (((hx t ht).sub_const xstar).norm_sq.const_mul r) using 1
        rw [real_inner_comm (dx t) (x t - xstar)]
        ring
      have hZineq : ∀ t ∈ Set.Ici t₀,
          derivWithin Z (Set.Ici t₀) t + r * Z t + β ^ 2 * ‖gradf (x t)‖ ^ 2 ≤ 2 * E t := by
        intro t ht
        rw [(hZderiv t ht).derivWithin (uniqueDiffOn_Ici _ _ ht), henergy t]
        have hsupport : f (x t) - f xstar ≤ inner ℝ (x t - xstar) (gradf (x t)) := by
          rw [real_inner_comm]
          have h := hgradient_gap (x t)
          linarith only [h, mul_nonneg (show 0 ≤ μ / 2 by positivity [hstrong.1]) (sq_nonneg ‖x t - xstar‖)]
        have hscaled := mul_le_mul_of_nonneg_left hsupport
          (show 0 ≤ 2 * r * β by positivity)
        have h := hnorm t
        change ‖Real.sqrt μ • (x t - xstar) + dx t + β • gradf (x t)‖ ^ 2 = _ at h
        rw [h]
        dsimp [Z, r] at hscaled ⊢
        nlinarith only [hscaled, hgap_energy t, sub_nonneg.mpr (hminimizer (x t)),
          sq_nonneg ‖dx t‖]
      have hE_int : MeasureTheory.IntegrableOn E (Set.Ici t₀) := by
        let K := (E t₀ + M * (∫ s in Set.Ici t₀, ‖g s‖)) / a
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
          (l := Filter.atTop) K t₀ (b := fun n : ℕ => t₀ + n)
        · intro n
          have hn : t₀ ≤ t₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
          exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mp
            ((hE_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hn)
        · simpa [add_comm] using Filter.tendsto_atTop_add_const_right Filter.atTop t₀
            tendsto_natCast_atTop_atTop
        · filter_upwards [] with n
          let t : ℝ := t₀ + n
          have ht : t₀ ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg n)
          have hnorm_eq : (∫ s in t₀..t, ‖E s‖) = ∫ s in t₀..t, E s := by
            apply intervalIntegral.integral_congr
            intro s _
            exact Real.norm_of_nonneg (hE_nonneg s)
          change (∫ s in t₀..t, ‖E s‖) ≤ K
          rw [hnorm_eq]
          have hgI : IntervalIntegrable (fun s => ‖g s‖) MeasureTheory.volume t₀ t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
              (hg_integrable.mono_set Set.Icc_subset_Ici_self)
          have hEI : IntervalIntegrable E MeasureTheory.volume t₀ t :=
            (hE_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
          have hqI := (hgI.const_mul M).sub (hEI.const_mul a)
          have hineq' := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
            (hE_cont.mono Set.Icc_subset_Ici_self)
            (fun s hs => (hE_derivative s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hqI)
            (fun s hs => by
              have h := hscalar s hs.1.le
              change derivWithin E (Set.Ici t₀) s + a * E s ≤ M * ‖g s‖ at h
              exact le_sub_iff_add_le.mpr h)
          rw [intervalIntegral.integral_sub (hgI.const_mul M) (hEI.const_mul a),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hineq'
          dsimp only [K]
          apply (le_div_iff₀ ha).mpr
          calc
            (∫ s in t₀..t, E s) * a ≤ E t₀ + M * (∫ s in t₀..t, ‖g s‖) := by
              rw [mul_comm _ a]
              linarith only [hineq', hE_nonneg t]
            _ ≤ _ := add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (hpartial t ht) hM_nonneg)
      obtain ⟨Cg, hCg, hcgrad⟩ := explicit_convolution_rate hr hp hE_int hE_nonneg
        ⟨C, hC, hE_rate⟩
      refine ⟨(Z t₀ * Real.exp (r * t₀) + 2 * Cg) / β ^ 2, by positivity [hZ0 t₀], ?_⟩
      filter_upwards [hcgrad, explicit_exp_le_rpow hr p, Filter.eventually_ge_atTop t₀]
        with t htconv htexp ht
      let q : ℝ → ℝ := fun s => Real.exp (r * s) * ‖gradf (x s)‖ ^ 2
      have hqcont : ContinuousOn q (Set.Ici t₀) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hgrad_cont.comp_continuousOn (fun s hs => (hx s hs).continuousWithinAt)).norm.pow 2)
      let F : ℝ → ℝ := fun s => Real.exp (r * s) * Z s
      let R : ℝ → ℝ := fun s => 2 * (Real.exp (r * s) * E s) - β ^ 2 * q s
      have hw_cont : ContinuousOn (fun s => Real.exp (r * s) * E s) (Set.Ici t₀) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont
      have hRcont : ContinuousOn R (Set.Ici t₀) :=
        (hw_cont.const_mul 2).sub (hqcont.const_mul _)
      have hFderiv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt F
          (Real.exp (r * s) * (derivWithin Z (Set.Ici t₀) s + r * Z s)) (Set.Ici t₀) s := by
        intro s hs
        have he : HasDerivAt (fun u : ℝ => Real.exp (r * u)) (r * Real.exp (r * s)) s := by
          convert (Real.hasDerivAt_exp (r * s)).comp s ((hasDerivAt_id s).const_mul r) using 1
          simp [mul_comm]
        rw [(hZderiv s hs).derivWithin (uniqueDiffOn_Ici _ _ hs)]
        convert he.hasDerivWithinAt.mul (hZderiv s hs) using 1
        ring
      have hFbound := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
        (g := F) (φ := R)
        (fun s hs => (hFderiv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
        (fun s hs => (hFderiv s hs.1.le).mono (fun u hu => hs.1.le.trans hu.le))
        (hRcont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
        (fun s hs => by
          have hb := mul_le_mul_of_nonneg_left (hZineq s hs.1.le) (Real.exp_pos (r * s)).le
          dsimp [R, q]
          nlinarith only [hb])
      have hweighted : IntervalIntegrable (fun s => Real.exp (r * s) * E s)
          MeasureTheory.volume t₀ t :=
        (hw_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hqI : IntervalIntegrable q MeasureTheory.volume t₀ t :=
        (hqcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      change F t - F t₀ ≤ (∫ s in t₀..t, 2 * (Real.exp (r * s) * E s) - β ^ 2 * q s) at hFbound
      rw [intervalIntegral.integral_sub (hweighted.const_mul 2) (hqI.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFbound
      have hpos : 0 ≤ Real.exp (r * t) * Z t := mul_nonneg (Real.exp_pos _).le (hZ0 t)
      have hgrad : β ^ 2 * (∫ s in t₀..t, q s) ≤
          Real.exp (r * t₀) * Z t₀ + 2 * (∫ s in t₀..t, Real.exp (r * s) * E s) := by
        dsimp only [F] at hFbound
        linarith only [hFbound, hpos]
      have hscale := mul_le_mul_of_nonneg_left hgrad (Real.exp_pos (-r * t)).le
      have hfinal : β ^ 2 * (Real.exp (-r * t) * ∫ s in t₀..t, q s) ≤
          (Z t₀ * Real.exp (r * t₀) + 2 * Cg) / t ^ p := by
        change Real.exp (-r * t) ≤ 1 / t ^ p at htexp
        change Real.exp (-r * t) * (∫ s in t₀..t, Real.exp (r * s) * E s) ≤
          Cg / t ^ p at htconv
        calc
          _ ≤ (Z t₀ * Real.exp (r * t₀)) * Real.exp (-r * t) +
              2 * (Real.exp (-r * t) * (∫ s in t₀..t, Real.exp (r * s) * E s)) := by
            convert hscale using 1 <;> ring
          _ ≤ (Z t₀ * Real.exp (r * t₀)) * (1 / t ^ p) + 2 * (Cg / t ^ p) :=
            add_le_add (mul_le_mul_of_nonneg_left htexp
              (mul_nonneg (hZ0 t₀) (Real.exp_pos (r * t₀)).le))
              (mul_le_mul_of_nonneg_left htconv (by norm_num))
          _ = _ := by ring
      change Real.exp (-r * t) * (∫ s in t₀..t, q s) ≤ _
      rw [show (Z t₀ * Real.exp (r * t₀) + 2 * Cg) / β ^ 2 / t ^ p =
        ((Z t₀ * Real.exp (r * t₀) + 2 * Cg) / t ^ p) / β ^ 2 by ring]
      exact (le_div_iff₀ (sq_pos_of_pos hβpos)).mpr (by simpa [mul_comm] using hfinal)
end AttouchFadiliKungurtsevHessianDamping2023
