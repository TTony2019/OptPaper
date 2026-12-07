import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_8
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3

open Set Filter MeasureTheory
open scoped Topology

private theorem thm_2_weighted_energy_rate {a : ℝ} {Γ W : ℝ → ℝ}
    (hc : ContinuousOn Γ (Ici a)) (hΓ : ∀ t ≥ a, 0 ≤ Γ t)
    (hW : ∀ t ≥ a, 0 ≤ W t) (hm : AntitoneOn W (Ici a))
    (hi : IntegrableOn (fun t => Γ t * W t) (Ici a))
    (hdiv : Tendsto (fun t => ∫ s in a..t, Γ s) atTop atTop) :
    Tendsto (fun t => W t * (∫ s in a..t, Γ s)) atTop (nhds 0) := by
  let f := fun t => Γ t * W t
  let F := fun t => ∫ s in a..t, Γ s
  have htail : Tendsto (fun b => ∫ s in Ioi b, f s) atTop (nhds 0) := by
    have hconv := intervalIntegral_tendsto_integral_Ioi a
      (hi.mono_set Ioi_subset_Ici_self) (tendsto_id : Tendsto id atTop atTop)
    have hconst : Tendsto (fun _ : ℝ => ∫ s in Ioi a, f s) atTop
        (nhds (∫ s in Ioi a, f s)) := tendsto_const_nhds
    have h := hconst.sub hconv
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop a] with b hb
    change (∫ s in Ioi a, f s) - (∫ s in a..b, f s) = ∫ s in Ioi b, f s
    have hs := intervalIntegral.integral_Ioi_sub_Ioi
      (hi.mono_set Ioi_subset_Ici_self) hb
    change (∫ s in Ioi a, f s) - (∫ s in Ioi b, f s) = ∫ s in a..b, f s at hs
    linarith
  have hlocal (b c : ℝ) (hb : a ≤ b) (hbc : b ≤ c) :
      IntervalIntegrable Γ volume b c :=
    (hc.mono (fun _ hx => hb.trans hx.1)).intervalIntegrable_of_Icc hbc
  apply tendsto_order.2
  constructor
  · intro ε hε
    filter_upwards [eventually_ge_atTop a] with t ht
    exact hε.trans_le (mul_nonneg (hW t ht)
      (intervalIntegral.integral_nonneg ht (fun s hs => hΓ s hs.1)))
  · intro ε hε
    obtain ⟨B, hB⟩ := eventually_atTop.1
      (htail.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith)))
    let b := max a B
    have hab : a ≤ b := le_max_left _ _
    have hsmall : (∫ s in Ioi b, f s) < ε / 2 := hB b (le_max_right _ _)
    filter_upwards [eventually_ge_atTop b, hdiv.eventually (eventually_ge_atTop (2 * F b))]
      with t hbt hFt
    have hfit := hi.mono_set (show Ioi b ⊆ Ici a from fun s hs => hab.trans hs.le)
    have hΓit := hlocal b t hab hbt
    have hfi : IntervalIntegrable f volume b t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbt]
      exact hfit.mono_set Ioc_subset_Ioi_self
    have hcompare : W t * (∫ s in b..t, Γ s) ≤ ∫ s in b..t, f s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hbt (hΓit.const_mul _) hfi
        (fun s hs => by
          rw [mul_comm (W t)]
          exact mul_le_mul_of_nonneg_left (hm (hab.trans hs.1) (hab.trans hbt) hs.2)
            (hΓ s (hab.trans hs.1)))
    have hbound : (∫ s in b..t, f s) ≤ ∫ s in Ioi b, f s := by
      rw [intervalIntegral.integral_of_le hbt]
      exact setIntegral_mono_set hfit
        (ae_restrict_of_forall_mem measurableSet_Ioi (fun s hs =>
          mul_nonneg (hΓ s (hab.trans hs.le)) (hW s (hab.trans hs.le))))
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    have hadd : F b + (∫ s in b..t, Γ s) = F t :=
      intervalIntegral.integral_add_adjacent_intervals (hlocal a b le_rfl hab) hΓit
    change 2 * F b ≤ F t at hFt
    have hhalf : F t / 2 ≤ ∫ s in b..t, Γ s := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf (hW t (hab.trans hbt))
    change W t * F t < ε
    linarith

private theorem thm_2_scalar_rates
    (t₀ : ℝ) (Γ W valueGap velocityNorm : ℝ → ℝ)
    (hΓnonneg : ∀ t ≥ t₀, 0 ≤ Γ t)
    (hFdiv : Filter.Tendsto (fun t => ∫ s in t₀..t, Γ s) Filter.atTop Filter.atTop)
    (hWdef : ∀ t ≥ t₀,
      W t = (1 / 2 : ℝ) * velocityNorm t ^ 2 + valueGap t)
    (hGapNonneg : ∀ t ≥ t₀, 0 ≤ valueGap t)
    (hVelNonneg : ∀ t ≥ t₀, 0 ≤ velocityNorm t)
    (henergy_rate : Filter.Tendsto
      (fun t => W t * (∫ s in t₀..t, Γ s)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => valueGap t * (∫ s in t₀..t, Γ s)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => velocityNorm t * Real.sqrt (∫ s in t₀..t, Γ s)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto valueGap Filter.atTop (nhds 0) ∧ Filter.Tendsto velocityNorm Filter.atTop (nhds 0) := by
  let F : ℝ → ℝ := fun t => ∫ s in t₀..t, Γ s
  have hFnonneg : ∀ t ≥ t₀, 0 ≤ F t := by
    intro t ht
    dsimp [F]
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact hΓnonneg s hs.1
  have hgap_le_W : ∀ t ≥ t₀, valueGap t ≤ W t := by
    intro t ht
    rw [hWdef t ht]
    nlinarith [sq_nonneg (velocityNorm t)]
  have hsq_le_two_W : ∀ t ≥ t₀, velocityNorm t ^ 2 ≤ 2 * W t := by
    intro t ht
    rw [hWdef t ht]
    nlinarith [hGapNonneg t ht]
  have henergy_rate' : Filter.Tendsto (fun t => W t * F t) Filter.atTop (nhds 0) := by
    simpa [F] using henergy_rate
  have ht0 : ∀ᶠ t : ℝ in Filter.atTop, t₀ ≤ t := Filter.eventually_ge_atTop t₀
  have hgaprate : Filter.Tendsto (fun t => valueGap t * F t) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [ht0] with t ht
      exact mul_nonneg (hGapNonneg t ht) (hFnonneg t ht)
    · filter_upwards [ht0] with t ht
      exact mul_le_mul_of_nonneg_right (hgap_le_W t ht) (hFnonneg t ht)
    · exact henergy_rate'
  have hsquared_rate : Filter.Tendsto (fun t => velocityNorm t ^ 2 * F t) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [ht0] with t ht
      exact mul_nonneg (sq_nonneg _) (hFnonneg t ht)
    · filter_upwards [ht0] with t ht
      exact mul_le_mul_of_nonneg_right (hsq_le_two_W t ht) (hFnonneg t ht)
    · simpa [mul_assoc] using henergy_rate'.const_mul 2
  have hvelrate : Filter.Tendsto (fun t => velocityNorm t * Real.sqrt (F t)) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun t => Real.sqrt (velocityNorm t ^ 2 * F t)) Filter.atTop (nhds 0) := by
      convert Real.continuous_sqrt.tendsto 0 |>.comp hsquared_rate using 1 <;> simp
    apply hsqrt.congr'
    filter_upwards [ht0] with t ht
    rw [Real.sqrt_mul (sq_nonneg (velocityNorm t)), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (hVelNonneg t ht)]
  have hFone : ∀ᶠ t in Filter.atTop, 1 ≤ F t := by
    simpa [F] using hFdiv.eventually (Filter.eventually_ge_atTop 1)
  have hgap0 : Filter.Tendsto valueGap Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hgaprate
    · filter_upwards [ht0] with t ht
      exact hGapNonneg t ht
    · filter_upwards [ht0, hFone] with t ht hF
      nlinarith [hGapNonneg t ht]
  have hvel0 : Filter.Tendsto velocityNorm Filter.atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hvelrate
    · filter_upwards [ht0] with t ht
      exact hVelNonneg t ht
    · filter_upwards [ht0, hFone] with t ht hF
      have hsqrt_one : 1 ≤ Real.sqrt (F t) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hF
      nlinarith [hVelNonneg t ht]
  exact ⟨by simpa [F] using hgaprate, by simpa [F] using hvelrate, hgap0, hvel0⟩

/-- Theorem 3.6: the objective gap and speed decay at the rates set by the
cumulative mass of the integrating-factor kernel. -/
theorem thm_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Φ : H → ℝ) (xbar : H)
    (hΦ : ContDiff ℝ 1 Φ) (hconvex : ConvexOn ℝ univ Φ)
    (hxbar : xbar ∈ Optimization.argminSet Φ)
    (hx : IsInertialGradientTrajectory t₀ γ Φ x)
    (hγcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m)
    (hdiv : Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop atTop) :
    let F := fun t => ∫ s in t₀..t, Γ s
    let v := derivWithin x (Ici t₀)
    Tendsto (fun t => (Φ (x t) - Φ xbar) * F t) atTop (nhds 0) ∧
      Tendsto (fun t => ‖v t‖ * Real.sqrt (F t)) atTop (nhds 0) ∧
      Tendsto (fun t => Φ (x t)) atTop (nhds (Φ xbar)) ∧
      Tendsto (fun t => ‖v t‖) atTop (nhds 0) := by
  intro F v
  let I := Ici t₀
  let gap := fun t => Φ (x t) - Φ xbar
  let W := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + gap t
  have hi : IntegrableOn (fun t => Γ t * W t) I :=
    (prop_8 t₀ γ p Γ x Φ xbar hΦ hconvex hxbar hx hγcont hγ hp hH0 hΓ hstrict).2.1
  have hΓ₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ Γ t :=
    (hΓ t ht).symm ▸ integratingFactorGamma_nonneg t₀ γ hγcont hγ p
      (fun u => hp u u.property) hH0 ⟨t, ht⟩
  have hpcont : ContinuousOn p I := by
    let g := fun t => γ (max t t₀)
    have hg : Continuous g :=
      hγcont.comp_continuous (continuous_id.max continuous_const) (fun t => show t₀ ≤ max t t₀ from le_max_right _ _)
    have hprim : Continuous (fun t => ∫ s in t₀..t, g s) :=
      intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) t₀
    refine (Real.continuous_exp.comp hprim).continuousOn.congr ?_
    intro t ht
    rw [hp t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    simp [g, max_eq_left hs.1]
  have hΓcont : ContinuousOn Γ I := by
    refine (hpcont.mul hH0.continuousOn_Ici_primitive_Ici).congr ?_
    intro t ht
    rw [hΓ t ht]
    congr 1
    change (∫ s, if t ≤ s then (p s)⁻¹ else 0) = ∫ s in Ici t, (p s)⁻¹
    rw [← integral_indicator measurableSet_Ici]
    rfl
  have hv := hx.1.derivWithin (uniqueDiffOn_Ici t₀)
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hWD (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt W (-γ t * ‖v t‖ ^ 2) I t := by
    have hxD := (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD := (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hpD := ((hx.2 t ht).1.hasFDerivAt.comp_hasDerivWithinAt t hxD).sub_const (Φ xbar)
    have h := ((hasDerivWithinAt_const t I (1 / 2 : ℝ)).mul hvD.norm_sq).add hpD
    have he := congrArg (fun z : H => inner ℝ (v t) z) (hx.2 t ht).2
    change inner ℝ (v t) (derivWithin v I t + γ t • v t + gradient Φ (x t)) =
      inner ℝ (v t) 0 at he
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at he
    rw [real_inner_comm (gradient Φ (x t)) (v t), inner_gradient_left (hx.2 t ht).1] at he
    convert h using 1
    linarith
  have hanti : AntitoneOn W I :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun t ht => (hWD t ht).continuousWithinAt)
      (fun t ht => (hWD t (interior_subset ht)).mono interior_subset)
      (fun t ht => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ t (interior_subset ht)))
        (sq_nonneg _))
  have hgap₀ (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
  have hrate := thm_2_weighted_energy_rate hΓcont hΓ₀
    (fun t _ => add_nonneg (by positivity) (hgap₀ t)) hanti hi hdiv
  have h := thm_2_scalar_rates t₀ Γ W gap (fun t => ‖v t‖) hΓ₀ hdiv
    (fun _ _ => rfl) (fun t _ => hgap₀ t) (fun _ _ => norm_nonneg _) hrate
  have hvalue : Tendsto (fun t => Φ (x t)) atTop (nhds (Φ xbar)) := by
    simpa [gap] using h.2.2.1.add_const (Φ xbar)
  exact ⟨h.1, h.2.1, hvalue, h.2.2.2⟩

