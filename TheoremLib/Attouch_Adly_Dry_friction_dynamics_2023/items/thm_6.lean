import Mathlib
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.def_1
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.def_2
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.thm_1
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.thm_2
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.thm_5
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.lem_1
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.ext_def_3
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.ext_def_4
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.ext_thm_2
import TheoremLib.Attouch_Adly_Dry_friction_dynamics_2023.items.ext_thm_3

namespace AttouchAdlyDryFrictionDynamics2023

/-! The following interfaces are the analytic transfer steps in the proof of
Theorem 4.2.  They correspond respectively to (4.20)--(4.22), (4.26)--(4.29),
and the final ergodic-limit argument in the paper. -/

theorem time_scale_velocity_transfer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s₀ α : ℝ}
    (hα : 1 < α) (hs₀ : 0 < s₀) (z y : ℝ → H)
    (hz : ContDiff ℝ 2 z)
    (hy : y = timeScaledTrajectory z (fun s => s ^ 2 / (2 * (α - 1))))
    (hzrate : Filter.Tendsto (fun t : ℝ => t * ‖deriv z t‖)
      Filter.atTop (nhds 0))
    (hzint : MeasureTheory.IntegrableOn (fun t : ℝ => ‖deriv z t‖)
      (Set.Ici (s₀ ^ 2 / (2 * (α - 1))))) :
    ∃ dy : ℝ → H,
      (∀ s ∈ Set.Ici s₀, HasDerivAt y (dy s) s) ∧
      Filter.Tendsto (fun s : ℝ => s * ‖dy s‖) Filter.atTop (nhds 0) ∧
      MeasureTheory.IntegrableOn (fun s : ℝ => ‖dy s‖) (Set.Ici s₀) := by
  let τ : ℝ → ℝ := fun s => s ^ 2 / (2 * (α - 1))
  let dτ : ℝ → ℝ := fun s => s / (α - 1)
  let dy : ℝ → H := fun s => dτ s • deriv z (τ s)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hτderiv : ∀ s : ℝ, HasDerivAt τ (dτ s) s := by
    intro s
    dsimp [τ, dτ]
    convert ((hasDerivAt_pow 2 s).div_const (2 * (α - 1))) using 1 <;>
      field_simp [ne_of_gt hα1] <;> ring
  have hτmono : StrictMonoOn τ (Set.Ici s₀) :=
    (quadraticTimeScale_isIncreasingC1TimeScaleOn hα hs₀).1
  have hτdomain : ∀ s ∈ Set.Ici s₀, τ s ∈ Set.Ici (τ s₀) := by
    intro s hs
    exact hτmono.monotoneOn (Set.mem_Ici.mpr le_rfl) hs hs
  have hdy : ∀ s ∈ Set.Ici s₀, HasDerivAt (timeScaledTrajectory z τ) (dy s) s := by
    intro s hs
    dsimp [timeScaledTrajectory, dy]
    simpa [Function.comp_def] using ((hz.differentiable (by norm_num) (τ s)).hasDerivAt.scomp s (hτderiv s))
  have hτtop : Filter.Tendsto τ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro b
    filter_upwards [Filter.eventually_atTop.2
      ⟨max 1 (2 * (α - 1) * b), fun s hs => hs⟩] with s hs
    have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
    have hsq : s ≤ s ^ 2 := by nlinarith
    have hsb : 2 * (α - 1) * b ≤ s := le_trans (le_max_right _ _) hs
    apply (le_div_iff₀ (mul_pos (by norm_num) hα1)).2
    nlinarith
  have hrate : Filter.Tendsto (fun s => τ s * ‖deriv z (τ s)‖)
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using hzrate.comp hτtop
  have hhydrate : Filter.Tendsto (fun s => s * ‖dy s‖)
      Filter.atTop (nhds 0) := by
    have heq : ∀ᶠ s : ℝ in Filter.atTop,
        s * ‖dy s‖ = (2 : ℝ) * (τ s * ‖deriv z (τ s)‖) := by
      filter_upwards [Filter.eventually_atTop.2
        ⟨s₀, fun s hs => hs⟩] with s hs
      have hspos : 0 ≤ s := le_trans (le_of_lt hs₀) hs
      dsimp [dy, dτ, τ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hspos hα1.le)]
      field_simp [ne_of_gt hα1]
    have hmul := hrate.const_mul (2 : ℝ)
    have hmul' : Filter.Tendsto (fun s => (2 : ℝ) *
        (τ s * ‖deriv z (τ s)‖)) Filter.atTop (nhds 0) := by simpa using hmul
    exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) hmul'
  refine ⟨dy, ?_, hhydrate, ?_⟩
  · intro s hs
    rw [hy]
    exact hdy s hs
  have hτmono' : MonotoneOn τ (Set.Ioi s₀) :=
    hτmono.monotoneOn.mono Set.Ioi_subset_Ici_self
  have himage : τ '' Set.Ioi s₀ ⊆ Set.Ici (τ s₀) := by
    rintro t ⟨s, hs, rfl⟩
    exact hτmono.monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.Ioi_subset_Ici_self hs) (le_of_lt (Set.mem_Ioi.mp hs))
  have hgint : MeasureTheory.IntegrableOn (fun t : ℝ => ‖deriv z t‖)
      (τ '' Set.Ioi s₀) := hzint.mono_set himage
  have hderivWithin : ∀ s ∈ Set.Ioi s₀,
      HasDerivWithinAt τ (dτ s) (Set.Ioi s₀) s := by
    intro s hs
    exact (hτderiv s).hasDerivWithinAt
  have hcompint : MeasureTheory.IntegrableOn
      (fun s : ℝ => dτ s * ‖deriv z (τ s)‖) (Set.Ioi s₀) := by
    simpa [smul_eq_mul] using
      (MeasureTheory.integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
        measurableSet_Ioi hderivWithin hτmono' (fun t : ℝ => ‖deriv z t‖)).mp hgint
  have hnormint : MeasureTheory.IntegrableOn (fun s : ℝ => ‖dy s‖)
      (Set.Ioi s₀) := by
    apply hcompint.congr_fun
    · intro s hs
      dsimp [dy, dτ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
      exact div_nonneg (le_of_lt (lt_trans hs₀ (Set.mem_Ioi.mp hs))) hα1.le
    · exact measurableSet_Ioi
  exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hnormint

open Filter MeasureTheory Set in
private theorem weighted_average_relation {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {s₀ α : ℝ}
    {x y dx : ℝ → H}
    (havg : IsWeightedAverageOn (fun s : ℝ => s ^ 2 / (2 * (α - 1)))
      (fun s : ℝ => s / (α - 1)) x y dx s₀) {s : ℝ} (hs : s₀ ≤ s) :
    dx s = ((α - 1) / s) • (y s - x s) := by
  have h := (havg.2.2 s hs).2
  rw [inv_div] at h
  calc
    dx s = -(((α - 1) / s) • (x s - y s)) := eq_neg_of_add_eq_zero_left h
    _ = ((α - 1) / s) • (y s - x s) := by rw [← smul_neg, neg_sub]

open Filter MeasureTheory Set in
theorem weighted_average_limit_transfer
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {s₀ α : ℝ}
    (hα : 1 < α) (hs₀ : 0 < s₀) (x y dx : ℝ → H) (xLimit : H)
    (haverage : IsWeightedAverageOn
      (fun s : ℝ => s ^ 2 / (2 * (α - 1)))
      (fun s : ℝ => s / (α - 1)) x y dx s₀)
    (hy_limit : Tendsto y atTop (nhds xLimit)) :
    Tendsto x atTop (nhds xLimit) := by
  let a := α - 1
  have ha : 0 < a := sub_pos.mpr hα
  let P := fun t : ℝ => t ^ a
  let dP := fun t : ℝ => a * t ^ (a - 1)
  let w := fun t : ℝ => P t • (x t - xLimit)
  have hP (t : ℝ) (ht : 0 < t) : HasDerivAt P (dP t) t := by
    simpa [P, dP, mul_comm] using Real.hasDerivAt_rpow_const (p := a) (Or.inl ht.ne')
  have hw (t : ℝ) (ht : s₀ ≤ t) : HasDerivAt w (dP t • (y t - xLimit)) t := by
    have htpos := hs₀.trans_le ht
    have heq : P t * (a / t) = dP t := by
      change t ^ a * (a / t) = a * t ^ (a - 1)
      have hp : t ^ (a - 1) = t ^ a / t := by
        rw [Real.rpow_sub htpos, Real.rpow_one]
      rw [hp]
      ring
    convert (hP t htpos).smul ((haverage.2.2 t ht).1.sub_const xLimit) using 1
    rw [weighted_average_relation haverage ht, smul_smul, heq, ← smul_add]
    congr 1
    abel
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  obtain ⟨S, hS₀, hS⟩ : ∃ S : ℝ, s₀ ≤ S ∧ ∀ t ≥ S, dist (y t) xLimit < ε / 2 := by
    obtain ⟨S, hS⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hy_limit (ε / 2) (by positivity))
    exact ⟨max s₀ S, le_max_left _ _, fun t ht => hS t ((le_max_right _ _).trans ht)⟩
  have hsmall : Tendsto (fun t : ℝ => ‖w S‖ * (P t)⁻¹) atTop (nhds 0) := by
    have h : Tendsto (fun t : ℝ => (P t)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop ha)
    simpa using h.const_mul ‖w S‖
  filter_upwards [eventually_ge_atTop S, (tendsto_order.1 hsmall).2 _ (show 0 < ε / 2 by positivity)]
    with t ht htail
  have hSpos := hs₀.trans_le hS₀
  have htpos := hSpos.trans_le ht
  have hPpos : 0 < P t := Real.rpow_pos_of_pos htpos _
  have hdP : ContinuousOn dP (Icc S t) := by
    intro r hr
    exact (continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (hSpos.trans_le hr.1).ne'))).continuousWithinAt
  have hPint : IntervalIntegrable dP volume S t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  have hiP := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P) (a := S) (b := t)
    (fun r hr => hP r (hSpos.trans_le ((uIcc_of_le ht ▸ hr).1))) hPint
  have hle : ‖w t - w S‖ ≤ ε / 2 * (P t - P S) := by
    rw [← hiP, ← intervalIntegral.integral_const_mul]
    apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
    · exact fun r hr => (hw r (hS₀.trans hr.1)).continuousAt.continuousWithinAt
    · exact fun r hr => (hw r (hS₀.trans hr.1.le)).differentiableAt.differentiableWithinAt
    · filter_upwards [] with r hr
      have hdPnonneg : 0 ≤ dP r :=
        mul_nonneg ha.le (Real.rpow_nonneg (hSpos.trans_le hr.1.le).le _)
      rw [(hw r (hS₀.trans hr.1.le)).deriv, norm_smul, Real.norm_of_nonneg hdPnonneg,
        mul_comm (ε / 2)]
      exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hS r hr.1.le).le) hdPnonneg
    · exact hPint.const_mul _
  have hnorm : ‖w t‖ ≤ ‖w S‖ + ε / 2 * P t := by
    have h := norm_add_le (w t - w S) (w S)
    rw [sub_add_cancel] at h
    have hn := mul_nonneg (show 0 ≤ ε / 2 by positivity) (show 0 ≤ P S from
      (Real.rpow_pos_of_pos hSpos _).le)
    linarith
  rw [dist_eq_norm]
  have hnorm' : P t * ‖x t - xLimit‖ ≤ ‖w S‖ + ε / 2 * P t := by
    simpa [w, norm_smul, Real.norm_of_nonneg hPpos.le] using hnorm
  have htail' : ‖w S‖ < ε / 2 * P t := (div_lt_iff₀ hPpos).mp (by
    simpa only [div_eq_mul_inv] using htail)
  by_contra! h
  have hh := mul_le_mul_of_nonneg_left h hPpos.le
  nlinarith

open Filter MeasureTheory Set in
private theorem damped_norm_derivative_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ℝ → H} {t k : ℝ} {g : H}
    (hw : HasDerivAt w (g - k • w t) t) :
    deriv (fun r => ‖w r‖) t + k * ‖w t‖ ≤ ‖g‖ := by
  by_cases hz : w t = 0
  · have hmin : IsLocalMin (fun r => ‖w r‖) t :=
      Eventually.of_forall fun r => by simpa [hz] using norm_nonneg (w r)
    rw [hmin.deriv_eq_zero, hz, norm_zero, mul_zero, zero_add]
    exact norm_nonneg g
  · have htpos : 0 < ‖w t‖ := norm_pos_iff.mpr hz
    have hsqrt := (Real.hasDerivAt_sqrt (sq_pos_of_pos htpos).ne').scomp t hw.norm_sq
    have hd : deriv (fun r => ‖w r‖) t = inner ℝ (w t) (g - k • w t) / ‖w t‖ := by
      have heq : (fun r => Real.sqrt (‖w r‖ ^ 2)) = fun r => ‖w r‖ := by
        funext r
        rw [Real.sqrt_sq (norm_nonneg _)]
      have hd := hsqrt.deriv
      change deriv (fun r => √(‖w r‖ ^ 2)) t = _ at hd
      rw [← heq, hd, Real.sqrt_sq (norm_nonneg _), smul_eq_mul]
      field_simp
    rw [hd, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hh : inner ℝ (w t) g / ‖w t‖ ≤ ‖g‖ := by
      apply (div_le_iff₀ htpos).2
      simpa [mul_comm] using real_inner_le_norm (w t) g
    calc
      (inner ℝ (w t) g - k * ‖w t‖ ^ 2) / ‖w t‖ + k * ‖w t‖ =
          inner ℝ (w t) g / ‖w t‖ := by field_simp; ring
      _ ≤ _ := hh

open Filter MeasureTheory Set in
theorem weighted_average_velocity_transfer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s₀ α : ℝ}
    (hα : 1 < α) (hs₀ : 0 < s₀) (x y dx dy : ℝ → H)
    (haverage : IsWeightedAverageOn
      (fun s : ℝ => s ^ 2 / (2 * (α - 1)))
      (fun s : ℝ => s / (α - 1)) x y dx s₀)
    (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hdy : ∀ s ∈ Ici s₀, HasDerivAt y (dy s) s)
    (hydyint : IntegrableOn (fun s : ℝ => ‖dy s‖) (Ici s₀)) :
    Tendsto (fun s : ℝ => s * ‖dx s‖) atTop (nhds 0) ∧
      IntegrableOn (fun s : ℝ => ‖dx s‖) (Ici s₀) := by
  let w : ℝ → H := fun s => y s - x s
  let v : ℝ → ℝ := fun s => ‖dx s‖
  have hν (s : ℝ) (hs : s₀ ≤ s) : v s = ((α - 1) / s) * ‖w s‖ := by
    rw [show v s = ‖dx s‖ from rfl, weighted_average_relation haverage hs,
      norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hα.le) (hs₀.trans_le hs).le)]
  have hνcont : ContinuousOn v (Ici s₀) := by
    intro s hs
    have hd : dx s = deriv x s := (haverage.2.2 s hs).1.deriv.symm
    apply ((hx.continuous_deriv le_rfl).norm.continuousOn (x := s) hs).congr ?_ ?_
    · intro t ht
      rw [show v t = ‖dx t‖ from rfl, (haverage.2.2 t ht).1.deriv]
    · rw [show v s = ‖dx s‖ from rfl, hd]
  have hW (T : ℝ) (hT : s₀ ≤ T) :
      AbsolutelyContinuousOnInterval (fun s => ‖w s‖) s₀ T := by
    obtain ⟨K, hK⟩ := ((hy.sub hx).contDiffOn (s := uIcc s₀ T)).exists_lipschitzOnWith
      (by decide) (convex_Icc _ _) isCompact_Icc
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    refine (dist_norm_norm_le (w r) (w s)).trans ?_
    rw [← dist_eq_norm]
    exact hK.dist_le_mul r hr s hs
  refine ⟨?_, (integrableOn_Ici_iff_integrableOn_Ioi).2 ?_⟩
  · have hdy_meas : AEStronglyMeasurable dy (volume.restrict (Ioi s₀)) := by
      apply (aestronglyMeasurable_deriv y _).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hdy s (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le)).deriv
    have hint : IntegrableOn dy (Ioi s₀) :=
      (integrable_norm_iff hdy_meas).1 ((integrableOn_Ici_iff_integrableOn_Ioi).1 hydyint)
    have hyLim := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun s hs => hdy s (Set.mem_Ici.mpr (Set.mem_Ioi.mp hs).le)) hint
    have hxLim := weighted_average_limit_transfer hα hs₀ x y dx (limUnder atTop y)
      haverage hyLim
    have hzero : Tendsto w atTop (nhds 0) := by simpa [w] using hyLim.sub hxLim
    refine (by simpa using hzero.norm.const_mul (α - 1) :
      Tendsto (fun s => (α - 1) * ‖w s‖) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_ge_atTop s₀] with s hs
    change (α - 1) * ‖w s‖ = s * v s
    rw [hν s hs]
    field_simp [(hs₀.trans_le hs).ne']
  · apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (I := ∫ s in Ici s₀, ‖dy s‖) (a := s₀) (b := id) (l := atTop)
    · intro T
      by_cases hT : s₀ ≤ T
      · exact (hνcont.mono fun _ hs => hs.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · simp [Ioc_eq_empty_of_le (le_of_not_ge hT)]
    · exact tendsto_id
    · filter_upwards [eventually_ge_atTop s₀] with T hT
      have hνint : IntervalIntegrable v volume s₀ T := by
        apply ContinuousOn.intervalIntegrable
        exact hνcont.mono (by rw [uIcc_of_le hT]; exact fun _ h => h.1)
      have hdint : IntervalIntegrable (fun s => ‖dy s‖) volume s₀ T :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hydyint.mono_set fun _ h => h.1.le)
      have hwAC := hW T hT
      have hderiv : ∀ᵐ s ∂volume.restrict (Icc s₀ T),
          deriv (fun r => ‖w r‖) s + v s ≤ ‖dy s‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hx' := (haverage.2.2 s hs.1).1
        have hw' : HasDerivAt w (dy s - ((α - 1) / s) • w s) s := by
          rw [← weighted_average_relation haverage hs.1]
          exact (hdy s hs.1).sub hx'
        rw [hν s hs.1]
        exact damped_norm_derivative_le hw'
      have hi := intervalIntegral.integral_mono_ae_restrict hT
        (hwAC.intervalIntegrable_deriv.add hνint) hdint hderiv
      rw [intervalIntegral.integral_add hwAC.intervalIntegrable_deriv hνint,
        hwAC.integral_deriv_eq_sub] at hi
      have hwzero : w s₀ = 0 := sub_eq_zero.mpr haverage.2.1.symm
      rw [hwzero, norm_zero, sub_zero] at hi
      have hbound : (∫ s in s₀..T, ‖dy s‖) ≤ ∫ s in Ici s₀, ‖dy s‖ := by
        rw [intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set hydyint (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ hs => hs.1.le)
      simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        (show (∫ s in s₀..T, v s) ≤ ∫ s in Ici s₀, ‖dy s‖ by
          linarith [hi, hbound, norm_nonneg (w T)])

/-! Theorem 4.2.  The hypotheses and the conclusion follow the statement in
the paper; the three transfer lemmas above isolate the change-of-time and
weighted-average calculations used in its proof. -/
theorem theorem_4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s₀ r α : ℝ} (hr : 0 < r) (hα : 1 < α) (hs₀ : 0 < s₀)
    (f : H → ℝ) (hf : ContDiff ℝ 2 f)
    (x p z : ℝ → H) (hx : ContDiff ℝ 2 x) (hz : ContDiff ℝ 2 z)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgradient_lip_on_bounded : ∀ R : ℝ, ∃ L : NNReal,
      LipschitzOnWith L (gradient f) (Metric.closedBall 0 R))
    (hmin : ∃ xstar : H, ∀ u : H, f xstar ≤ f u)
    (hsolution : IsDryStarTrajectory r α s₀ f x p)
    (hsol : IsDrygradTrajectory r f z (s₀ ^ 2 / (2 * (α - 1))))
    (hbridge_initial : x s₀ = z (s₀ ^ 2 / (2 * (α - 1))))
    (hbridge_relation : ∀ s ∈ Set.Ici s₀,
      z (s ^ 2 / (2 * (α - 1))) =
        x s + (s / (α - 1)) • deriv x s)
    (hinitial : r < ‖gradient f (z (s₀ ^ 2 / (2 * (α - 1))))‖) :
    Filter.Tendsto (fun s : ℝ => s * ‖deriv x s‖) Filter.atTop (nhds 0) ∧
      MeasureTheory.IntegrableOn (fun s => ‖deriv x s‖) (Set.Ici s₀) ∧
      ∃ xLimit, Filter.Tendsto x Filter.atTop (nhds xLimit) ∧
        ‖gradient f xLimit‖ = r := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hz_diff : Differentiable ℝ z := hz.differentiable (by norm_num)
  have hgradient_lip : LocallyLipschitz (gradient f) := by
    intro u
    obtain ⟨L, hL⟩ := hgradient_lip_on_bounded (‖u‖ + 1)
    refine ⟨L, Metric.ball u 1, Metric.ball_mem_nhds u zero_lt_one, hL.mono ?_⟩
    intro v hv
    have hvdist : dist v u < 1 := by simpa [Metric.mem_ball] using hv
    have hvdist' : ‖v - u‖ < 1 := by simpa [dist_eq_norm] using hvdist
    have hvnorm : ‖v‖ ≤ ‖u‖ + 1 := by
      have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
        calc
          ‖v‖ = ‖(v - u) + u‖ := by congr 1; abel
          _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      exact (lt_of_le_of_lt htri (by linarith)).le
    simpa [frictionBall, dist_zero_right] using hvnorm
  obtain ⟨xstar, hxstar⟩ := hmin
  have hlower : ∃ m : ℝ, ∀ u : H, m ≤ f u := ⟨f xstar, hxstar⟩
  have hzrate := theorem_3_1 hr f z hf hconvex hsol hlower hgradient_lip hz hinitial
  have hzmain := theorem_2_1 hr f z hf₁ hlower hgradient_lip hz_diff hinitial hsol
  obtain ⟨y, hy, haverage⟩ := reverse_time_scaling_average hα hs₀ x z hx
    hbridge_initial hbridge_relation
  obtain ⟨dy, hdy, _, hydyint⟩ := time_scale_velocity_transfer
    hα hs₀ z y hz hy hzrate.2 hzmain.2.2.1
  have hyDiff : ContDiff ℝ 1 y := by
    rw [hy]
    exact (hz.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp
      ((contDiff_id.pow 2).div_const _)
  have hxt := weighted_average_velocity_transfer hα hs₀ x y (deriv x) dy
    haverage (hx.of_le (by norm_num)) hyDiff hdy hydyint
  obtain ⟨zLimit, hzLimit, hzGrad, _⟩ := hzmain.2.2.2
  have hyLimit : Filter.Tendsto y Filter.atTop (nhds zLimit) := by
    have hden : 0 < 2 * (α - 1) := mul_pos (by norm_num) (sub_pos.mpr hα)
    have hτ : Filter.Tendsto
        (fun s : ℝ => s ^ 2 / (2 * (α - 1))) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro b
      filter_upwards [Filter.eventually_atTop.2
        ⟨max 1 (2 * (α - 1) * b), fun s hs => hs⟩] with s hs
      have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
      have hsq : s ≤ s ^ 2 := by nlinarith
      have hsb : 2 * (α - 1) * b ≤ s := le_trans (le_max_right _ _) hs
      apply (le_div_iff₀ hden).2
      nlinarith
    rw [hy]
    exact hzLimit.comp hτ
  have hxLimit := weighted_average_limit_transfer hα hs₀ x y (deriv x) zLimit
    haverage hyLimit
  refine ⟨hxt.1, hxt.2, zLimit, hxLimit, ?_⟩
  exact hzGrad

end AttouchAdlyDryFrictionDynamics2023
