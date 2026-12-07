import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Metric, principal angle, and front variation

These are the explicit definitions in `def_3`, using the dependency's spatial
derivative domain `[0,S]`. They are intended at `s ∈ [0,S]` and `t ≥ 0`.

Statement-check blocker: the supplied text does not specify angle charts or
a continuous lift of the tangent angle. Its literal principal arctangent is
not such a lift. For example, for the stationary counterclockwise unit circle
`X(s,t) = (cos s, sin s)`, the ratio is `-cot s`; at `s = π` its arctangent
has a jump. Thus the globally claimed `theta_s = g K` is not a theorem about
the literal definition below. Lean's totalized division does not repair it.
The identity between the two variation integrals also needs a separate
almost-everywhere argument; a failed global derivative identity is not one.

There is a further source/interface conflict already noted in `def_1`.
`asm_1` uses left unit-normal velocity, giving formally `g_t = -F(K) g K`.
The literal component equations in `def_1` instead simplify to right-normal
velocity of magnitude `F(K) g`, giving `g_t = F(K) g^2 K` under sufficient
regularity. Neither supplies the stated `g_t = F(K) g K` in general.
The authorized corrected statement below uses the inherited left-normal motion,
a supplied smooth real tangent-angle lift, and explicit joint regularity.
The literal principal-angle definitions are retained separately. In particular,
the corrected variation identity concerns the lift, not `curveAngle`.
The helper and theorem bodies are proof obligations, not certifications.
-/

namespace OsherSethian1988

/-- The metric factor `g(s,t) = sqrt (x_s^2 + y_s^2)`. -/
noncomputable def curveMetric (c : PlanarMovingCurveSetting) (s t : ℝ) : ℝ :=
  let xs := derivWithin (fun r => c.X r t 0) (Set.Icc 0 c.period) s
  let ys := derivWithin (fun r => c.X r t 1) (Set.Icc 0 c.period) s
  Real.sqrt (xs ^ 2 + ys ^ 2)

/-- The paper's literal `arctan (y_s / x_s)`, with the principal branch.
This definition does not assert that the resulting function is a continuous
tangent angle at vertical tangents. -/
noncomputable def curveAngle (c : PlanarMovingCurveSetting) (s t : ℝ) : ℝ :=
  let xs := derivWithin (fun r => c.X r t 0) (Set.Icc 0 c.period) s
  let ys := derivWithin (fun r => c.X r t 1) (Set.Icc 0 c.period) s
  Real.arctan (ys / xs)

/-- The front variation `Var(t) = integral_0^S |K(s,t)| g(s,t) ds`.
The curvature is the geometric curvature from `asm_1`; `def_1` records its
identification with the coordinate-curvature formula. -/
noncomputable def frontVariation (c : PlanarMovingCurveSetting) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..c.period, |c.curvature s t| * curveMetric c s t

/-- The second integral displayed in the paper's variation formula.
Its equality with `frontVariation` is not assumed by either definition. -/
noncomputable def frontAngleVariation (c : PlanarMovingCurveSetting) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..c.period,
    |derivWithin (fun r => curveAngle c r t) (Set.Icc 0 c.period) s|

/-- Additional regularity and a supplied real tangent-angle lift for the
corrected evolution statement. No evolution identity is assumed here.
The lift is not required to be periodic in the spatial variable. -/
structure SmoothTangentAngleLift (c : PlanarMovingCurveSetting)
    (θ : ℝ → ℝ → ℝ) : Prop where
  position_contDiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => c.X p.1 p.2)
  speed_contDiff : ContDiff ℝ 1 c.speed
  angle_contDiff : ContDiff ℝ 2 (fun p : ℝ × ℝ => θ p.1 p.2)
  unit_tangent_eq :
    ∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      (‖c.tangent s t‖)⁻¹ • c.tangent s t =
        !₂[Real.cos (θ s t), Real.sin (θ s t)]

/-- Variation computed using a supplied lift, separately from the paper's
literal principal-arctangent expression `frontAngleVariation`. -/
noncomputable def frontLiftedAngleVariation (c : PlanarMovingCurveSetting)
    (θ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..c.period,
    |derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s|

/-- Inventory `metric-frame`: the coordinate metric and the orthonormal
tangent/left-normal frame, requiring only the inherited assumptions. -/
lemma curve_metric_frame (c : PlanarMovingCurveSetting) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    derivWithin (fun r => c.X r t 0) (Set.Icc 0 c.period) s = c.tangent s t 0 ∧
    derivWithin (fun r => c.X r t 1) (Set.Icc 0 c.period) s = c.tangent s t 1 ∧
    curveMetric c s t = ‖c.tangent s t‖ ∧
    0 < curveMetric c s t ∧
    ‖(‖c.tangent s t‖)⁻¹ • c.tangent s t‖ = 1 ∧
    ‖c.normal s t‖ = 1 ∧
    inner ℝ ((‖c.tangent s t‖)⁻¹ • c.tangent s t) (c.normal s t) = 0 := by
  have hu := (uniqueDiffOn_Icc c.period_pos) s hs
  have hd := c.tangent_derivative s t hs ht
  have hcoord (i : Fin 2) :
      derivWithin (fun r => c.X r t i) (Set.Icc 0 c.period) s = c.tangent s t i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hd).derivWithin hu
  have hn : ‖c.tangent s t‖ ≠ 0 := norm_ne_zero_iff.mpr (c.regular s t hs ht)
  have hnorm (v : EuclideanSpace ℝ (Fin 2)) :
      ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hg : curveMetric c s t = ‖c.tangent s t‖ := by
    simp only [curveMetric, hcoord, hnorm]
  refine ⟨hcoord 0, hcoord 1, hg, ?_, norm_smul_inv_norm (c.regular s t hs ht), ?_, ?_⟩
  · rw [hg]
    exact norm_pos_iff.mpr (c.regular s t hs ht)
  · rw [c.normal_is_left_unit s t hs ht, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_nonneg (norm_nonneg _)]
    have he : ‖(!₂[-(c.tangent s t) 1, (c.tangent s t) 0] :
        EuclideanSpace ℝ (Fin 2))‖ = ‖c.tangent s t‖ := by
      simp [hnorm, add_comm]
    rw [he, inv_mul_cancel₀ hn]
  · rw [c.normal_is_left_unit s t hs ht]
    simp [PiLp.inner_apply, Fin.sum_univ_two, real_inner_comm]


private lemma ambient_tangent_eq (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    fderiv ℝ (fun p : ℝ × ℝ => c.X p.1 p.2) (s, t) (1, 0) = c.tangent s t := by
  have hd := ((h.position_contDiff.differentiable (by norm_num)) (s, t)).hasFDerivAt
    |>.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact (hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs)).symm.trans
    ((c.tangent_derivative s t hs ht).derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs))

/-- The regularity portion of inventory `metric-frame`, on the full closed
spatial interval and the time half-line. -/
lemma curve_metric_contDiffOn (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => curveMetric c p.1 p.2)
      (Set.Icc 0 c.period ×ˢ Set.Ici 0) := by
  have hd : ContDiff ℝ 1 (fun p : ℝ × ℝ =>
      fderiv ℝ (fun q : ℝ × ℝ => c.X q.1 q.2) p (1, 0)) :=
    (h.position_contDiff.fderiv_right (by norm_num)).clm_apply contDiff_const
  have he : Set.EqOn (fun p : ℝ × ℝ =>
      fderiv ℝ (fun q : ℝ × ℝ => c.X q.1 q.2) p (1, 0))
      (fun p => c.tangent p.1 p.2) (Set.Icc 0 c.period ×ˢ Set.Ici 0) := by
    intro p hp
    exact ambient_tangent_eq c θ h p.1 p.2 hp.1 hp.2
  have hc := hd.contDiffOn.congr (fun p hp => (he hp).symm)
  exact (hc.norm ℝ (fun p hp => c.regular p.1 p.2 hp.1 hp.2)).congr
    (fun p hp => (curve_metric_frame c p.1 p.2 hp.1 hp.2).2.2.1)


private lemma angle_spatial_smooth (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (t : ℝ) : ContDiff ℝ 2 (fun s => θ s t) :=
  h.angle_contDiff.comp (contDiff_id.prodMk contDiff_const)

private lemma normal_eq_lift (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    c.normal s t = !₂[-Real.sin (θ s t), Real.cos (θ s t)] := by
  have hu := h.unit_tangent_eq s t hs ht
  ext i
  fin_cases i
  · simpa [c.normal_is_left_unit s t hs ht] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => -v 1) hu
  · simpa [c.normal_is_left_unit s t hs ht] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hu

private lemma trig_frame_derivative {f : ℝ → ℝ} {d a : ℝ} {I : Set ℝ}
    (hd : HasDerivWithinAt f d I a) :
    HasDerivWithinAt (fun r => (!₂[Real.cos (f r), Real.sin (f r)] :
      EuclideanSpace ℝ (Fin 2))) (d • !₂[-Real.sin (f a), Real.cos (f a)]) I a ∧
    HasDerivWithinAt (fun r => (!₂[-Real.sin (f r), Real.cos (f r)] :
      EuclideanSpace ℝ (Fin 2))) ((-d) • !₂[Real.cos (f a), Real.sin (f a)]) I a := by
  constructor
  · convert (hd.cos.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hd.sin.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    · funext r; ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp <;> ring
  · convert (hd.sin.neg.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hd.cos.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    · funext r; ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp <;> ring

/-- Inventory `angular-spatial-frame`: differentiation of the supplied lift
and comparison with the inherited signed-curvature derivative. -/
lemma lifted_angle_spatial_frame (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => (‖c.tangent r t‖)⁻¹ • c.tangent r t)
      ((derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s) • c.normal s t)
      (Set.Icc 0 c.period) s ∧
    HasDerivWithinAt (fun r => c.normal r t)
      ((-derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s) •
        ((‖c.tangent s t‖)⁻¹ • c.tangent s t)) (Set.Icc 0 c.period) s ∧
    derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s =
      curveMetric c s t * c.curvature s t := by
  have hu := (uniqueDiffOn_Icc c.period_pos) s hs
  have hd : HasDerivWithinAt (fun r => θ r t)
      (derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s) (Set.Icc 0 c.period) s := by
    have ha := (angle_spatial_smooth c θ h t).differentiable (by norm_num) s
    exact ha.differentiableWithinAt.hasDerivWithinAt
  obtain ⟨hU, hN⟩ := trig_frame_derivative hd
  rw [← normal_eq_lift c θ h s t hs ht] at hU
  rw [← h.unit_tangent_eq s t hs ht] at hN
  have hU' := hU.congr (fun r hr => h.unit_tangent_eq r t hr ht)
    (h.unit_tangent_eq s t hs ht)
  have hN' := hN.congr (fun r hr => normal_eq_lift c θ h r t hr ht)
    (normal_eq_lift c θ h s t hs ht)
  refine ⟨hU', hN', ?_⟩
  have he := hU'.derivWithin hu |>.symm.trans
    ((c.curvature_derivative s t hs ht).derivWithin hu)
  have hn := (curve_metric_frame c s t hs ht).2.2.2.2.2.1
  have hinner := congrArg (fun v => inner ℝ v (c.normal s t)) he
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hinner
  rw [(curve_metric_frame c s t hs ht).2.2.1]
  simpa [mul_comm] using hinner


private lemma metric_spatial_smooth (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (t : ℝ) (ht : 0 ≤ t) :
    ContDiffOn ℝ 1 (fun s => curveMetric c s t) (Set.Icc 0 c.period) :=
  (curve_metric_contDiffOn c θ h).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs, ht⟩)

/-- Inventory `speed-differentiability`: the actual speed agrees on the
spatial domain with its lifted-angle expression and is continuously
differentiable there. -/
lemma lifted_speed_differentiability (c : PlanarMovingCurveSetting)
    (θ : ℝ → ℝ → ℝ) (h : SmoothTangentAngleLift c θ) (t : ℝ) (ht : 0 ≤ t) :
    Set.EqOn (fun s => c.speed (c.curvature s t))
      (fun s => c.speed
        (derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s / curveMetric c s t))
      (Set.Icc 0 c.period) ∧
    ContDiffOn ℝ 1 (fun s => c.speed (c.curvature s t)) (Set.Icc 0 c.period) := by
  have he : Set.EqOn (fun s => c.speed (c.curvature s t))
      (fun s => c.speed (derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s /
        curveMetric c s t)) (Set.Icc 0 c.period) := by
    intro s hs
    apply congrArg c.speed
    change c.curvature s t = _
    rw [(lifted_angle_spatial_frame c θ h s t hs ht).2.2]
    exact (mul_div_cancel_left₀ _ (ne_of_gt (curve_metric_frame c s t hs ht).2.2.2.1)).symm
  refine ⟨he, ?_⟩
  have ha : ContDiffOn ℝ 1 (derivWithin (fun r => θ r t) (Set.Icc 0 c.period))
      (Set.Icc 0 c.period) :=
    (angle_spatial_smooth c θ h t).contDiffOn.derivWithin
      (uniqueDiffOn_Icc c.period_pos) (by norm_num)
  have hq := ha.div (metric_spatial_smooth c θ h t ht)
    (fun s hs => ne_of_gt (curve_metric_frame c s t hs ht).2.2.2.1)
  exact (h.speed_contDiff.comp_contDiffOn hq).congr (fun s hs => he hs)


private lemma ambient_velocity_eq (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    fderiv ℝ (fun p : ℝ × ℝ => c.X p.1 p.2) (s, t) (0, 1) =
      c.speed (c.curvature s t) • c.normal s t := by
  have hd := ((h.position_contDiff.differentiable (by norm_num)) (s, t)).hasFDerivAt
    |>.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  exact (hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)).symm.trans
    (((c.velocity_derivative s t hs ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)).trans
      (c.evolves_by_curvature_speed s t hs ht))

/-- Inventory `tangent-time-identity`: the spatial derivative of the actual
normal velocity, after commuting the position's mixed partial derivatives. -/
lemma tangent_time_from_motion (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    HasDerivWithinAt (c.tangent s)
      ((derivWithin (fun r => c.speed (c.curvature r t)) (Set.Icc 0 c.period) s) •
          c.normal s t -
        (c.speed (c.curvature s t) *
          derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s) •
          ((‖c.tangent s t‖)⁻¹ • c.tangent s t))
      (Set.Ici 0) t := by
  let P := fun p : ℝ × ℝ => c.X p.1 p.2
  let A := fderiv ℝ P
  let B := fderiv ℝ A (s, t)
  have hA : ContDiff ℝ 1 A := h.position_contDiff.fderiv_right (by norm_num)
  have hdA : HasFDerivAt A B (s, t) := (hA.differentiable (by norm_num) (s, t)).hasFDerivAt
  have hdt := hdA.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hds := hdA.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have hT : HasDerivWithinAt (c.tangent s) (B (0, 1) (1, 0)) (Set.Ici 0) t := by
    have hv : HasDerivWithinAt (fun u => A (s, u) (1, 0))
        (B (0, 1) (1, 0)) (Set.Ici 0) t := by
      simpa only [map_zero, add_zero] using
        (hdt.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))).hasDerivWithinAt
    exact hv.congr (fun u hu => (ambient_tangent_eq c θ h s u hs hu).symm)
      (ambient_tangent_eq c θ h s t hs ht).symm
  have hV : HasDerivWithinAt (fun r => c.speed (c.curvature r t) • c.normal r t)
      (B (1, 0) (0, 1)) (Set.Icc 0 c.period) s := by
    have hv : HasDerivWithinAt (fun r => A (r, t) (0, 1))
        (B (1, 0) (0, 1)) (Set.Icc 0 c.period) s := by
      simpa only [map_zero, add_zero] using
        (hds.clm_apply (hasDerivAt_const s ((0, 1) : ℝ × ℝ))).hasDerivWithinAt
    exact hv.congr (fun r hr => (ambient_velocity_eq c θ h r t hr ht).symm)
      (ambient_velocity_eq c θ h s t hs ht).symm
  have hF := ((lifted_speed_differentiability c θ h t ht).2.differentiableOn
    (by norm_num) s hs).hasDerivWithinAt
  have hN := (lifted_angle_spatial_frame c θ h s t hs ht).2.1
  have he := (hF.smul hN).derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs)
    |>.symm.trans (hV.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs))
  have hsym : B (0, 1) (1, 0) = B (1, 0) (0, 1) :=
    second_derivative_symmetric
      (fun p => (h.position_contDiff.differentiable (by norm_num) p).hasFDerivAt)
      hdA (0, 1) (1, 0)
  apply hT.congr_deriv
  rw [hsym, ← he]
  ext i
  simp
  ring


/-- Inventory `temporal-frame-decomposition`: differentiation of `T = g U`
in time, with the supplied lift determining the derivative of `U`. -/
lemma tangent_time_from_frame (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
    HasDerivWithinAt (c.tangent s)
      ((derivWithin (curveMetric c s) (Set.Ici 0) t) •
          ((‖c.tangent s t‖)⁻¹ • c.tangent s t) +
        (curveMetric c s t * derivWithin (θ s) (Set.Ici 0) t) • c.normal s t)
      (Set.Ici 0) t := by
  have hg : ContDiffOn ℝ 1 (curveMetric c s) (Set.Ici 0) :=
    (curve_metric_contDiffOn c θ h).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun u hu => ⟨hs, hu⟩)
  have hdg := (hg.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have ha : ContDiff ℝ 2 (θ s) :=
    h.angle_contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hda : HasDerivWithinAt (θ s) (derivWithin (θ s) (Set.Ici 0) t) (Set.Ici 0) t :=
    (ha.differentiable (by norm_num) t).differentiableWithinAt.hasDerivWithinAt
  have hU := (trig_frame_derivative hda).1
  rw [← normal_eq_lift c θ h s t hs ht] at hU
  have hU' := hU.congr (fun u hu => h.unit_tangent_eq s u hs hu)
    (h.unit_tangent_eq s t hs ht)
  have he (u : ℝ) (hu : 0 ≤ u) : c.tangent s u =
      curveMetric c s u • ((‖c.tangent s u‖)⁻¹ • c.tangent s u) := by
    rw [(curve_metric_frame c s u hs hu).2.2.1, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (c.regular s u hs hu)), one_smul]
  have hd := (hdg.smul hU').congr (fun u hu => he u hu) (he t ht)
  apply hd.congr_deriv
  rw [smul_smul, add_comm]


/-- Inventory `variation-density`: equality of the two densities, continuity,
and genuine interval integrability, before applying integral congruence. -/
lemma lifted_variation_density (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (h : SmoothTangentAngleLift c θ) (t : ℝ) (ht : 0 ≤ t) :
    (∀ s ∈ Set.Icc 0 c.period,
      |c.curvature s t| * curveMetric c s t =
        |derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s|) ∧
    ContinuousOn (fun s => |c.curvature s t| * curveMetric c s t)
      (Set.Icc 0 c.period) ∧
    ContinuousOn (fun s => |derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s|)
      (Set.Icc 0 c.period) ∧
    IntervalIntegrable (fun s => |c.curvature s t| * curveMetric c s t)
      MeasureTheory.volume 0 c.period ∧
    IntervalIntegrable
      (fun s => |derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s|)
      MeasureTheory.volume 0 c.period := by
  have he : ∀ s ∈ Set.Icc 0 c.period,
      |c.curvature s t| * curveMetric c s t =
        |derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s| := by
    intro s hs
    rw [(lifted_angle_spatial_frame c θ h s t hs ht).2.2, abs_mul,
      abs_of_pos (curve_metric_frame c s t hs ht).2.2.2.1, mul_comm]
  have ha : ContDiffOn ℝ 1 (derivWithin (fun r => θ r t) (Set.Icc 0 c.period))
      (Set.Icc 0 c.period) :=
    (angle_spatial_smooth c θ h t).contDiffOn.derivWithin
      (uniqueDiffOn_Icc c.period_pos) (by norm_num)
  have hc := ha.continuousOn.abs
  have hk : ContinuousOn (fun s => |c.curvature s t| * curveMetric c s t)
      (Set.Icc 0 c.period) := hc.congr he
  have hi : Set.uIcc (0 : ℝ) c.period = Set.Icc 0 c.period :=
    Set.uIcc_of_le c.period_pos.le
  have hku : ContinuousOn (fun s => |c.curvature s t| * curveMetric c s t)
      (Set.uIcc 0 c.period) := by rw [hi]; exact hk
  have hcu : ContinuousOn
      (fun s => |derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s|)
      (Set.uIcc 0 c.period) := by rw [hi]; exact hc
  exact ⟨he, hk, hc, hku.intervalIntegrable, hcu.intervalIntegrable⟩


/-- The authorized corrected version of the paper's angle, metric evolution,
angle evolution, and variation identities. The negative metric sign follows
the dependency's left unit normal. This does not assert a global identity for
the literal principal-arctangent `curveAngle`. -/
theorem metric_angle_variation_evolution (c : PlanarMovingCurveSetting)
    (θ : ℝ → ℝ → ℝ) (h : SmoothTangentAngleLift c θ) :
    (∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s =
        curveMetric c s t * c.curvature s t) ∧
    (∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      derivWithin (curveMetric c s) (Set.Ici 0) t =
        -(derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s) *
          c.speed (derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s /
            curveMetric c s t)) ∧
    (∀ s t, s ∈ Set.Icc 0 c.period → 0 ≤ t →
      derivWithin (θ s) (Set.Ici 0) t = (curveMetric c s t)⁻¹ *
        derivWithin (fun r => c.speed
          (derivWithin (fun u => θ u t) (Set.Icc 0 c.period) r / curveMetric c r t))
          (Set.Icc 0 c.period) s) ∧
    (∀ t, 0 ≤ t → frontVariation c t = frontLiftedAngleVariation c θ t) := by
  have hev (s t : ℝ) (hs : s ∈ Set.Icc 0 c.period) (ht : 0 ≤ t) :
      derivWithin (curveMetric c s) (Set.Ici 0) t =
        -derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s *
          c.speed (c.curvature s t) ∧
      derivWithin (θ s) (Set.Ici 0) t = (curveMetric c s t)⁻¹ *
        derivWithin (fun r => c.speed (c.curvature r t)) (Set.Icc 0 c.period) s := by
    let U := (‖c.tangent s t‖)⁻¹ • c.tangent s t
    have hf := curve_metric_frame c s t hs ht
    have hUU : inner ℝ U U = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖U‖ = 1 from hf.2.2.2.2.1, one_pow]
    have hNN : inner ℝ (c.normal s t) (c.normal s t) = 1 := by
      rw [real_inner_self_eq_norm_sq, hf.2.2.2.2.2.1, one_pow]
    have hUN : inner ℝ U (c.normal s t) = 0 := hf.2.2.2.2.2.2
    have hNU : inner ℝ (c.normal s t) U = 0 := by rw [real_inner_comm]; exact hUN
    have he := (tangent_time_from_motion c θ h s t hs ht).derivWithin
      ((uniqueDiffOn_Ici 0) t ht) |>.symm.trans
      ((tangent_time_from_frame c θ h s t hs ht).derivWithin ((uniqueDiffOn_Ici 0) t ht))
    change _ • c.normal s t - _ • U = _ • U + _ • c.normal s t at he
    have hpU := congrArg (fun v => inner ℝ v U) he
    have hpN := congrArg (fun v => inner ℝ v (c.normal s t)) he
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      hUU, hNU, mul_one, mul_zero, add_zero, zero_sub] at hpU
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      hNN, hUN, mul_one, mul_zero, zero_add, sub_zero] at hpN
    refine ⟨by simpa [mul_comm] using hpU.symm, ?_⟩
    calc
      derivWithin (θ s) (Set.Ici 0) t = (curveMetric c s t)⁻¹ *
          (curveMetric c s t * derivWithin (θ s) (Set.Ici 0) t) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hf.2.2.2.1), one_mul]
      _ = _ := by rw [← hpN]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hs ht
    exact (lifted_angle_spatial_frame c θ h s t hs ht).2.2
  · intro s t hs ht
    have hf : c.speed (c.curvature s t) = c.speed
        (derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s / curveMetric c s t) :=
      (lifted_speed_differentiability c θ h t ht).1 hs
    rw [← hf]
    exact (hev s t hs ht).1
  · intro s t hs ht
    have he := (lifted_speed_differentiability c θ h t ht).1
    rw [derivWithin_congr he.symm (he hs).symm]
    exact (hev s t hs ht).2
  · intro t ht
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 c.period := by
      simpa only [Set.uIcc_of_le c.period_pos.le] using hs
    exact (lifted_variation_density c θ h t ht).1 s hs'


end OsherSethian1988
