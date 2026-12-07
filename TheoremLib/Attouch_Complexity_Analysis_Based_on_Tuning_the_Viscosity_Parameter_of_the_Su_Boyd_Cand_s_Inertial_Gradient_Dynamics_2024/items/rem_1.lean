import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.thm_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_thm_3

namespace AttouchComplexity

open scoped NNReal

/-- The positive square-root time substitution in Remark 1 preserves the proposed
rate propositions. Its inverse is `t ↦ t ^ 2 / c` on the nonnegative tail;
no regularity of `g` or assertion of either rate is required. -/
private theorem positive_time_change_isBigO_iff
    (g : ℝ → ℝ) (c : ℝ) (hc : 0 < c) :
    Asymptotics.IsBigO Filter.atTop
        (fun s : ℝ => g (Real.sqrt (c * s)))
        (fun s : ℝ => 1 / s) ↔
      Asymptotics.IsBigO Filter.atTop g
        (fun t : ℝ => 1 / t ^ 2) := by
  have hquad : Filter.Tendsto (fun t : ℝ => t ^ 2 / c)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hc (Filter.tendsto_pow_atTop (by decide))
  have hlinear : Filter.Tendsto (fun s : ℝ => c * s)
      Filter.atTop Filter.atTop := by
    simpa only [mul_comm] using
      (Filter.Tendsto.atTop_mul_const hc
        (Filter.tendsto_id : Filter.Tendsto (fun s : ℝ => s)
          Filter.atTop Filter.atTop))
  constructor
  · intro h
    have hcomp := h.comp_tendsto hquad
    have hbound : Asymptotics.IsBigO Filter.atTop g
        (fun t : ℝ => c * (1 / t ^ 2)) := by
      apply hcomp.congr'
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp only [Function.comp_def]
        rw [mul_div_cancel₀ _ (ne_of_gt hc), Real.sqrt_sq ht]
      · exact Filter.Eventually.of_forall (fun t => by
          simp [div_eq_mul_inv, mul_comm])
    exact (Asymptotics.isBigO_const_mul_right_iff (ne_of_gt hc)).mp hbound
  · intro h
    have hcomp := h.comp_tendsto (Real.tendsto_sqrt_atTop.comp hlinear)
    have hbound : Asymptotics.IsBigO Filter.atTop
        (fun s : ℝ => g (Real.sqrt (c * s)))
        (fun s : ℝ => (1 / c) * (1 / s)) := by
      apply hcomp.congr'
      · exact Filter.Eventually.of_forall (fun _ => rfl)
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
        dsimp only [Function.comp_def]
        rw [Real.sq_sqrt (mul_nonneg (le_of_lt hc) hs)]
        simp [div_eq_mul_inv, mul_comm]
    exact (Asymptotics.isBigO_const_mul_right_iff
      (one_div_ne_zero (ne_of_gt hc))).mp hbound

/-- The two proposed rates in Remark 1, represented as propositions rather than
proofs. No fixed-parameter long-time rate is inferred from compact-time limits. -/
structure ApproximateAVDRateSuggestion where
  rescaledInverseTime : {alpha : ℝ // 3 ≤ alpha} → Prop
  originalInverseSquare : {alpha : ℝ // 3 ≤ alpha} → Prop

/-- Explicit meanings of the two rate propositions suggested by the source.
The `suggestion` records their content and does not assert either proposition. -/
noncomputable def approximateAVDRateSuggestion {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : AVDProblem H) (x : ℝ → ℝ → H) : ApproximateAVDRateSuggestion :=
  { rescaledInverseTime := fun alpha =>
      Asymptotics.IsBigO Filter.atTop
        (fun s : ℝ => P.f (rescaledTrajectory (x alpha) alpha s) - sInf (Set.range P.f))
        (fun s : ℝ => 1 / s)
    originalInverseSquare := fun alpha =>
      Asymptotics.IsBigO Filter.atTop
        (fun t : ℝ => P.f (x alpha t) - sInf (Set.range P.f))
        (fun t : ℝ => 1 / t ^ 2) }

/-- User-authorized interpretation of Remark 1 (2026-11-24): retain the proposed
rates as specification data, and prove the time-change equivalence between them.
The objective estimate for the limiting flow is conditional on convexity; the
bounded-time approximation itself retains the nonconvex standing assumptions.
Neither proposed long-time AVD rate is asserted by this theorem. -/
theorem remark_one_approximate_avd_rates {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (S : Set H) (t0 : ℝ) (x0 x1 : H)
    (x v a : ℝ → ℝ → H)
    (hf : ContDiff ℝ 1 P.f)
    (hgrad_lipschitz : ∀ s : Set H, Bornology.IsBounded s →
      ∃ K : ℝ≥0, LipschitzOnWith K P.grad s)
    (hbelow : BddBelow (Set.range P.f))
    (hS : S.Nonempty)
    (hmin : ∀ z, z ∈ S ↔ P.f z = sInf (Set.range P.f))
    (hsol : ∀ alpha : ℝ, 0 < alpha →
      IsAVDTrajectory P alpha t0 (x alpha) (v alpha) (a alpha) ∧
      x alpha t0 = x0 ∧ v alpha t0 = x1)
    (y vy : ℝ → H) (hflow : IsSteepestDescentTrajectory P x0 y vy) :
    let suggestion := approximateAVDRateSuggestion P x
    (∀ T : ℝ, 0 < T →
      TendstoUniformlyOn
        (fun alpha : ℝ => extendedRescaledTrajectory x0 alpha t0
          (rescaledTrajectory (x alpha) alpha))
        y Filter.atTop (Set.Icc (0 : ℝ) T)) ∧
    (∀ alpha : {alpha : ℝ // 3 ≤ alpha},
      suggestion.rescaledInverseTime alpha ↔ suggestion.originalInverseSquare alpha) ∧
    (ConvexOn ℝ Set.univ P.f →
      ∀ s : ℝ, 0 < s → P.f (y s) - sInf (Set.range P.f) ≤
        Metric.infDist x0 S ^ 2 / (2 * s)) := by
  dsimp only
  have hexists : ∃ z : H, IsMinOn P.f Set.univ z := by
    obtain ⟨z, hz⟩ := hS
    refine ⟨z, ?_⟩
    intro w hw
    rw [(hmin z).mp hz]
    exact csInf_le hbelow ⟨w, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hconv := AttouchComplexity.rescaled_avd_converges_to_steepest_descent
      P t0 x0 x1 x v a hf hgrad_lipschitz hbelow hexists hsol y vy hflow T hT ε hε
    filter_upwards [hconv] with alpha halpha
    intro s hs
    rw [dist_comm, dist_eq_norm]
    exact halpha s hs
  · intro alpha
    have hc : 0 < 2 * ((alpha : ℝ) + 1) := by
      have ha := alpha.property
      linarith
    exact positive_time_change_isBigO_iff
      (fun t : ℝ => P.f (x alpha t) - sInf (Set.range P.f))
      (2 * ((alpha : ℝ) + 1)) hc
  · intro hconvex
    rename_i normedGroup normedSpace innerSpace finiteDim completeSpace
    have hspaces : ∀ n1 n2 : NormedSpace ℝ H, n1 = n2 := by
      intro n1 n2
      apply NormedSpace.ext
      funext c z
      exact @map_real_smul H _ n1.toModule _ (by infer_instance)
        H _ n2.toModule _ (by infer_instance) _ (H →+ H) _ _
        (AddMonoidHom.id H) continuous_id c z
    have hspace := hspaces normedSpace innerSpace.toNormedSpace
    cases hspace
    exact AttouchComplexity.gradient_flow_value_estimate
      P S x0 y vy hS hmin hbelow hconvex hflow

/-- Remark 1: the rescaling converts an `O(1/s)` value estimate into an `O(1/t²)` estimate. -/
theorem rescaling_rate_transfer {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : AVDProblem H) (x : ℝ → H) (α K : ℝ) (hα : -1 < α) (_hK : 0 ≤ K)
    (hrate : ∀ s, 0 < s → P.f (rescaledTrajectory x α s) - sInf (Set.range P.f) ≤ K / s) :
    ∀ t, 0 < t → P.f (x t) - sInf (Set.range P.f) ≤ 2 * K * (α + 1) / t ^ 2 := by
  intro t ht
  have hα1 : 0 < α + 1 := by
    linarith
  let s : ℝ := t ^ 2 / (2 * (α + 1))
  have hs : 0 < s := by
    dsimp [s]
    positivity
  have hclock : Real.sqrt (2 * (α + 1) * s) = t := by
    dsimp [s]
    have hins : 2 * (α + 1) * (t ^ 2 / (2 * (α + 1))) = t ^ 2 := by
      field_simp [hα1.ne']
    rw [hins, Real.sqrt_sq_eq_abs, abs_of_pos ht]
  have h := hrate s hs
  rw [rescaledTrajectory, hclock] at h
  convert h using 1
  dsimp [s]
  field_simp [hα1.ne', ne_of_gt ht]

end AttouchComplexity
