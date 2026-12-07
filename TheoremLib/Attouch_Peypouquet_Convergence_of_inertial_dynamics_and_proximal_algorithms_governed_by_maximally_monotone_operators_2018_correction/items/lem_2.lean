import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_1
open scoped Pointwise Topology

/-! Lemma 2.3, the strengthened continuous energy inequality. -/

private theorem strengthened_yosida_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (r : ℝ → ℝ) (hr : ∀ t, 0 < r t) (hrc : Continuous r)
    (x : ℝ → H) (hxc : Continuous x) :
    Continuous (fun t => A.yosidaRegularization hA (r t) (hr t) (x t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let Y (u : ℝ) := A.yosidaRegularization hA (r u) (hr u)
  let b := Y t (x t)
  let p := x t - r t • b
  have hb : b ∈ A p := SetValuedOperator.yosida_selection_mem_original_rem6 A hA _ _ _
  have hshift (u : ℝ) : Y u (p + r u • b) = b := by
    have hp : p ∈ (r u • A).resolvent (p + r u • b) := by
      rw [SetValuedOperator.mem_resolvent_smul_iff, SetValuedOperator.identityAddScaled]
      exact ⟨b, hb, rfl⟩
    have hmem : b ∈ paperYosidaApproximation A (r u) (hr u) (p + r u • b) :=
      ⟨p, hp, by abel⟩
    rw [paperYosidaApproximation_eq_foundation A hA] at hmem
    simp only [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hbound (u : ℝ) : ‖Y u (x u) - b‖ ≤ (1 / r u) * ‖x u - (p + r u • b)‖ := by
    calc
      ‖Y u (x u) - b‖ = ‖Y u (x u) - Y u (p + r u • b)‖ := by rw [hshift]
      _ ≤ (1 / r u) * ‖x u - (p + r u • b)‖ :=
        (SetValuedOperator.yosidaRegularization_properties A hA (r u) (hr u)).2.1 _ _
  have hc : ContinuousAt (fun u => (1 / r u) * ‖x u - (p + r u • b)‖) t := by
    exact (continuousAt_const.div hrc.continuousAt (hr t).ne').mul
      (hxc.continuousAt.sub (continuousAt_const.add (hrc.continuousAt.smul
        continuousAt_const))).norm
  have hzero : x t - (p + r t • b) = 0 := by dsimp [p]; abel
  change Filter.Tendsto (fun u => Y u (x u)) (𝓝 t) (𝓝 b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun u => norm_nonneg _) hbound
  simpa only [hzero, norm_zero, mul_zero] using hc.tendsto

private theorem strengthened_velocity_derivative
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (x F : ℝ → H) (alpha t0 : ℝ) (ht0 : 0 < t0)
    (hx : DifferentiableOn ℝ x (Set.Ici t0)) (hF : ContinuousOn F (Set.Ici t0))
    (hode : ∀ t > t0, HasDerivWithinAt (derivWithin x (Set.Ici t0))
      (-((alpha / t) • derivWithin x (Set.Ici t0) t + F t)) (Set.Ici t0) t) :
    ∀ t ≥ t0, HasDerivWithinAt (derivWithin x (Set.Ici t0))
      (-((alpha / t) • derivWithin x (Set.Ici t0) t + F t)) (Set.Ici t0) t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht
  swap
  · exact hode t ht
  let v := derivWithin x (Set.Ici t0)
  let c (u : ℝ) := alpha / u
  let d (u : ℝ) := -alpha / u ^ 2
  have hcDeriv (u : ℝ) (hu : 0 < u) : HasDerivAt c (d u) u := by
    convert (hasDerivAt_const u alpha).div (hasDerivAt_id u) hu.ne' using 1 <;> simp [d]
  let g (u : ℝ) := d u • x u - F u
  have hd : ContinuousOn d (Set.Ici t0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun u hu => pow_ne_zero _ (ht0.trans_le hu).ne')
  have hg : ContinuousOn g (Set.Ici t0) := (hd.smul hx.continuousOn).sub hF
  let clamp (u : ℝ) := max t0 u
  have hclamp : Continuous clamp := continuous_const.max continuous_id
  have hclamp_mem (u : ℝ) : clamp u ∈ Set.Ici t0 := Set.mem_Ici.mpr (le_max_left _ _)
  have hclamp_eq (u : ℝ) (hu : t0 ≤ u) : clamp u = u := max_eq_right hu
  let G (u : ℝ) := g (clamp u)
  have hG : Continuous G := hg.comp_continuous hclamp hclamp_mem
  let P (u : ℝ) := ∫ q in t0..u, G q
  have hP (u : ℝ) : HasDerivAt P (G u) u :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hxDeriv (u : ℝ) (hu : t0 < u) : HasDerivAt x (v u) u :=
    (hx u hu.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hu)
  let w (u : ℝ) := v u + c u • x u
  have hw (u : ℝ) (hu : t0 < u) : HasDerivAt w (G u) u := by
    have hv := (hode u hu).hasDerivAt (Ici_mem_nhds hu)
    rw [show G u = g u from congrArg g (hclamp_eq u hu.le)]
    convert hv.add ((hcDeriv u (ht0.trans hu)).smul (hxDeriv u hu)) using 1
    dsimp [g, c, v]
    abel
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_eq_add_of_deriv_eq (convex_Ioi t0).isPreconnected
    (fun u hu => (hw u hu).differentiableAt.differentiableWithinAt)
    (fun u _ => (hP u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hw u hu).deriv.trans (hP u).deriv.symm)
  let V (u : ℝ) := P u + C - c u • x u
  have hvV (u : ℝ) (hu : t0 < u) : v u = V u := by
    have he := hC hu
    change v u + c u • x u = P u + C at he
    change v u = P u + C - c u • x u
    rw [← he]
    abel
  have hc : ContinuousOn c (Set.Ici t0) :=
    continuousOn_const.div continuous_id.continuousOn (fun u hu => (ht0.trans_le hu).ne')
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun u => (hP u).continuousAt
  have hV : ContinuousOn V (Set.Ici t0) :=
    (hPc.continuousOn.add continuousOn_const).sub (hc.smul hx.continuousOn)
  let Vext (u : ℝ) := V (clamp u)
  have hVext : Continuous Vext := hV.comp_continuous hclamp hclamp_mem
  have hxFTC : Set.EqOn (fun u => x t0 + ∫ q in t0..u, Vext q) x (Set.Ici t0) := by
    intro u hu
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      (hx.continuousOn.mono (fun _ h => h.1))
      (fun q hq => by
        rw [show Vext q = V q from congrArg V (hclamp_eq q hq.1.le), ← hvV q hq.1]
        exact hxDeriv q hq.1)
      (hVext.intervalIntegrable t0 u)
    change x t0 + (∫ q in t0..u, Vext q) = x u
    rw [he]
    abel
  have hV0 : V t0 = v t0 := by
    have hi := intervalIntegral.integral_hasDerivAt_right (a := t0) (b := t0)
      (hVext.intervalIntegrable t0 t0) hVext.stronglyMeasurable.stronglyMeasurableAtFilter
      hVext.continuousAt
    have he := ((hi.const_add (x t0)).hasDerivWithinAt.congr
      (fun u hu => (hxFTC hu).symm) (hxFTC Set.self_mem_Ici).symm).derivWithin
        (uniqueDiffWithinAt_Ici t0)
    have hVext0 : Vext t0 = V t0 := congrArg V (hclamp_eq t0 le_rfl)
    change v t0 = Vext t0 at he
    exact hVext0.symm.trans he.symm
  have hVder : HasDerivWithinAt V (G t0 - (c t0 • v t0 + d t0 • x t0))
      (Set.Ici t0) t0 := ((hP t0).add_const C).hasDerivWithinAt.sub
    ((hcDeriv t0 ht0).hasDerivWithinAt.smul
      ((hx t0 Set.self_mem_Ici).hasDerivWithinAt))
  have hveq : Set.EqOn v V (Set.Ici t0) := by
    intro u hu
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hu) with rfl | hlt
    · exact hV0.symm
    · exact hvV u hlt
  have hvalue : G t0 - (c t0 • v t0 + d t0 • x t0) = -(c t0 • v t0 + F t0) := by
    rw [show G t0 = g t0 from congrArg g (hclamp_eq t0 le_rfl)]
    dsimp [g]
    abel
  rw [hvalue] at hVder
  exact hVder.congr (fun u hu => hveq hu) hV0.symm

private theorem scaled_acceleration_velocity_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (lambda alpha t : ℝ) (ht : t ≠ 0) (a v : H) :
    lambda * ‖a + (alpha / t) • v‖ ^ 2 =
      lambda * ‖a‖ ^ 2 + (alpha * lambda / t) * (2 * inner ℝ v a) +
        (lambda * alpha ^ 2 / t ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [ht]

set_option maxHeartbeats 600000 in
theorem strengthened_anchor_energy_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x : ℝ → H) (lambda : ℝ → ℝ) (alpha epsilon t0 : ℝ) (z : H)
    (ht0 : 0 < t0) (_hepsilon : 0 < epsilon)
    (hz : z ∈ zeroSet A)
    (hparameter : ∀ t ≥ t0, 1 + epsilon ≤ lambda t * alpha ^ 2 / t ^ 2)
    (hlambda : ∀ t ≥ t0, 0 < lambda t)
    (hlambda_cont : ContinuousOn lambda (Set.Ici t0))
    (hx : DifferentiableOn ℝ x (Set.Ici t0))
    (equation12 : ∀ t (ht : t0 < t),
      HasDerivWithinAt (derivWithin x (Set.Ici t0))
        (-((alpha / t) • derivWithin x (Set.Ici t0) t +
          A.yosidaRegularization hA (lambda t) (hlambda t ht.le) (x t))) (Set.Ici t0) t) :
    let D := Set.Ici t0
    let v := derivWithin x D
    let h := fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2
    ∀ t ≥ t0, derivWithin (derivWithin h D) D t +
      (alpha / t) * derivWithin h D t + epsilon * ‖v t‖ ^ 2 +
      (alpha * lambda t / t) * derivWithin (fun s => ‖v s‖ ^ 2) D t +
      lambda t * ‖derivWithin v D t‖ ^ 2 ≤ 0 := by
  dsimp only
  let D := Set.Ici t0
  let v := derivWithin x D
  let h (s : ℝ) := (1 / 2 : ℝ) * ‖x s - z‖ ^ 2
  let r (s : ℝ) := lambda (max t0 s)
  let xt (s : ℝ) := x (max t0 s)
  have hr (s : ℝ) : 0 < r s := hlambda _ (le_max_left _ _)
  have hclamp : Continuous (fun s : ℝ => max t0 s) := continuous_const.max continuous_id
  let F (s : ℝ) := A.yosidaRegularization hA (r s) (hr s) (xt s)
  have hF : Continuous F := strengthened_yosida_continuous A hA r hr
    (hlambda_cont.comp_continuous hclamp (fun _ => Set.mem_Ici.mpr (le_max_left _ _))) xt
    (hx.continuousOn.comp_continuous hclamp (fun _ => Set.mem_Ici.mpr (le_max_left _ _)))
  have hFeq (s : ℝ) (hs : t0 ≤ s) :
      F s = A.yosidaRegularization hA (lambda s) (hlambda s hs) (x s) := by
    let Y (q : Set.Ici t0) := A.yosidaRegularization hA (lambda q) (hlambda q q.property) (x q)
    exact congrArg Y (Subtype.ext (max_eq_right hs) :
      (⟨max t0 s, le_max_left t0 s⟩ : Set.Ici t0) = ⟨s, hs⟩)
  intro t ht
  have hv := strengthened_velocity_derivative x F alpha t0 ht0 hx hF.continuousOn
    (fun s hs => by rw [hFeq s hs.le]; exact equation12 s hs) t ht
  have hderiv := hv.derivWithin (uniqueDiffOn_Ici t0 t ht)
  have hF_neg : F t = -(derivWithin v D t + (alpha / t) • v t) := by
    rw [hderiv]
    abel
  have h14 := anchor_energy_inequality A hA x lambda alpha t0 z ht0 hz
    hlambda hlambda_cont hx equation12 t ht
  change derivWithin (derivWithin h D) D t + (alpha / t) * derivWithin h D t +
    lambda t * ‖A.yosidaRegularization hA (lambda t) (hlambda t ht) (x t)‖ ^ 2 ≤ ‖v t‖ ^ 2 at h14
  rw [← hFeq t ht, hF_neg, norm_neg] at h14
  have hvel : derivWithin (fun s => ‖v s‖ ^ 2) D t =
      2 * inner ℝ (v t) (derivWithin v D t) := by
    rw [hderiv]
    exact hv.norm_sq.derivWithin (uniqueDiffOn_Ici t0 t ht)
  rw [scaled_acceleration_velocity_square (lambda t) alpha t (ht0.trans_le ht).ne', ← hvel] at h14
  have hcoef : epsilon ≤ lambda t * alpha ^ 2 / t ^ 2 - 1 := by
    linarith [hparameter t ht]
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖v t‖)
  change derivWithin (derivWithin h D) D t + (alpha / t) * derivWithin h D t +
    epsilon * ‖v t‖ ^ 2 + (alpha * lambda t / t) * derivWithin (fun s => ‖v s‖ ^ 2) D t +
    lambda t * ‖derivWithin v D t‖ ^ 2 ≤ 0
  linarith
