import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_3
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.prop_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_3
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_8
open MeasureTheory

private abbrev DampedPhase (H : Type*) := WithLp 2 (H × H)

private noncomputable def phaseEnergy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (lam : ℝ) (q : DampedPhase H) : ℝ :=
  ‖q.snd‖ ^ 2 / 2 + f q.fst + lam * inner ℝ (gradient f q.fst) q.snd

private noncomputable def phaseField {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f φ : H → ℝ) (q : DampedPhase H) : DampedPhase H :=
  WithLp.toLp 2 (-q.snd, gradient φ q.snd + gradient f q.fst)

/-- The gradient of the deformed energy, using the adjoint of the objective's gradient derivative. -/
private theorem phase_energy_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf : ContDiff ℝ 2 f)
    (lam : ℝ) (q : DampedPhase H) :
    gradient (phaseEnergy f lam) q =
      WithLp.toLp 2 (gradient f q.fst +
        lam • (fderiv ℝ (gradient f) q.fst).adjoint q.snd, q.snd + lam • gradient f q.fst) := by
  let pos : DampedPhase H →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
  let vel : DampedPhase H →L[ℝ] H :=
    (ContinuousLinearMap.snd ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
  have hf' := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hg' : Differentiable ℝ (gradient f) := by
    have hf_succ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
      norm_num
      exact hf
    have hder := (contDiff_succ_iff_fderiv.mp hf_succ).2.2
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
      (hder.differentiable (by norm_num))
  have hpos : HasFDerivAt (fun y : DampedPhase H => y.fst) pos q := pos.hasFDerivAt
  have hvel : HasFDerivAt (fun y : DampedPhase H => y.snd) vel q := vel.hasFDerivAt
  have hkin := (hvel.norm_sq).mul_const (2 : ℝ)⁻¹
  have hpot := (hf' q.fst).hasGradientAt.hasFDerivAt.comp q hpos
  have hg := (hg' q.fst).hasFDerivAt.comp q hpos
  have hmix := HasFDerivAt.const_mul (hg.inner ℝ hvel) lam
  have hsum := (hkin.add hpot).add hmix
  apply HasGradientAt.gradient
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hsum using 1
  ext w
  have hposw : w.ofLp.1 = pos w := rfl
  have hvelw : w.ofLp.2 = vel w := rfl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
    inner_add_left, real_inner_smul_left, innerSL_apply_apply, fderivInnerCLM_apply,
    Function.comp_apply, two_nsmul, hposw, hvelw]
  rw [ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm (fderiv ℝ (gradient f) q.fst (pos w)) q.snd]
  ring

private theorem damping_subgradient_eq_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hdφ : Differentiable ℝ φ)
    {u w : H} (hw : w ∈ ERealFunction.subdifferential (fun z ↦ (φ z : EReal)) u) :
    w = gradient φ u := by
  apply ext_inner_right ℝ
  intro e
  have hline : HasDerivAt (fun s : ℝ => φ (u + s • e))
      (inner ℝ (gradient φ u) e) 0 := by
    have harg : HasDerivAt (fun s : ℝ => u + s • e) e 0 := by
      simpa only [Pi.add_def, id_eq, one_smul, zero_add] using
        (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const e)
    have hφu : HasFDerivAt φ (InnerProductSpace.toDual ℝ H (gradient φ u)) (u + (0 : ℝ) • e) := by
      simpa using (hdφ u).hasGradientAt.hasFDerivAt
    simpa only [InnerProductSpace.toDual_apply_apply, Function.comp_def] using
      hφu.comp_hasDerivAt 0 harg
  let g : ℝ → ℝ := fun s => φ (u + s • e) - s * inner ℝ w e
  have hmin : IsMinOn g Set.univ 0 := by
    apply isMinOn_univ_iff.mpr
    intro s
    have hs := (ERealFunction.mem_subdifferential_iff _ _ _).mp hw (u + s • e)
    change (inner ℝ (u + s • e - u) w : EReal) + (φ u : EReal) ≤
      (φ (u + s • e) : EReal) at hs
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_comm w e,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
    dsimp [g]
    simp only [zero_smul, add_zero, zero_mul, sub_zero]
    linarith only [hs]
  have hd : HasDerivAt g (inner ℝ (gradient φ u) e - inner ℝ w e) 0 := by
    simpa [g, id] using hline.sub ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ w e))
  have hzero := (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hd
  linarith only [hzero]

/-- In finite dimension, bounded subgradients and the supporting inequalities
identify every subsequential limit with the gradient at the limit point. -/
private theorem continuous_damping_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
    {φ : H → ℝ} (hφ : IsDampingPotential φ) (hdφ : Differentiable ℝ φ) :
    Continuous (gradient φ) := by
  have hsub (u : H) :
      gradient φ u ∈ ERealFunction.subdifferential (fun y ↦ (φ y : EReal)) u := by
    obtain ⟨M, hM⟩ := hφ.2.2.2.2 (‖u‖ + 1) (by positivity)
    obtain ⟨w, hw, _, _⟩ := hM u (by linarith)
    rwa [damping_subgradient_eq_gradient hdφ hw] at hw
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  apply Filter.tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hs) 1 one_pos
  obtain ⟨M, hM⟩ := hφ.2.2.2.2 (‖u‖ + 1) (by positivity)
  have hbounded (n : ℕ) : gradient φ (s (n + N)) ∈ Metric.closedBall (0 : H) M := by
    have hd := hN (n + N) (by omega)
    rw [dist_eq_norm] at hd
    have hu : ‖s (n + N)‖ ≤ ‖u‖ + 1 := by
      have hb' := norm_add_le (s (n + N) - u) u
      rw [sub_add_cancel] at hb'
      linarith only [hb', hd]
    obtain ⟨w, hw, _, hwM⟩ := hM _ hu
    rw [Metric.mem_closedBall, dist_zero_right, ← damping_subgradient_eq_gradient hdφ hw]
    exact hwM
  obtain ⟨w, _, σ, hσ, hw⟩ := (isCompact_closedBall (0 : H) M).tendsto_subseq hbounded
  let m : ℕ → ℕ := fun n ↦ σ n + N
  have hm : Filter.Tendsto m Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat N |>.comp hσ.tendsto_atTop
  have hsm := hs.comp hm
  have hwsub : w ∈ ERealFunction.subdifferential (fun y ↦ (φ y : EReal)) u := by
    apply (ERealFunction.mem_subdifferential_iff _ _ _).mpr
    intro y
    change (inner ℝ (y - u) w : EReal) + (φ u : EReal) ≤ (φ y : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hlim : Filter.Tendsto (fun n ↦ inner ℝ (y - s (m n)) (gradient φ (s (m n))) +
        φ (s (m n))) Filter.atTop (nhds (inner ℝ (y - u) w + φ u)) :=
      ((tendsto_const_nhds.sub hsm).inner hw).add (hdφ.continuous.continuousAt.tendsto.comp hsm)
    apply le_of_tendsto hlim
    exact Filter.Eventually.of_forall fun n ↦ by
      have h := (ERealFunction.mem_subdifferential_iff _ _ _).mp (hsub (s (m n))) y
      change (inner ℝ (y - s (m n)) (gradient φ (s (m n))) : EReal) +
        (φ (s (m n)) : EReal) ≤ (φ y : EReal) at h
      rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact ⟨m, damping_subgradient_eq_gradient hdφ hwsub ▸ hw⟩

/-- Integrating the continuous acceleration gives a differentiable extension
of the strong solution, including its position and velocity. -/
private theorem extend_damped_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x v b : ℝ → H}
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hb : Continuous b)
    (hvLip : ∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (b t) t) :
    ∃ X V : ℝ → H, (∀ t, HasDerivAt X (V t) t) ∧ (∀ t, HasDerivAt V (b t) t) ∧
      (∀ t, 0 ≤ t → X t = x t) ∧ (∀ t, 0 ≤ t → V t = v t) := by
  let V : ℝ → H := fun t ↦ v 0 + ∫ s in 0..t, b s
  have hV (t : ℝ) : HasDerivAt V (b t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hb.intervalIntegrable 0 t)
      hb.aestronglyMeasurable.stronglyMeasurableAtFilter hb.continuousAt).const_add (v 0)
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun t ↦ (hV t).continuousAt
  let X : ℝ → H := fun t ↦ x 0 + ∫ s in 0..t, V s
  have hX (t : ℝ) : HasDerivAt X (V t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hVc.intervalIntegrable 0 t)
      hVc.aestronglyMeasurable.stronglyMeasurableAtFilter hVc.continuousAt).const_add (x 0)
  have hVeq (t : ℝ) (ht : 0 ≤ t) : V t = v t := by
    rcases eq_or_lt_of_le ht with rfl | ht'
    · simp [V]
    apply ext_inner_left ℝ
    intro d
    let L : H →L[ℝ] ℝ := innerSL ℝ d
    let g : ℝ → ℝ := L ∘ v
    obtain ⟨K, hK⟩ := hvLip t ht'
    have hLip : LipschitzOnWith (‖L‖₊ * K) g (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact L.lipschitz.comp_lipschitzOnWith hK
    have hAC := hLip.absolutelyContinuousOnInterval
    have hd : deriv g =ᵐ[volume.restrict (Set.Ioc 0 t)] fun s ↦ L (b s) := by
      have hmono : volume.restrict (Set.Ioc 0 t) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
        Measure.restrict_mono (fun _ hs ↦ hs.1) le_rfl
      filter_upwards [hae.filter_mono (ae_mono hmono)] with s hs
      exact (L.hasFDerivAt.comp_hasDerivAt s hs).deriv
    have hint := intervalIntegral.integral_congr_ae_restrict
      (by rwa [Set.uIoc_of_le ht] : deriv g =ᵐ[volume.restrict (Set.uIoc 0 t)]
        fun s ↦ L (b s))
    rw [hAC.integral_deriv_eq_sub, L.intervalIntegral_comp_comm (hb.intervalIntegrable 0 t)] at hint
    change L (V t) = g t
    rw [show V t = v 0 + ∫ s in 0..t, b s from rfl, map_add, ← hint]
    dsimp [g]
    ring
  refine ⟨X, V, hX, hV, ?_, hVeq⟩
  intro t ht
  have hxc : ContinuousOn x (Set.Ici 0) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hint : (∫ s in 0..t, V s) = x t - x 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
      (hxc.mono fun _ hs ↦ hs.1) _ (hVc.intervalIntegrable 0 t)
    intro s hs
    rw [hVeq s hs.1.le]
    exact (hx s hs.1.le).mono fun _ hr ↦ hs.1.le.trans hr.le
  dsimp [X]
  rw [hint, add_sub_cancel]

private theorem damping_supports_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : IsDampingPotential φ)
    (hdφ : Differentiable ℝ φ) (u : H) : φ u ≤ inner ℝ u (gradient φ u) := by
  obtain ⟨M, hM⟩ := hφ.2.2.2.2 (‖u‖ + 1) (by positivity)
  obtain ⟨w, hw, _, _⟩ := hM u (by linarith)
  have hs := (ERealFunction.mem_subdifferential_iff _ _ _).mp hw 0
  change (inner ℝ (0 - u) w : EReal) + (φ u : EReal) ≤ (φ 0 : EReal) at hs
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hφ.2.2.2.1, zero_sub, inner_neg_left,
    damping_subgradient_eq_gradient hdφ hw] at hs
  linarith only [hs]

/-- The coercive lower bound in the phase angle estimate. Here `w` is the Hessian
action on the velocity, `g` the objective gradient, and `d` the damping gradient. -/
private theorem phase_angle_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u g d w : H) (lam γ δ M : ℝ)
    (hlam : 0 < lam) (hd : ‖d‖ ≤ δ * ‖u‖)
    (hwu : ‖w‖ ≤ M * ‖u‖) (hcoercive : γ * ‖u‖ ^ 2 ≤ inner ℝ u d) :
    (γ - lam * (M + δ ^ 2 / 2)) * ‖u‖ ^ 2 + lam / 2 * ‖g‖ ^ 2 ≤
      inner ℝ (WithLp.toLp 2 (g + lam • w, u + lam • g) : DampedPhase H)
        (WithLp.toLp 2 (-u, d + g)) := by
  have hw : inner ℝ w u ≤ M * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖w‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ (M * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hwu (norm_nonneg u)
      _ = _ := by ring
  have hmix : -inner ℝ g d ≤ (‖g‖ ^ 2 + δ ^ 2 * ‖u‖ ^ 2) / 2 := by
    have hcs : -inner ℝ g d ≤ ‖g‖ * (δ * ‖u‖) :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg g)))
    nlinarith only [hcs, sq_nonneg (‖g‖ - δ * ‖u‖)]
  change _ ≤ inner ℝ (g + lam • w) (-u) + inner ℝ (u + lam • g) (d + g)
  rw [inner_neg_right, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith only [hcoercive, real_inner_comm u g,
    mul_le_mul_of_nonneg_left hw hlam.le, mul_le_mul_of_nonneg_left hmix hlam.le]

private theorem phase_norm_le_sum {H : Type*} [NormedAddCommGroup H] (u w : H) :
    ‖WithLp.toLp 2 (u, w)‖ ≤ ‖u‖ + ‖w‖ := by
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖u‖ ^ 2 + ‖w‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2
  nlinarith only [mul_nonneg (norm_nonneg u) (norm_nonneg w)]

private theorem phase_angle_and_rest {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f φ : H → ℝ}
    (hf : ContDiff ℝ 2 f) (hφ : IsDampingPotential φ) (hdφ : Differentiable ℝ φ)
    (Γ : Set (DampedPhase H)) (lam γ δ M : ℝ)
    (hlam : 0 < lam) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hsmall : lam * (M + δ ^ 2 / 2) < γ)
    (hlocal : ∀ q ∈ Γ, γ * ‖q.snd‖ ^ 2 ≤ φ q.snd ∧
      ‖gradient φ q.snd‖ ≤ δ * ‖q.snd‖)
    (hHess : ∀ q ∈ Γ, ‖(fderiv ℝ (gradient f) q.fst).adjoint q.snd‖ ≤ M * ‖q.snd‖)
    (hzero : gradient φ 0 = 0) :
    ∃ α : ℝ, 0 < α ∧
      (∀ q ∈ Γ, α * ‖gradient (phaseEnergy f lam) q‖ * ‖phaseField f φ q‖ ≤
        inner ℝ (gradient (phaseEnergy f lam) q) (phaseField f φ q)) ∧
      ∀ q ∈ Γ, gradient (phaseEnergy f lam) q = 0 ↔ phaseField f φ q = 0 := by
  let A := min (γ - lam * (M + δ ^ 2 / 2)) (lam / 2)
  let B := 1 + lam * (M + 1)
  let K := 2 * B * (1 + δ)
  have hA : 0 < A := lt_min (sub_pos.mpr hsmall) (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hlower (q : DampedPhase H) (hq : q ∈ Γ) :
      A * (‖q.snd‖ ^ 2 + ‖gradient f q.fst‖ ^ 2) ≤
        inner ℝ (gradient (phaseEnergy f lam) q) (phaseField f φ q) := by
    have hu := (hlocal q hq).1.trans (damping_supports_energy hφ hdφ q.snd)
    have hbound := phase_angle_lower_bound q.snd (gradient f q.fst) (gradient φ q.snd)
      ((fderiv ℝ (gradient f) q.fst).adjoint q.snd) lam γ δ M hlam (hlocal q hq).2
      (hHess q hq) hu
    rw [phase_energy_gradient hf, phaseField]
    exact (by
      have hh₁ := mul_le_mul_of_nonneg_right
        (min_le_left (γ - lam * (M + δ ^ 2 / 2)) (lam / 2)) (sq_nonneg ‖q.snd‖)
      have hh₂ := mul_le_mul_of_nonneg_right
        (min_le_right (γ - lam * (M + δ ^ 2 / 2)) (lam / 2)) (sq_nonneg ‖gradient f q.fst‖)
      simpa only [A, mul_add] using add_le_add hh₁ hh₂ : _ ≤ _).trans hbound
  refine ⟨A / K, div_pos hA hK, ?_, ?_⟩
  · intro q hq
    let u := q.snd
    let g := gradient f q.fst
    let d := gradient φ q.snd
    let w := (fderiv ℝ (gradient f) q.fst).adjoint q.snd
    have hnormGrad : ‖gradient (phaseEnergy f lam) q‖ ≤ B * (‖u‖ + ‖g‖) := by
      rw [phase_energy_gradient hf]
      change ‖WithLp.toLp 2 (g + lam • w, u + lam • g)‖ ≤ _
      refine (phase_norm_le_sum _ _).trans ?_
      have hg := norm_add_le g (lam • w)
      have hu := norm_add_le u (lam • g)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam] at hg hu
      have hw := mul_le_mul_of_nonneg_left (hHess q hq) hlam.le
      change lam * ‖w‖ ≤ lam * (M * ‖u‖) at hw
      have hv := mul_nonneg hlam.le (norm_nonneg u)
      have hgM := mul_nonneg (mul_nonneg hlam.le hM) (norm_nonneg g)
      dsimp [B]
      linarith only [hg, hu, hw, hv, hgM]
    have hnormF : ‖phaseField f φ q‖ ≤ (1 + δ) * (‖u‖ + ‖g‖) := by
      change ‖WithLp.toLp 2 (-u, d + g)‖ ≤ _
      refine (phase_norm_le_sum _ _).trans ?_
      rw [norm_neg]
      have hb := norm_add_le d g
      have hd : ‖d‖ ≤ δ * ‖u‖ := (hlocal q hq).2
      linarith only [hb, hd, mul_nonneg hδ (norm_nonneg g)]
    have hprod : ‖gradient (phaseEnergy f lam) q‖ * ‖phaseField f φ q‖ ≤
        K * (‖u‖ ^ 2 + ‖g‖ ^ 2) := by
      calc
        _ ≤ (B * (‖u‖ + ‖g‖)) * ((1 + δ) * (‖u‖ + ‖g‖)) :=
          mul_le_mul hnormGrad hnormF (norm_nonneg _) (by positivity)
        _ = (B * (1 + δ)) * (‖u‖ + ‖g‖) ^ 2 := by ring
        _ ≤ (B * (1 + δ)) * (2 * (‖u‖ ^ 2 + ‖g‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith only [sq_nonneg (‖u‖ - ‖g‖)]
        _ = _ := by dsimp [K]; ring
    calc
      _ = (A / K) * (‖gradient (phaseEnergy f lam) q‖ * ‖phaseField f φ q‖) :=
        mul_assoc _ _ _
      _ ≤ (A / K) * (K * (‖u‖ ^ 2 + ‖g‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod (div_nonneg hA.le hK.le)
      _ = A * (‖u‖ ^ 2 + ‖g‖ ^ 2) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
      _ ≤ _ := hlower q hq
  · intro q hq
    constructor
    · intro hg
      have hv := hlower q hq
      rw [hg, inner_zero_left] at hv
      have hs := nonpos_of_mul_nonpos_right hv hA
      have hvel : q.snd = 0 := by
        have h' : ‖q.snd‖ ^ 2 ≤ 0 := by linarith only [hs, sq_nonneg ‖gradient f q.fst‖]
        exact norm_eq_zero.mp ((sq_eq_zero_iff).mp (le_antisymm h' (sq_nonneg _)))
      have hgrad : gradient f q.fst = 0 := by
        have h' : ‖gradient f q.fst‖ ^ 2 ≤ 0 := by linarith only [hs, sq_nonneg ‖q.snd‖]
        exact norm_eq_zero.mp ((sq_eq_zero_iff).mp (le_antisymm h' (sq_nonneg _)))
      simp [phaseField, hvel, hgrad, hzero]
    · intro hF
      have hvel : q.snd = 0 := by
        simpa [phaseField] using congrArg (fun q : DampedPhase H => q.fst) hF
      have hgrad : gradient f q.fst = 0 := by
        simpa [phaseField, hvel, hzero] using congrArg (fun q : DampedPhase H => q.snd) hF
      rw [phase_energy_gradient hf]
      simp [hvel, hgrad]

private theorem phase_cluster_rest {n : Type*} [NormedAddCommGroup n]
    [InnerProductSpace ℝ n] [FiniteDimensional ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (gradE : n → n) (α : ℝ) (Γ : Set n)
    (hcompact : IsCompact Γ) (hF : Continuous F)
    (hbounded : ∀ t : ℝ, 0 ≤ t → z t ∈ Γ)
    (hderiv : ∀ t, HasDerivAt z (zdot t) t)
    (hvelocity : ∀ t, 0 ≤ t → zdot t = -F (z t))
    (halpha : 0 < α)
    (hangle : ∀ q ∈ Γ, α * ‖gradE q‖ * ‖F q‖ ≤ inner ℝ (gradE q) (F q))
    (hrest : ∀ q ∈ Γ, gradE q = 0 ↔ F q = 0)
    (hKL : HasKLProperty E gradE) {c : n} (hc : c ∈ Γ)
    (hmin : ∀ t, 0 ≤ t → E c ≤ E (z t)) (σ : ℕ → ℕ)
    (hcluster : Filter.Tendsto (fun k ↦ z (σ k)) Filter.atTop (nhds c)) :
    F c = 0 := by
  by_contra hne
  have hgrad : gradE c ≠ 0 := fun h ↦ hne ((hrest c hc).mp h)
  let L := fderiv ℝ E c
  let k := inner ℝ (gradE c) (F c)
  have hk : 0 < k :=
    (mul_pos (mul_pos halpha (norm_pos_iff.mpr hgrad)) (norm_pos_iff.mpr hne)).trans_le
      (hangle c hc)
  have hLc : L (-F c) = -k := by
    dsimp [L, k]
    rw [hKL.2.1, inner_neg_right]
  obtain ⟨M₀, hM₀⟩ := hcompact.bddAbove_image hF.norm.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
  have hspeed (t : ℝ) (ht : 0 ≤ t) : ‖zdot t‖ ≤ M := by
    rw [hvelocity t ht, norm_neg]
    exact (hM₀ ⟨z t, hbounded t ht, rfl⟩).trans (le_max_right _ _)
  have hslope : ∀ᶠ y in nhds c, L (-F y) < -(k / 2) := by
    have hc' : L (-F c) < -(k / 2) := by rw [hLc]; linarith
    exact ((L.continuous.comp hF.neg).continuousAt (x := c)).tendsto.eventually
      (gt_mem_nhds hc')
  have herror := (hKL.1 c).hasFDerivAt.isLittleO.def
    (show 0 < k / (8 * (M + 1)) by positivity)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hslope.and herror)
  let d := ρ / (2 * (M + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have hMd : (M + 1) * d = ρ / 2 := by
    dsimp [d]
    field_simp [show M + 1 ≠ 0 by positivity]
  have hnear : 0 < min d (k * d / (8 * (‖L‖ + 1))) :=
    lt_min hd (by positivity)
  obtain ⟨i, hi⟩ := ((Metric.tendsto_nhds.mp hcluster) _ hnear).exists
  let t : ℝ := σ i
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hti : ‖z t - c‖ < min d (k * d / (8 * (‖L‖ + 1))) := by
    simpa [t, dist_eq_norm] using hi
  have ht1 := hti.trans_le (min_le_left _ _)
  have ht2 := hti.trans_le (min_le_right _ _)
  have hlocal (r : ℝ) (hr : r ∈ Set.Icc t (t + d)) : z r ∈ Metric.ball c ρ := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u hu ↦ hspeed u (ht.trans hu.1)) r hr
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖z r - c‖ ≤ ‖z r - z t‖ + ‖z t - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (M + 1) * d := by
        have hn := mul_le_mul_of_nonneg_left (show r - t ≤ d by linarith [hr.2]) hM.le
        linarith
      _ < ρ := by rw [hMd]; linarith
  let G : ℝ → ℝ := fun r ↦ L (z r - c) + (k / 2) * (r - t)
  have hG (r : ℝ) : HasDerivAt G (L (zdot r) + k / 2) r := by
    convert (L.hasFDerivAt.comp_hasDerivAt r ((hderiv r).sub_const c)).add
      (((hasDerivAt_id r).sub_const t).const_mul (k / 2)) using 1
    ring
  have hanti : AntitoneOn G (Set.Icc t (t + d)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr fun r ↦ (hG r).continuousAt).continuousOn
    · exact fun r _ ↦ (hG r).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' := interior_subset hr
      rw [(hG r).deriv, hvelocity r (ht.trans hr'.1)]
      have hs := (hρsub (hlocal r hr')).1
      linarith
  have htd : t ≤ t + d := by linarith
  have hright : t + d ∈ Set.Icc t (t + d) := ⟨htd, le_rfl⟩
  have hlinear := hanti ⟨le_rfl, htd⟩ hright htd
  have hLsmall : L (z t - c) ≤ k * d / 8 := by
    have hnorm := L.le_opNorm (z t - c)
    have hprod : (‖L‖ + 1) * ‖z t - c‖ < k * d / 8 := by
      have h := (lt_div_iff₀ (show 0 < 8 * (‖L‖ + 1) by positivity)).mp ht2
      linarith
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans (hnorm.trans (le_of_lt (by linarith [norm_nonneg (z t - c)])))
  have hdist : ‖z (t + d) - c‖ ≤ (M + 1) * d := by
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ ↦ (hderiv u).hasDerivWithinAt) (fun u hu ↦ hspeed u (ht.trans hu.1))
      (t + d) hright
    calc
      ‖z (t + d) - c‖ ≤ ‖z (t + d) - z t‖ + ‖z t - c‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (M + 1) * d := by linarith
  have herr := (hρsub (hlocal (t + d) hright)).2
  have herrbound : ‖E (z (t + d)) - E c - L (z (t + d) - c)‖ ≤ k * d / 8 := by
    refine herr.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
    field_simp [show M + 1 ≠ 0 by positivity]
  dsimp [G] at hlinear
  have hf : E (z (t + d)) - E c - L (z (t + d) - c) ≤ k * d / 8 :=
    (abs_le.mp (by simpa only [Real.norm_eq_abs] using herrbound)).2
  linarith [hf, hmin (t + d) (ht.trans htd), mul_pos hk hd]

/-- Theorem 6 on a compact set, with continuity of the field sufficient for the trapping proof. -/
private theorem localized_phase_convergence {n : Type*}
    [NormedAddCommGroup n] [InnerProductSpace ℝ n]
    [FiniteDimensional ℝ n]
    (F : n → n) (z zdot : ℝ → n) (E : n → ℝ) (α : ℝ) (Γ : Set n)
    (hcompact : IsCompact Γ) (hF : Continuous F)
    (hbounded : ∀ t : ℝ, 0 ≤ t → z t ∈ Γ)
    (hderiv : ∀ t, HasDerivAt z (zdot t) t) (hzdot : Continuous zdot)
    (hflow : ∀ t, 0 ≤ t → zdot t + F (z t) = 0)
    (gradE : n → n) (halpha : 0 < α)
    (hangle : ∀ q ∈ Γ, α * ‖gradE q‖ * ‖F q‖ ≤ inner ℝ (gradE q) (F q))
    (hrestEquiv : ∀ q ∈ Γ, gradE q = 0 ↔ F q = 0)
    (hKL : HasKLProperty E gradE) :
    ∃ zLimit, F zLimit = 0 ∧ Filter.Tendsto z Filter.atTop (nhds zLimit) ∧
      MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ici 0) ∧ Filter.Tendsto zdot Filter.atTop (nhds 0) ∧
      ∃ (η : ℝ) (U : Set n) (θ : ℝ → ℝ) (T : ℝ),
        0 < η ∧ U ∈ nhds zLimit ∧ 0 ≤ T ∧
        ContinuousOn θ (Set.Ico 0 η) ∧ ConcaveOn ℝ (Set.Ico 0 η) θ ∧
        MonotoneOn θ (Set.Ico 0 η) ∧ θ 0 = 0 ∧ ContDiffOn ℝ 1 θ (Set.Ioo 0 η) ∧
        (∀ y ∈ U, E zLimit < E y → E y < E zLimit + η →
          1 ≤ deriv θ (E y - E zLimit) * ‖gradE y‖) ∧
        ∀ t, T ≤ t → (E (z t) - E zLimit) ∈ Set.Ico 0 η ∧
          ‖z t - zLimit‖ ≤ α⁻¹ * θ (E (z t) - E zLimit) := by
  have hE_diff := hKL.1
  have hzDiff : Differentiable ℝ z := fun t ↦ (hderiv t).differentiableAt
  have hvelocity (t : ℝ) (ht : 0 ≤ t) : zdot t = -F (z t) :=
    eq_neg_of_add_eq_zero_left (hflow t ht)
  have hdescent (t : ℝ) (ht : 0 ≤ t) :
      deriv (fun s ↦ E (z s)) t ≤ -α * ‖gradE (z t)‖ * ‖F (z t)‖ := by
    have hd := (hE_diff (z t)).hasFDerivAt.comp_hasDerivAt t (hderiv t)
    rw [show (fun s ↦ E (z s)) = E ∘ z by rfl, hd.deriv, hKL.2.1,
      hvelocity t ht, inner_neg_right]
    simpa only [neg_mul] using neg_le_neg (hangle (z t) (hbounded t ht))
  have hanti : AntitoneOn (fun t ↦ E (z t)) (Set.Ici 0) := by
    have hd := hE_diff.comp hzDiff
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hd.continuous.continuousOn
    · exact hd.differentiableOn.mono interior_subset
    · intro t ht
      have hnonneg : 0 ≤ α * ‖gradE (z t)‖ * ‖F (z t)‖ := by positivity
      exact (hdescent t (interior_subset ht)).trans (by simpa only [neg_mul] using neg_nonpos.mpr hnonneg)
  let P : ℝ → ℝ := fun t ↦ E (z (max t 0))
  have hP : Antitone P := fun a b h ↦
    hanti (show max a 0 ∈ Set.Ici 0 from le_max_right a 0)
      (show max b 0 ∈ Set.Ici 0 from le_max_right b 0) (max_le_max_right 0 h)
  have hPbounded : BddBelow (Set.range P) := by
    obtain ⟨m, hm⟩ := hcompact.bddBelow_image hE_diff.continuous.continuousOn
    refine ⟨m, ?_⟩
    intro y hy
    rcases hy with ⟨t, rfl⟩
    apply hm
    exact ⟨z (max t 0), hbounded _ (le_max_right t 0), rfl⟩
  let ell := sInf (Set.range P)
  have hell : Filter.Tendsto (fun t ↦ E (z t)) Filter.atTop (nhds ell) := by
    have hlim := tendsto_atTop_ciInf hP hPbounded
    exact hlim.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      show P t = E (z t) by simp [P, max_eq_left ht])
  have hmin (t : ℝ) (ht : 0 ≤ t) : ell ≤ E (z t) := by
    exact le_of_tendsto hell ((Filter.eventually_ge_atTop t).mono fun r hr ↦
      hanti ht (ht.trans hr) hr)
  have hzball (k : ℕ) : z k ∈ Γ := hbounded k (Nat.cast_nonneg k)
  obtain ⟨zCluster, hzCluster, σ, hσ, hcluster⟩ := hcompact.tendsto_subseq hzball
  have htime : Filter.Tendsto (fun k ↦ (σ k : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.comp tendsto_natCast_atTop_atTop hσ.tendsto_atTop
  have hclusterEnergy : E zCluster = ell := by
    exact tendsto_nhds_unique ((hE_diff.continuous.continuousAt).tendsto.comp hcluster)
      (hell.comp htime)
  have hrest : F zCluster = 0 :=
    phase_cluster_rest F z zdot E gradE α Γ hcompact hF hbounded hderiv hvelocity
      halpha hangle hrestEquiv hKL
      hzCluster (fun t ht ↦ by rw [hclusterEnergy]; exact hmin t ht) σ hcluster
  have hcritical := (hrestEquiv zCluster hzCluster).mpr hrest
  obtain ⟨η, hη, U, hU, θ, hθc, hθconc, hθmono, hθnonneg, hθzero,
    φ, hφθ, hφsmooth, hineq⟩ := hKL.2.2 zCluster hcritical
  have hvelocity_limit (hzlim : Filter.Tendsto z Filter.atTop (nhds zCluster)) :
      Filter.Tendsto zdot Filter.atTop (nhds 0) := by
    have hlim := hF.neg.continuousAt.tendsto.comp hzlim
    simpa only [Pi.neg_apply, hrest, neg_zero] using
      hlim.congr' ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hvelocity t ht).symm)
  have hspeed := hzdot.norm
  have hφeq : Set.EqOn φ θ (Set.Ico 0 η) := fun r hr ↦ hφθ ⟨r, hr⟩
  have hφc : ContinuousOn φ (Set.Ico 0 η) := hθc.congr hφeq
  have hφconc : ConcaveOn ℝ (Set.Ico 0 η) φ := hθconc.congr hφeq.symm
  have hφmono : MonotoneOn φ (Set.Ico 0 η) := by
    intro r hr s hs hrs
    rw [hφeq hr, hφeq hs]
    exact hθmono hr hs hrs
  have hφzero : φ 0 = 0 := (hφeq ⟨le_rfl, hη⟩).trans hθzero
  have hφnonneg (s : ℝ) (hs : s ∈ Set.Ico 0 η) : 0 ≤ φ s := by
    rw [hφeq hs]
    exact hθnonneg s hs
  have hnormint (s t : ℝ) (hst : s ≤ t) :
      ‖z t - z s‖ ≤ ∫ r in s..t, ‖zdot r‖ := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (hzdot.intervalIntegrable s t)]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  by_cases hplateau : ∃ t ≥ 0, E (z t) = ell
  · obtain ⟨s, hs₀, hs⟩ := hplateau
    let T := max 0 s + 1
    have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_left 0 s]
    have hsT : s < T := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have heq (t : ℝ) (ht : s ≤ t) : E (z t) = ell :=
      (hanti hs₀ (hs₀.trans ht) ht |>.trans_eq hs).antisymm (hmin t (hs₀.trans ht))
    have hFzero (t : ℝ) (ht : T ≤ t) : F (z t) = 0 := by
      have hconst : (fun r ↦ E (z r)) =ᶠ[nhds t] fun _ ↦ ell :=
        Filter.mem_of_superset (Ioi_mem_nhds (hsT.trans_le ht)) (fun r hr ↦ heq r hr.le)
      have hder := ((hasDerivAt_const t ell).congr_of_eventuallyEq hconst).deriv
      by_contra hne
      have hzb := hbounded t (hT.trans ht)
      have hgn : gradE (z t) ≠ 0 := fun hh ↦ hne ((hrestEquiv _ hzb).mp hh)
      have hpos := mul_pos (mul_pos halpha (norm_pos_iff.mpr hgn)) (norm_pos_iff.mpr hne)
      have hb := hdescent t (hT.trans ht)
      rw [hder, neg_mul, neg_mul] at hb
      linarith
    have hstop (t : ℝ) (ht : T ≤ t) : zdot t = 0 := by
      rw [hvelocity t (hT.trans ht), hFzero t ht, neg_zero]
    have hzstop (t : ℝ) (ht : T ≤ t) : z t = z T := by
      have hb := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun r _ ↦ (hderiv r).hasDerivWithinAt)
        (C := 0) (fun r hr ↦ by rw [hstop r hr.1, norm_zero]) t ⟨ht, le_rfl⟩
      rw [zero_mul, norm_le_zero_iff] at hb
      exact sub_eq_zero.mp hb
    have hzlim : Filter.Tendsto z Filter.atTop (nhds (z T)) :=
      tendsto_const_nhds.congr' ((Filter.eventually_ge_atTop T).mono fun t ht ↦ (hzstop t ht).symm)
    have heqc : z T = zCluster := tendsto_nhds_unique (hzlim.comp htime) hcluster
    have hIntTail : MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ici T) := by
      have hzero : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici T) :=
        (MeasureTheory.integrable_zero _ _ _).integrableOn
      apply hzero.congr_fun _ measurableSet_Ici
      intro t ht
      change (0 : ℝ) = ‖zdot t‖
      rw [hstop t ht, norm_zero]
    have hInt := (hspeed.integrableOn_Icc (a := 0) (b := T)).union hIntTail
    rw [Set.Icc_union_Ici_eq_Ici hT] at hInt
    have hzlim' : Filter.Tendsto z Filter.atTop (nhds zCluster) := by
      simpa only [heqc] using hzlim
    refine ⟨zCluster, hrest, hzlim', hInt, hvelocity_limit hzlim',
      η, U, φ, T, hη, hU, hT, hφc, hφconc, hφmono, hφzero, hφsmooth, hineq, ?_⟩
    intro t ht
    have hzt : z t = zCluster := (hzstop t ht).trans heqc
    rw [hzt, sub_self, hφzero, mul_zero, sub_self, norm_zero]
    exact ⟨⟨le_rfl, hη⟩, le_rfl⟩
  · have hgap_pos (t : ℝ) (ht : 0 ≤ t) : 0 < E (z t) - ell :=
      sub_pos.mpr (lt_of_le_of_ne (hmin t ht) fun he ↦ hplateau ⟨t, ht, he.symm⟩)
    let g : ℝ → ℝ := fun t ↦ E (z t) - ell
    have hgdiff : Differentiable ℝ g := (hE_diff.comp hzDiff).sub_const ell
    have hglim : Filter.Tendsto g Filter.atTop (nhds 0) :=
      quasiGradient_energy_gap_tendsto z E ell hell
    have hηevent : ∀ᶠ t in Filter.atTop, g t < η := (tendsto_order.mp hglim).2 η hη
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hηevent
    let T₀ := max 0 S
    have hT₀zero : 0 ≤ T₀ := le_max_left _ _
    have hT₀ (t : ℝ) (ht : T₀ ≤ t) := hS t ((le_max_right 0 S).trans ht)
    have hgmem (t : ℝ) (ht : T₀ ≤ t) : g t ∈ Set.Ico 0 η :=
      ⟨(hgap_pos t (hT₀zero.trans ht)).le, hT₀ t ht⟩
    have hpot : Filter.Tendsto (fun t ↦ φ (g t)) Filter.atTop (nhds 0) := by
      rw [← hφzero]
      exact (hφc 0 ⟨le_rfl, hη⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hglim,
          (Filter.eventually_ge_atTop T₀).mono hgmem⟩)
    obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU
    let r := ρ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hballU : Metric.closedBall zCluster r ⊆ U := by
      intro y hy
      exact hρU (Metric.mem_ball.mpr (hy.trans_lt (by dsimp [r]; linarith)))
    have hlength (s t : ℝ) (hs : T₀ ≤ s) (hst : s ≤ t)
        (hpath : ∀ u ∈ Set.Icc s t, z u ∈ Metric.closedBall zCluster r) :
        α * (∫ u in s..t, ‖zdot u‖) ≤ φ (g s) := by
      let J : ℝ → ℝ := fun u ↦ ∫ a in s..u, ‖zdot a‖
      have hJ (u : ℝ) : HasDerivAt J ‖zdot u‖ u :=
        intervalIntegral.integral_hasDerivAt_right (hspeed.intervalIntegrable s u)
          hspeed.aestronglyMeasurable.stronglyMeasurableAtFilter
          hspeed.continuousAt
      have hφg : ContinuousOn (fun u ↦ φ (g u)) (Set.Icc s t) :=
        hφc.comp hgdiff.continuous.continuousOn (fun u hu ↦ hgmem u (hs.trans hu.1))
      let Q : ℝ → ℝ := fun u ↦ φ (g u) + α * J u
      have hQc : ContinuousOn Q (Set.Icc s t) := hφg.add
        ((continuous_iff_continuousAt.mpr fun u ↦ (hJ u).continuousAt).continuousOn.const_mul α)
      have derivQ (u : ℝ) (hu : u ∈ Set.Icc s t) :
          HasDerivAt Q (deriv φ (g u) * deriv g u + α * ‖zdot u‖) u := by
        have hgI : g u ∈ Set.Ioo 0 η :=
          ⟨hgap_pos u (hT₀zero.trans (hs.trans hu.1)), hT₀ u (hs.trans hu.1)⟩
        have hφd := (hφsmooth.differentiableOn (by norm_num) (g u) hgI).differentiableAt
          (Ioo_mem_nhds hgI.1 hgI.2)
        exact (hφd.hasDerivAt.comp u (hgdiff u).hasDerivAt).add ((hJ u).const_mul α)
      have hQanti : AntitoneOn Q (Set.Icc s t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hQc
        · exact fun u hu ↦ (derivQ u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          have hu₀ := hT₀zero.trans (hs.trans hu'.1)
          rw [(derivQ u hu').deriv, hvelocity u hu₀, norm_neg]
          have hKL' := hineq (z u) (hballU (hpath u hu'))
            (by rw [hclusterEnergy]; exact sub_pos.mp (hgap_pos u hu₀))
            (by rw [hclusterEnergy]; have h := hT₀ u (hs.trans hu'.1); dsimp [g] at h; linarith)
          rw [hclusterEnergy] at hKL'
          change 1 ≤ deriv φ (g u) * ‖gradE (z u)‖ at hKL'
          have hφd : 0 ≤ deriv φ (g u) := by
            by_contra! hneg
            have hnonpos := mul_nonpos_of_nonpos_of_nonneg hneg.le (norm_nonneg (gradE (z u)))
            linarith
          have hgd : deriv g u ≤ -α * ‖gradE (z u)‖ * ‖F (z u)‖ := by
            have hd : HasDerivAt g (deriv (fun w ↦ E (z w)) u) u :=
              ((hE_diff.comp hzDiff u).hasDerivAt).sub_const ell
            rw [hd.deriv]
            exact hdescent u hu₀
          have hmul := mul_le_mul_of_nonneg_left hgd hφd
          have hk := mul_le_mul_of_nonneg_left hKL' (mul_nonneg halpha.le (norm_nonneg (F (z u))))
          linarith only [hmul, hk]
      have hh := hQanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
      dsimp [Q, J] at hh
      rw [intervalIntegral.integral_same, mul_zero, add_zero] at hh
      linarith [hφnonneg (g t) (hgmem t (hs.trans hst))]
    have hφsmall : ∀ᶠ t in Filter.atTop, φ (g t) < α * (r / 2) :=
      (tendsto_order.mp hpot).2 _ (by positivity)
    have htimes := (Filter.eventually_ge_atTop (max 0 T₀)).and hφsmall
    obtain ⟨i, hi, hsi, hsmall⟩ := (((Metric.tendsto_nhds.mp hcluster) (r / 2)
      (by positivity)).and (htime.eventually htimes)).exists
    let T : ℝ := σ i
    have hT₀' : T₀ ≤ T := (le_max_right 0 T₀).trans hsi
    have hT : 0 ≤ T := (le_max_left 0 T₀).trans hsi
    have hstart : dist (z T) zCluster < r / 2 := hi
    have hstay (t : ℝ) (ht : T ≤ t) : z t ∈ Metric.closedBall zCluster r := by
      by_contra hbad
      have hbad' : r ≤ dist (z t) zCluster := le_of_lt (lt_of_not_ge hbad)
      let D : ℝ → ℝ := fun u ↦ dist (z u) zCluster
      have hD : Continuous D := hzDiff.continuous.dist continuous_const
      have hhit : (Set.Icc T t ∩ {u | D u = r}).Nonempty := by
        obtain ⟨u, hu, hur⟩ := intermediate_value_Icc ht hD.continuousOn
          (show r ∈ Set.Icc (D T) (D t) from ⟨by dsimp [D]; linarith, hbad'⟩)
        exact ⟨u, hu, hur⟩
      obtain ⟨u, hu⟩ :=
        (isCompact_Icc.inter_right (isClosed_eq hD continuous_const)).exists_isLeast hhit
      have hupath (w : ℝ) (hw : w ∈ Set.Icc T u) : z w ∈ Metric.closedBall zCluster r := by
        by_contra hwbad
        have hwbad' : r ≤ D w := le_of_lt (lt_of_not_ge hwbad)
        obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc hw.1 hD.continuousOn
          (show r ∈ Set.Icc (D T) (D w) from ⟨by dsimp [D]; linarith, hwbad'⟩)
        have huv := hu.2 ⟨⟨hv.1, hv.2.trans (hw.2.trans hu.1.1.2)⟩, hvr⟩
        have heq : w = u := (huv.trans hv.2).antisymm' hw.2
        have hDu : D u = r := hu.1.2
        exact hwbad (show D w ≤ r by rw [heq, hDu])
      have hlen := hlength T u hT₀' hu.1.1.1 hupath
      have hmove : dist (z u) (z T) < r / 2 := by
        rw [dist_eq_norm]
        apply (hnormint T u hu.1.1.1).trans_lt
        exact lt_of_mul_lt_mul_left (hlen.trans_lt hsmall) halpha.le
      have hDu : D u = r := hu.1.2
      have htri := dist_triangle (z u) (z T) zCluster
      change D u ≤ _ at htri
      linarith
    have htail (s t : ℝ) (hs : T ≤ s) (hst : s ≤ t) :
        α * ‖z t - z s‖ ≤ φ (g s) :=
      (mul_le_mul_of_nonneg_left (hnormint s t hst) halpha.le).trans
        (hlength s t (hT₀'.trans hs) hst (fun u hu ↦ hstay u (hs.trans hu.1)))
    have hrate (s : ℝ) (hs : T ≤ s) : ‖z s - zCluster‖ ≤ α⁻¹ * φ (g s) := by
      have hlim : Filter.Tendsto (fun n ↦ α * ‖z (σ n) - z s‖) Filter.atTop
          (nhds (α * ‖zCluster - z s‖)) :=
        tendsto_const_nhds.mul ((hcluster.sub tendsto_const_nhds).norm)
      have hb := le_of_tendsto hlim
        ((htime.eventually (Filter.eventually_ge_atTop s)).mono fun n hn ↦ htail s (σ n) hs hn)
      rw [norm_sub_rev]
      rw [inv_mul_eq_div, le_div_iff₀ halpha]
      simpa only [mul_comm] using hb
    have hzlim : Filter.Tendsto z Filter.atTop (nhds zCluster) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim : Filter.Tendsto (fun t ↦ α⁻¹ * φ (g t)) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hpot (a := α⁻¹)
      filter_upwards [Filter.eventually_ge_atTop T, (tendsto_order.mp hlim).2 ε hε] with t ht hb
      simpa only [dist_eq_norm] using (hrate t ht).trans_lt hb
    have hIoi : MeasureTheory.IntegrableOn (fun t ↦ ‖zdot t‖) (Set.Ioi T) := by
      apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (α⁻¹ * φ (g T)) T
        (b := id) (l := Filter.atTop) (μ := MeasureTheory.volume)
      · exact fun t ↦ hspeed.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · exact Filter.tendsto_id
      · filter_upwards [Filter.eventually_ge_atTop T] with t ht
        simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rw [inv_mul_eq_div, le_div_iff₀ halpha, mul_comm]
        exact hlength T t hT₀' ht (fun u hu ↦ hstay u hu.1)
    have hInt := (hspeed.integrableOn_Icc (a := 0) (b := T)).union hIoi
    have hcover : Set.Icc 0 T ∪ Set.Ioi T = Set.Ici (0 : ℝ) := by
      ext t
      simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
      constructor
      · rintro (ht | ht)
        · exact ht.1
        · exact hT.trans ht.le
      · intro ht
        exact (le_or_gt t T).imp (And.intro ht) id
    rw [hcover] at hInt
    refine ⟨zCluster, hrest, hzlim, hInt, hvelocity_limit hzlim,
      η, U, φ, T, hη, hU, hT, hφc, hφconc, hφmono, hφzero, hφsmooth, hineq, ?_⟩
    intro t ht
    rw [hclusterEnergy]
    exact ⟨hgmem t (hT₀'.trans ht), hrate t ht⟩

/-- Project a convergent phase trajectory and its length bound onto position. -/
private theorem project_phase_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f φ : H → ℝ) (lam : ℝ)
    (x v : ℝ → H) (qLim : DampedPhase H) (α : ℝ) (θ : ℝ → ℝ) (T : ℝ)
    (hrest : phaseField f φ qLim = 0) (hφ0 : gradient φ 0 = 0)
    (hq : Filter.Tendsto (fun t => WithLp.toLp 2 (x t, v t)) Filter.atTop (nhds qLim))
    (hθ : ∀ t, T ≤ t → ‖WithLp.toLp 2 (x t, v t) - qLim‖ ≤
      α⁻¹ * θ (phaseEnergy f lam (WithLp.toLp 2 (x t, v t)) - phaseEnergy f lam qLim)) :
    ∃ xLim, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ gradient f xLim = 0 ∧
      ∀ t, T ≤ t → ‖x t - xLim‖ ≤ α⁻¹ * θ (phaseEnergy f lam (WithLp.toLp 2 (x t, v t)) -
        f xLim) := by
  have hvLim : qLim.snd = 0 := by
    have hh := congrArg (fun q : DampedPhase H => q.fst) hrest
    simpa [phaseField] using hh
  have hgLim : gradient f qLim.fst = 0 := by
    have hh := congrArg (fun q : DampedPhase H => q.snd) hrest
    simpa [phaseField, hvLim, hφ0] using hh
  let pos : DampedPhase H →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
  refine ⟨qLim.fst, ?_, hgLim, fun t ht => ?_⟩
  · exact (pos.continuous.tendsto qLim).comp hq
  · have hn := WithLp.norm_fst_le H (p := 2) (WithLp.toLp 2 (x t, v t) - qLim)
    exact hn.trans (by simpa [phaseEnergy, hvLim] using hθ t ht)

/-- KL convergence of a bounded trajectory for the nonlinear damped system. -/
theorem nonlinear_damping_kl_convergence {N : ℕ}
    (f φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x v a : ℝ → EuclideanSpace ℝ (Fin N)) (γ δ ε c p : ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hgrad_lip : ∀ C : Set (EuclideanSpace ℝ (Fin N)), Bornology.IsBounded C →
      ∃ K : NNReal, LipschitzOnWith K (gradient f) C)
    (hf_bdd : BddBelow (Set.range f)) (hγ : 0 < γ) (hδ : 0 < δ)
    (hε : 0 < ε) (hc : 0 < c) (hp : 1 ≤ p)
    (hφ : IsDampingPotential φ) (hdφ : Differentiable ℝ φ)
    (hlocal : ∀ u, ‖u‖ ≤ ε →
      γ * ‖u‖ ^ 2 ≤ φ u ∧ ‖gradient φ u‖ ≤ δ * ‖u‖)
    (hglobal : ∀ u, c * ‖u‖ ^ p ≤ φ u)
    (hbounded : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)))
    (hsol : ContinuousOn v (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (a t) t) ∧
      (∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T)) ∧
      (∀ T : ℝ, 0 < T → MemLp a ⊤ (volume.restrict (Set.Ioo 0 T))) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ∃ w ∈ ERealFunction.subdifferential (fun u ↦ (φ u : EReal)) (v t),
          a t + w + gradient f (x t) = 0) :
    ∃ R lamMax : ℝ, (∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R) ∧
      0 < lamMax ∧ ∀ lam : ℝ, 0 < lam → lam < lamMax →
      HasKLProperty (phaseEnergy f lam) (gradient (phaseEnergy f lam)) →
      ∃ xLim, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ gradient f xLim = 0 ∧
        IntegrableOn (fun t ↦ ‖v t‖) (Set.Ici 0) ∧ Filter.Tendsto v Filter.atTop (nhds 0) ∧
        ∃ (α η : ℝ) (U : Set (DampedPhase (EuclideanSpace ℝ (Fin N))))
          (θ : ℝ → ℝ) (T : ℝ),
          0 < α ∧
          (∀ q : DampedPhase (EuclideanSpace ℝ (Fin N)), ‖q.fst‖ ≤ R → ‖q.snd‖ ≤ ε →
            α * ‖gradient (phaseEnergy f lam) q‖ * ‖phaseField f φ q‖ ≤
              inner ℝ (gradient (phaseEnergy f lam) q) (phaseField f φ q)) ∧
          0 < η ∧ U ∈ nhds (WithLp.toLp 2 (xLim, (0 : EuclideanSpace ℝ (Fin N)))) ∧ 0 ≤ T ∧
          ContinuousOn θ (Set.Ico 0 η) ∧ ConcaveOn ℝ (Set.Ico 0 η) θ ∧
          MonotoneOn θ (Set.Ico 0 η) ∧ θ 0 = 0 ∧ ContDiffOn ℝ 1 θ (Set.Ioo 0 η) ∧
          (∀ q ∈ U, f xLim < phaseEnergy f lam q → phaseEnergy f lam q < f xLim + η →
            1 ≤ deriv θ (phaseEnergy f lam q - f xLim) * ‖gradient (phaseEnergy f lam) q‖) ∧
          ∀ t, T ≤ t →
            (phaseEnergy f lam (WithLp.toLp 2 (x t, v t)) - f xLim) ∈ Set.Ico 0 η ∧
            ‖x t - xLim‖ ≤ α⁻¹ * θ (phaseEnergy f lam (WithLp.toLp 2 (x t, v t)) - f xLim) := by
  have hdf : ∀ y, HasGradientAt f (gradient f y) y :=
    fun y => (hC2.differentiable (by norm_num) y).hasGradientAt
  have hv0 := (adige_v_energy_dissipation f φ (gradient f) x v a hφ hf_bdd hdf hgrad_lip
    hsol).2.2.2.2 hbounded ⟨p, c, hp, hc, hglobal⟩
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hv0
  obtain ⟨R, hR⟩ := hbounded.exists_norm_le
  have hxR (t : ℝ) (ht : 0 ≤ t) : ‖x t‖ ≤ R := hR (x t) ⟨t, ht, rfl⟩
  obtain ⟨t₁, ht₁⟩ := (Metric.tendsto_atTop.mp hv0) ε hε
  have hv_small (t : ℝ) (ht : t₁ ≤ t) : ‖v t‖ ≤ ε := by
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (ht₁ t ht).le
  have hφ0 : gradient φ 0 = 0 := by
    have hz : ‖(0 : EuclideanSpace ℝ (Fin N))‖ ≤ ε := by simpa using hε.le
    have hd := (hlocal 0 hz).2
    simp only [norm_zero, mul_zero, norm_le_zero_iff] at hd
    exact hd
  let t₀ := max 0 t₁
  have ht₀ : 0 ≤ t₀ := le_max_left _ _
  let Γ : Set (DampedPhase (EuclideanSpace ℝ (Fin N))) :=
    {q | ‖q.fst‖ ≤ R ∧ ‖q.snd‖ ≤ ε}
  have hΓ : IsCompact Γ := by
    apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · exact (isClosed_le (WithLp.continuous_fst 2 _ _).norm continuous_const).inter
        (isClosed_le (WithLp.continuous_snd 2 _ _).norm continuous_const)
    · apply Metric.isBounded_iff.2
      refine ⟨2 * (R + ε), ?_⟩
      intro q hq y hy
      rw [dist_eq_norm]
      calc
        ‖q - y‖ ≤ ‖q‖ + ‖y‖ := by
          simpa only [sub_eq_add_neg, norm_neg] using norm_add_le q (-y)
        _ ≤ (‖q.fst‖ + ‖q.snd‖) + (‖y.fst‖ + ‖y.snd‖) := by
          gcongr <;> exact phase_norm_le_sum _ _
        _ ≤ 2 * (R + ε) := by linarith [hq.1, hq.2, hy.1, hy.2]
  have hgf : Continuous (gradient f) := by
    have hf_succ : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by simpa using hC2
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
      (contDiff_succ_iff_fderiv.mp hf_succ).2.2.continuous
  have hgφ := continuous_damping_gradient hφ hdφ
  let b : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    -(gradient φ (v (max t 0)) + gradient f (x (max t 0)))
  have hxc : ContinuousOn x (Set.Ici 0) := fun t ht ↦ (hsol.2.1 t ht).continuousWithinAt
  have hclamp : Continuous (fun t : ℝ ↦ max t 0) := continuous_id.max continuous_const
  have hb : Continuous b := by
    have hx' := hxc.comp_continuous hclamp (fun t ↦ le_max_right t 0)
    have hv' := hsol.1.comp_continuous hclamp (fun t ↦ le_max_right t 0)
    exact ((hgφ.comp hv').add (hgf.comp hx')).neg
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (b t) t := by
    filter_upwards [hsol.2.2.1, hsol.2.2.2.2.2, ae_restrict_mem measurableSet_Ioi]
      with t hd hincl ht
    obtain ⟨w, hw, heq⟩ := hincl
    rw [damping_subgradient_eq_gradient hdφ hw, add_assoc] at heq
    have hbt : a t = b t := by
      dsimp [b]
      rw [max_eq_left (Set.mem_Ioi.mp ht).le]
      exact eq_neg_of_add_eq_zero_left heq
    rwa [← hbt]
  obtain ⟨X, V, hX, hV, hXeq, hVeq⟩ :=
    extend_damped_trajectory hsol.2.1 hb hsol.2.2.2.1 hae
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).symm
  let z : ℝ → DampedPhase (EuclideanSpace ℝ (Fin N)) :=
    fun s ↦ e (X (t₀ + s), V (t₀ + s))
  let zdot : ℝ → DampedPhase (EuclideanSpace ℝ (Fin N)) :=
    fun s ↦ e (V (t₀ + s), b (t₀ + s))
  have hz (s : ℝ) : HasDerivAt z (zdot s) s := by
    have hpair := ((hX (t₀ + s)).comp_const_add t₀ s).prodMk
      ((hV (t₀ + s)).comp_const_add t₀ s)
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpair
  have hVc : Continuous V :=
    continuous_iff_continuousAt.mpr fun t ↦ (hV t).continuousAt
  have hzdot : Continuous zdot :=
    (e.continuous.comp (hVc.prodMk hb)).comp (continuous_const.add continuous_id)
  have hz_eq (s : ℝ) (hs : 0 ≤ s) :
      z s = WithLp.toLp 2 (x (t₀ + s), v (t₀ + s)) := by
    dsimp [z]
    rw [hXeq _ (add_nonneg ht₀ hs), hVeq _ (add_nonneg ht₀ hs)]
    rfl
  have hzΓ (s : ℝ) (hs : 0 ≤ s) : z s ∈ Γ := by
    rw [hz_eq s hs]
    exact ⟨hxR _ (add_nonneg ht₀ hs),
      hv_small _ ((le_max_right 0 t₁).trans (le_add_of_nonneg_right hs))⟩
  have hF : Continuous (phaseField f φ) :=
    e.continuous.comp (((WithLp.continuous_snd 2 _ _).neg).prodMk
      ((hgφ.comp (WithLp.continuous_snd 2 _ _)).add
        (hgf.comp (WithLp.continuous_fst 2 _ _))))
  have hflow (s : ℝ) (hs : 0 ≤ s) : zdot s + phaseField f φ (z s) = 0 := by
    have ht : 0 ≤ t₀ + s := add_nonneg ht₀ hs
    rw [hz_eq s hs]
    change e (V (t₀ + s), b (t₀ + s)) +
      e (-v (t₀ + s), gradient φ (v (t₀ + s)) + gradient f (x (t₀ + s))) = 0
    rw [← e.map_add, hVeq _ ht]
    simp [b, max_eq_left ht, Prod.add_def]
  obtain ⟨M, hM⟩ := hgrad_lip (Metric.closedBall 0 (R + 1)) Metric.isBounded_closedBall
  have hHess (q : DampedPhase (EuclideanSpace ℝ (Fin N))) (hq : q ∈ Γ) :
      ‖(fderiv ℝ (gradient f) q.fst).adjoint q.snd‖ ≤ (M : ℝ) * ‖q.snd‖ := by
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1) ∈ nhds q.fst :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]
        exact hq.1.trans_lt (lt_add_one _))) Metric.ball_subset_closedBall
    have hop := norm_fderiv_le_of_lipschitzOn ℝ hnhds hM
    refine ((fderiv ℝ (gradient f) q.fst).adjoint.le_opNorm q.snd).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hop (norm_nonneg _)
  let L : ℝ := (M : ℝ) + δ ^ 2 / 2
  let lamMax : ℝ := γ / L
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨R, lamMax, hxR, div_pos hγ hL, fun lam hlam hlt hKL ↦ ?_⟩
  have hsmall : lam * ((M : ℝ) + δ ^ 2 / 2) < γ := (lt_div_iff₀ hL).mp hlt
  obtain ⟨α, hα, hangle, hrest⟩ := phase_angle_and_rest hC2 hφ hdφ Γ lam γ δ M
    hlam hδ.le M.coe_nonneg hsmall (fun q hq ↦ hlocal q.snd hq.2) hHess hφ0
  obtain ⟨qLim, hrestLim, hzlim, hlen, _, η, U, θ, T, hη, hU, hT,
    hθc, hθconc, hθmono, hθzero, hθdiff, hθKL, hrate⟩ :=
    localized_phase_convergence (phaseField f φ) z zdot (phaseEnergy f lam) α Γ hΓ hF
      hzΓ hz hzdot hflow (gradient (phaseEnergy f lam)) hα hangle hrest hKL
  have hshift : Filter.Tendsto (fun t : ℝ ↦ t - t₀) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.mpr
    intro l
    filter_upwards [Filter.eventually_ge_atTop (l + t₀)] with t ht
    exact le_sub_iff_add_le.mpr ht
  have hzlim' : Filter.Tendsto (fun t ↦ WithLp.toLp 2 (x t, v t))
      Filter.atTop (nhds qLim) := by
    apply (hzlim.comp hshift).congr'
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    change z (t - t₀) = WithLp.toLp 2 (x t, v t)
    rw [hz_eq _ (sub_nonneg.mpr ht), show t₀ + (t - t₀) = t by ring]
  have hlen_shift : IntegrableOn (fun s ↦ ‖v (t₀ + s)‖) (Set.Ici 0) := by
    have hlenV : IntegrableOn (fun s ↦ ‖V (t₀ + s)‖) (Set.Ici 0) := by
      apply Integrable.mono' hlen
      · exact (hVc.comp (continuous_const.add continuous_id)).norm.aestronglyMeasurable
      · filter_upwards with s
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          (WithLp.norm_fst_le (EuclideanSpace ℝ (Fin N)) (p := 2) (zdot s))
    exact hlenV.congr_fun (fun s hs ↦ by rw [hVeq _ (add_nonneg ht₀ hs)]) measurableSet_Ici
  have hlen_tail : IntegrableOn (fun t ↦ ‖v t‖) (Set.Ici t₀) := by
    have hp := MeasureTheory.MeasurePreserving.integrableOn_comp_preimage
      (measurePreserving_add_left (volume : Measure ℝ) t₀)
      (MeasurableEquiv.addLeft t₀).measurableEmbedding
      (f := fun t ↦ ‖v t‖) (s := Set.Ici t₀)
    have hpre : (t₀ + ·) ⁻¹' Set.Ici t₀ = Set.Ici (0 : ℝ) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun hs ↦ by linarith, fun hs ↦ le_add_of_nonneg_right hs⟩
    rw [hpre] at hp
    exact hp.mp hlen_shift
  have hlen_init : IntegrableOn (fun t ↦ ‖v t‖) (Set.Icc 0 t₀) :=
    (hsol.1.norm.mono fun _ ht ↦ ht.1).integrableOn_compact isCompact_Icc
  have hlen_all : IntegrableOn (fun t ↦ ‖v t‖) (Set.Ici 0) :=
    (hlen_init.union hlen_tail).mono_set (fun t ht ↦
      (le_or_gt t t₀).imp (And.intro ht) (fun h ↦ h.le))
  have hvLim : qLim.snd = 0 := by
    simpa [phaseField] using congrArg (fun q : DampedPhase (EuclideanSpace ℝ (Fin N)) ↦ q.fst)
      hrestLim
  have hgLim : gradient f qLim.fst = 0 := by
    simpa [phaseField, hvLim, hφ0] using
      congrArg (fun q : DampedPhase (EuclideanSpace ℝ (Fin N)) ↦ q.snd) hrestLim
  have hqLim : WithLp.toLp 2 (qLim.fst, (0 : EuclideanSpace ℝ (Fin N))) = qLim := by
    rw [← hvLim]
    rfl
  have hELim : phaseEnergy f lam qLim = f qLim.fst := by simp [phaseEnergy, hvLim]
  refine ⟨qLim.fst, ((WithLp.continuous_fst 2 _ _).tendsto qLim).comp hzlim', hgLim, hlen_all,
    hv_tendsto, α, η, U, θ, t₀ + T, hα, fun q hq hu ↦ hangle q ⟨hq, hu⟩,
    hη, by simpa only [hqLim] using hU, add_nonneg ht₀ hT,
    hθc, hθconc, hθmono, hθzero, hθdiff, ?_, ?_⟩
  · simpa only [hELim] using hθKL
  · intro t ht
    have hs : T ≤ t - t₀ := by linarith
    have h := hrate (t - t₀) hs
    rw [hz_eq _ (hT.trans hs), show t₀ + (t - t₀) = t by ring, hELim] at h
    exact ⟨h.1, (WithLp.norm_fst_le (EuclideanSpace ℝ (Fin N)) (p := 2)
      (WithLp.toLp 2 (x t, v t) - qLim)).trans h.2⟩
