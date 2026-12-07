import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_1

open ERealFunction Filter Set
open scoped Topology Pointwise Gradient

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def moreauValueAtParameter (f : H → Set.Ioi (⊥ : EReal))
    (x : H) (r : ℝ) : ℝ :=
  if hr : 0 < r then (moreauEnvelope f (⟨r, hr⟩ : PosReal) x).toReal else 0

private theorem moreau_parameter_prox_continuous (f : H → Set.Ioi (⊥ : EReal))
    (hf : f ∈ Γ₀(H)) (x : H) :
    ContinuousOn
      (fun r : ℝ => if hr : 0 < r then scaledProximityOperator f hf ⟨r, hr⟩ x else x)
      (Ioi 0) := by
  let J (r : ℝ) : H → H :=
    if hr : 0 < r then scaledProximityOperator f hf ⟨r, hr⟩ else id
  let A := subdifferential (fun y => (f y : EReal))
  have hA : A.IsMaximalMonotone := subdifferential_isMaximalMonotone_of_mem_gammaZero hf
  have hres (r : ℝ) (hr : 0 < r) (y : H) : J r y ∈ (r • A).resolvent y := by
    apply (SetValuedOperator.mem_resolvent_smul_iff A r y (J r y)).mpr
    refine ⟨r⁻¹ • (y - J r y), ?_, ?_⟩
    · simpa only [J, dif_pos hr] using scaledProximityOperator_residual_mem hf ⟨r, hr⟩ y
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hJ (r : ℝ) : J r x =
      if hr : 0 < r then scaledProximityOperator f hf ⟨r, hr⟩ x else x := by
    by_cases hr : 0 < r <;> simp [J, hr]
  simp_rw [← hJ]
  intro r hr
  have hr' : 0 < r := hr
  apply ContinuousAt.continuousWithinAt
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  have hupper : Tendsto (fun q : ℝ => |r - q| * ‖r⁻¹ • (x - J r x)‖)
      (𝓝 r) (𝓝 0) := by
    have hcont := (((continuousAt_const.sub continuousAt_id).abs).mul
      (continuousAt_const (y := ‖r⁻¹ • (x - J r x)‖)) :
      ContinuousAt (fun q : ℝ => |r - q| * ‖r⁻¹ • (x - J r x)‖) r)
    simpa using hcont.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [isOpen_Ioi.mem_nhds hr] with q hq
    rw [norm_sub_rev]
    exact (SetValuedOperator.resolvent_equation_and_parameter_estimate
      A hA.1 J hres r q hr' hq x).2

private theorem moreau_parameter_comparison (f : H → Set.Ioi (⊥ : EReal))
    (hf : f ∈ Γ₀(H)) (x : H) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    moreauValueAtParameter f x q - moreauValueAtParameter f x r ≤
      ((2 * q)⁻¹ - (2 * r)⁻¹) *
        ‖x - scaledProximityOperator f hf (⟨r, hr⟩ : PosReal) x‖ ^ 2 := by
  let p := scaledProximityOperator f hf (⟨r, hr⟩ : PosReal) x
  have hpBot : (f p : EReal) ≠ ⊥ := ne_of_gt (f p).2
  have hval : moreauEnvelope f (⟨r, hr⟩ : PosReal) x =
      (f p : EReal) + ↑((2 * r)⁻¹ * ‖x - p‖ ^ 2) := by
    simpa [p, div_eq_mul_inv, mul_comm] using
      moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero f ⟨r, hr⟩ hf x
  have hpTop : (f p : EReal) ≠ ⊤ := by
    obtain ⟨w, hw⟩ := hf.2.nonempty
    have hwTop : (f w : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hw)
    have htest : moreauEnvelope f (⟨r, hr⟩ : PosReal) x ≤
        (f w : EReal) + ↑((2 * r)⁻¹ * ‖x - w‖ ^ 2) := by
      rw [moreauEnvelope_apply, one_div]
      exact iInf_le _ w
    intro hTop
    rw [hval, hTop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at htest
    exact EReal.add_ne_top hwTop (EReal.coe_ne_top _) (top_unique htest)
  have htest : moreauEnvelope f (⟨q, hq⟩ : PosReal) x ≤
      (f p : EReal) + ↑((2 * q)⁻¹ * ‖x - p‖ ^ 2) := by
    rw [moreauEnvelope_apply, one_div]
    exact iInf_le _ p
  let u := scaledProximityOperator f hf (⟨q, hq⟩ : PosReal) x
  have hqBot : moreauEnvelope f (⟨q, hq⟩ : PosReal) x ≠ ⊥ := by
    rw [moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero f ⟨q, hq⟩ hf x]
    exact EReal.add_ne_bot_iff.mpr ⟨ne_of_gt (f u).2, EReal.coe_ne_bot _⟩
  have hreal := EReal.toReal_le_toReal htest hqBot (EReal.add_ne_top hpTop (EReal.coe_ne_top _))
  rw [EReal.toReal_add hpTop hpBot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe] at hreal
  have hrreal := congrArg EReal.toReal hval
  rw [EReal.toReal_add hpTop hpBot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe] at hrreal
  simp only [moreauValueAtParameter, dif_pos hr, dif_pos hq]
  change _ ≤ _ * ‖x - p‖ ^ 2
  rw [hrreal]
  linarith [hreal]

/-- The Moreau parameter derivative and the envelope semigroup law. -/
theorem moreau_parameter_derivative (f : H → Set.Ioi (⊥ : EReal)) (hf : f ∈ Γ₀(H))
    (x : H) :
    ContDiffOn ℝ 1 (moreauValueAtParameter f x) (Ioi 0) ∧
    (∀ (r : ℝ) (hr : 0 < r),
      HasDerivAt (moreauValueAtParameter f x)
        (-‖∇ (fun y => (moreauEnvelope f (⟨r, hr⟩ : PosReal) y).toReal) x‖ ^ 2 / 2) r) ∧
    ∀ (ell mu : PosReal),
      moreauEnvelope (moreauEnvelope f ell) mu x = moreauEnvelope f (ell + mu) x := by
  let p (r : ℝ) := if hr : 0 < r then scaledProximityOperator f hf ⟨r, hr⟩ x else x
  let d (r : ℝ) := ‖x - p r‖ ^ 2
  let a (r : ℝ) := (2 * r)⁻¹
  let E := moreauValueAtParameter f x
  have hp : ContinuousOn p (Ioi 0) := moreau_parameter_prox_continuous f hf x
  have hd : ContinuousOn d (Ioi 0) := (continuousOn_const.sub hp).norm.pow 2
  have hderiv (r : ℝ) (hr : 0 < r) : HasDerivAt E (-(2 * r^2)⁻¹ * d r) r := by
    have ha : HasDerivAt a (-(2 * r^2)⁻¹) r := by
      have hlin : HasDerivAt (fun q : ℝ => 2 * q) 2 r := by
        simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
      convert hlin.inv (mul_ne_zero (by norm_num) hr.ne') using 1
      field_simp [hr.ne']
      <;> ring
    rw [hasDerivAt_iff_tendsto_slope] at ha ⊢
    have hdt : Tendsto d (𝓝[≠] r) (𝓝 (d r)) :=
      ((hd r hr).continuousAt (isOpen_Ioi.mem_nhds hr)).tendsto.mono_left nhdsWithin_le_nhds
    have ht₁ := ha.mul (tendsto_const_nhds (x := d r))
    have ht₂ := ha.mul hdt
    have hmin : Tendsto (fun q => min (slope a r q * d r) (slope a r q * d q))
        (𝓝[≠] r) (𝓝 (-(2 * r^2)⁻¹ * d r)) := by simpa using ht₁.min ht₂
    have hmax : Tendsto (fun q => max (slope a r q * d r) (slope a r q * d q))
        (𝓝[≠] r) (𝓝 (-(2 * r^2)⁻¹ * d r)) := by simpa using ht₁.max ht₂
    have hpos : ∀ᶠ q in 𝓝[≠] r, 0 < q :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr)
    have hbounds : ∀ᶠ q in 𝓝[≠] r,
        min (slope a r q * d r) (slope a r q * d q) ≤ slope E r q ∧
        slope E r q ≤ max (slope a r q * d r) (slope a r q * d q) := by
      filter_upwards [hpos, (self_mem_nhdsWithin : {r}ᶜ ∈ 𝓝[≠] r)] with q hq hqr
      have hqr' : q ≠ r := hqr
      have h₁ : E q - E r ≤ (a q - a r) * d r := by
        simpa [E, a, d, p, hr] using moreau_parameter_comparison f hf x hr hq
      have h₂ : (a q - a r) * d q ≤ E q - E r := by
        have h : E r - E q ≤ (a r - a q) * d q := by
          simpa [E, a, d, p, hq] using moreau_parameter_comparison f hf x hq hr
        linarith
      simp only [slope_def_field, div_mul_eq_mul_div]
      rcases lt_or_gt_of_ne hqr' with hlt | hgt
      · have hden := (sub_neg.mpr hlt).le
        exact ⟨(min_le_left _ _).trans (div_le_div_of_nonpos_of_le hden h₁),
          (div_le_div_of_nonpos_of_le hden h₂).trans (le_max_right _ _)⟩
      · have hden := (sub_pos.mpr hgt).le
        exact ⟨(min_le_right _ _).trans (div_le_div_of_nonneg_right h₂ hden),
          (div_le_div_of_nonneg_right h₁ hden).trans (le_max_left _ _)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
      (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hcontinuous : ContinuousOn (fun r : ℝ => -(2 * r^2)⁻¹ * d r) (Ioi 0) := by
    apply ContinuousOn.mul _ hd
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_const.mul (continuousOn_id.pow 2))
    intro r hr
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (ne_of_gt hr))
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rw [contDiffWithinAt_iff_contDiffAt (isOpen_Ioi.mem_nhds hr), contDiffAt_one_iff]
    refine ⟨fun q : ℝ => (-(2 * q^2)⁻¹ * d q) • (1 : ℝ →L[ℝ] ℝ), Ioi 0,
      isOpen_Ioi.mem_nhds hr, hcontinuous.smul continuousOn_const, ?_⟩
    intro q hq
    convert (hderiv q hq).hasFDerivAt using 1
    ext
    simp
  · intro r hr
    rw [gradient_moreauEnvelope_toReal_eq_inv_smul_sub_scaledProximityOperator_of_mem_gammaZero f
      ⟨r, hr⟩ hf, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    convert hderiv r hr using 1
    simp only [d, p, dif_pos hr]
    field_simp [hr.ne']
    <;> ring
  · intro ell mu
    rw [add_comm ell mu]
    exact congrFun (iterated_moreauEnvelope_eq_moreauEnvelope_add f mu ell) x

end
