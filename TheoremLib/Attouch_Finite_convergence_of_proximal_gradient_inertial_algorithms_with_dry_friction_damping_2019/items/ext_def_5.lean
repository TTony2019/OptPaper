import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_2
import Mathlib
open scoped InnerProductSpace

namespace Attouch2019
/-- The Moreau envelope of a proper lsc convex extended-real-valued function. -/
noncomputable def extendedMoreauEnvelope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (lam : ℝ) (x : H) : EReal :=
  ⨅ z, f z + (‖x - z‖ ^ 2 / (2 * lam) : ℝ)

/-- Real-valued specialization used by the algorithmic development. -/
noncomputable def moreauEnvelope {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (lam : ℝ) (x : H) : ℝ := ⨅ z, f z + ‖x - z‖ ^ 2 / (2 * lam)

/-- A selected minimizer of the extended proximal objective has finite value. -/
private theorem extended_proximal_value_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hproper : ERealFunction.IsProper f)
    {lam : ℝ} (hlam : 0 < lam) (x p : H)
    (hp : IsExtendedProximalPoint f lam x p) : f p ≠ ⊤ := by
  obtain ⟨w, hw⟩ := hproper.2
  have hw_top : f w ≠ ⊤ := ne_of_lt ((ERealFunction.mem_dom_iff f w).mp hw)
  intro hp_top
  have h := hp w
  rw [hp_top, EReal.mul_top_of_pos (by exact_mod_cast hlam),
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
  exact (not_le_of_gt (EReal.add_lt_top
    ((EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
      Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hw_top⟩)
    (EReal.coe_ne_top _))) h

/-- The extended-real proximal inequality, expressed over the reals. -/
private theorem extended_proximal_real_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hproper : ERealFunction.IsProper f)
    {lam : ℝ} (hlam : 0 < lam) {x p z : H}
    (hp : IsExtendedProximalPoint f lam x p) (hz_top : f z ≠ ⊤) :
    lam * (f p).toReal + ‖x - p‖ ^ 2 / 2 ≤
      lam * (f z).toReal + ‖x - z‖ ^ 2 / 2 := by
  have hp_top := extended_proximal_value_ne_top f hproper hlam x p hp
  have hleft_top : (lam : EReal) * f p ≠ ⊤ :=
    (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
      Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hp_top⟩
  have hleft_bot : (lam : EReal) * f p ≠ ⊥ :=
    (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.1 p),
      Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast hlam.le)⟩
  have hright_top : (lam : EReal) * f z ≠ ⊤ :=
    (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
      Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hz_top⟩
  have hright_bot : (lam : EReal) * f z ≠ ⊥ :=
    (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.1 z),
      Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast hlam.le)⟩
  have hreal := EReal.toReal_le_toReal (hp z)
    (EReal.add_ne_bot_iff.mpr ⟨hleft_bot, EReal.coe_ne_bot _⟩)
    (EReal.add_ne_top hright_top (EReal.coe_ne_top _))
  rw [EReal.toReal_add hleft_top hleft_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_add hright_top hright_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hreal
  norm_num at hreal
  simpa only [EReal.toReal_mul, EReal.toReal_coe] using hreal

/-- The infimum in the extended Moreau envelope is attained at a selected
proximal point. -/
private theorem extendedMoreauEnvelope_eq_prox_value {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hproper : ERealFunction.IsProper f)
    {lam : ℝ} (hlam : 0 < lam) (x p : H)
    (hp : IsExtendedProximalPoint f lam x p) :
    extendedMoreauEnvelope f lam x = f p + (‖x - p‖ ^ 2 / (2 * lam) : ℝ) := by
  unfold extendedMoreauEnvelope
  apply le_antisymm
  · exact iInf_le _ p
  · apply le_iInf
    intro z
    by_cases hz_top : f z = ⊤
    · simp [hz_top]
    · have hp_top := extended_proximal_value_ne_top f hproper hlam x p hp
      have hreal := extended_proximal_real_ineq f hproper hlam hp hz_top
      have hdiv : (f p).toReal + ‖x - p‖ ^ 2 / (2 * lam) ≤
          (f z).toReal + ‖x - z‖ ^ 2 / (2 * lam) := by
        have hlam0 : lam ≠ 0 := ne_of_gt hlam
        field_simp [hlam0] at *
        nlinarith
      rw [← EReal.coe_toReal hp_top (hproper.1 p),
        ← EReal.coe_toReal hz_top (hproper.1 z)]
      exact_mod_cast hdiv

/-- Real form of the attained-value formula for the Moreau envelope. -/
private theorem extendedMoreauEnvelope_toReal_eq_prox_value {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hproper : ERealFunction.IsProper f)
    {lam : ℝ} (hlam : 0 < lam) (x p : H)
    (hp : IsExtendedProximalPoint f lam x p) :
    (extendedMoreauEnvelope f lam x).toReal =
      (f p).toReal + ‖x - p‖ ^ 2 / (2 * lam) := by
  have hp_top := extended_proximal_value_ne_top f hproper hlam x p hp
  rw [extendedMoreauEnvelope_eq_prox_value f hproper hlam x p hp,
    EReal.toReal_add hp_top (hproper.1 p) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
  norm_num

private theorem extended_proximal_residual_mem_subgradient_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → EReal) (hproper : ERealFunction.IsProper u)
    (hconv : Convex ℝ (ERealFunction.epigraph u)) {lam : ℝ} (hlam : 0 < lam)
    (x w : H) (hmin : IsExtendedProximalPoint u lam x w) :
    lam⁻¹ • (x - w) ∈ ERealFunction.subdifferential u w := by
  obtain ⟨p, hp, hx⟩ := (extended_proximal_optimality_iff u hproper hconv hlam x w).mp hmin
  have hres : x - w = lam • p := by rw [hx]; abel
  rwa [hres, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

private theorem extended_prox_firm_nonexpansive_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (ERealFunction.epigraph f))
    {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) (x y : H) :
    ‖prox lam x - prox lam y‖ ^ 2 ≤
      inner ℝ (prox lam x - prox lam y) (x - y) := by
  have hx := extended_proximal_residual_mem_subgradient_local f hproper hconv hlam x
    (prox lam x) (hprox x)
  have hy := extended_proximal_residual_mem_subgradient_local f hproper hconv hlam y
    (prox lam y) (hprox y)
  have h := ERealFunction.isMonotone_subdifferential f hproper _ hx _ hy
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have h' : 0 ≤ inner ℝ ((x - y) - (prox lam x - prox lam y))
      (prox lam x - prox lam y) := by
    rw [show (lam⁻¹ • (x - prox lam x)) - lam⁻¹ • (y - prox lam y) =
        lam⁻¹ • ((x - y) - (prox lam x - prox lam y)) by module,
      inner_smul_left, starRingEnd_apply, star_trivial] at h
    by_contra hneg
    have hneg' : inner ℝ ((x - y) - (prox lam x - prox lam y))
        (prox lam x - prox lam y) < 0 := lt_of_not_ge hneg
    have : lam⁻¹ * inner ℝ ((x - y) - (prox lam x - prox lam y))
        (prox lam x - prox lam y) < 0 := mul_neg_of_pos_of_neg hinv hneg'
    linarith
  rw [inner_sub_left, inner_self_eq_norm_sq_to_K] at h'
  rw [real_inner_comm] at h'
  exact sub_nonneg.mp h'

private theorem extended_prox_residual_nonexpansive_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (ERealFunction.epigraph f))
    {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) (x y : H) :
    ‖(x - prox lam x) - (y - prox lam y)‖ ≤ ‖x - y‖ := by
  have hfirm := extended_prox_firm_nonexpansive_local f prox hproper hlsc hconv hlam hprox x y
  have hsq : ‖(x - prox lam x) - (y - prox lam y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [show (x - prox lam x) - (y - prox lam y) =
        (x - y) - (prox lam x - prox lam y) by module, norm_sub_sq_real]
    have hfirm' : ‖prox lam x - prox lam y‖ ^ 2 ≤
        inner ℝ (x - y) (prox lam x - prox lam y) := by
      rw [real_inner_comm]
      exact hfirm
    nlinarith [sq_nonneg ‖prox lam x - prox lam y‖]
  nlinarith [norm_nonneg ((x - prox lam x) - (y - prox lam y)), norm_nonneg (x - y)]

/-- The selected proximal residual, scaled by a positive parameter, is Lipschitz. -/
theorem moreauEnvelope_gradient_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (prox : ℝ → H → H)
    (hproper : ERealFunction.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (ERealFunction.epigraph f)) {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) (x y : H) :
    ‖(lam⁻¹) • (x - prox lam x) - (lam⁻¹) • (y - prox lam y)‖ ≤
      lam⁻¹ * ‖x - y‖ := by
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  rw [show (lam⁻¹) • (x - prox lam x) - (lam⁻¹) • (y - prox lam y) =
      lam⁻¹ • ((x - prox lam x) - (y - prox lam y)) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
  exact mul_le_mul_of_nonneg_left
    (extended_prox_residual_nonexpansive_local f prox hproper hlsc hconv hlam hprox x y) hinv.le

private theorem moreauEnvelope_upper_remainder_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) (x h : H) :
    (extendedMoreauEnvelope f lam (x + h)).toReal -
        (extendedMoreauEnvelope f lam x).toReal -
        inner ℝ (lam⁻¹ • (x - prox lam x)) h ≤ ‖h‖ ^ 2 / (2 * lam) := by
  let p := prox lam x
  let q := prox lam (x + h)
  have hp := hprox x
  have hq := hprox (x + h)
  have hp_top := extended_proximal_value_ne_top f hproper hlam x p hp
  have hineq := extended_proximal_real_ineq f hproper hlam hq hp_top
  have hx := extendedMoreauEnvelope_toReal_eq_prox_value f hproper hlam x p hp
  have hxh := extendedMoreauEnvelope_toReal_eq_prox_value f hproper hlam (x + h) q hq
  have hsplit : (x + h) - p = (x - p) + h := by module
  rw [hsplit, norm_add_sq_real] at hineq
  rw [hxh, hx, inner_smul_left, starRingEnd_apply, star_trivial]
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  field_simp [hlam0] at hineq ⊢
  dsimp [p, q] at hineq ⊢
  nlinarith

private theorem moreauEnvelope_lower_remainder_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (ERealFunction.epigraph f))
    {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) (x h : H) :
    -(3 * ‖h‖ ^ 2 / (2 * lam)) ≤
      (extendedMoreauEnvelope f lam (x + h)).toReal -
        (extendedMoreauEnvelope f lam x).toReal -
        inner ℝ (lam⁻¹ • (x - prox lam x)) h := by
  let p := prox lam x
  let q := prox lam (x + h)
  have hp := hprox x
  have hq := hprox (x + h)
  have hq_top := extended_proximal_value_ne_top f hproper hlam (x + h) q hq
  have hineq := extended_proximal_real_ineq f hproper hlam hp hq_top
  have hx := extendedMoreauEnvelope_toReal_eq_prox_value f hproper hlam x p hp
  have hxh := extendedMoreauEnvelope_toReal_eq_prox_value f hproper hlam (x + h) q hq
  have hlip := moreauEnvelope_gradient_lipschitz f prox hproper hlsc hconv hlam hprox x (x + h)
  have hlip' : ‖lam⁻¹ • ((x + h) - q) - lam⁻¹ • (x - p)‖ ≤ lam⁻¹ * ‖h‖ := by
    calc
      ‖lam⁻¹ • ((x + h) - q) - lam⁻¹ • (x - p)‖ =
          ‖-(lam⁻¹ • (x - prox lam x) - lam⁻¹ • (x + h - prox lam (x + h)))‖ := by
            congr 1
            dsimp [p, q]
            module
      _ = ‖lam⁻¹ • (x - prox lam x) - lam⁻¹ • (x + h - prox lam (x + h))‖ := norm_neg _
      _ ≤ lam⁻¹ * ‖x - (x + h)‖ := hlip
      _ = lam⁻¹ * ‖h‖ := by
        rw [show x - (x + h) = -h by module, norm_neg]
  have hinner := neg_le_of_abs_le
    (abs_real_inner_le_norm (lam⁻¹ • ((x + h) - q) - lam⁻¹ • (x - p)) h)
  have hsplit : x - q = ((x + h) - q) - h := by module
  rw [hsplit] at hineq
  simp_rw [norm_sub_sq_real] at hineq
  rw [inner_sub_left] at hinner
  rw [inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial] at hinner
  rw [hxh, hx, inner_smul_left, starRingEnd_apply, star_trivial]
  simp_rw [norm_sub_sq_real]
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hnorm : 0 ≤ ‖h‖ := norm_nonneg _
  field_simp [hlam0] at hineq ⊢
  dsimp [p, q] at hineq hlip' hinner ⊢
  nlinarith [mul_le_mul_of_nonneg_right hlip' hnorm]

private theorem extendedMoreauEnvelope_hasFDerivAt_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (ERealFunction.epigraph f))
    {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) (x : H) :
    HasFDerivAt (fun y => (extendedMoreauEnvelope f lam y).toReal)
      (innerSL ℝ (lam⁻¹ • (x - prox lam x))) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := 3 / (2 * lam)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine Metric.eventually_nhds_iff.2 ⟨ε / C, div_pos hε hC, ?_⟩
  intro h hh
  have hdist : ‖h‖ < ε / C := by simpa [dist_eq_norm] using hh
  have hupper := moreauEnvelope_upper_remainder_local f prox hproper hlam hprox x h
  have hlower := moreauEnvelope_lower_remainder_local f prox hproper hlsc hconv hlam hprox x h
  have hnorm : 0 ≤ ‖h‖ := norm_nonneg _
  have hsmall : C * ‖h‖ ≤ ε := by
    simpa [mul_comm] using le_of_lt ((lt_div_iff₀ hC).1 hdist)
  have hquad : C * ‖h‖ ^ 2 ≤ ε * ‖h‖ := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hnorm]
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · dsimp [C] at hlower hquad ⊢
    have hlow_eq : 3 * ‖h‖ ^ 2 / (2 * lam) = 3 / (2 * lam) * ‖h‖ ^ 2 := by
      field_simp [ne_of_gt hlam]
    rw [hlow_eq] at hlower
    nlinarith
  · dsimp [C] at hupper hquad ⊢
    have hupper' : ‖h‖ ^ 2 / (2 * lam) ≤ 3 / (2 * lam) * ‖h‖ ^ 2 := by
      have hsq : 0 ≤ ‖h‖ ^ 2 := sq_nonneg _
      field_simp [ne_of_gt hlam]
      nlinarith
    exact hupper.trans (hupper'.trans hquad)

/-- Gradient formula and Lipschitz bound for the Moreau envelope. -/
theorem moreauEnvelope_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (prox : ℝ → H → H) (hproper : ERealFunction.IsProper f)
    (hlsc : LowerSemicontinuous f) (hconv : Convex ℝ (ERealFunction.epigraph f)) {lam : ℝ} (hlam : 0 < lam)
    (hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x)) :
    Differentiable ℝ (fun x => (extendedMoreauEnvelope f lam x).toReal) ∧
      (∀ x, fderiv ℝ (fun x => (extendedMoreauEnvelope f lam x).toReal) x = fun v => inner ℝ ((lam⁻¹) • (x - prox lam x)) v) ∧
      ∀ x y, ‖(lam⁻¹) • (x - prox lam x) - (lam⁻¹) • (y - prox lam y)‖ ≤ lam⁻¹ * ‖x - y‖ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (extendedMoreauEnvelope_hasFDerivAt_local f prox hproper hlsc hconv hlam hprox x).differentiableAt
  · intro x
    rw [(extendedMoreauEnvelope_hasFDerivAt_local f prox hproper hlsc hconv hlam hprox x).fderiv]
    ext v
    change inner ℝ (lam⁻¹ • (x - prox lam x)) v = _
    rw [inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial]
  · intro x y
    exact moreauEnvelope_gradient_lipschitz f prox hproper hlsc hconv hlam hprox x y

/-- The Moreau envelope of a proper lower semicontinuous convex function on a real Hilbert
space is finite and continuously differentiable, with Lipschitz gradient. -/
theorem extendedMoreauEnvelope_smooth {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal)
    (hproper : ERealFunction.IsProper f) (hlsc : LowerSemicontinuous f)
    (hconv : Convex ℝ (ERealFunction.epigraph f)) {lam : ℝ} (hlam : 0 < lam) :
    ∃ p : H → H,
      (∀ x, IsExtendedProximalPoint f lam x (p x)) ∧
      (∀ x, extendedMoreauEnvelope f lam x ≠ ⊥ ∧ extendedMoreauEnvelope f lam x ≠ ⊤) ∧
      ContDiff ℝ 1 (fun x => (extendedMoreauEnvelope f lam x).toReal) ∧
      (∀ x, HasGradientAt (fun y => (extendedMoreauEnvelope f lam y).toReal)
        (lam⁻¹ • (x - p x)) x) ∧
      LipschitzWith ⟨lam⁻¹, (inv_pos.mpr hlam).le⟩ (fun x => lam⁻¹ • (x - p x)) := by
  classical
  choose p hp using fun x => (extended_proximal_exists_unique f hproper hlsc hconv hlam x).exists
  let prox : ℝ → H → H := fun _ => p
  let grad : H → H := fun x => lam⁻¹ • (x - p x)
  have hprox : ∀ x, IsExtendedProximalPoint f lam x (prox lam x) := hp
  have hlip : LipschitzWith ⟨lam⁻¹, (inv_pos.mpr hlam).le⟩ grad :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      simpa only [dist_eq_norm] using
        moreauEnvelope_gradient_lipschitz f prox hproper hlsc hconv hlam hprox x y
  have hderiv (x : H) :
      HasFDerivAt (fun y => (extendedMoreauEnvelope f lam y).toReal)
        (InnerProductSpace.toDual ℝ H (grad x)) x := by
    have hdual : InnerProductSpace.toDual ℝ H (grad x) = innerSL ℝ (grad x) := by
      ext v
      rfl
    rw [hdual]
    exact extendedMoreauEnvelope_hasFDerivAt_local f prox hproper hlsc hconv hlam hprox x
  refine ⟨p, hp, ?_, ?_, fun x => hasGradientAt_iff_hasFDerivAt.mpr (hderiv x), hlip⟩
  · intro x
    rw [extendedMoreauEnvelope_eq_prox_value f hproper hlam x (p x) (hp x)]
    exact ⟨EReal.add_ne_bot_iff.mpr ⟨hproper.1 _, EReal.coe_ne_bot _⟩,
      EReal.add_ne_top (extended_proximal_value_ne_top f hproper hlam x _ (hp x))
        (EReal.coe_ne_top _)⟩
  · exact contDiff_one_iff_hasFDerivAt.mpr
      ⟨fun x => InnerProductSpace.toDual ℝ H (grad x),
        (InnerProductSpace.toDual ℝ H).continuous.comp hlip.continuous, hderiv⟩

end Attouch2019
