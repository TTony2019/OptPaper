import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_2
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_1
import Foundation.FixedPoint.Nonexpansive

namespace AttouchContinuousNewton

/-- Classical regularity on the physical time domain. Derivatives at zero refer
 to a differentiable extension and therefore agree with the right derivative. -/
structure ClassicalHalfLineTrajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℝ → E) : Prop where
  hasDeriv_x : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (deriv x t) t
  continuous_x : ContinuousOn x (Set.Ici 0)

/-- P2: the supplied genuine gradient of a C² objective is C¹. -/
theorem comparison_grad_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E)
    (hf : ContDiff ℝ 2 f) (hgrad : ∀ y, HasGradientAt f (grad y) y) :
    ContDiff ℝ 1 grad := by
  rw [← gradient_eq hgrad]
  exact ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff).comp
    (hf.fderiv_right (m := 1) (by norm_num))

/-- P2: genuine differentiation of the gradient along a classical path. -/
theorem comparison_gradient_path_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (x : ℝ → E)
    (hf : ContDiff ℝ 2 f) (hgrad : ∀ y, HasGradientAt f (grad y) y)
    (hx : ClassicalHalfLineTrajectory x) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => grad (x s))
      ((fderiv ℝ grad (x t)) (deriv x t)) t := by
  exact (((comparison_grad_contDiff f grad hf hgrad).differentiable (by norm_num)
    (x t)).hasFDerivAt).comp_hasDerivAt t (hx.hasDeriv_x t ht)

/-- P2: the model's Hessian-vector field agrees with the C¹ gradient derivative. -/
theorem comparison_hessVel_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (x hessVel : ℝ → E)
    (hf : ContDiff ℝ 2 f) (hgrad : ∀ y, HasGradientAt f (grad y) y)
    (hx : ClassicalHalfLineTrajectory x)
    (hhess : ∀ t, 0 ≤ t → hessVel t = deriv (fun s => grad (x s)) t)
    (t : ℝ) (ht : 0 ≤ t) :
    hessVel t = (fderiv ℝ grad (x t)) (deriv x t) := by
  exact (hhess t ht).trans
    (comparison_gradient_path_hasDerivAt f grad x hf hgrad hx t ht).deriv

/-- P2: strong convexity on each two-point bounded set implies gradient monotonicity. -/
theorem comparison_gradient_monotone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ)
    (hA : Assumption1 f grad α ε) (y z : E) :
    0 ≤ inner ℝ (grad y - grad z) (y - z) := by
  obtain ⟨μ, hμ, hstrong⟩ := hA.strongly_convex_on_bounded {y, z}
    ((Set.finite_singleton z).insert y).isBounded
  exact (mul_nonneg hμ.le (sq_nonneg ‖y - z‖)).trans
    (hstrong y (by simp) z (by simp))

/-- P2: differentiating gradient monotonicity along a line gives the Hessian sign. -/
theorem comparison_hessian_nonnegative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ)
    (hA : Assumption1 f grad α ε)
    (hgrad : ∀ y, HasGradientAt f (grad y) y) (y v : E) :
    0 ≤ inner ℝ ((fderiv ℝ grad y) v) v := by
  have hmono : Monotone (fun t : ℝ => inner ℝ (grad (y + t • v)) v) := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hst
    · exact le_rfl
    · have hp := comparison_gradient_monotone f grad α ε hA
        (y + t • v) (y + s • v)
      have heq : y + t • v - (y + s • v) = (t - s) • v := by module
      rw [heq, inner_smul_right, inner_sub_left] at hp
      nlinarith
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
  have hg := (((comparison_grad_contDiff f grad
    hA.twice_continuously_differentiable hgrad).differentiable (by norm_num)
      (y + (0 : ℝ) • v)).hasFDerivAt).comp_hasDerivAt 0 hline
  have hd := hg.inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hn := hd.nonneg_of_monotone hmono
  simpa only [zero_smul, add_zero, inner_zero_right, zero_add] using hn


/-- P3: half-line differentiability gives genuine total derivatives at positive times. -/
theorem comparison_coefficient_hasDerivAt
    (a : ℝ → ℝ) (ha : DifferentiableOn ℝ a (Set.Ici 0))
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt a (derivWithin a (Set.Ici 0) t) t := by
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact ((ha t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt

/-- P3: coefficient right continuity uses no regularity of negative-time extensions. -/
theorem comparison_coefficients_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ)
    (hA : Assumption1 f grad α ε) :
    ContinuousOn α (Set.Ici 0) ∧ ContinuousOn ε (Set.Ici 0) ∧
      ContinuousOn (derivWithin ε (Set.Ici 0)) (Set.Ici 0) := by
  exact ⟨hA.alpha_differentiable.continuousOn,
    (hA.epsilon_twice_continuously_differentiable.differentiableOn (by norm_num)).continuousOn,
    (hA.epsilon_twice_continuously_differentiable.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num))⟩

/-- P3: momentum cancels the Hessian term in the positive-time VM equation. -/
theorem comparison_momentum_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E)
    (hA : Assumption1 f grad α ε)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ε s • deriv x s + β • grad (x s))
      ((derivWithin ε (Set.Ici 0) t - α t) • deriv x t - grad (x t)) t := by
  have hg := comparison_gradient_path_hasDerivAt f grad x
    hA.twice_continuously_differentiable hvm.1 hx t ht.le
  have hh := comparison_hessVel_eq f grad x hessVel
    hA.twice_continuously_differentiable hvm.1 hx hvm.2.2 t ht.le
  have hp := ((comparison_coefficient_hasDerivAt ε (hA.epsilon_twice_continuously_differentiable.differentiableOn (by norm_num)) t ht).smul
    (hxx t ht)).add (hg.const_smul β)
  convert hp using 1
  rw [← hh, sub_smul]
  have heq := hvm.2.1 (t := t) ht.le
  calc
    derivWithin ε (Set.Ici 0) t • deriv x t - α t • deriv x t - grad (x t) =
        ε t • deriv (deriv x) t + derivWithin ε (Set.Ici 0) t • deriv x t +
          β • hessVel t -
          (ε t • deriv (deriv x) t + α t • deriv x t + β • hessVel t +
            grad (x t)) := by abel
    _ = ε t • deriv (deriv x) t + derivWithin ε (Set.Ici 0) t • deriv x t +
        β • hessVel t := by rw [heq, sub_zero]

/-- P3: the momentum satisfies a scalar linear equation on positive times. -/
theorem comparison_momentum_linear_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E)
    (hA : Assumption1 f grad α ε)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => ε s • deriv x s + β • grad (x s))
      (((derivWithin ε (Set.Ici 0) t - α t) / ε t) •
          (ε t • deriv x t + β • grad (x t)) -
        (1 + β * ((derivWithin ε (Set.Ici 0) t - α t) / ε t)) • grad (x t)) t := by
  convert comparison_momentum_hasDerivAt f grad α ε β x hessVel
    hA hvm hx hxx t ht using 1
  have he : ε t ≠ 0 := ne_of_gt (hA.epsilon_positive t ht.le)
  simp only [smul_add, smul_smul, add_smul, one_smul]
  rw [div_mul_cancel₀ _ he]
  module

/-- P3: the scalar linear momentum coefficient extends continuously to zero. -/
theorem comparison_momentum_coefficient_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ)
    (hA : Assumption1 f grad α ε) :
    ContinuousOn (fun t => (derivWithin ε (Set.Ici 0) t - α t) / ε t)
      (Set.Ici 0) := by
  exact ((hA.epsilon_twice_continuously_differentiable.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).sub
    hA.alpha_differentiable.continuousOn).div
      (hA.epsilon_twice_continuously_differentiable.differentiableOn (by norm_num)).continuousOn
      (fun t ht => ne_of_gt (hA.epsilon_positive t ht))

/-- P3: an integrating factor gives a right limit for the scalar-linear momentum
 equation, without assuming continuity of the momentum at zero. -/
theorem comparison_linear_momentum_right_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : ℝ → ℝ) (b p : ℝ → E) (ha : Continuous a) (hb : Continuous b)
    (hp : ∀ t, 0 < t → HasDerivAt p (a t • p t + b t) t) :
    ∃ L : E, Filter.Tendsto p (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, a s
  have hA : ∀ t, HasDerivAt A (a t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  let m : ℝ → ℝ := fun t => Real.exp (-A t)
  have hm : ∀ t, HasDerivAt m (-(m t * a t)) t := by
    intro t
    simpa only [m, mul_neg] using (hA t).neg.exp
  have hmc : Continuous m := continuous_iff_continuousAt.mpr
    (fun t => (hm t).continuousAt)
  have hmb : Continuous (fun t => m t • b t) := hmc.smul hb
  let Q : ℝ → E := fun t => ∫ s in (0 : ℝ)..t, m s • b s
  have hQ : ∀ t, HasDerivAt Q (m t • b t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hmb.intervalIntegrable 0 t)
      (hmb.stronglyMeasurableAtFilter _ _) hmb.continuousAt
  let F : ℝ → E := fun t => m t • p t - Q t
  have hF : ∀ t, 0 < t → HasDerivAt F 0 t := by
    intro t ht
    convert ((hm t).smul (hp t ht)).sub (hQ t) using 1
    dsimp [F]
    simp only [smul_add, neg_smul, smul_smul]
    module
  have hconst : ∀ t, 0 < t → F t = F 1 := by
    intro t ht
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hF s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hF s hs).deriv) ht (by norm_num)
  let P : ℝ → E := fun t => (m t)⁻¹ • (F 1 + Q t)
  have hPc : Continuous P := (hmc.inv₀ (fun t => Real.exp_ne_zero _)).smul
    (continuous_const.add (continuous_iff_continuousAt.mpr
      (fun t => (hQ t).continuousAt)))
  have heq : ∀ t, 0 < t → P t = p t := by
    intro t ht
    have he := hconst t ht
    dsimp [F] at he
    dsimp [P, F]
    rw [← he, sub_add_cancel, inv_smul_smul₀ (Real.exp_ne_zero _)]
  refine ⟨P 0, Filter.Tendsto.congr' ?_
    (hPc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩
  exact Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => heq t ht)

/-- P3: positivity of the mass recovers a velocity right limit from momentum. -/
theorem comparison_velocity_right_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E)
    (hA : Assumption1 f grad α ε)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    ∃ v : E, Filter.Tendsto (deriv x) (nhdsWithin 0 (Set.Ioi 0)) (nhds v) := by
  let a : ℝ → ℝ := fun t => (derivWithin ε (Set.Ici 0) t - α t) / ε t
  let g : ℝ → E := fun t => grad (x t)
  let p : ℝ → E := fun t => ε t • deriv x t + β • g t
  have ha : ContinuousOn a (Set.Ici 0) :=
    comparison_momentum_coefficient_continuousOn f grad α ε hA
  have hg : ContinuousOn g (Set.Ici 0) :=
    (comparison_grad_contDiff f grad hA.twice_continuously_differentiable
      hvm.1).continuous.comp_continuousOn hx.continuous_x
  have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hmem : ∀ t : ℝ, max t 0 ∈ Set.Ici (0 : ℝ) := fun t => le_max_right t 0
  let ae : ℝ → ℝ := fun t => a (max t 0)
  let ge : ℝ → E := fun t => g (max t 0)
  have hae : Continuous ae := ha.comp_continuous hc hmem
  have hge : Continuous ge := hg.comp_continuous hc hmem
  obtain ⟨L, hL⟩ := comparison_linear_momentum_right_limit ae
    (fun t => -(1 + β * ae t) • ge t) p hae
    ((continuous_const.add (continuous_const.mul hae)).neg.smul hge) (by
      intro t ht
      simpa only [ae, ge, max_eq_left ht.le, neg_smul, sub_eq_add_neg] using
        comparison_momentum_linear_hasDerivAt f grad α ε β x hessVel
          hA hvm hx hxx t ht)
  have he : Filter.Tendsto ε (nhdsWithin 0 (Set.Ioi 0)) (nhds (ε 0)) :=
    ((hA.epsilon_twice_continuously_differentiable.differentiableOn (by norm_num)).continuousOn 0 (by simp only [Set.mem_Ici, le_refl])).mono
      (Set.Ioi_subset_Ici_self)
  have hg0 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    (hg 0 (by simp only [Set.mem_Ici, le_refl])).mono Set.Ioi_subset_Ici_self
  refine ⟨(ε 0)⁻¹ • (L - β • g 0), Filter.Tendsto.congr' ?_
    ((he.inv₀ (ne_of_gt (hA.epsilon_positive 0 le_rfl))).smul
      (hL.sub (hg0.const_smul β)))⟩
  exact Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => by
    dsimp [p]
    rw [add_sub_cancel_right, inv_smul_smul₀
      (ne_of_gt (hA.epsilon_positive t ht.le))])

/-- P3: the endpoint derivative identifies the right velocity limit; no right
acceleration at zero is assumed. -/
theorem comparison_velocity_continuousWithinAt_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E)
    (hA : Assumption1 f grad α ε)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    ContinuousWithinAt (deriv x) (Set.Ici 0) 0 := by
  obtain ⟨v, hv⟩ := comparison_velocity_right_limit f grad α ε β x hessVel
    hA hvm hx hxx
  have hd : HasDerivWithinAt x v (Set.Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun t ht => (hx.hasDeriv_x t ht).differentiableAt.differentiableWithinAt)
      (hx.continuous_x 0 (by simp only [Set.mem_Ici, le_refl]))
      (Filter.mem_of_superset self_mem_nhdsWithin Set.Ioi_subset_Ici_self) hv
  have heq : v = deriv x 0 :=
    (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      ((hx.hasDeriv_x 0 le_rfl).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0))
  rw [heq] at hv
  have hc : ContinuousWithinAt (deriv x) (Set.Ioi 0) 0 := hv
  have hs : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
    ext t
    simp only [Set.mem_insert_iff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro (rfl | ht)
      · exact le_rfl
      · exact ht.le
    · intro ht
      rcases eq_or_lt_of_le ht with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  simpa only [hs] using hc.insert

/-- P3: velocity is continuous on the half-line using only positive-time
second differentiability. -/
theorem comparison_velocity_continuousOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E)
    (hA : Assumption1 f grad α ε)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    ContinuousOn (deriv x) (Set.Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    exact comparison_velocity_continuousWithinAt_zero f grad α ε β x
      hessVel hA hvm hx hxx
  · exact (hxx t h).continuousAt.continuousWithinAt

/-- The unshifted mechanical energy decreases along a genuine classical VM path.
This vector-valued version needs no unproved existence theorem. -/
theorem comparison_energy_antitone
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E) (hA : Assumption1 f grad α ε) (hβ : 0 ≤ β)
    (hvm : VMDINAVD f grad ε α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x)
    (hxx : ∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) :
    AntitoneOn (fun t => ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t)) (Set.Ici 0) := by
  have hv := comparison_velocity_continuousOn f grad α ε β x hessVel hA hvm hx hxx
  have hc : ContinuousOn (fun t => ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t))
      (Set.Ici 0) :=
    ((hA.epsilon_twice_continuously_differentiable.continuousOn.div_const 2).mul
      (hv.norm.pow 2)).add
      (hA.twice_continuously_differentiable.continuous.comp_continuousOn hx.continuous_x)
  have hd : ∀ t, 0 < t → HasDerivAt
      (fun t => ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t))
      (deriv ε t / 2 * ‖deriv x t‖ ^ 2 - α t * ‖deriv x t‖ ^ 2 -
        β * inner ℝ (hessVel t) (deriv x t)) t := by
    intro t ht
    have he := ((hA.epsilon_twice_continuously_differentiable.differentiableOn
      (by norm_num)).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
    have hf := (hvm.1 (x t)).hasFDerivAt.comp_hasDerivAt t (hx.hasDeriv_x t ht.le)
    have hv' := (hxx t ht).norm_sq
    have hcalc := ((he.div_const 2).mul hv').add hf
    have heq := congrArg (fun z : E => inner ℝ z (deriv x t)) (hvm.2.1 ht.le)
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq] at heq
    rw [← real_inner_comm (deriv (deriv x) t) (deriv x t)] at heq
    convert hcalc using 1
    simp only [InnerProductSpace.toDual_apply_apply]
    nlinarith [heq]
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hc
  · intro t ht
    exact (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : 0 < t := by simpa using ht
    rw [(hd t ht').deriv]
    have he : deriv ε t ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht')]
      exact hA.epsilon_antitone.derivWithin_nonpos
    have hh := comparison_hessVel_eq f grad x hessVel
      hA.twice_continuously_differentiable hvm.1 hx (fun t ht => hvm.2.2 ht) t ht'.le
    have hp : 0 ≤ inner ℝ (hessVel t) (deriv x t) := by
      rw [hh]
      exact comparison_hessian_nonnegative f grad α ε hA hvm.1 (x t) (deriv x t)
    have h1 := mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg he (by norm_num : (0:ℝ) ≤ 2))
      (sq_nonneg ‖deriv x t‖)
    have h2 := mul_nonneg (hA.alpha_nonnegative t ht'.le) (sq_nonneg ‖deriv x t‖)
    have h3 := mul_nonneg hβ hp
    linarith

/-- Every classical LM trajectory stays in its initial objective sublevel.
The same proof covers continuous Newton by setting `α = 0`. -/
theorem comparison_lm_sublevel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E) (hA : Assumption1 f grad α ε) (hβ : 0 ≤ β)
    (hlm : LevenbergMarquardt f grad α β x hessVel)
    (hx : ClassicalHalfLineTrajectory x) :
    ∀ t, 0 ≤ t → f (x t) ≤ f (x 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => f (x s))
      (inner ℝ (grad (x t)) (deriv x t)) t := by
    intro t ht
    exact (hlm.1 (x t)).hasFDerivAt.comp_hasDerivAt t (hx.hasDeriv_x t ht)
  have hanti : AntitoneOn (fun t => f (x t)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      (hA.twice_continuously_differentiable.continuous.comp_continuousOn hx.continuous_x)
    · intro t ht
      exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      change deriv (fun s => f (x s)) t ≤ 0
      rw [(hd t ht').deriv]
      have heq := congrArg (fun z : E => inner ℝ z (deriv x t)) (hlm.2.1 ht')
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq] at heq
      have hh := comparison_hessVel_eq f grad x hessVel
        hA.twice_continuously_differentiable hlm.1 hx (fun t ht => hlm.2.2 ht) t ht'
      have hp : 0 ≤ inner ℝ (hessVel t) (deriv x t) := by
        rw [hh]
        exact comparison_hessian_nonnegative f grad α ε hA hlm.1 (x t) (deriv x t)
      have h1 := mul_nonneg (hA.alpha_nonnegative t ht') (sq_nonneg ‖deriv x t‖)
      have h2 := mul_nonneg hβ hp
      linarith
  exact fun t ht => hanti (show (0:ℝ) ∈ Set.Ici 0 from by simp) ht ht

/-- Coercivity gives an attained lower bound in the finite-dimensional setting
of the paper. -/
theorem comparison_exists_minimizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ)
    (hA : Assumption1 f grad α ε) : ∃ z, ∀ y, f z ≤ f y := by
  let K := {y : E | f y ≤ f 0}
  have hK : IsCompact K := (Metric.isCompact_iff_isClosed_bounded).2
    ⟨isClosed_le hA.twice_continuously_differentiable.continuous continuous_const,
      hA.coercive (f 0)⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn ⟨0, show (0:E) ∈ K from by simp [K]⟩
    hA.twice_continuously_differentiable.continuous.continuousOn
  refine ⟨z, fun y => ?_⟩
  by_cases hy : f y ≤ f 0
  · exact hmin hy
  · exact hz.trans (le_of_not_ge hy)

/-- A damped vector equation with a continuous scalar majorant. The derivative
itself need not be continuous (in particular `α'` need not be continuous). -/
theorem comparison_damped_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u du : ℝ → E) (b : ℝ → ℝ) (β : ℝ)
    (hu : ContinuousOn u (Set.Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt u (-(1 / β) • u t + du t) t)
    (hb : ContinuousOn b (Set.Ici 0))
    (hbound : ∀ t, 0 < t → ‖du t‖ ≤ b t) :
    ∀ t, 0 ≤ t → ‖u t‖ ≤ Real.exp (-t / β) * ‖u 0‖ +
      ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * b s := by
  intro t ht
  let v := fun s => Real.exp ((s - t) / β) • u s
  have hv : ContinuousOn v (Set.Icc 0 t) := by
    exact (by fun_prop : Continuous (fun s : ℝ => Real.exp ((s - t) / β))).continuousOn.smul
      (hu.mono Set.Icc_subset_Ici_self)
  have hderiv : ∀ s, 0 < s → HasDerivAt v
      (Real.exp ((s - t) / β) • du s) s := by
    intro s hs
    have he := (((hasDerivAt_id s).sub_const t).div_const β).exp
    convert he.smul (hd s hs) using 1
    simp only [id_eq, smul_add, smul_smul]
    module
  have hmajor : ContinuousOn (fun s => Real.exp ((s - t) / β) * b s) (Set.Icc 0 t) :=
    (by fun_prop : Continuous (fun s : ℝ => Real.exp ((s - t) / β))).continuousOn.mul
      (hb.mono Set.Icc_subset_Ici_self)
  have hraw := norm_sub_le_integral_of_norm_deriv_le_of_le ht hv
    (fun s hs => (hderiv s hs.1).differentiableAt.differentiableWithinAt)
    (by
      filter_upwards [] with s hs
      rw [(hderiv s hs.1).deriv, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbound s hs.1) (Real.exp_pos _).le)
    (hmajor.intervalIntegrable_of_Icc ht)
  have htri := norm_le_norm_sub_add (v t) (v 0)
  have hv0 : ‖v 0‖ = Real.exp (-t / β) * ‖u 0‖ := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hvt : v t = u t := by simp [v]
  rw [hvt] at hraw htri
  rw [hv0] at htri
  linarith
/-- A comparison estimate obtained from a damped momentum defect. -/
theorem comparison_from_defect
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (grad : E → E) (x y e u du : ℝ → E) (w : ℝ → ℝ)
    (β μ D K J : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hu : ContinuousOn u (Set.Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt u (-(1 / β) • u t + du t) t)
    (hw : ContinuousOn w (Set.Ici 0)) (hwpos : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hdu : ∀ t, 0 < t → ‖du t‖ ≤ K * w t)
    (he : ∀ t, 0 ≤ t → ‖e t‖ ≤ D * w t)
    (hu0 : ‖u 0‖ ≤ J)
    (hid : ∀ t, 0 ≤ t → β • (grad (x t) - grad (y t)) = u t - e t)
    (hmono : ∀ t, 0 ≤ t → μ * ‖x t - y t‖ ^ 2 ≤
      inner ℝ (grad (x t) - grad (y t)) (x t - y t)) :
    ∀ t, 0 ≤ t → ‖x t - y t‖ ≤ (J + D + K) / (β * μ) *
      (Real.exp (-t / β) + w t +
        ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s) := by
  intro t ht
  have hub := comparison_damped_bound u du (fun s => K * w s) β hu hd
    (continuousOn_const.mul hw) hdu t ht
  have hi : (∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * (K * w s)) =
      K * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    ring
  rw [hi] at hub
  have hb0 := mul_le_mul_of_nonneg_left hu0 (Real.exp_pos (-t / β)).le
  have he' := he t ht
  have hgrad : β * ‖grad (x t) - grad (y t)‖ ≤
      Real.exp (-t / β) * J + D * w t +
        K * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
    have hnorm := congrArg norm (hid t ht)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ] at hnorm
    have htri := norm_sub_le (u t) (e t)
    linarith
  have hdist := distance_le_grad_difference_of_strong_monotone grad μ
    (x t) (y t) (hmono t ht)
  have hs := mul_le_mul_of_nonneg_left hdist hβ.le
  have hi0 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (Real.exp_pos _).le (hwpos s hs.1)
  have hnum : β * μ * ‖x t - y t‖ ≤ (J + D + K) *
      (Real.exp (-t / β) + w t +
        ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s) := by
    nlinarith [hwpos t ht, Real.exp_pos (-t / β),
      mul_nonneg hD (Real.exp_pos (-t / β)).le,
      mul_nonneg hK (Real.exp_pos (-t / β)).le,
      mul_nonneg hJ (hwpos t ht), mul_nonneg hK (hwpos t ht),
      mul_nonneg hJ hi0, mul_nonneg hD hi0]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos hβ hμ)).2
  nlinarith only [hnum]

/-- Continuous Newton also decreases the objective. -/
theorem comparison_cn_sublevel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (β : ℝ)
    (x hessVel : ℝ → E) (hA : Assumption1 f grad α ε) (hβ : 0 ≤ β)
    (hcn : ContinuousNewton f grad β x hessVel)
    (hx : ClassicalHalfLineTrajectory x) :
    ∀ t, 0 ≤ t → f (x t) ≤ f (x 0) := by
  let A0 : Assumption1 f grad (fun _ => 0) ε :=
    { hA with
      alpha_antitone := fun _ _ _ _ _ => le_rfl
      alpha_nonnegative := fun _ _ => le_rfl
      alpha_differentiable := differentiableOn_const _
      alpha_zero_nonnegative := le_rfl }
  have hm : LevenbergMarquardt f grad (fun _ => 0) β x hessVel := by
    refine ⟨hcn.1, ?_, hcn.2.2⟩
    intro t ht
    simpa using hcn.2.1 ht
  exact comparison_lm_sublevel f grad (fun _ => 0) ε β x hessVel A0 hβ hm hx

/-- Newton's gradient satisfies its scalar exponential decay equation. -/
theorem comparison_cn_gradient_deriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (β : ℝ) (x hessVel : ℝ → E)
    (hf : ContDiff ℝ 2 f) (hβ : β ≠ 0)
    (hcn : ContinuousNewton f grad β x hessVel)
    (hx : ClassicalHalfLineTrajectory x) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s => grad (x s)) (-(1 / β) • grad (x t)) t := by
  have hg := comparison_gradient_path_hasDerivAt f grad x hf hcn.1 hx t ht
  have heq := hcn.2.1 ht
  have hh := comparison_hessVel_eq f grad x hessVel hf hcn.1 hx
    (fun _ ht => hcn.2.2 ht) t ht
  rw [hh] at heq
  have hd : (fderiv ℝ grad (x t)) (deriv x t) = -(1 / β) • grad (x t) := by
    apply (smul_right_injective E hβ)
    dsimp only
    rw [smul_smul]
    have hb : β * -(1 / β) = -1 := by field_simp
    rw [hb, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left heq
  exact hd ▸ hg
/-- A comparison estimate obtained from a damped momentum defect. -/
theorem comparison_from_defect_sharp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (grad : E → E) (x y e u du : ℝ → E) (w : ℝ → ℝ)
    (β μ D K J : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hu : ContinuousOn u (Set.Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt u (-(1 / β) • u t + du t) t)
    (hw : ContinuousOn w (Set.Ici 0)) (hwpos : ∀ t, 0 ≤ t → 0 ≤ w t)
    (hdu : ∀ t, 0 < t → ‖du t‖ ≤ K * w t)
    (he : ∀ t, 0 ≤ t → ‖e t‖ ≤ D * w t)
    (hu0 : ‖u 0‖ ≤ J)
    (hid : ∀ t, 0 ≤ t → β • (grad (x t) - grad (y t)) = u t - e t)
    (hmono : ∀ t, 0 ≤ t → μ * ‖x t - y t‖ ^ 2 ≤
      inner ℝ (grad (x t) - grad (y t)) (x t - y t)) :
    ∀ t, 0 ≤ t → ‖x t - y t‖ ≤ J / (β * μ) * Real.exp (-t / β) +
      D / (β * μ) * w t + K / (β * μ) *
        ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
  intro t ht
  have hub := comparison_damped_bound u du (fun s => K * w s) β hu hd
    (continuousOn_const.mul hw) hdu t ht
  have hi : (∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * (K * w s)) =
      K * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext s
    ring
  rw [hi] at hub
  have hb0 := mul_le_mul_of_nonneg_left hu0 (Real.exp_pos (-t / β)).le
  have he' := he t ht
  have hgrad : β * ‖grad (x t) - grad (y t)‖ ≤
      Real.exp (-t / β) * J + D * w t +
        K * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
    have hnorm := congrArg norm (hid t ht)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ] at hnorm
    have htri := norm_sub_le (u t) (e t)
    linarith
  have hdist := distance_le_grad_difference_of_strong_monotone grad μ
    (x t) (y t) (hmono t ht)
  have hs := mul_le_mul_of_nonneg_left hdist hβ.le
  have hnum : β * μ * ‖x t - y t‖ ≤
      Real.exp (-t / β) * J + D * w t +
        K * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s := by
    nlinarith only [hgrad, hs]
  have hh : ‖x t - y t‖ ≤ (Real.exp (-t / β) * J + D * w t +
      K * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s) / (β * μ) := by
    apply (le_div_iff₀ (mul_pos hβ hμ)).2
    nlinarith only [hnum]
  convert hh using 1 <;> ring


end AttouchContinuousNewton
