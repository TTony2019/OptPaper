import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_1

open Filter Asymptotics
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def nagCentered (X : ℝ → H) (t h : ℝ) : H :=
  (h ^ 2)⁻¹ • (X (t + h) - (2 : ℝ) • X t + X (t - h))

private noncomputable def nagBackward (X : ℝ → H) (t h : ℝ) : H :=
  h⁻¹ • (X t - X (t - h))

private noncomputable def nagLookahead (α : ℝ) (X : ℝ → H) (t h : ℝ) : H :=
  X t + (1 - α * h / (t + α * h / 2)) • (X t - X (t - h))

/-- Equation (3.4) after normalizing the coefficient of the Taylor acceleration. -/
noncomputable def nagDiscreteResidual (α : ℝ) (f : H → ℝ) (X : ℝ → H) (t h : ℝ) : H :=
  let c := 1 + α * h / (2 * t)
  c • nagCentered X t h + (α / t) • nagBackward X t h +
    c • gradient f (nagLookahead α X t h)

/-- On the grid from Theorem 3.1, a sampled NAG trajectory has zero residual. -/
theorem nagDiscreteResidual_eq_zero (α h : ℝ) (f : H → ℝ) (X : ℝ → H)
    (x y : ℕ → H) (hstep : 0 < h) (hNAG : IsNAG α (h ^ 2) f x y)
    (hsample : ∀ j : ℕ, x j = X (h * ((j : ℝ) - α / 2)))
    (k : ℕ) (hk : 1 ≤ k) (ht : 0 < h * ((k : ℝ) - α / 2)) :
    nagDiscreteResidual α f X (h * ((k : ℝ) - α / 2)) h = 0 := by
  let t : ℝ := h * ((k : ℝ) - α / 2)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hh : h ≠ 0 := ne_of_gt hstep
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hplus : X (t + h) = x (k + 1) := by
    rw [hsample (k + 1), Nat.cast_add, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hminus : X (t - h) = x (k - 1) := by
    rw [hsample (k - 1), Nat.cast_sub hk, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hd : t + α * h / 2 = h * k := by dsimp [t]; ring
  have hm : α * h / (t + α * h / 2) = α / (k : ℝ) := by
    rw [hd]
    field_simp
  have hc : (α / t) * h⁻¹ =
      (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * (α / (k : ℝ)) := by
    field_simp
    dsimp [t]
    ring
  have hw := (hNAG k hk).2.1
  have hu := (hNAG k hk).2.2
  have hlook : nagLookahead α X t h = y k := by
    rw [nagLookahead, hm, ← hsample k, hminus, ← hw]
  have hraw :
      x (k + 1) - (2 : ℝ) • x k + x (k - 1) +
        (α / (k : ℝ)) • (x k - x (k - 1)) +
        (h ^ 2) • gradient f (y k) = 0 := by
    rw [hu, hw]
    module
  change nagDiscreteResidual α f X t h = 0
  rw [nagDiscreteResidual, nagCentered, nagBackward, hlook, hplus, hminus, ← hsample k]
  simp only [smul_smul, hc]
  calc
    _ = ((1 + α * h / (2 * t)) * (h ^ 2)⁻¹) •
        (x (k + 1) - (2 : ℝ) • x k + x (k - 1) +
          (α / (k : ℝ)) • (x k - x (k - 1)) + (h ^ 2) • gradient f (y k)) := by
      have hcoef : (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * h ^ 2 =
          1 + α * h / (2 * t) := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hh), mul_one]
      simp only [smul_add, smul_smul, hcoef]
    _ = 0 := by rw [hraw, smul_zero]

omit [CompleteSpace H] in
private theorem nagTaylorDifferences (X : ℝ → H) (t : ℝ) (hX : ContDiff ℝ 3 X) :
    ((fun h => nagCentered X t h - deriv (deriv X) t) =o[𝓝[>] (0 : ℝ)] fun h => h) ∧
    ((fun h => nagBackward X t h - (deriv X t - (h / 2) • deriv (deriv X) t))
      =o[𝓝[>] (0 : ℝ)] fun h => h) := by
  let v := deriv X t
  let a := deriv (deriv X) t
  let b := iteratedDeriv 3 X t
  let P : ℝ → H := fun h => X t + h • v + (h ^ 2 / 2) • a + (h ^ 3 / 6) • b
  let Q : ℝ → H := fun h => X t + h • v + (h ^ 2 / 2) • a
  have hQ (h : ℝ) : taylorWithinEval X 2 Set.univ t (t + h) = Q h := by
    rw [taylorWithinEval_succ X 1, taylorWithinEval_succ X 0, taylor_within_zero_eval]
    have ha : iteratedDeriv 2 X = deriv (deriv X) := by
      change iteratedDeriv (1 + 1) X = _
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    norm_num [Q, Nat.factorial, v, a, iteratedDerivWithin_univ, iteratedDeriv_one, ha]
    module
  have hP (h : ℝ) : taylorWithinEval X 3 Set.univ t (t + h) = P h := by
    rw [taylorWithinEval_succ X 2, hQ]
    norm_num [P, Q, b, Nat.factorial, iteratedDerivWithin_univ]
    module
  have hplus : Tendsto (fun h : ℝ => t + h) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun h : ℝ => t + h) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))
  have hminus : Tendsto (fun h : ℝ => t + -h) (𝓝 0) (𝓝 t) := by
    have hc : Continuous (fun h : ℝ => t + -h) := by fun_prop
    simpa [ContinuousAt] using hc.continuousAt (x := (0 : ℝ))
  have hthirdPlus : (fun h => X (t + h) - P h) =o[𝓝 0] (fun h => h ^ 3) := by
    refine ((taylor_isLittleO_univ (x₀ := t) (n := 3) hX).comp_tendsto hplus).congr ?_ ?_
    · intro h
      change X (t + h) - taylorWithinEval X 3 Set.univ t (t + h) = _
      rw [hP]
    · intro h
      change (t + h - t) ^ 3 = h ^ 3
      rw [add_sub_cancel_left]
  have hthirdMinus : (fun h => X (t + -h) - P (-h)) =o[𝓝 0] (fun h => h ^ 3) := by
    apply IsLittleO.of_neg_right
    refine ((taylor_isLittleO_univ (x₀ := t) (n := 3) hX).comp_tendsto hminus).congr ?_ ?_
    · intro h
      change X (t + -h) - taylorWithinEval X 3 Set.univ t (t + -h) = _
      rw [hP]
    · intro h
      change (t + -h - t) ^ 3 = -(h ^ 3)
      ring
  have hsecondMinus : (fun h => X (t + -h) - Q (-h)) =o[𝓝 0] (fun h => h ^ 2) := by
    have hsecond := taylor_isLittleO_univ (x₀ := t) (n := 2) (hX.of_le (by norm_num))
    refine (hsecond.comp_tendsto hminus).congr ?_ ?_
    · intro h
      change X (t + -h) - taylorWithinEval X 2 Set.univ t (t + -h) = _
      rw [hQ]
    · intro h
      change (t + -h - t) ^ 2 = h ^ 2
      ring
  have hnonzero : ∀ᶠ h : ℝ in 𝓝[>] 0, h ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ne_of_gt hh
  constructor
  · have hn := (isBigO_refl (fun h : ℝ => (h ^ 2)⁻¹) (𝓝[>] 0)).smul_isLittleO
      ((hthirdPlus.add hthirdMinus).mono nhdsWithin_le_nhds)
    apply hn.congr'
    · filter_upwards [hnonzero] with h hh
      have he : X (t + h) - P h + (X (t + -h) - P (-h)) =
          (X (t + h) - (2 : ℝ) • X t + X (t - h)) - h ^ 2 • a := by
        simp only [P, sub_eq_add_neg]
        module
      rw [he, smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hh), one_smul]
      rfl
    · filter_upwards [hnonzero] with h hh
      change (h ^ 2)⁻¹ * h ^ 3 = h
      field_simp
  · have hn := (isBigO_refl (fun h : ℝ => h⁻¹) (𝓝[>] 0)).smul_isLittleO
      (hsecondMinus.neg_left.mono nhdsWithin_le_nhds)
    apply hn.congr'
    · filter_upwards [hnonzero] with h hh
      change h⁻¹ • -(X (t + -h) - Q (-h)) =
        nagBackward X t h - (v - (h / 2) • a)
      have he : -(X (t + -h) - Q (-h)) =
          X t - X (t - h) - h • v + (h ^ 2 / 2) • a := by
        simp only [Q, sub_eq_add_neg]
        module
      have h2 : h⁻¹ * (h ^ 2 / 2) = h / 2 := by field_simp
      rw [he, smul_add, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hh, one_smul, h2]
      unfold nagBackward
      abel
    · filter_upwards [hnonzero] with h hh
      change h⁻¹ * h ^ 2 = h
      field_simp

/-- The left side of the NAG high-resolution ODE at time `t > 0`. -/
noncomputable def nagODEResidual (α : ℝ) (f : H → ℝ) (X : ℝ → H) (t h : ℝ) : H :=
  deriv (deriv X) t + h • fderiv ℝ (gradient f) (X t) (deriv X t) +
    (α / t) • deriv X t + (1 + α * h / (2 * t)) • gradient f (X t)

private theorem nagDifferentiableGradient (f : H → ℝ) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  let R : StrongDual ℝ H ≃L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact R.differentiable.comp (hd.differentiable one_ne_zero)

/-- The first-order truncation of the normalized NAG residual is the left side of (3.9).
The residual comparison is at each fixed positive time as the temporal step tends to zero. -/
theorem nag_high_resolution_ode (α t : ℝ) (ht : 0 < t) (f : H → ℝ) (X : ℝ → H)
    (hf : ContDiff ℝ 2 f) (hX : ContDiff ℝ 3 X) :
    (fun h => nagDiscreteResidual α f X t h - nagODEResidual α f X t h)
      =o[𝓝[>] (0 : ℝ)] (fun h => h) := by
  let l := 𝓝[>] (0 : ℝ)
  let c : ℝ → ℝ := fun h => 1 + α * h / (2 * t)
  let a := deriv (deriv X) t
  let v := deriv X t
  let g := gradient f (X t)
  let j := fderiv ℝ (gradient f) (X t) v
  obtain ⟨hcenter, hback⟩ := nagTaylorDifferences X t hX
  have hXm : HasDerivAt (fun h => X (t - h)) (-v) 0 := by
    have ht' : HasDerivAt (fun h : ℝ => t - h) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ))
    have hXt : HasDerivAt X v t := ((hX.differentiable (by norm_num)) t).hasDerivAt
    simpa [Function.comp_def] using hXt.scomp_of_eq 0 ht' (by simp)
  have hcoeff : DifferentiableAt ℝ (fun h : ℝ => 1 - α * h / (t + α * h / 2)) 0 := by
    have ht0 := ne_of_gt ht
    fun_prop (disch := simp [ht0])
  have hlook : HasDerivAt (nagLookahead α X t) v 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (X t)).sub hXm
    have he := (hasDerivAt_const (0 : ℝ) (X t)).add (hcoeff.hasDerivAt.smul hd)
    simpa [nagLookahead] using he
  have hlook0 : nagLookahead α X t 0 = X t := by simp [nagLookahead]
  have hgrad0 : HasDerivAt (fun h => gradient f (nagLookahead α X t h)) j 0 :=
    ((nagDifferentiableGradient f hf) (X t)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hlook hlook0.symm
  have hgrad : (fun h => gradient f (nagLookahead α X t h) - (g + h • j))
      =o[l] (fun h => h) := by
    refine ((hasDerivAt_iff_isLittleO_nhds_zero.mp hgrad0).mono
      nhdsWithin_le_nhds).congr_left ?_
    intro h
    simp only [zero_add, hlook0, g]
    abel
  have hc : c =O[l] (fun _ => (1 : ℝ)) := by
    have hcontinuous : Continuous c := by unfold c; fun_prop
    exact (hcontinuous.continuousWithinAt : ContinuousWithinAt c (Set.Ioi 0) 0).isBigO_one ℝ
  have hce : (fun h => c h • (nagCentered X t h - a)) =o[l] (fun h => h) := by
    simpa only [smul_eq_mul, one_mul] using hc.smul_isLittleO hcenter
  have hbe : (fun h => (α / t) • (nagBackward X t h - (v - (h / 2) • a)))
      =o[l] (fun h => h) := by
    simpa only [Pi.smul_apply] using hback.const_smul_left (α / t)
  have hge : (fun h => c h • (gradient f (nagLookahead α X t h) - (g + h • j)))
      =o[l] (fun h => h) := by
    simpa only [smul_eq_mul, one_mul] using hc.smul_isLittleO hgrad
  have hj : (fun h : ℝ => h ^ 2 • ((α / (2 * t)) • j)) =o[l] (fun h => h) := by
    simpa only [smul_eq_mul, mul_one] using
      ((isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide)).mono
        (show l ≤ 𝓝 0 from nhdsWithin_le_nhds)).smul_isBigO
        (isBigO_const_const ((α / (2 * t)) • j) one_ne_zero l :
          (fun _ => (α / (2 * t)) • j) =O[l] (fun _ => (1 : ℝ)))
  refine (((hce.add hbe).add hge).add hj).congr_left ?_
  intro h
  change _ = c h • nagCentered X t h + (α / t) • nagBackward X t h +
    c h • gradient f (nagLookahead α X t h) - (a + h • j + (α / t) • v + c h • g)
  unfold c
  module
