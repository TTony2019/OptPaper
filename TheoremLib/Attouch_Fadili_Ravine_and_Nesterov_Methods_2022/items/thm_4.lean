import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_2

open Filter Asymptotics
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def ragCentered (Y : ℝ → H) (t h : ℝ) : H :=
  (h ^ 2)⁻¹ • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h))

private noncomputable def ragBackward (Y : ℝ → H) (t h : ℝ) : H :=
  h⁻¹ • (Y t - Y (t - h))

private noncomputable def ragGradientDifference (f : H → ℝ) (Y : ℝ → H) (t h : ℝ) : H :=
  gradient f (Y t) - gradient f (Y (t - h))

/-- Equation (4.3) normalized on the shifted time grid of Theorem 4.1. -/
noncomputable def ragDiscreteResidual (α : ℝ) (f : H → ℝ) (Y : ℝ → H) (t h : ℝ) : H :=
  let c := 1 + α * h / (2 * t)
  let d := 1 - α * h / (2 * t)
  c • ragCentered Y t h + (α / t) • ragBackward Y t h +
    c • gradient f (Y t) + d • ragGradientDifference f Y t h

/-- On the shifted grid, a sampled RAG trajectory has zero residual wherever
the two successive gradient steps are given by RAG. -/
theorem ragDiscreteResidual_eq_zero (α h : ℝ) (f : H → ℝ) (Y : ℝ → H)
    (y w : ℕ → H) (hstep : 0 < h) (hRAG : IsRAG α (h ^ 2) f y w)
    (hsample : ∀ j : ℕ, y j = Y (h * ((j : ℝ) + 1 - α / 2)))
    (k : ℕ) (hk : 2 ≤ k) (ht : 0 < h * ((k : ℝ) + 1 - α / 2)) :
    ragDiscreteResidual α f Y (h * ((k : ℝ) + 1 - α / 2)) h = 0 := by
  let t : ℝ := h * ((k : ℝ) + 1 - α / 2)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hh : h ≠ 0 := ne_of_gt hstep
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk1 : 1 ≤ k := by omega
  have hplus : Y (t + h) = y (k + 1) := by
    rw [hsample (k + 1), Nat.cast_add, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hminus : Y (t - h) = y (k - 1) := by
    rw [hsample (k - 1), Nat.cast_sub hk1, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hc : (α / t) * h⁻¹ =
      (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * (α / ((k : ℝ) + 1)) := by
    field_simp
    dsimp [t]
    ring
  have hd : (1 + α * h / (2 * t)) * (1 - α / ((k : ℝ) + 1)) =
      1 - α * h / (2 * t) := by
    field_simp
    dsimp [t]
    ring
  have hw := (hRAG k hk1).2.1
  have hwprev := (hRAG (k - 1) (by omega)).2.1
  have hy := (hRAG k hk1).2.2
  rw [Nat.cast_add, Nat.cast_one] at hy
  have hraw :
      y (k + 1) - (2 : ℝ) • y k + y (k - 1) +
        (α / ((k : ℝ) + 1)) • (y k - y (k - 1)) +
        (h ^ 2) • gradient f (y k) +
        ((h ^ 2) * (1 - α / ((k : ℝ) + 1))) •
          (gradient f (y k) - gradient f (y (k - 1))) = 0 := by
    rw [hy, hw, hwprev]
    module
  change ragDiscreteResidual α f Y t h = 0
  unfold ragDiscreteResidual ragCentered ragBackward ragGradientDifference
  rw [hplus, hminus, ← hsample k]
  simp only [smul_smul, hc]
  calc
    _ = ((1 + α * h / (2 * t)) * (h ^ 2)⁻¹) •
        (y (k + 1) - (2 : ℝ) • y k + y (k - 1) +
          (α / ((k : ℝ) + 1)) • (y k - y (k - 1)) +
          (h ^ 2) • gradient f (y k) +
          ((h ^ 2) * (1 - α / ((k : ℝ) + 1))) •
            (gradient f (y k) - gradient f (y (k - 1)))) := by
      have hcoef : (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * h ^ 2 =
          1 + α * h / (2 * t) := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hh), mul_one]
      have hdiff : (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ *
          (h ^ 2 * (1 - α / ((k : ℝ) + 1))) = 1 - α * h / (2 * t) := by
        rw [← mul_assoc, hcoef, hd]
      simp only [smul_add, smul_smul, hcoef, hdiff]
    _ = 0 := by rw [hraw, smul_zero]

omit [CompleteSpace H] in
private theorem ragTaylorDifferences (X : ℝ → H) (t : ℝ) (hX : ContDiff ℝ 3 X) :
    ((fun h => ragCentered X t h - deriv (deriv X) t) =o[𝓝[>] (0 : ℝ)] fun h => h) ∧
    ((fun h => ragBackward X t h - (deriv X t - (h / 2) • deriv (deriv X) t))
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
        ragBackward X t h - (v - (h / 2) • a)
      have he : -(X (t + -h) - Q (-h)) =
          X t - X (t - h) - h • v + (h ^ 2 / 2) • a := by
        simp only [Q, sub_eq_add_neg]
        module
      have h2 : h⁻¹ * (h ^ 2 / 2) = h / 2 := by field_simp
      rw [he, smul_add, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hh, one_smul, h2]
      unfold ragBackward
      abel
    · filter_upwards [hnonzero] with h hh
      change h⁻¹ * h ^ 2 = h
      field_simp

/-- The left side of the RAG high-resolution ODE at time `t > 0`. -/
noncomputable def ragODEResidual (α : ℝ) (f : H → ℝ) (Y : ℝ → H) (t h : ℝ) : H :=
  deriv (deriv Y) t + (α / t) • deriv Y t +
    h • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
    (1 + α * h / (2 * t)) • gradient f (Y t)

private theorem ragDifferentiableGradient (f : H → ℝ) (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  let R : StrongDual ℝ H ≃L[ℝ] H :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact R.differentiable.comp (hd.differentiable one_ne_zero)

/-- The first-order truncation of the normalized RAG residual is the left side of (4.2).
The residual comparison is at each fixed positive time as the temporal step tends to zero. -/
theorem rag_high_resolution_ode (α t : ℝ) (_ht : 0 < t) (f : H → ℝ) (Y : ℝ → H)
    (hf : ContDiff ℝ 2 f) (hY : ContDiff ℝ 3 Y) :
    (fun h => ragDiscreteResidual α f Y t h - ragODEResidual α f Y t h)
      =o[𝓝[>] (0 : ℝ)] (fun h => h) := by
  let l := 𝓝[>] (0 : ℝ)
  let c : ℝ → ℝ := fun h => 1 + α * h / (2 * t)
  let d : ℝ → ℝ := fun h => 1 - α * h / (2 * t)
  let a := deriv (deriv Y) t
  let v := deriv Y t
  let g := gradient f (Y t)
  let j := fderiv ℝ (gradient f) (Y t) v
  obtain ⟨hcenter, hback⟩ := ragTaylorDifferences Y t hY
  have hYm : HasDerivAt (fun h => Y (t - h)) (-v) 0 := by
    have ht' : HasDerivAt (fun h : ℝ => t - h) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ))
    have hYt : HasDerivAt Y v t := ((hY.differentiable (by norm_num)) t).hasDerivAt
    simpa [Function.comp_def] using hYt.scomp_of_eq 0 ht' (by simp)
  have hgrad0 : HasDerivAt (fun h => gradient f (Y (t - h))) (-j) 0 := by
    have he := ((ragDifferentiableGradient f hf) (Y t)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hYm (by simp)
    simpa [j, Function.comp_def] using he
  have hgrad : (fun h => ragGradientDifference f Y t h - h • j)
      =o[l] (fun h => h) := by
    refine ((hasDerivAt_iff_isLittleO_nhds_zero.mp hgrad0).neg_left.mono
      nhdsWithin_le_nhds).congr_left ?_
    intro h
    simp only [zero_add, sub_zero, smul_neg, ragGradientDifference]
    abel
  have hc : c =O[l] (fun _ => (1 : ℝ)) := by
    have hcontinuous : Continuous c := by unfold c; fun_prop
    exact (hcontinuous.continuousWithinAt : ContinuousWithinAt c (Set.Ioi 0) 0).isBigO_one ℝ
  have hd : d =O[l] (fun _ => (1 : ℝ)) := by
    have hcontinuous : Continuous d := by unfold d; fun_prop
    exact (hcontinuous.continuousWithinAt : ContinuousWithinAt d (Set.Ioi 0) 0).isBigO_one ℝ
  have hce : (fun h => c h • (ragCentered Y t h - a)) =o[l] (fun h => h) := by
    simpa only [smul_eq_mul, one_mul] using hc.smul_isLittleO hcenter
  have hbe : (fun h => (α / t) • (ragBackward Y t h - (v - (h / 2) • a)))
      =o[l] (fun h => h) := by
    simpa only [Pi.smul_apply] using hback.const_smul_left (α / t)
  have hge : (fun h => d h • (ragGradientDifference f Y t h - h • j))
      =o[l] (fun h => h) := by
    simpa only [smul_eq_mul, one_mul] using hd.smul_isLittleO hgrad
  have hj : (fun h : ℝ => h ^ 2 • ((-(α / (2 * t))) • j)) =o[l] (fun h => h) := by
    simpa only [smul_eq_mul, mul_one] using
      ((isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by decide)).mono
        (show l ≤ 𝓝 0 from nhdsWithin_le_nhds)).smul_isBigO
        (isBigO_const_const ((-(α / (2 * t))) • j) one_ne_zero l :
          (fun _ => (-(α / (2 * t))) • j) =O[l] (fun _ => (1 : ℝ)))
  refine (((hce.add hbe).add hge).add hj).congr_left ?_
  intro h
  change _ = c h • ragCentered Y t h + (α / t) • ragBackward Y t h +
    c h • g + d h • ragGradientDifference f Y t h - (a + (α / t) • v + h • j + c h • g)
  unfold c d
  module
