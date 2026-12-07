import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_6
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_lem_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.algo_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_7

/-- The extended-real energy estimate, with eventual monotonicity. -/
theorem ifb_discrete_energy_descent (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (alpha s : ℝ)
    (hyp : IFBHypothesis H P alpha s) (it : IFB H P alpha s)
    (z : H) (hz : z ∈ hyp.minimizers) :
    let hzmin : IsMinOn P.objective Set.univ z := fun x _ => by
      rw [(hyp.minimizer_spec z).mp hz]
      exact hyp.objective_inf_le x
    let W := discreteEnergy H P s hyp.step_pos it.x z hzmin
    (∀ k : ℕ+, W (k + 1) ≤ W k +
      ((-((1 - ifbCoefficient alpha k ^ 2) / (2 * s)) *
        ‖it.x k - it.x ((k : ℕ) - 1)‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ k : ℕ+, alpha ≤ 2 * (k : ℕ) → W (k + 1) ≤ W k) := by
  dsimp only
  let G := forwardBackwardOperator P s hyp.step_pos
  have hs : s ≠ 0 := hyp.step_pos.ne'
  have hbound (k : ℕ+) :
      discreteEnergy H P s hyp.step_pos it.x z (by
        intro x _
        rw [(hyp.minimizer_spec z).mp hz]
        exact hyp.objective_inf_le x) (k + 1) ≤
      discreteEnergy H P s hyp.step_pos it.x z (by
        intro x _
        rw [(hyp.minimizer_spec z).mp hz]
        exact hyp.objective_inf_le x) k +
        ((-((1 - ifbCoefficient alpha k ^ 2) / (2 * s)) *
          ‖it.x k - it.x ((k : ℕ) - 1)‖ ^ 2 : ℝ) : EReal) := by
    have hp := (proximalMap_existsUnique P s hyp.step_pos
      (it.y k - s • P.gradPhi (it.y k))).unique
      (it.update k) (ifbProximalPoint_mem P s hyp.step_pos _)
    have hupdate : it.x ((k : ℕ) + 1) = it.y k - s • G (it.y k) := by
      rw [hp]
      simp [G, forwardBackwardOperator, smul_smul, hs, sub_sub_cancel]
    have hyx : it.y k - it.x k =
        ifbCoefficient alpha k • (it.x k - it.x ((k : ℕ) - 1)) := by
      rw [it.extrapolation k]
      simp [ifbCoefficient]
    have hmain := (forward_backward_descent_rule H P hyp).1 (it.x k) (it.y k)
    change P.objective (it.y k - s • G (it.y k)) ≤ _ at hmain
    rw [← hupdate] at hmain
    let u : H := it.x ((k : ℕ) + 1) - it.x k
    let v : H := it.x k - it.x ((k : ℕ) - 1)
    let a : ℝ := ifbCoefficient alpha k
    have hdelta : s • G (it.y k) = a • v - u := by
      dsimp [u, v, a]
      calc
        s • G (it.y k) = it.y k - it.x ((k : ℕ) + 1) := by rw [hupdate]; abel
        _ = (it.y k - it.x k) - (it.x ((k : ℕ) + 1) - it.x k) := by abel
        _ = _ := by rw [hyx]
    have hlin : 2 * s *
        (inner (𝕜 := ℝ) (G (it.y k)) (it.y k - it.x k) -
          (s / 2) * ‖G (it.y k)‖ ^ 2) =
        a ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2 := by
      have hsq : ‖a • v‖ ^ 2 = a ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_smul]
        simp [mul_pow, sq_abs]
      have hid : 2 * inner (𝕜 := ℝ) (a • v - u) (a • v) - ‖a • v - u‖ ^ 2 =
          ‖a • v‖ ^ 2 - ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
        rw [real_inner_comm u (a • v)]
        ring
      have hxy : it.y k - it.x k = a • v := by
        simpa [a, v] using hyx
      calc
        2 * s * (inner (𝕜 := ℝ) (G (it.y k)) (it.y k - it.x k) -
            (s / 2) * ‖G (it.y k)‖ ^ 2) =
            2 * inner (𝕜 := ℝ) (s • G (it.y k)) (it.y k - it.x k) -
              ‖s • G (it.y k)‖ ^ 2 := by
                rw [real_inner_smul_left, norm_smul]
                simp [mul_pow, sq_abs]
                ring
        _ = 2 * inner (𝕜 := ℝ) (a • v - u) (a • v) - ‖a • v - u‖ ^ 2 := by
          rw [hdelta, hxy]
        _ = ‖a • v‖ ^ 2 - ‖u‖ ^ 2 := hid
        _ = _ := by rw [hsq]
    have hterm : inner ℝ (G (it.y k)) (it.y k - it.x k) -
        (s / 2) * ‖G (it.y k)‖ ^ 2 =
        (a ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2) / (2 * s) :=
      (eq_div_iff (by positivity : 2 * s ≠ 0)).2 (by linarith only [hlin])
    have hcost :
        (a ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2) / (2 * s) +
            (1 / (2 * s)) * ‖u‖ ^ 2 =
          (1 / (2 * s)) * ‖v‖ ^ 2 + (-((1 - a ^ 2) / (2 * s))) * ‖v‖ ^ 2 := by
      ring
    rw [hterm] at hmain
    have hb := add_le_add_right (add_le_add_right hmain (-P.objective z))
      (((1 / (2 * s)) * ‖u‖ ^ 2 : ℝ) : EReal)
    have hb' : P.objective (it.x ((k : ℕ) + 1)) + -P.objective z +
        (((1 / (2 * s)) * ‖u‖ ^ 2 : ℝ) : EReal) ≤
        (P.objective (it.x k) + -P.objective z) +
          (((a ^ 2 * ‖v‖ ^ 2 - ‖u‖ ^ 2) / (2 * s) : ℝ) : EReal) +
          (((1 / (2 * s)) * ‖u‖ ^ 2 : ℝ) : EReal) := by
      convert hb using 1 <;> ac_rfl
    rw [add_assoc (P.objective (it.x k) + -P.objective z),
      ← EReal.coe_add, hcost, EReal.coe_add, ← add_assoc] at hb'
    simpa [discreteEnergy, sub_eq_add_neg, u, v, a] using hb'
  refine ⟨hbound, fun k hk => (hbound k).trans ?_⟩
  have hkpos : (0 : ℝ) < (k : ℕ) := by exact_mod_cast k.pos
  have hlow : -1 ≤ ifbCoefficient alpha k := by
    unfold ifbCoefficient
    have h := (div_le_iff₀ hkpos).2 hk
    linarith
  have hu : ifbCoefficient alpha k ≤ 1 := by
    unfold ifbCoefficient
    linarith [div_nonneg hyp.alpha_pos.le hkpos.le]
  have hsq : ifbCoefficient alpha k ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + ifbCoefficient alpha k by linarith)]
  have hcor : -((1 - ifbCoefficient alpha k ^ 2) / (2 * s)) *
      ‖it.x k - it.x ((k : ℕ) - 1)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr hsq) (mul_nonneg (by norm_num) hyp.step_pos.le))) (sq_nonneg _)
  simpa only [add_zero] using add_le_add_right (EReal.coe_nonpos.mpr hcor)
    (discreteEnergy H P s hyp.step_pos it.x z _ k)
