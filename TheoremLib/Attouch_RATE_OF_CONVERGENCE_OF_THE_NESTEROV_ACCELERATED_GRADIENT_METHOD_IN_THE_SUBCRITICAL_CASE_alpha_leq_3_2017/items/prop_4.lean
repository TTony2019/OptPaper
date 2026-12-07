import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_6
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_lem_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.algo_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_7

/-- Proposition 4.2: the anchor-function inequality. -/
private lemma ifb_extrapolation_norm_sq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a : ℝ) (xm1 x z : H) :
    ‖(x + a • (x - xm1)) - z‖ ^ 2 =
      ‖x - z‖ ^ 2 + a * (‖x - z‖ ^ 2 - ‖xm1 - z‖ ^ 2) +
        (a ^ 2 + a) * ‖x - xm1‖ ^ 2 := by
  have hscale : ‖a • (x - xm1)‖ ^ 2 = a ^ 2 * ‖x - xm1‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hsub : ‖xm1 - z‖ ^ 2 = ‖(x - z) - (x - xm1)‖ ^ 2 := by
    congr 1
    abel_nf
  have hcross : 2 * inner ℝ (x - z) (x - xm1) =
      ‖x - z‖ ^ 2 + ‖x - xm1‖ ^ 2 - ‖xm1 - z‖ ^ 2 := by
    calc
      2 * inner ℝ (x - z) (x - xm1) =
          ‖x - z‖ ^ 2 + ‖x - xm1‖ ^ 2 - ‖(x - z) - (x - xm1)‖ ^ 2 := by
            nlinarith [norm_sub_sq_real (x - z) (x - xm1)]
      _ = ‖x - z‖ ^ 2 + ‖x - xm1‖ ^ 2 - ‖xm1 - z‖ ^ 2 := by rw [← hsub]
  rw [show (x + a • (x - xm1)) - z = (x - z) + a • (x - xm1) by abel,
    norm_add_sq_real, hscale, real_inner_smul_right]
  rw [show 2 * (a * inner ℝ (x - z) (x - xm1)) =
      a * (2 * inner ℝ (x - z) (x - xm1)) by ring, hcross]
  ring

private lemma norm_sq_difference_as_inner (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v z : H) :
    (1 / 2 : ℝ) * (‖u - z‖ ^ 2 - ‖v - z‖ ^ 2) =
      inner ℝ (u - v) (v - z) + (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
  rw [show u - z = (u - v) + (v - z) by abel, norm_add_sq_real]
  ring

theorem ifb_anchor_inequality (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H) (alpha s : ℝ)
    (hyp : IFBHypothesis H P alpha s) (it : IFB H P alpha s)
    (z : H) (hz : z ∈ hyp.minimizers) (kp : ℕ+) :
    let hzmin : IsMinOn P.objective Set.univ z := fun x _ => by
      rw [(hyp.minimizer_spec z).mp hz]
      exact hyp.objective_inf_le x
    let h := anchorEnergy H P it.x z hzmin
    ((h (kp + 1) - h kp - ifbCoefficient alpha kp *
      (h kp - (1 / 2 : ℝ) * ‖it.x ((kp : ℕ) - 1) - z‖ ^ 2) : ℝ) : EReal) ≤
      (((ifbCoefficient alpha kp ^ 2 + ifbCoefficient alpha kp) / 2 *
        ‖it.x kp - it.x ((kp : ℕ) - 1)‖ ^ 2 : ℝ) : EReal) -
        (s : EReal) * (P.objective (it.x ((kp : ℕ) + 1)) - P.objective z) := by
  let k : ℕ := kp
  let G := forwardBackwardOperator P s hyp.step_pos
  have hp := (proximalMap_existsUnique P s hyp.step_pos
    (it.y kp - s • P.gradPhi (it.y kp))).unique
    (it.update kp) (ifbProximalPoint_mem P s hyp.step_pos _)
  have hupdate : it.x (k + 1) = it.y kp - s • G (it.y kp) := by
    change it.x ((kp : ℕ) + 1) = _
    rw [hp]
    simp [G, forwardBackwardOperator, smul_smul, hyp.step_pos.ne', sub_sub_cancel]
  have hdisp : it.x (k + 1) - it.y kp = (-s) • G (it.y kp) := by
    rw [hupdate, neg_smul]
    abel
  have hextrap : it.y kp = it.x k + ifbCoefficient alpha kp • (it.x k - it.x (k - 1)) := by
    exact it.extrapolation kp
  have hY : ‖it.y kp - z‖ ^ 2 =
      ‖it.x k - z‖ ^ 2 + ifbCoefficient alpha kp *
        (‖it.x k - z‖ ^ 2 - ‖it.x (k - 1) - z‖ ^ 2) +
        (ifbCoefficient alpha kp ^ 2 + ifbCoefficient alpha kp) * ‖it.x k - it.x (k - 1)‖ ^ 2 := by
    rw [hextrap]
    exact ifb_extrapolation_norm_sq H (ifbCoefficient alpha kp) (it.x (k - 1)) (it.x k) z
  have henergy :
      (1 / 2 : ℝ) * ‖it.x (k + 1) - z‖ ^ 2 -
        (1 / 2 : ℝ) * ‖it.x k - z‖ ^ 2 -
        ifbCoefficient alpha kp *
          ((1 / 2 : ℝ) * ‖it.x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖it.x (k - 1) - z‖ ^ 2) =
        inner ℝ (it.x (k + 1) - it.y kp) (it.y kp - z) +
          (1 / 2 : ℝ) * ‖it.x (k + 1) - it.y kp‖ ^ 2 +
          ((ifbCoefficient alpha kp ^ 2 + ifbCoefficient alpha kp) / 2) *
            ‖it.x k - it.x (k - 1)‖ ^ 2 := by
    rw [← norm_sq_difference_as_inner H (it.x (k + 1)) (it.y kp) z]
    linear_combination (1 / 2 : ℝ) * hY
  have hdesc := (forward_backward_descent_rule H P hyp).1 z (it.y kp)
  change P.objective (it.y kp - s • G (it.y kp)) ≤
    P.objective z + ((inner ℝ (G (it.y kp)) (it.y kp - z) -
      s / 2 * ‖G (it.y kp)‖ ^ 2 : ℝ) : EReal) at hdesc
  rw [← hupdate] at hdesc
  have hbot (x : H) : P.objective x ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, P.Psi_proper.1 x⟩
  have hztop : P.objective z ≠ ⊤ := by
    obtain ⟨u, hu⟩ := P.Psi_proper.2
    have hu' := ((ERealFunction.mem_dom_iff P.Psi u).mp hu).ne
    have hle := hyp.objective_inf_le u
    rw [← (hyp.minimizer_spec z).mp hz] at hle
    have huFin : P.objective u ≠ ⊤ := by
      change (P.Phi u : EReal) + P.Psi u ≠ ⊤
      rw [← EReal.coe_toReal hu' (P.Psi_proper.1 u), ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact fun he => huFin (top_unique (he ▸ hle))
  have hzreal := EReal.coe_toReal hztop (hbot z)
  rw [← hzreal, ← EReal.coe_add] at hdesc
  have hnexttop : P.objective (it.x (k + 1)) ≠ ⊤ :=
    fun he => EReal.coe_ne_top _ (top_unique (he ▸ hdesc))
  have hnextreal := EReal.coe_toReal hnexttop (hbot (it.x (k + 1)))
  rw [← hnextreal, EReal.coe_le_coe_iff] at hdesc
  change ((1 / 2 * ‖it.x (k + 1) - z‖ ^ 2 -
      1 / 2 * ‖it.x k - z‖ ^ 2 - ifbCoefficient alpha kp *
      (1 / 2 * ‖it.x k - z‖ ^ 2 - 1 / 2 * ‖it.x (k - 1) - z‖ ^ 2) : ℝ) : EReal) ≤ _
  change _ ≤ ((_ : ℝ) : EReal) - (s : EReal) * (P.objective (it.x (k + 1)) - P.objective z)
  rw [← hnextreal, ← hzreal, ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_sub, EReal.coe_le_coe_iff, henergy, hdisp,
    real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq]
  have hm := mul_le_mul_of_nonneg_left hdesc hyp.step_pos.le
  linarith only [hm]
