import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_4

namespace AttouchRate

private noncomputable def inexactProximalMapping {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) :
    ProximalMapping hyp.psi hyp.s :=
  ProximalMapping.ofProper hyp.s_pos hyp.psi_proper hyp.psi_lsc (by
    intro x y a ha0 ha1
    simpa only [add_comm] using hyp.psi_convex y x a ha0 ha1)

/-- Inexact algorithm (21), with the gradient and proximal roles from Hypothesis (H). -/
structure InexactAcceleratedForwardBackward {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ) where
  x : ℕ → H
  y : ℕ → H
  g : ℕ → H
  alpha_pos : 0 < alpha
  extrapolation : ∀ k : ℕ, 1 ≤ k →
    y k = x k + (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) • (x k - x (k - 1))
  update : ∀ k : ℕ, 1 ≤ k →
    x (k + 1) = (inexactProximalMapping hyp).prox (y k - hyp.s • (hyp.gradPhi (y k) - g k))

/-- The perturbed proximal step implies the inexact inclusion at every admissible radius. -/
theorem InexactAcceleratedForwardBackward.inexact_inclusion {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {hyp : HypothesisH H} {alpha : ℝ} (alg : InexactAcceleratedForwardBackward hyp alpha)
    (k : ℕ) (eps : ℝ) (hk : 1 ≤ k) (heps : ‖alg.g k‖ ≤ eps) :
    ∃ u ∈ ERealFunction.subdifferential hyp.psi (alg.x (k + 1)),
      ∃ e ∈ closedBall (0 : H) eps (le_trans (norm_nonneg _) heps),
        alg.y k - hyp.s • hyp.gradPhi (alg.y k) = alg.x (k + 1) + hyp.s • (u + e) := by
  let w := alg.y k - hyp.s • (hyp.gradPhi (alg.y k) - alg.g k)
  have hupdate : alg.x (k + 1) = (inexactProximalMapping hyp).prox w := alg.update k hk
  have hsub := (inexactProximalMapping hyp).optimality w
  rw [← hupdate] at hsub
  refine ⟨hyp.s⁻¹ • (w - alg.x (k + 1)), hsub, -alg.g k, ?_, ?_⟩
  · simpa only [closedBall, Metric.mem_closedBall, dist_eq_norm, sub_zero, norm_neg] using heps
  · rw [smul_add, smul_smul, mul_inv_cancel₀ hyp.s_pos.ne', one_smul, smul_neg]
    dsimp only [w]
    rw [smul_sub]
    abel

end AttouchRate
