import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_2

namespace AttouchRate

/-- The scaled forward--backward residual operator `G_s`. -/
noncomputable def forwardBackwardResidual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ)
    (_hphi : Differentiable ℝ phi) {psi : H → EReal} {s : ℝ}
    (prox : ProximalMapping psi s) (y : H) : H :=
  s⁻¹ • (y - prox.prox (y - s • gradient phi y))

/-- The algorithmic update rewritten through `G_s`. -/
theorem accelerated_update_eq_residual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {phi : H → ℝ} {psi : H → EReal}
    {s alpha : ℝ} (alg : AcceleratedForwardBackward phi psi s alpha) (k : ℕ) (hk : 1 ≤ k) :
    alg.x (k + 1) = alg.y k - s •
      forwardBackwardResidual phi alg.differentiable_phi alg.proximal_mapping (alg.y k) := by
  have hs_ne : s ≠ 0 := ne_of_gt alg.s_pos
  rw [alg.update k hk]
  unfold forwardBackwardResidual
  rw [← mul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  abel

end AttouchRate
