import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_1

namespace AttouchRate

/-- Hypothesis (H) for the accelerated forward--backward method. -/
structure HypothesisH (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  psi : H → EReal
  phi : H → ℝ
  gradPhi : H → H
  psi_proper : ERealFunction.IsProper psi
  psi_lsc : LowerSemicontinuous psi
  psi_convex : ∀ (x y : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
    psi ((1 - t) • x + t • y) ≤ ((1 - t : ℝ) : EReal) * psi x + (t : EReal) * psi y
  phi_convex : ConvexOn ℝ Set.univ phi
  gradPhi_is_gradient : ∀ x, HasFDerivAt phi (innerSL ℝ (gradPhi x)) x
  phi_continuously_differentiable : ContDiff ℝ 1 phi
  L : ℝ
  L_pos : 0 < L
  grad_lipschitz : ∀ x y, ‖gradPhi x - gradPhi y‖ ≤ L * ‖x - y‖
  minimizers_nonempty : (argminSet (fun x => psi x + (phi x : EReal))).Nonempty
  s : ℝ
  s_pos : 0 < s
  s_le_inv_L : s ≤ L⁻¹

end AttouchRate
