import Mathlib

/-! Assumptions (H) from the paper. -/

structure HBFSetup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  Phi : H → ℝ
  gradPhi : H → H
  phi_contDiff : ContDiff ℝ 1 Phi
  gradPhi_is_gradient : ∀ x v : H,
    HasDerivAt (fun t : ℝ => Phi (x + t • v)) (inner ℝ (gradPhi x) v) 0
  bounded_below : ∃ m : ℝ, ∀ x : H, m ≤ Phi x
  grad_lipschitz_on_bounded : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
    ∀ x y : H, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖gradPhi x - gradPhi y‖ ≤ L * ‖x - y‖
