import Mathlib

/-! The heavy-ball-with-friction equation, including its velocity variables. -/
def IsHBFSystem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (lambda_f m g : ℝ) (hm : m ≠ 0) (Phi : H → ℝ) (gradPhi : H → H)
    (gradPhi_is_gradient : ∀ x v : H,
      HasDerivAt (fun t : ℝ => Phi (x + t • v)) (inner ℝ (gradPhi x) v) 0)
    (x v a : ℝ → H) : Prop :=
  (∀ t, HasDerivAt x (v t) t) ∧ (∀ t, HasDerivAt v (a t) t) ∧
    ∀ t, a t + (lambda_f / m) • v t + g • gradPhi (x t) = 0
