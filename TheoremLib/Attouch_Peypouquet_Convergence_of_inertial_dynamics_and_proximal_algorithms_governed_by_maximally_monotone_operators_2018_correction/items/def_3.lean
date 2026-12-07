import Foundation.Hilbert.Basic

/-! Equation (43): the discrete anchor function. -/
noncomputable def discreteAnchor {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (z : H) (k : ℕ) (_hk : 1 ≤ k) : ℝ :=
  (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
