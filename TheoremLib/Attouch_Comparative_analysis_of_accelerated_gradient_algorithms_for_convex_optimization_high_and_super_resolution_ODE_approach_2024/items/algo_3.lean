import Mathlib

/-- The inertial gradient algorithm with Hessian-driven damping. -/
def IsIGAHD {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α β s : ℝ) (grad : H → H) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) -
      (β * Real.sqrt s) • (grad (x k) - grad (x (k - 1))) -
      (β * Real.sqrt s / (k : ℝ)) • grad (x (k - 1)) ∧
    x (k + 1) = y k - s • grad (y k)
