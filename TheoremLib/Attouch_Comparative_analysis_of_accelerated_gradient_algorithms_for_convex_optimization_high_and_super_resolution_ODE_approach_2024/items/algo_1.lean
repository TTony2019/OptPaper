import Mathlib

/-- The Nesterov accelerated-gradient recurrence. -/
def IsNAG {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α s : ℝ) (grad : H → H) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) ∧
    x (k + 1) = y k - s • grad (y k)
