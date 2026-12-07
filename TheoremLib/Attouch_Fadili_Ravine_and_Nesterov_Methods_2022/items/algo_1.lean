import Mathlib

/-- The Nesterov accelerated-gradient recurrence. -/
def IsNAG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α s : ℝ) (f : H → ℝ) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    DifferentiableAt ℝ f (y k) ∧
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) ∧
    x (k + 1) = y k - s • gradient f (y k)
