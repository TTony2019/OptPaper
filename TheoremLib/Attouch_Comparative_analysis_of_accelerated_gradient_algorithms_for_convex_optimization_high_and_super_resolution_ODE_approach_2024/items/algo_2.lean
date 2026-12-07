import Mathlib

/-- The Ravine accelerated-gradient recurrence. -/
def IsRAG {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α s : ℝ) (grad : H → H) (y w : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    w k = y k - s • grad (y k) ∧
    y (k + 1) = w k + (1 - α / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1))
