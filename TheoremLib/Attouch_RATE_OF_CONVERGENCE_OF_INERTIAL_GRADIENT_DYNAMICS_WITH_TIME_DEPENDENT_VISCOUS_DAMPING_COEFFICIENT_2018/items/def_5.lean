import Mathlib

/-- There is an admissible positive `r` for the eventual condition `(H_{γ,r})`. -/
def SatisfiesDampingCondition (γ : ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    2 * r ^ 2 * γ t ^ 3 ≤ deriv (deriv γ) t
