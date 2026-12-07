import Mathlib

/-- Quadratic-growth condition (1.27) for functions that can take the value `⊤`.
The center has finite value, as follows from (1.27) for a proper function. -/
def HasStrongMinimumWithTop {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → WithTop ℝ) (xstar : H) : Prop :=
  Φ xstar ≠ ⊤ ∧
    ∃ β : ℝ, 0 < β ∧
      ∀ x : H, Φ xstar + ↑(β / 2 * ‖x - xstar‖ ^ 2 : ℝ) ≤ Φ x

/-- Real-valued specialization of the quadratic-growth condition (1.27). -/
def HasStrongMinimum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (xstar : H) : Prop :=
  ∃ β : ℝ, 0 < β ∧ ∀ x : H, Φ x ≥ Φ xstar + β / 2 * ‖x - xstar‖^2
