import Mathlib

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- The system `ż + F(z) = 0` has a quasi-gradient structure for `E` on `Γ`. -/
def HasQuasiGradientStructure {N : ℕ}
    (E : EuclideanSpace ℝ (Fin N) → ℝ)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Γ : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  Γ.Nonempty ∧ IsClosed Γ ∧ Differentiable ℝ E ∧
    (∀ z, ∃ U ∈ nhds z, ∃ K, LipschitzOnWith K F U) ∧
    (∃ α : ℝ, 0 < α ∧
      ∀ z ∈ Γ, α * ‖gradient E z‖ * ‖F z‖ ≤ inner ℝ (gradient E z) (F z)) ∧
    (∀ z ∈ Γ, gradient E z = 0 ↔ F z = 0)

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
