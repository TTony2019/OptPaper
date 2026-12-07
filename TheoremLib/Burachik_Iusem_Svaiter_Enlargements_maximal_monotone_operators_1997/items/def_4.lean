import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2

/-- Power-type uniform monotonicity from the paper. -/
def IsUniformlyMonotone {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : Prop :=
  SetValuedOperator.IsMaximalMonotone T ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ p : ℝ, 1 < p ∧
    ∀ ⦃x y u v⦄, x ∈ T.dom → y ∈ T.dom → u ∈ T x → v ∈ T y →
      γ * ‖x - y‖ ^ p ≤ inner ℝ (u - v) (x - y)
