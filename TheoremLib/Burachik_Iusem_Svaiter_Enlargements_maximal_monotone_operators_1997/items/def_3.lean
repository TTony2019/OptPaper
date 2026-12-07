import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

/-- The epsilon-enlargement of a set-valued operator (equation (1)). -/
def enlargement {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (ε : ℝ) (hε : 0 ≤ ε) :
    SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦ {u | 0 ≤ ε ∧ ∀ y v, v ∈ T y → -ε ≤ inner ℝ (u - v) (x - y)}
