import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

/-- The solution set of the variational inequality problem VIP(T,C). -/
def variationalInequalitySolutions {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z | z ∈ C ∧ ∃ u ∈ T z, ∀ x ∈ C, 0 ≤ inner ℝ u (x - z)}
