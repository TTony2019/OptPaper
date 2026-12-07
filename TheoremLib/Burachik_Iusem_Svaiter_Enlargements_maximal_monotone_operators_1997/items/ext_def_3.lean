import Mathlib
import Foundation.SetValued.Basic
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

/-- Point-to-point behavior of an operator on a specified set. -/
def IsPointToPointOn {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop := ∀ x ∈ D, (T x).Nonempty ∧ (T x).Subsingleton
