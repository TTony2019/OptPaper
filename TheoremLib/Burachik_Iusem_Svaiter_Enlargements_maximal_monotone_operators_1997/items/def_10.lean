import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2

/-- Paramonotonicity: equality in the monotonicity pairing swaps both values. -/
def IsParamonotone {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : Prop :=
  SetValuedOperator.IsMonotone T ∧ ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y →
    inner ℝ (u - v) (x - y) = 0 → u ∈ T y ∧ v ∈ T x
