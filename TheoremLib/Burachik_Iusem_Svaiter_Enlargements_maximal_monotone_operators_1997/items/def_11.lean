import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

/-- The extended-real gap function of equation (22). -/
noncomputable def gapFunction {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  sSup ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    (inner ℝ p.2 (x - p.1) : EReal)) '' {p | p.1 ∈ C ∧ p.2 ∈ T p.1})
