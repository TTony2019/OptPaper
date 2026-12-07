import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1

/-- The convex epsilon-subdifferential, empty outside the effective domain. -/
def extendedEpsilonSubdifferential {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (_hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ε : ℝ) (_hε : 0 ≤ ε) : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦ {u | f x ≠ ⊤ ∧
    ∀ y, f x + ((inner ℝ u (y - x) - ε : ℝ) : WithTop ℝ) ≤ f y}
