import Mathlib
import Foundation.SetValued.Basic

open scoped Pointwise

/-- The subdifferential formula for real-valued functions on Euclidean space. -/
def subdifferential {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦ {u | ∀ y, 0 ≤ f y - f x - inner ℝ u (y - x)}

/-- The convex subdifferential, empty outside the effective domain.
Convexity is expressed by convexity of the real epigraph. -/
def extendedSubdifferential {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (_hf : Convex ℝ
      {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)}) :
    SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦ {u | f x ≠ ⊤ ∧ ∀ y, f x + (inner ℝ u (y - x) : WithTop ℝ) ≤ f y}
