import Mathlib
import Foundation.SetValued.Basic

/- The paper's domain, range, inverse, and graph operations are recalled from Foundation. -/
recall SetValuedOperator.dom
recall SetValuedOperator.range
recall SetValuedOperator.inverse
recall SetValuedOperator.graph

/-- Pointwise sum of set-valued operators. -/
def operatorAdd {n : ℕ} (A B : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦ {u | ∃ a ∈ A x, ∃ b ∈ B x, u = a + b}

/-- Pointwise scalar multiplication of a set-valued operator, for nonnegative scalars. -/
def operatorScale {n : ℕ} (α : ℝ) (A : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  fun x ↦ {u | 0 ≤ α ∧ ∃ a ∈ A x, u = α • a}
