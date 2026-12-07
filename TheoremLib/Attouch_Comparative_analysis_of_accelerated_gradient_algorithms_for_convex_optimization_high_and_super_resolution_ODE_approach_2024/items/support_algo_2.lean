import Mathlib
import Foundation.Hilbert.WeakConvergence

/-! Namespaced reuse of the verified algo_2 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- The Ravine accelerated-gradient recurrence. -/
def IsRAG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α s : ℝ) (f : H → ℝ) (y w : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    DifferentiableAt ℝ f (y k) ∧
    w k = y k - s • gradient f (y k) ∧
    y (k + 1) = w k + (1 - α / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1))

end ComparativeSupport
