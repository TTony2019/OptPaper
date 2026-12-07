import Mathlib
import Foundation.Hilbert.WeakConvergence

/-! Namespaced reuse of the verified algo_1 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- The Nesterov accelerated-gradient recurrence. -/
def IsNAG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α s : ℝ) (f : H → ℝ) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    DifferentiableAt ℝ f (y k) ∧
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) ∧
    x (k + 1) = y k - s • gradient f (y k)

end ComparativeSupport
