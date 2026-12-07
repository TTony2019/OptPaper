import Mathlib
import Foundation.Hilbert.WeakConvergence

/-! Namespaced reuse of the verified algo_3 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- The inertial gradient algorithm with Hessian-driven damping. -/
def IsIGAHD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β s : ℝ) (f : H → ℝ) (x y : ℕ → H) : Prop :=
  0 ≤ s ∧ ∀ k : ℕ, 1 ≤ k →
    DifferentiableAt ℝ f (x k) ∧ DifferentiableAt ℝ f (x (k - 1)) ∧
    DifferentiableAt ℝ f (y k) ∧
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) -
      (β * Real.sqrt s) • (gradient f (x k) - gradient f (x (k - 1))) -
      (β * Real.sqrt s / (k : ℝ)) • gradient f (x (k - 1)) ∧
    x (k + 1) = y k - s • gradient f (y k)

end ComparativeSupport
