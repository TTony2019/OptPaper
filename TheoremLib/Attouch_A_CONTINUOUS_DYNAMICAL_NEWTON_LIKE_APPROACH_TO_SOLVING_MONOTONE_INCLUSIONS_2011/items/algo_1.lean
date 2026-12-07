import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Gradient.Basic

open scoped InnerProductSpace

namespace AttouchSvaiter2011

/-- Algorithm (92)--(93), represented by its iterates, directions, and accepted steps. -/
structure NewtonArmijoAlgorithm (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  x : ℕ → H
  directions : ℕ → H
  step : ℕ → ℝ
  lambda : ℕ → ℝ
  beta : ℝ
  objective : H → ℝ
  beta_mem : beta ∈ Set.Ioo 0 (1 / 2)
  newton_direction : ∀ k, directions k =
    -((fderiv ℝ (gradient objective) (x k) + lambda k • ContinuousLinearMap.id ℝ H).inverse
      (gradient objective (x k)))
  update : ∀ k, x (k + 1) = x k + (step k) • directions k
  step_mem : ∀ k, step k ∈ Set.range (fun n : ℕ => (2 : ℝ)⁻¹ ^ n)
  armijo_accepts : ∀ k, objective (x k + step k • directions k) ≤
    objective (x k) + beta * step k * ⟪directions k, gradient objective (x k)⟫_ℝ
  armijo_maximal : ∀ k n, step k < (2 : ℝ)⁻¹ ^ n →
    objective (x k + ((2 : ℝ)⁻¹ ^ n) • directions k) >
      objective (x k) + beta * ((2 : ℝ)⁻¹ ^ n) *
        ⟪directions k, gradient objective (x k)⟫_ℝ

end AttouchSvaiter2011
