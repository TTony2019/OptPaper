import Mathlib
import Foundation.Optimization.Argmin
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_2

/-- Iterates of the inertial forward-backward method. The update is expressed
as membership in the proximal minimizer set for the step size `s`. -/
structure IFB (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (alpha s : ℝ) where
  step_pos : 0 < s
  x : ℕ → H
  y : ℕ+ → H
  extrapolation : ∀ k : ℕ+,
    y k = x (k : ℕ) + (1 - alpha / ((k : ℕ) : ℝ)) • (x (k : ℕ) - x ((k : ℕ) - 1))
  update : ∀ k : ℕ+, x ((k : ℕ) + 1) ∈
    Argmin (fun u : H => P.Psi u +
      ((‖u - (y k - s • P.gradPhi (y k))‖ ^ 2 / (2 * s) : ℝ) : EReal))
