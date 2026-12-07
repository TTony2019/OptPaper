import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_3

/-- Iterates of the perturbed inertial forward-backward method.
The proximal step is expressed by its defining minimization problem. -/
structure PerturbedIFB (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (alpha s : ℝ) (_hs : 0 < s) (g : ℕ → H) where
  x : ℕ → H
  y : ℕ+ → H
  extrapolation : ∀ k : ℕ+, y k = x k + (1 - alpha / (k : ℕ)) • (x k - x ((k : ℕ) - 1))
  update : ∀ k : ℕ+,
    IsMinOn (fun u : H => P.Psi u +
      ((‖u - (y k - s • P.gradPhi (y k) - s • g k)‖ ^ 2 / (2 * s) : ℝ) : EReal))
      Set.univ (x ((k : ℕ) + 1))
