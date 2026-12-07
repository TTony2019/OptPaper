import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_2

/-- Hypothesis `(H)` used for the discrete forward-backward analysis. -/
structure IFBHypothesis (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H) (alpha s : ℝ) where
  minimizers : Set H
  minimizers_nonempty : minimizers.Nonempty
  objective_inf : EReal
  objective_inf_le : ∀ x, objective_inf ≤ P.objective x
  minimizer_spec : ∀ z, z ∈ minimizers ↔ P.objective z = objective_inf
  alpha_pos : 0 < alpha
  step_pos : 0 < s
  step_le : s ≤ 1 / P.lipschitz_constant
