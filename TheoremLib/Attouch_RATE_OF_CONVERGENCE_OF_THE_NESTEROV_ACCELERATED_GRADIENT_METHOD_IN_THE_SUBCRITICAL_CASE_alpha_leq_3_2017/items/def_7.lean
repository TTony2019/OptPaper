import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_2

/-- The potential-plus-kinetic energy at a positive natural stage. -/
noncomputable def discreteEnergy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (s : ℝ) (_hs : 0 < s) (x : ℕ → H) (z : H)
    (_hz : IsMinOn P.objective Set.univ z) (k : ℕ+) : EReal :=
  P.objective (x (k : ℕ)) - P.objective z +
    (((1 / (2 * s)) * ‖x (k : ℕ) - x ((k : ℕ) - 1)‖ ^ 2 : ℝ) : EReal)

/-- Squared distance of an iterate to a chosen minimizer of the objective. -/
noncomputable def anchorEnergy (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (x : ℕ → H) (z : H) (_hz : IsMinOn P.objective Set.univ z) (k : ℕ+) : ℝ :=
  (1 / 2 : ℝ) * ‖x (k : ℕ) - z‖ ^ 2
