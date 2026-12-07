import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_7

/-- The discrete energy from equation (43), specialized to the critical case α = 3. -/
noncomputable def criticalDiscreteEnergy (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (s : ℝ) (_hs : 0 < s) (x : ℕ → H) (xStar : H)
    (_hxStar : IsMinOn P.objective Set.univ xStar) (k : ℕ+) : EReal :=
  ((s * ((k : ℕ) + 1 : ℝ) ^ 2 : ℝ) : EReal) *
    (P.objective (x k) - P.objective xStar) +
    ((2 * ‖x k - xStar + (((k : ℕ) - 1 : ℝ) / 2) • (x k - x ((k : ℕ) - 1))‖ ^ 2 : ℝ) : EReal)
