import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1

/-- Equation (6) on the forward time interval, with a nonnegative weight `xi`. -/
noncomputable def lyapunovEnergy (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ)
    (x velocity : ℝ → H) (z : H) (hz : IsMinOn Phi Set.univ z)
    (lam xi : ℝ → ℝ) (p t0 : ℝ) (ht0 : 0 ≤ t0)
    (_hvelocity : ∀ t ∈ Set.Ici t0, HasDerivWithinAt x (velocity t) (Set.Ici t0) t)
    (hxi : ∀ t ∈ Set.Ici t0, 0 ≤ xi t) (t : Set.Ici t0) : NNReal := by
  refine ⟨(t : ℝ) ^ (2 * p) * (Phi (x t) - Phi z) +
    (1 / 2 : ℝ) * ‖lam t • (x t - z) + (t : ℝ) ^ p • velocity t‖ ^ 2 +
    (xi t / 2) * ‖x t - z‖ ^ 2, ?_⟩
  have hmin : Phi z ≤ Phi (x t) := hz (Set.mem_univ (x t))
  have hweight : 0 ≤ xi t := hxi t t.property
  have htime : 0 ≤ (t : ℝ) := ht0.trans t.property
  exact add_nonneg (add_nonneg
    (mul_nonneg (Real.rpow_nonneg htime _) (sub_nonneg.mpr hmin)) (by positivity))
    (mul_nonneg (div_nonneg hweight (by norm_num)) (sq_nonneg _))
