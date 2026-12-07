import Mathlib
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_2

/-- The discrete velocity used in the RAG energy. -/
noncomputable def ragVelocity {H : Type*} [AddCommGroup H] [Module ℝ H]
    (h : ℝ) (y : ℕ → H) (k : ℕ) : H := h⁻¹ • (y (k + 1) - y k)

/-- The auxiliary vector in the RAG Lyapunov energy. -/
noncomputable def ragEnergyVector {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α h : ℝ) (grad : H → H) (y : ℕ → H) (xStar : H) (k : ℕ) : H :=
  (α - 1) • (y (k + 1) - xStar) + (h * ((k : ℝ) + 2 - α)) •
    (ragVelocity h y k + h • grad (y k))

/-- The RAG Lyapunov energy from equations (7)--(8). -/
noncomputable def ragEnergy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α h : ℝ) (f : H → ℝ) (grad : H → H) (y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * (f (y k) - f xStar) +
    (1 / 2) * ‖ragEnergyVector α h grad y xStar k‖ ^ 2
