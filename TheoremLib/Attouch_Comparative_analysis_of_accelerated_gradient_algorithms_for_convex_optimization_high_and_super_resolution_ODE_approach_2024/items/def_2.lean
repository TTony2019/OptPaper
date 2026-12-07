import Mathlib
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_3

/-- The time scale `t_k = (k - 1)/(α - 1)`. -/
noncomputable def igahdTime (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) - 1) / (α - 1)

/-- The auxiliary velocity in the IGAHD Lyapunov sequence. -/
noncomputable def igahdVelocity {H : Type*} [AddCommGroup H] [Module ℝ H]
    (α β s : ℝ) (grad : H → H) (x : ℕ → H) (xStar : H) (k : ℕ) : H :=
  x (k - 1) - xStar + igahdTime α k •
    (x k - x (k - 1) + (β * Real.sqrt s) • grad (x (k - 1)))

/-- The IGAHD Lyapunov energy from equations (17)--(18). -/
noncomputable def igahdEnergy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α β s : ℝ) (f : H → ℝ) (grad : H → H) (x : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  igahdTime α k ^ 2 * (f (x k) - f xStar) +
    (1 / (2 * s)) * ‖igahdVelocity α β s grad x xStar k‖ ^ 2
