import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_2

/-- A classical steepest-descent trajectory with its initial point. -/
structure SteepestDescentTrajectory (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : SmoothConvexProblem H) (x0 : H) where
  y : ℝ → H
  dy : ℝ → H
  derivative : ∀ s, 0 ≤ s → HasDerivAt y (dy s) s
  satisfies : ∀ s, 0 ≤ s → dy s + P.gradient (y s) = 0
  initial : y 0 = x0

/-- A classical Levenberg--Marquardt trajectory with its initial point. -/
structure LevenbergMarquardtTrajectory (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : SmoothConvexProblem H) (beta0 : ℝ) (x0 : H) where
  betaPositive : 0 < beta0
  y : ℝ → H
  dy : ℝ → H
  derivative : ∀ s, 0 ≤ s → HasDerivAt y (dy s) s
  satisfies : ∀ s, 0 ≤ s → dy s + beta0 • P.hessian (y s) (dy s) + P.gradient (y s) = 0
  initial : y 0 = x0
