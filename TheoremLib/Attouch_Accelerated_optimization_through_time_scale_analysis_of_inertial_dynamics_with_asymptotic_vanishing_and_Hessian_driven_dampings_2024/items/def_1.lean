import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_2

/-- A classical solution of `(DIN-AVD)_{alpha,beta,b}`. -/
structure DinAvdTrajectory (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (beta b : ℝ → ℝ) (x0 x1 : H) where
  trajectory : ClassicalCauchyTrajectory H t0
    (fun t x v => (alpha / t) • v + beta t • P.hessian x v + b t • P.gradient x) x0 x1
