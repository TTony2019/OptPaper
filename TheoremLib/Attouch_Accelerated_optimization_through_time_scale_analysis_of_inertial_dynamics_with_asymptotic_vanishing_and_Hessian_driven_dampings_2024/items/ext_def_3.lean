import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_2

noncomputable section

/-- The time rescaling and constant extension used for the large-parameter limit. -/
def rescalingStart (t0 alpha : ℝ) (_ : -1 < alpha) : ℝ := t0 ^ 2 / (2 * (alpha + 1))

/-- The time change `tau_alpha(s) = sqrt (2 (alpha + 1) s)`. -/
def rescalingTime (alpha s : ℝ) (_ : -1 < alpha) (_ : 0 ≤ s) : ℝ :=
  Real.sqrt (2 * (alpha + 1) * s)

/-- The rescaled curve, on the domain where the time change is relevant. -/
def rescaledTrajectory {H : Type*} (x : ℝ → H) (alpha : ℝ) (s : ℝ)
    (halpha : -1 < alpha) (hs : 0 ≤ s) : H :=
  x (rescalingTime alpha s halpha hs)

/-- The constant extension of a rescaled trajectory below its initial rescaled time. -/
def constantExtension {H : Type*} (x0 : H) (t0 alpha : ℝ) (y : ℝ → H)
    (halpha : -1 < alpha) : Set.Ici (0 : ℝ) → H :=
  fun s => if s.1 < rescalingStart t0 alpha halpha then x0 else y s.1
