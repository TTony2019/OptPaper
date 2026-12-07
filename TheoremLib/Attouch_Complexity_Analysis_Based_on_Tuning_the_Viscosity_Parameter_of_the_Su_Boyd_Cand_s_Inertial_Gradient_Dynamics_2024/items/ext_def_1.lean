import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_2

namespace AttouchComplexity

/-- The fixed-domain extension of a rescaled trajectory. -/
noncomputable def extendedRescaledTrajectory {H : Type*} (x0 : H) (α t0 : ℝ) (y : ℝ → H) (s : ℝ) : H :=
  if s ≤ t0 ^ 2 / (2 * (α + 1)) then x0 else y s

end AttouchComplexity
