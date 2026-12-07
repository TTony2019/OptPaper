import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1

namespace AttouchComplexity

/-- A continuous steepest-descent trajectory with prescribed initial point. -/
def IsSteepestDescentTrajectory {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    (P : AVDProblem H) (x0 : H) (y v : ℝ → H) : Prop :=
  HasGradient P ∧ y 0 = x0 ∧ (∀ s, 0 ≤ s → HasDerivAt y (v s) s) ∧
    ∀ s, 0 ≤ s → v s + P.grad (y s) = 0

end AttouchComplexity
