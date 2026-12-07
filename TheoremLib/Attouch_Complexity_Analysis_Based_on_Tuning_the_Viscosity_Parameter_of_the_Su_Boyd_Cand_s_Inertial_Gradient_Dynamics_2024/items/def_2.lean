import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1

namespace AttouchComplexity

/-- The time-rescaling used to pass from AVD to steepest descent. -/
noncomputable def rescaledTrajectory {H : Type*} (x : ℝ → H) (α : ℝ) (s : ℝ) : H :=
  x (Real.sqrt (2 * (α + 1) * s))

/-- The rescaled AVD equation from (10). -/
def IsRescaledAVDTrajectory {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    (P : AVDProblem H) (α t0 : ℝ) (y v a : ℝ → H) : Prop :=
  HasGradient P ∧ 0 < t0 ∧ -1 < α ∧
    (∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → HasDerivAt y (v s) s) ∧
    (∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → HasDerivAt v (a s) s) ∧
    ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s →
      (2 * s / (α + 1)) • a s + v s + P.grad (y s) = 0

end AttouchComplexity
