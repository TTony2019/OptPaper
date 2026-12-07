import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1

namespace AttouchComplexity

/-- The best constant in the AVD `t⁻²` value estimate (35). -/
noncomputable def bestAVDConstant {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : AVDProblem H) (α t0 : ℝ) (x : ℝ → H) : ℝ :=
  sInf {C : ℝ | 3 ≤ α ∧ ∀ t, t0 ≤ t →
    P.f (x t) - sInf (Set.range P.f) ≤ C / t ^ 2}

end AttouchComplexity
