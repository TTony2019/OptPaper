import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_5


namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

noncomputable def igahdGradientCorrection (alpha beta h t : ℝ) (g hv ha tvv : H) : H :=
  beta • hv+(beta/t) • g+h • ((beta*(alpha-2)/(2*t)) • hv-
    (beta/2) • tvv-(beta/2) • ha)

/-- The corrected IGAHD residual reduces to NAG at beta=0, and its exact
additional gradient/Hessian/third-derivative terms are computed for all beta. -/
theorem igahd_hessian_damping_comparison (alpha beta h t : ℝ) (vel acc g hv ha tvv : H) :
    igahdHighResolutionResidual alpha beta h t vel acc g hv ha tvv =
      nagOrderOneResidual alpha h t vel acc g hv+
        igahdGradientCorrection alpha beta h t g hv ha tvv := by
  unfold igahdHighResolutionResidual nagOrderOneResidual igahdGradientCorrection
  module

theorem igahd_beta_zero (alpha h t : ℝ) (vel acc g hv ha tvv : H) :
    igahdHighResolutionResidual alpha 0 h t vel acc g hv ha tvv =
      nagOrderOneResidual alpha h t vel acc g hv := by
  rw [igahd_hessian_damping_comparison]
  simp [igahdGradientCorrection]
end Comparative2024
