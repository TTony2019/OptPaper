import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_3


namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- Theorem 3.3: the residual difference is exactly h² times the cubic
objective tensor contraction. It need not be nonzero on every trajectory. -/
theorem nag_rag_super_resolution_distinct (alpha h t : ℝ)
    (vel acc jerk fourth g hv ha tvv : H) :
    nagSuperResolutionResidual alpha h t vel acc jerk fourth g hv ha tvv-
      ragSuperResolutionResidual alpha h t vel acc jerk fourth g hv ha tvv = h^2 • tvv := by
  unfold nagSuperResolutionResidual ragSuperResolutionResidual
  module

theorem nag_rag_residuals_ne (alpha h t : ℝ) (vel acc jerk fourth g hv ha tvv : H)
    (hh : h ≠ 0) (ht : tvv ≠ 0) :
    nagSuperResolutionResidual alpha h t vel acc jerk fourth g hv ha tvv ≠
      ragSuperResolutionResidual alpha h t vel acc jerk fourth g hv ha tvv := by
  intro he
  have hz := nag_rag_super_resolution_distinct alpha h t vel acc jerk fourth g hv ha tvv
  rw [he,sub_self] at hz
  exact (smul_ne_zero (pow_ne_zero 2 hh) ht) hz.symm
end Comparative2024
