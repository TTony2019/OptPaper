import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_2


noncomputable section
namespace Comparative2024
open ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The first-order Taylor coefficients of (19) after its time shift.
The differentiated gradient difference contributes beta*H X' at degree zero
and beta*(alpha-2)/(2t)*H X' - beta/2*(H X''+T[X',X']) at degree one. -/
def igahdResidualJet (alpha beta t : ℝ) (vel acc g hv ha tvv : H) : Jet2 H :=
  scale (scalar 1 (alpha/(2*t)) 0) (vector acc 0 0)+
    scale (scalar (alpha/t) 0 0) (backwardJet vel acc 0)+
    scale (scalar beta (beta*(alpha-2)/(2*t)) 0)
      (vector hv (-(1/2 : ℝ) • (ha+tvv)) 0)+
    scale (scalar (beta/t) 0 0) (vector g 0 0)+
    scale (scalar 1 (alpha/(2*t)) 0) (vector g hv 0)

noncomputable def igahdHighResolutionResidual (alpha beta h t : ℝ)
    (vel acc g hv ha tvv : H) : H :=
  acc+(alpha/t) • vel+beta • hv+(1+beta/t) • g+
    h • ((alpha/(2*t)) • g+(1+beta*(alpha-2)/(2*t)) • hv-
      (beta/2) • tvv-(beta/2) • ha)

/-- Theorem 4.2, correcting the sign obtained by expanding the actual scheme.
There is no retained-equation hypothesis. -/
theorem igahd_high_resolution_ode (alpha beta h t : ℝ) (vel acc g hv ha tvv : H) :
    orderOne h (igahdResidualJet alpha beta t vel acc g hv ha tvv) =
      igahdHighResolutionResidual alpha beta h t vel acc g hv ha tvv := by
  simp [orderOne,igahdResidualJet,igahdHighResolutionResidual,
    scale,scalar,vector,backwardJet]
  module

/-- Exact rational calculation before truncation; its linear coefficient has
positive beta*(alpha-2)/(2t). -/
theorem igahd_hessian_coefficient (alpha beta h t : ℝ) (ht : t ≠ 0)
    (hd : t+alpha*h/2 ≠ 0) :
    (1+alpha*h/(2*t))*(h*(1-alpha*h/(t+alpha*h/2))+
      beta*(1-h/(t+alpha*h/2))) =
      beta+h*(1+beta*(alpha-2)/(2*t))-alpha*h^2/(2*t) := by
  have hd2 : t*2+alpha*h ≠ 0 := by intro he; apply hd; linarith
  field_simp [ht,hd]
  <;> ring_nf
  <;> field_simp [hd2]
  <;> ring

/-- A scalar instance separates the corrected and printed signs. -/
theorem printed_hessian_sign_counterexample :
    (1+(4 : ℝ)*1/(2*1))*(1*(1-4*1/(1+4*1/2))+1*(1-1/(1+4*1/2))) = 1 ∧
    (1+(1 : ℝ)*(1+1*(4-2)/(2*1))-4*1^2/(2*1)) = 1 ∧
    (1+(1 : ℝ)*(1+1*(4-2)/(2*1))) ≠ 1+1*(1-1*(4-2)/(2*1)) := by norm_num
end Comparative2024
