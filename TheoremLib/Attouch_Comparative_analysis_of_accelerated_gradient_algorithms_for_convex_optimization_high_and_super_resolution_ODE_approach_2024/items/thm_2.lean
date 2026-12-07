import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.ext_def_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.ext_def_3


noncomputable section
namespace Comparative2024
open ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Taylor coefficients of the centered acceleration and backward velocity. -/
def centeredJet (acc fourth : H) : Jet2 H := vector acc 0 ((1/12 : ℝ) • fourth)
def backwardJet (vel acc jerk : H) : Jet2 H := vector vel (-(1/2 : ℝ) • acc) ((1/6 : ℝ) • jerk)

/-- Second-order Taylor composition of the NAG lookahead gradient.
The h² displacement is -X''/2-(alpha/t)X'; differentiating the gradient
contributes the Hessian term plus half its second derivative on X'. -/
def nagLookaheadGradientJet (alpha t : ℝ) (g hv ha tvv : H) : Jet2 H :=
  vector g hv (-(1/2 : ℝ) • ha-(alpha/t) • hv+(1/2 : ℝ) • tvv)

/-- Scheme (4), divided by 1-alpha/(2k), at k=t/h+alpha/2.
The h X'' terms cancel between acceleration and damping. -/
def nagResidualJet (alpha t : ℝ) (vel acc jerk fourth g hv ha tvv : H) : Jet2 H :=
  scale (scalar 1 (alpha/(2*t)) 0) (centeredJet acc fourth) +
    scale (scalar (alpha/t) 0 0) (backwardJet vel acc jerk) +
    scale (scalar 1 (alpha/(2*t)) 0) (nagLookaheadGradientJet alpha t g hv ha tvv)

noncomputable def nagSuperResolutionResidual (alpha h t : ℝ)
    (vel acc jerk fourth g hv ha tvv : H) : H :=
  acc+(alpha/t) • vel+h • hv+(1+alpha*h/(2*t)) • g+
    (h^2/2) • ((1/6 : ℝ) • fourth+(alpha/(3*t)) • jerk-
      (alpha/t) • hv-ha+tvv)

noncomputable def nagOrderOneResidual (alpha h t : ℝ) (vel acc g hv : H) : H :=
  acc+(alpha/t) • vel+h • hv+(1+alpha*h/(2*t)) • g

/-- Theorem 2.2: an explicit calculation of both retained polynomials.
This identifies the formal ODE without assuming it is a solution equation. -/
theorem nag_super_resolution_ode (alpha h t : ℝ)
    (vel acc jerk fourth g hv ha tvv : H) :
    evaluate h (nagResidualJet alpha t vel acc jerk fourth g hv ha tvv) =
      nagSuperResolutionResidual alpha h t vel acc jerk fourth g hv ha tvv ∧
    orderOne h (nagResidualJet alpha t vel acc jerk fourth g hv ha tvv) =
      nagOrderOneResidual alpha h t vel acc g hv := by
  constructor <;>
    simp [evaluate,orderOne,nagResidualJet,nagSuperResolutionResidual,nagOrderOneResidual,
      scale,scalar,vector,centeredJet,backwardJet,nagLookaheadGradientJet] <;> module

/-- The normalized extrapolation coefficient is the one obtained from the
original recurrence, not an independently chosen Taylor coefficient. -/
theorem nag_normalization (alpha h t : ℝ) (ht : t ≠ 0)
    (hd : t+alpha*h/2 ≠ 0) :
    (1+alpha*h/(2*t))*(1-alpha*h/(t+alpha*h/2)) = 1-alpha*h/(2*t) := by
  have hd2 : t*2+alpha*h ≠ 0 := by intro he; apply hd; linarith
  field_simp [ht,hd]
  <;> ring_nf
  <;> field_simp [hd2]
  <;> ring
end Comparative2024
