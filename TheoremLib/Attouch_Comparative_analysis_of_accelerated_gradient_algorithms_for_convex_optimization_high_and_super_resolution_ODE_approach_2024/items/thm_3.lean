import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.thm_2


noncomputable section
namespace Comparative2024
open ComparativeTaylor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def forwardJet (vel acc jerk : H) : Jet2 H :=
  vector vel ((1/2 : ℝ) • acc) ((1/6 : ℝ) • jerk)

def gradientDifferenceJet (hv ha tvv : H) : Jet2 H :=
  vector 0 hv (-(1/2 : ℝ) • (ha+tvv))

/-- RAG after eliminating w: the centered and backward-gradient coefficients
are 1-alpha*h/(2t), and the gradient coefficient is 1+alpha*h/(2t). -/
def ragResidualJet (alpha t : ℝ) (vel acc jerk fourth g hv ha tvv : H) : Jet2 H :=
  scale (scalar 1 (-(alpha/(2*t))) 0) (centeredJet acc fourth)+
    scale (scalar (alpha/t) 0 0) (forwardJet vel acc jerk)+
    scale (scalar 1 (alpha/(2*t)) 0) (vector g 0 0)+
    scale (scalar 1 (-(alpha/(2*t))) 0) (gradientDifferenceJet hv ha tvv)

noncomputable def ragSuperResolutionResidual (alpha h t : ℝ)
    (vel acc jerk fourth g hv ha tvv : H) : H :=
  acc+(alpha/t) • vel+h • hv+(1+alpha*h/(2*t)) • g+
    (h^2/2) • ((1/6 : ℝ) • fourth+(alpha/(3*t)) • jerk-
      (alpha/t) • hv-ha-tvv)

/-- Theorem 3.2: RAG's computed quadratic polynomial has the opposite
third-derivative contraction. Its linear truncation equals NAG's. -/
theorem rag_super_resolution_ode (alpha h t : ℝ)
    (vel acc jerk fourth g hv ha tvv : H) :
    evaluate h (ragResidualJet alpha t vel acc jerk fourth g hv ha tvv) =
      ragSuperResolutionResidual alpha h t vel acc jerk fourth g hv ha tvv ∧
    orderOne h (ragResidualJet alpha t vel acc jerk fourth g hv ha tvv) =
      nagOrderOneResidual alpha h t vel acc g hv := by
  constructor <;>
    simp [evaluate,orderOne,ragResidualJet,ragSuperResolutionResidual,nagOrderOneResidual,
      scale,scalar,vector,centeredJet,forwardJet,gradientDifferenceJet] <;> module
end Comparative2024
