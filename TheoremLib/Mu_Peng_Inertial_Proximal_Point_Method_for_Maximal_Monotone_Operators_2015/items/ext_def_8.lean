import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_1
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_3

open scoped Pointwise

/-!
# Optimality residual for alternating inertial PPM
-/

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The squared optimality residual associated with iteration `i` of the alternating inertial
PPM. -/
def alternatingResidualSq {T : SetValuedOperator H H} {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (i : ℕ) : ℝ :=
  ‖alg.x (i + 1) - alg.xbar i‖ ^ 2

/-- A fixed point of a nonzero-parameter resolvent is a zero of the operator. -/
private theorem mem_zeros_of_mem_resolvent_self {T : SetValuedOperator H H} {lam : ℝ}
    (hlam : lam ≠ 0) {x : H} (hx : x ∈ SetValuedOperator.resolvent ((lam) • T) x) :
    x ∈ SetValuedOperator.zeros T := by
  rw [SetValuedOperator.mem_resolvent_smul_iff] at hx
  rcases hx with ⟨u, hu, hxu⟩
  rw [SetValuedOperator.mem_zeros_iff]
  have hsmul : lam • u = 0 := by
    have hsub : lam • u = 0 := by
      simpa only [sub_self, add_sub_cancel_left] using congrArg (fun y => y - x) hxu
    exact hsub
  have hu_zero : u = 0 := by
    exact (smul_eq_zero.mp hsmul).resolve_left hlam
  simpa [hu_zero] using hu

/-- If the next iterate equals the extrapolated point, then it solves the inclusion. -/
theorem mem_solutions_of_zero_residual {T : SetValuedOperator H H} {lam : ℝ}
    (alg : AlternatingInertialPPM T lam) (i : ℕ)
    (hfix : alg.x (i + 1) = alg.xbar i) :
    alg.x (i + 1) ∈ operatorInclusionSolutions T := by
  rw [operatorInclusionSolutions]
  apply mem_zeros_of_mem_resolvent_self alg.lam_pos.ne'
  have hstep : alg.x (i + 1) = alg.J (alg.xbar i) := alg.step i
  have hxbar : alg.xbar i = alg.J (alg.xbar i) := by
    exact hfix.symm.trans hstep
  have hres := alg.hJ (alg.xbar i)
  rw [← hstep, ← hfix] at hres
  exact hres
