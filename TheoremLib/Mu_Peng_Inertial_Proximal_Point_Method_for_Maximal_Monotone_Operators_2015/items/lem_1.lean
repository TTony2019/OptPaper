import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_1
import TheoremLib.Mu_Peng_Inertial_Proximal_Point_Method_for_Maximal_Monotone_Operators_2015.items.def_2

/-!
# Lemma 1: contractive property of PPM
-/

open SetValuedOperator

open scoped Pointwise

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma 1, variational inequality form. -/
theorem ppm_resolvent_inner_nonpos (T : SetValuedOperator H H)
    (hT : SetValuedOperator.IsMaximalMonotone T) {lam : ℝ} (hlam : 0 < lam)
    {x xplus xstar : H} (hres : xplus ∈ (lam • T).resolvent x)
    (hxstar : xstar ∈ operatorInclusionSolutions T) :
    inner ℝ (xplus - xstar) (xplus - x) ≤ 0 := by
  rw [SetValuedOperator.mem_resolvent_smul_iff] at hres
  simp [SetValuedOperator.identityAddScaled] at hres
  rcases hres with ⟨u, hu, hx_eq⟩
  have hzero : (0 : H) ∈ T xstar := by
    simpa [operatorInclusionSolutions, SetValuedOperator.zeros] using hxstar
  have hmono : 0 ≤ inner ℝ (u - 0) (xplus - xstar) :=
    hT.1 (x := xplus) (y := xstar) u hu 0 hzero
  have hx_sub : xplus - x = -lam • u := by
    rw [← hx_eq]
    abel_nf
    simp
  rw [hx_sub, real_inner_smul_right]
  rw [sub_zero] at hmono
  rw [real_inner_comm] at hmono
  nlinarith [mul_nonneg hlam.le hmono]

/-- Lemma 1, norm contraction consequence. -/
theorem ppm_resolvent_norm_sq_le (T : SetValuedOperator H H)
    (hT : SetValuedOperator.IsMaximalMonotone T) {lam : ℝ} (hlam : 0 < lam)
    {x xplus xstar : H} (hres : xplus ∈ (lam • T).resolvent x)
    (hxstar : xstar ∈ operatorInclusionSolutions T) :
    ‖xplus - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2 - ‖xplus - x‖ ^ 2 := by
  have hinner := ppm_resolvent_inner_nonpos T hT hlam hres hxstar
  have hdecomp : x - xstar = (xplus - xstar) - (xplus - x) := by
    abel
  have hsq := norm_sub_sq_real (xplus - xstar) (xplus - x)
  rw [← hdecomp] at hsq
  nlinarith
