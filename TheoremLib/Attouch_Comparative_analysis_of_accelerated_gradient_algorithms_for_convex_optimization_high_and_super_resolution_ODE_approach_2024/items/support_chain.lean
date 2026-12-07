import Foundation.Differentiation.Gateaux
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Gradient.Basic
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.ext_def_1

namespace Comparative2024

/-- P1: the identified gradient of a C³ objective is C². -/
theorem contDiff_two_of_hasGradientAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H)
    (hf : ContDiff ℝ 3 f) (hgrad : ∀ x, HasGradientAt f (grad x) x) :
    ContDiff ℝ 2 grad := by
  have hdf : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 2 (gradient f) :=
    (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.contDiff.comp hdf
  rw [gradient_eq hgrad] at hg
  exact hg

/-- P2: identify the operator derivative of the Hessian field, with the
 differentiation direction before the fixed vector argument. -/
theorem contDiff_hessian_and_fderiv_hessian_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (grad : H → H) (hess : H → H → H) (third : H → H → H → H)
    (hgrad : ContDiff ℝ 2 grad)
    (hhess : ∀ x u, fderiv ℝ grad x u = hess x u)
    (hthird : ∀ x u v, fderiv ℝ (fun z => hess z u) x v = third x v u) :
    ContDiff ℝ 1 (fderiv ℝ grad) ∧
      ∀ x v u, (fderiv ℝ (fderiv ℝ grad) x v) u = third x v u := by
  have hA : ContDiff ℝ 1 (fderiv ℝ grad) := hgrad.fderiv_right (by norm_num)
  refine ⟨hA, ?_⟩
  intro x v u
  have hEval := ((hA.differentiable (by norm_num)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)
  have heq : (fun z => fderiv ℝ grad z u) = (fun z => hess z u) :=
    funext (fun z => hhess z u)
  have hd := congrArg (fun L : H →L[ℝ] H => L v) hEval.fderiv
  simpa [heq, hthird] using hd.symm

/-- For a C³ objective with its gradient, Hessian, and third derivative identified by
`IsC3Objective`, the actual second time derivative of the gradient along every C² curve
is the sum of the third-derivative and acceleration terms. -/
theorem higherDerivativesAlong
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (hess : H → H → H)
    (third : H → H → H → H)
    (hf : IsC3Objective f grad hess third)
    (X : ℝ → H) (hX : ContDiff ℝ 2 X) (t : ℝ) :
    deriv (fun s => deriv (fun r => grad (X r)) s) t =
      third (X t) (deriv X t) (deriv X t) +
        hess (X t) (deriv (deriv X) t) := by
  rcases hf with ⟨hf, hgrad, hhess, hthird⟩
  have hg : ContDiff ℝ 2 grad := contDiff_two_of_hasGradientAt f grad hf hgrad
  obtain ⟨hA, hB⟩ :=
    contDiff_hessian_and_fderiv_hessian_apply grad hess third hg hhess hthird
  have hdg : Differentiable ℝ grad := hg.differentiable (by norm_num)
  have hdA : Differentiable ℝ (fderiv ℝ grad) := hA.differentiable (by norm_num)
  have hdX : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hdV : Differentiable ℝ (deriv X) := hX.differentiable_deriv_two
  have hfirst : (fun s => deriv (fun r => grad (X r)) s) =
      (fun s => fderiv ℝ grad (X s) (deriv X s)) := by
    funext s
    exact ((hdg (X s)).hasFDerivAt.comp_hasDerivAt s
      (hdX s).hasDerivAt).deriv
  have hAt := (hdA (X t)).hasFDerivAt.comp_hasDerivAt t (hdX t).hasDerivAt
  have hsecond := hAt.clm_apply (hdV t).hasDerivAt
  rw [hfirst]
  simpa only [Function.comp_apply, hB, hhess] using hsecond.deriv

end Comparative2024
