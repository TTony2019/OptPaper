import Mathlib

namespace RudinOsherFatemi1992

/-- The information about an externally cited method that is explicit in the
paper: the method's description and the role for which it is invoked. -/
structure ExternalMethodInvocation where
  methodDescription : String
  roleInPaper : String
  deriving DecidableEq

/-- The paper's reference to Rosen's gradient-projection method. This record
does not supply an algorithm or a mathematical theorem absent from the quoted
source context. -/
def rosenGradientProjectionMethodInvocation : ExternalMethodInvocation where
  methodDescription :=
    "the gradient-projection method for nonlinear programming with nonlinear constraints"
  roleInPaper :=
    "theoretical justification for the paper's constrained evolution approach"

/-- A first-order calculation related to the cited gradient-projection method.
For a smooth equality constraint, the negative orthogonal projection of the
objective gradient to the derivative kernel is linearly feasible and is a
descent direction. This asserts neither feasibility of a finite step nor
convergence of an algorithm or the paper's constrained evolution. -/
theorem rosenGradientProjectionMethod
    {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : E → ℝ) (c : E → Y) (x g : E) (A : E →L[ℝ] Y)
    (hfeas : c x = 0) (hgrad : HasGradientAt f g x)
    (hconstr : HasFDerivAt c A x) :
    letI : CompleteSpace (A.ker) := FiniteDimensional.complete ℝ (A.ker)
    let d : E := - ((A.ker).orthogonalProjection g : E)
    fderiv ℝ c x d = 0 ∧
      fderiv ℝ f x d = - ‖d‖ ^ 2 ∧
      fderiv ℝ f x d ≤ 0 ∧
      (d ≠ 0 → fderiv ℝ f x d < 0) := by
  letI : CompleteSpace (A.ker) := FiniteDimensional.complete ℝ (A.ker)
  let p : A.ker := (A.ker).orthogonalProjection g
  let d : E := -(p : E)
  change fderiv ℝ c x d = 0 ∧
    fderiv ℝ f x d = - ‖d‖ ^ 2 ∧
    fderiv ℝ f x d ≤ 0 ∧
    (d ≠ 0 → fderiv ℝ f x d < 0)
  have hker : A d = 0 := by
    simp [d]
  have hproj : inner ℝ (p : E) (p : E) = inner ℝ (p : E) g := by
    exact Submodule.inner_orthogonalProjection_eq_of_mem_left p g
  have hdescent : fderiv ℝ f x d = - ‖d‖ ^ 2 := by
    rw [hgrad.fderiv_apply]
    simp only [d, inner_neg_right, norm_neg]
    rw [real_inner_comm (p : E) g, ← hproj, real_inner_self_eq_norm_sq]
  refine ⟨?_, hdescent, ?_, ?_⟩
  · rw [hconstr.fderiv]
    exact hker
  · rw [hdescent]
    exact neg_nonpos.mpr (sq_nonneg _)
  · intro hd
    rw [hdescent]
    have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    nlinarith

end RudinOsherFatemi1992
