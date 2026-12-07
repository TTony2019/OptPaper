import Mathlib

open scoped Gradient

/-- A twice continuously differentiable function whose Hessian is invertible
at every critical point. The gradient and Hessian are those of `Phi` itself. -/
noncomputable def IsMorseFunction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) : Prop :=
  ContDiff ℝ 2 Phi ∧ ∀ x : H, gradient Phi x = 0 →
    ∃ hess : H →L[ℝ] H,
      HasFDerivAt (gradient Phi) hess x ∧ IsUnit hess

/-- The critical points of a Morse function are isolated. -/
theorem morse_critical_points_are_isolated
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Phi : H → ℝ) (hPhi : IsMorseFunction Phi) (x : H)
    (hx : gradient Phi x = 0) :
    ∃ U : Set H, x ∈ U ∧ IsOpen U ∧
      ∀ y ∈ U, gradient Phi y = 0 → y = x := by
  rcases hPhi with ⟨hPhi, hcritical⟩
  obtain ⟨hess, hderiv, hess_unit⟩ := hcritical x hx
  have hgrad : ContDiff ℝ 1 (gradient Phi) := by
    have hfderiv : ContDiff ℝ 1 (fderiv ℝ Phi) :=
      ContDiff.fderiv_right hPhi (by norm_num)
    change ContDiff ℝ 1
      (fun z => (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ Phi z))
    exact ((InnerProductSpace.toDual ℝ H).symm.contDiff).comp hfderiv
  have hbij : Function.Bijective hess :=
    ContinuousLinearMap.isUnit_iff_bijective.mp hess_unit
  have hker : hess.ker = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
  have hrange : hess.range = ⊤ := LinearMap.range_eq_top.mpr hbij.2
  let hes : H ≃L[ℝ] H := ContinuousLinearEquiv.ofBijective hess hker hrange
  have hderiv' : HasFDerivAt (gradient Phi) (hes : H →L[ℝ] H) x := by
    simpa [hes] using hderiv
  have hstrict : HasStrictFDerivAt (gradient Phi) (hes : H →L[ℝ] H) x :=
    hgrad.contDiffAt.hasStrictFDerivAt' hderiv' (by norm_num)
  let e : OpenPartialHomeomorph H H :=
    HasStrictFDerivAt.toOpenPartialHomeomorph (gradient Phi) hstrict
  refine ⟨e.source, hstrict.mem_toOpenPartialHomeomorph_source, e.open_source, ?_⟩
  intro y hy hycrit
  have hEq : gradient Phi y = gradient Phi x := by rw [hycrit, hx]
  have hMapEq : e y = e x := by simpa [e] using hEq
  exact e.injOn hy hstrict.mem_toOpenPartialHomeomorph_source hMapEq
