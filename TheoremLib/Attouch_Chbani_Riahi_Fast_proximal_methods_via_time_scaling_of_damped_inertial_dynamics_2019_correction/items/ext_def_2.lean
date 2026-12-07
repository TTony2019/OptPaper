import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Subdifferential
import Foundation.SetValued.Resolvent

/-! The convex subdifferential is supplied canonically by Foundation. -/
recall ERealFunction.subdifferential

/-- The subdifferential and proximal relation are used for a proper convex function. -/
def IsProperConvexFunction {H : Type*} [AddCommGroup H] [Module ℝ H] (Φ : H → EReal) : Prop :=
  ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ)

/-- The paper's subdifferential for a proper convex extended-real function. -/
def extendedConvexSubdifferential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → EReal) (_hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (x : H) : Set H :=
  {ξ | ∀ u, Φ u ≥ Φ x + (inner ℝ ξ (u - x) : EReal)}

section

open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem extendedConvexSubdifferential_eq (Φ : H → EReal) (hΦ : IsProperConvexFunction Φ) (x : H) :
    extendedConvexSubdifferential Φ hΦ x = ERealFunction.subdifferential Φ x := by
  ext ξ
  change (∀ u, Φ x + (inner ℝ ξ (u - x) : EReal) ≤ Φ u) ↔
    (∀ u, (inner ℝ (u - x) ξ : EReal) + Φ x ≤ Φ u)
  simp only [add_comm, real_inner_comm]

/-- The paper's proximal relation for an extended-real objective, as a resolvent. -/
def IsExtendedProximalPoint (Φ : H → EReal) (step : ℝ) (y p : H) : Prop :=
  0 < step ∧ p ∈ SetValuedOperator.resolvent (step • ERealFunction.subdifferential Φ) y

theorem isExtendedProximalPoint_iff_mem_identityAddScaled (Φ : H → EReal)
    {step : ℝ} (hstep : 0 < step) (y p : H) :
    IsExtendedProximalPoint Φ step y p ↔
      y ∈ (ERealFunction.subdifferential Φ).identityAddScaled step p := by
  rw [IsExtendedProximalPoint, and_iff_right hstep, SetValuedOperator.mem_resolvent_smul_iff]

theorem isExtendedProximalPoint_iff_subdifferential (Φ : H → EReal)
    (hΦ : IsProperConvexFunction Φ) {step : ℝ} (hstep : 0 < step) (y p : H) :
    IsExtendedProximalPoint Φ step y p ↔
      step⁻¹ • (y - p) ∈ extendedConvexSubdifferential Φ hΦ p := by
  rw [isExtendedProximalPoint_iff_mem_identityAddScaled Φ hstep,
    extendedConvexSubdifferential_eq]
  change (∃ ξ ∈ ERealFunction.subdifferential Φ p, p + step • ξ = y) ↔ _
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    have hsub : p + step • ξ - p = step • ξ := by abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hstep.ne', one_smul]
    exact hξ
  · intro h
    refine ⟨_, h, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ hstep.ne', one_smul]
    abel

end
