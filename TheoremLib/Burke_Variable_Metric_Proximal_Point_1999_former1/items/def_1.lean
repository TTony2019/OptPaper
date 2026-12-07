import Mathlib
import Foundation.SetValued.Resolvent

open scoped Pointwise

/-! Equation (2): the residual operator of the proximal point map. -/
namespace BurkeQian

universe u

/-- The inverse relation of `I + cT`, expressed using a value of `T`. -/
lemma mem_scaled_resolvent_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SetValuedOperator E E) (c : ℝ) (p z : E) :
    p ∈ (c • T).resolvent z ↔ ∃ v ∈ T p, z = p + c • v := by
  rw [SetValuedOperator.mem_resolvent_smul_iff]
  change (∃ v ∈ T p, p + c • v = z) ↔ ∃ v ∈ T p, z = p + c • v
  constructor
  · rintro ⟨v, hv, hz⟩
    exact ⟨v, hv, hz.symm⟩
  · rintro ⟨v, hv, hz⟩
    exact ⟨v, hv, hz.symm⟩

/-- `D_c = (I + cT)⁻¹ - I`: a residual is `p - z`, where `z ∈ p + cT(p)`. -/
def proximalResidual {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SetValuedOperator E E) (c : ℝ) : SetValuedOperator E E :=
  fun z => { d | ∃ p v, v ∈ T p ∧ z = p + c • v ∧ d = p - z }

end BurkeQian
