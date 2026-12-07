import Mathlib.Tactic
import Foundation.SetValued.Yosida
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_3

open scoped Pointwise

namespace Guler1991

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The resolvent of a maximal monotone operator at a positive parameter. -/
noncomputable abbrev resolvent
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (ρ : ℝ) (hρ : 0 < ρ) : H → H :=
  A.resolventMap hA ρ hρ

/-- The resolvent value is characterized by the scaled inverse relation. -/
theorem eq_resolvent_iff
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (ρ : ℝ) (hρ : 0 < ρ) (x z : H) :
    z = resolvent A hA ρ hρ x ↔ ∃ a ∈ A z, x = z + ρ • a := by
  have hz :
      z ∈ SetValuedOperator.resolvent (ρ • A) x ↔ ∃ a ∈ A z, x = z + ρ • a := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    change (∃ a ∈ A z, z + ρ • a = x) ↔ _
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  have hJ := SetValuedOperator.resolventMap_mem A hA ρ hρ x
  rw [← hz]
  exact ⟨fun h => h ▸ hJ, fun h =>
    SetValuedOperator.resolvent_unique_of_monotone hA.1 hρ h hJ⟩

/-- The vector-valued Yosida approximation at a positive parameter. -/
noncomputable abbrev yosidaApproximation
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (ρ : ℝ) (hρ : 0 < ρ) : H → H :=
  A.yosidaRegularization hA ρ hρ

/-- The Yosida approximation is the resolvent residual divided by the parameter. -/
theorem yosidaApproximation_apply
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (ρ : ℝ) (hρ : 0 < ρ) (x : H) :
    yosidaApproximation A hA ρ hρ x = ρ⁻¹ • (x - resolvent A hA ρ hρ x) := by
  rfl

end Guler1991
