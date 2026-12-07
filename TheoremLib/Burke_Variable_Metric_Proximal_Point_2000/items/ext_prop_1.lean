import Foundation.SetValued.Resolvent
import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1

namespace BurkeVariableMetric
open scoped Pointwise InnerProductSpace

/-- The operator `v ↦ v + T⁻¹ (v / λ)` occurring in Rockafellar's
displacement-map representation. -/
private def inverseInputScaled {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (T : SetValuedOperator E E) (lam : ℝ) : SetValuedOperator E E :=
  fun v => {q | ∃ p ∈ T.inverse (lam⁻¹ • v), q = v + p}

/-- Rockafellar's displacement-map identities and firm estimate (Proposition 1). -/
theorem proximal_displacement_properties {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : SetValuedOperator E E) (lam : ℝ)
    (hT : SetValuedOperator.IsMaximalMonotone T) (hlam : 0 < lam)
    (P D : E → E) (hP : ∀ z, P z ∈ (lam • T).resolvent z)
    (hPD : ∀ z, D z = P z - z) :
    (∀ z, -D z ∈ (inverseInputScaled T lam).inverse z) ∧ (∀ z, -(lam⁻¹) • D z ∈ T (P z)) ∧
    (∀ z z', ⟪P z - P z', D z - D z'⟫_ℝ ≤ 0) ∧
    (∀ z z', ‖P z - P z'‖ ^ 2 + ‖D z - D z'‖ ^ 2 ≤ ‖z - z'‖ ^ 2) := by
  have hgraph : ∀ z, -(lam⁻¹) • D z ∈ T (P z) := by
    intro z
    have hPz := hP z
    rw [SetValuedOperator.mem_resolvent_smul_iff] at hPz
    simp only [SetValuedOperator.identityAddScaled, Set.mem_setOf_eq] at hPz
    rcases hPz with ⟨u, hu, hz⟩
    have hD : D z = -lam • u := by
      calc
        D z = P z - z := hPD z
        _ = P z - (P z + lam • u) := by rw [hz]
        _ = -(lam • u) := by abel
        _ = -lam • u := by rw [neg_smul]
    have hscalar : -(lam⁻¹) • D z = u := by
      rw [hD]
      rw [smul_smul]
      have hcoeff : -lam⁻¹ * -lam = (1 : ℝ) := by
        field_simp
      rw [hcoeff, one_smul]
    rw [hscalar]
    exact hu
  have hinverse : ∀ z, -D z ∈ (inverseInputScaled T lam).inverse z := by
    intro z
    rw [SetValuedOperator.mem_inverse_iff, inverseInputScaled]
    refine ⟨P z, ?_, ?_⟩
    · rw [SetValuedOperator.mem_inverse_iff]
      have hg := hgraph z
      rw [neg_smul] at hg
      rw [smul_neg]
      exact hg
    · rw [hPD z]
      abel
  have hcross : ∀ z z', ⟪P z - P z', D z - D z'⟫_ℝ ≤ 0 := by
    intro z z'
    have hmono := hT.1 (x := P z) (y := P z') (-(lam⁻¹) • D z) (hgraph z)
      (-(lam⁻¹) • D z') (hgraph z')
    have hdif : -(lam⁻¹) • D z - -(lam⁻¹) • D z' =
        -(lam⁻¹) • (D z - D z') := by
      module
    have hmono' : 0 ≤ (-lam⁻¹) * ⟪P z - P z', D z - D z'⟫_ℝ := by
      rw [hdif, real_inner_smul_left, real_inner_comm] at hmono
      exact hmono
    have hneg : -lam⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hlam)
    nlinarith
  refine ⟨hinverse, hgraph, hcross, ?_⟩
  intro z z'
  have hsum : z - z' = (P z - P z') - (D z - D z') := by
    rw [hPD z, hPD z']
    abel
  have hsq := norm_sub_sq_real (P z - P z') (D z - D z')
  rw [← hsum] at hsq
  nlinarith [hcross z z']

end BurkeVariableMetric
