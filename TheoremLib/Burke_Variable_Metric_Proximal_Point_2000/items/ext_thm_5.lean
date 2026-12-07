import Mathlib
namespace BurkeVariableMetric
/-- Banach perturbation lemma for a bounded linear operator. -/
theorem banach_perturbation_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    Function.Bijective (ContinuousLinearMap.id ℝ E - A) ∧
      ∃ B : E →L[ℝ] E, (ContinuousLinearMap.id ℝ E - A).comp B = ContinuousLinearMap.id ℝ E ∧ B.comp (ContinuousLinearMap.id ℝ E - A) = ContinuousLinearMap.id ℝ E ∧
        B = ∑' i : ℕ, A ^ i ∧ ‖B‖ ≤ (1 - ‖A‖)⁻¹ := by
  let B : E →L[ℝ] E := ∑' i : ℕ, A ^ i
  have hleft_ring : (1 - A) * B = 1 := by
    simpa [B] using mul_neg_geom_series A hA
  have hright_ring : B * (1 - A) = 1 := by
    simpa [B] using geom_series_mul_neg A hA
  have hleft : (ContinuousLinearMap.id ℝ E - A).comp B = ContinuousLinearMap.id ℝ E := by
    exact hleft_ring
  have hright : B.comp (ContinuousLinearMap.id ℝ E - A) = ContinuousLinearMap.id ℝ E := by
    exact hright_ring
  have hbij : Function.Bijective (ContinuousLinearMap.id ℝ E - A) := by
    refine Function.bijective_iff_has_inverse.mpr ⟨B, ?_, ?_⟩
    · intro x
      simpa using DFunLike.congr_fun hright x
    · intro x
      simpa using DFunLike.congr_fun hleft x
  have hgeom_norm : ‖B‖ ≤ ‖(1 : E →L[ℝ] E)‖ - 1 + (1 - ‖A‖)⁻¹ := by
    simpa [B] using tsum_geometric_le_of_norm_lt_one A hA
  have hid_norm : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
    simpa using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1)
  have hnorm : ‖B‖ ≤ (1 - ‖A‖)⁻¹ := by
    linarith
  exact ⟨hbij, B, hleft, hright, rfl, hnorm⟩
end BurkeVariableMetric
