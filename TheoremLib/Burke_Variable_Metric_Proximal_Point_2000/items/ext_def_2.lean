import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1

namespace BurkeVariableMetric

open scoped Pointwise
open SetValuedOperator

/-- The local VMPPA approximation condition `(L)`. -/
def LocalApproximationCriterion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : SetValuedOperator E E) (hT : T.IsMaximalMonotone)
    (z w : ℕ → E) (delta lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k) : Prop :=
  (∀ k, ∃ d ∈ proximalDisplacement T (lam k) hT (hlam k) (z k),
    ‖w k - d‖ ≤ delta k * ‖w k‖) ∧ Summable delta

/-- The residual set at a trial displacement. -/
def vmppaResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SetValuedOperator E E) (z w : E) (lam : ℝ) : Set E :=
  {v | ∃ t ∈ T (z + w), v = t + lam⁻¹ • w}

/-- The implementable residual criterion `(L')`. Nonemptiness makes the
real-valued distance test agree with distance taking value infinity on the empty set. -/
def ImplementableApproximationCriterion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : SetValuedOperator E E)
    (_hT : T.IsMaximalMonotone) (z w : ℕ → E) (delta lam : ℕ → ℝ)
    (_hlam : ∀ k, 0 < lam k) : Prop :=
  ∀ k, (vmppaResidual T (z k) (w k) (lam k)).Nonempty ∧
    Metric.infDist 0 (vmppaResidual T (z k) (w k) (lam k)) ≤ (delta k / lam k) * ‖w k‖

/-- The residual test implies the local displacement test for summable tolerances. -/
theorem ImplementableApproximationCriterion.implies_local
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : SetValuedOperator E E) (hT : T.IsMaximalMonotone)
    (z w : ℕ → E) (delta lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k)
    (hsum : Summable delta) (hres : ImplementableApproximationCriterion T hT z w delta lam hlam) :
    LocalApproximationCriterion T hT z w delta lam hlam := by
  refine ⟨?_, hsum⟩
  intro k
  let R := resolventMap T hT (lam k) (hlam k)
  let p := R (z k)
  have hR (x : E) : R x ∈ ((lam k) • T).resolvent x :=
    resolventMap_mem T hT (lam k) (hlam k) x
  refine ⟨p - z k, ⟨p, hR (z k), rfl⟩, ?_⟩
  obtain ⟨hne, hbound⟩ := hres k
  have hdist : ‖w k - (p - z k)‖ / lam k ≤
      Metric.infDist 0 (vmppaResidual T (z k) (w k) (lam k)) := by
    apply (Metric.le_infDist hne).2
    intro v hv
    obtain ⟨t, ht, rfl⟩ := hv
    let v := t + (lam k)⁻¹ • w k
    have hscale : (lam k) • v = (lam k) • t + w k := by
      dsimp [v]
      rw [smul_add, smul_smul, mul_inv_cancel₀ (hlam k).ne', one_smul]
    have hshift : z k + w k ∈ ((lam k) • T).resolvent (z k + (lam k) • v) := by
      rw [mem_resolvent_smul_iff]
      exact ⟨t, ht, by rw [hscale]; abel⟩
    have hRshift : R (z k + (lam k) • v) = z k + w k :=
      resolvent_unique_of_monotone hT.1 (hlam k) (hR _) hshift
    have hnonexp := resolvent_selection_nonexpansive_single T hT.1 (hlam k) R hR
      (z k + (lam k) • v) (z k)
    rw [hRshift, show z k + w k - p = w k - (p - z k) by abel,
      show z k + (lam k) • v - z k = (lam k) • v by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (hlam k)] at hnonexp
    rw [dist_zero_left, div_le_iff₀ (hlam k)]
    simpa [v, mul_comm] using hnonexp
  calc
    ‖w k - (p - z k)‖ ≤ ((delta k / lam k) * ‖w k‖) * lam k :=
      (div_le_iff₀ (hlam k)).mp (hdist.trans hbound)
    _ = delta k * ‖w k‖ := by
      rw [mul_right_comm, div_mul_cancel₀ _ (hlam k).ne']

end BurkeVariableMetric
