import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

/-- The supremum of the norms of all values attained over `Q`. -/
noncomputable def operatorBound {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (Q : Set (EuclideanSpace ℝ (Fin n))) : EReal :=
  sSup ((fun u ↦ (‖u‖ : EReal)) '' {u | ∃ x ∈ Q, u ∈ T x})

/-- An operator is bounded on `Q` if its values have a uniform real norm bound. -/
def IsBoundedOn {n : ℕ} (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (Q : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ M : ℝ, ∀ x ∈ Q, ∀ u ∈ T x, ‖u‖ ≤ M

theorem isBoundedOn_iff_operatorBound_lt_top {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsBoundedOn T Q ↔ operatorBound T Q < ⊤ := by
  constructor
  · rintro ⟨M, hM⟩
    refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_top M)
    rintro _ ⟨u, ⟨x, hx, hu⟩, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hM x hx u hu)
  · intro h
    refine ⟨(operatorBound T Q).toReal, fun x hx u hu ↦ EReal.coe_le_coe_iff.mp ?_⟩
    have huBound : (‖u‖ : EReal) ≤ operatorBound T Q := by
      unfold operatorBound
      exact le_sSup ⟨u, ⟨x, hx, hu⟩, rfl⟩
    exact huBound.trans (EReal.le_coe_toReal h.ne)
