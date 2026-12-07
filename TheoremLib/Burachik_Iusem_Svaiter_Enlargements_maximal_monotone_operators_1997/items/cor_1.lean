import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_3

/-- Corollary 2: a locally point-to-point maximal monotone operator is continuous. -/
theorem point_to_point_maximal_monotone_continuous {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T)
    (hsingle : IsPointToPointOn T (interior T.dom)) :
    ∀ x ∈ interior T.dom, ∀ η > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ,
      ∀ u ∈ T x, ∀ v ∈ T y, ‖v - u‖ < η := by
  intro x hx η hη
  have hhalf : 0 < η / 2 := by linarith
  rcases maximal_monotone_local_value_approximation T hT x hx (η / 2) hhalf with
    ⟨δ, hδ, happrox⟩
  refine ⟨δ, hδ, ?_⟩
  intro y hy u hu v hv
  rcases happrox y hy v hv with ⟨w, hw, hvw⟩
  obtain ⟨_, hsub⟩ := hsingle x hx
  have huw : u = w := hsub hu hw
  calc
    ‖v - u‖ = ‖v - w‖ := by rw [huw]
    _ ≤ η / 2 := hvw
    _ < η := by linarith
