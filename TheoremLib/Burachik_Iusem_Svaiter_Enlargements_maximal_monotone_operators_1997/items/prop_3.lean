import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

/-- Proposition 3: the epsilon-subdifferential is contained in the operator enlargement. -/
theorem epsilonSubdifferential_subset_enlargement {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hconvex : Convex ℝ
      {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (ε : ℝ) (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin n)) :
    extendedEpsilonSubdifferential f hconvex ε hε x ⊆
      enlargement (extendedSubdifferential f hconvex) ε hε x := by
  rintro u ⟨hx, hu⟩
  change 0 ≤ ε ∧ ∀ y v, v ∈ extendedSubdifferential f hconvex y →
    -ε ≤ inner ℝ (u - v) (x - y)
  refine ⟨hε, ?_⟩
  rintro y v ⟨hy, hv⟩
  have hu_y := hu y
  have hv_x := hv x
  cases hfx : f x with
  | top => exact (hx hfx).elim
  | coe fx =>
    cases hfy : f y with
    | top => exact (hy hfy).elim
    | coe fy =>
      rw [hfx, hfy, ← WithTop.coe_add, WithTop.coe_le_coe] at hu_y
      rw [hfx, hfy, ← WithTop.coe_add, WithTop.coe_le_coe] at hv_x
      have hrev : y - x = -(x - y) := by abel
      rw [hrev, inner_neg_right] at hu_y
      rw [inner_sub_left]
      linarith
