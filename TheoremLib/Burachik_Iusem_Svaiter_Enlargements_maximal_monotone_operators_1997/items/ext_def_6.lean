import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_5

open Set

/-- For an affine set, the normal cone is the image of the transpose; outside it is empty. -/
theorem affine_normalCone_formula {m n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (AT : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (V : Set (EuclideanSpace ℝ (Fin n)))
    (hAT : ∀ x y, inner ℝ (A x) y = inner ℝ x (AT y))
    (hV : V = {x | A x = b})
    (x : EuclideanSpace ℝ (Fin n)) :
    (x ∈ V → normalCone V x = Set.range AT) ∧
    (x ∉ V → normalCone V x = ∅) := by
  have hAT_eq : ∀ q, AT q = A.adjoint q := by
    intro q
    apply ext_inner_left ℝ
    intro z
    rw [← hAT z q, A.adjoint_inner_right]
  constructor
  · intro hx
    have hAx : A x = b := by simpa [hV] using hx
    ext w
    constructor
    · intro hw
      rw [Set.mem_normalCone_iff_forall] at hw
      have horth : w ∈ A.kerᗮ := by
        rw [Submodule.mem_orthogonal']
        intro z hz
        change A z = 0 at hz
        have hx_plus : x + z ∈ V := by
          rw [hV]
          change A (x + z) = b
          rw [A.map_add, hAx, hz, add_zero]
        have hx_minus : x - z ∈ V := by
          rw [hV]
          change A (x - z) = b
          rw [A.map_sub, hAx, hz, sub_zero]
        have hle : inner ℝ w z ≤ 0 := by
          have h := hw.2 (x + z) hx_plus
          simpa [add_sub_cancel_left, real_inner_comm] using h
        have hneg_le : inner ℝ w (-z) ≤ 0 := by
          have h := hw.2 (x - z) hx_minus
          simpa [sub_sub_cancel_left, real_inner_comm] using h
        rw [inner_neg_right] at hneg_le
        linarith
      have hAdjRange : w ∈ A.adjoint.range := by
        rw [← LinearMap.orthogonal_ker A]
        exact horth
      rcases hAdjRange with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      calc
        AT q = A.adjoint q := hAT_eq q
        _ = w := hq
    · rintro ⟨q, rfl⟩
      rw [Set.mem_normalCone_iff_forall]
      refine ⟨hx, ?_⟩
      intro y hy
      have hAy : A y = b := by simpa [hV] using hy
      have hAdiff : A (y - x) = 0 := by
        calc
          A (y - x) = A y - A x := A.map_sub y x
          _ = b - b := by rw [hAy, hAx]
          _ = 0 := sub_self b
      have hzero : inner ℝ (AT q) (y - x) = 0 := by
        calc
          inner ℝ (AT q) (y - x) = inner ℝ (y - x) (AT q) := real_inner_comm _ _
          _ = inner ℝ (A (y - x)) q := (hAT (y - x) q).symm
          _ = inner ℝ 0 q := by rw [hAdiff]
          _ = 0 := inner_zero_left _
      simpa [real_inner_comm] using hzero.le
  · intro hx
    ext w
    constructor
    · intro hw
      rw [Set.mem_normalCone_iff_forall] at hw
      exact (hx hw.1).elim
    · simp

/-- Consequence of normal-cone membership used for affine constraints. -/
theorem normalCone_inner_nonpos {n : ℕ} (V : Set (EuclideanSpace ℝ (Fin n)))
    {x w y : EuclideanSpace ℝ (Fin n)} (hw : w ∈ normalCone V x) (hy : y ∈ V) :
    inner ℝ w (y - x) ≤ 0 := by
  rw [Set.mem_normalCone_iff_forall] at hw
  simpa [real_inner_comm] using hw.2 y hy
