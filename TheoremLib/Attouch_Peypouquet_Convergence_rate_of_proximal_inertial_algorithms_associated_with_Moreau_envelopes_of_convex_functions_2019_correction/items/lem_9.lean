import Mathlib

/-- The elementary discrete Gronwall estimate of Lemma 1.9. -/
theorem quadratic_sequence_bound_positive (a β : ℕ → ℝ) (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hβ : ∀ k ≥ 1, 0 ≤ β k) (hc : 0 ≤ c)
    (hs : Summable (fun j : ℕ => β (j + 1)))
    (hrec : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, β j * a j) :
    ∀ k, a k ≤ c + ∑' j : ℕ, β (j + 1) := by
  let B : ℝ := ∑' j : ℕ, β (j + 1)
  have hβ_shift (j : ℕ) : 0 ≤ β (j + 1) := hβ _ (by omega)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact tsum_nonneg hβ_shift
  intro k
  change a k ≤ c + B
  by_cases hk0 : k = 0
  · subst k
    have hrec0 := hrec 0
    simp at hrec0
    have ha0_le_c : a 0 ≤ c := by
      nlinarith [sq_nonneg (a 0 - c)]
    linarith
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    let S : Finset ℕ := Finset.Icc 1 k
    have hS : S.Nonempty := by
      refine ⟨1, ?_⟩
      exact Finset.mem_Icc.2 ⟨le_rfl, hk⟩
    let T : Finset ℝ := S.image a
    have hT : T.Nonempty := Finset.image_nonempty.mpr hS
    let A : ℝ := T.max' hT
    have hmax_le : ∀ j, j ∈ S → a j ≤ A := by
      intro j hj
      exact Finset.le_max' T (a j) (by exact Finset.mem_image.2 ⟨j, hj, rfl⟩)
    have hA_mem : A ∈ T := Finset.max'_mem T hT
    obtain ⟨m, hmS, hmA⟩ := Finset.mem_image.1 hA_mem
    have hA_nonneg : 0 ≤ A := by
      rw [← hmA]
      exact ha m
    have hsub : Finset.Icc 1 m ⊆ S := by
      intro j hj
      exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
        le_trans (Finset.mem_Icc.1 hj).2 (Finset.mem_Icc.1 hmS).2⟩
    have hsum_sub : ∑ j ∈ Finset.Icc 1 m, β j * a j ≤ ∑ j ∈ S, β j * a j := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun j hj _ => mul_nonneg (hβ j (Finset.mem_Icc.mp hj).1) (ha j))
    have hsum_max : ∑ j ∈ S, β j * a j ≤ ∑ j ∈ S, β j * A := by
      refine Finset.sum_le_sum ?_
      intro j hj
      exact mul_le_mul_of_nonneg_left (hmax_le j hj) (hβ j (Finset.mem_Icc.mp hj).1)
    have hquad_fin : A ^ 2 ≤ c ^ 2 + A * (∑ j ∈ S, β j) := by
      calc
        A ^ 2 = a m ^ 2 := by rw [hmA]
        _ ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 m, β j * a j := hrec m
        _ ≤ c ^ 2 + ∑ j ∈ S, β j * a j := add_le_add_right hsum_sub _
        _ ≤ c ^ 2 + ∑ j ∈ S, β j * A := add_le_add_right hsum_max _
        _ = c ^ 2 + A * (∑ j ∈ S, β j) := by
          rw [Finset.mul_sum]
          simp [mul_comm]
    have hS_le_B : ∑ j ∈ S, β j ≤ B := by
      calc
        ∑ j ∈ S, β j = ∑ j ∈ Finset.range ((k + 1) - 1), β (j + 1) := by
          dsimp [S]
          rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
          simp [Nat.add_comm]
        _ ≤ B := hs.sum_le_tsum _ (fun j _ => hβ_shift j)
    have hquad : A ^ 2 ≤ c ^ 2 + A * B :=
      hquad_fin.trans (add_le_add_right (mul_le_mul_of_nonneg_left hS_le_B hA_nonneg) _)
    have hA_le : A ≤ c + B := by
      by_contra hnot
      have hlt : c + B < A := lt_of_not_ge hnot
      have hd : 0 < A - c - B := by linarith
      have hA_pos : 0 < A := by linarith
      have hpos : 0 < A * (A - c - B) := mul_pos hA_pos hd
      have hAc_nonneg : 0 ≤ A - c := by linarith
      have hnonneg : 0 ≤ c * (A - c) := mul_nonneg hc hAc_nonneg
      nlinarith
    exact (hmax_le k (Finset.mem_Icc.2 ⟨hk, le_rfl⟩)).trans hA_le

/-- Weaker bound for callers using the full natural-number series. -/
theorem quadratic_sequence_bound (a β : ℕ → ℝ) (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hβ : ∀ k, 0 ≤ β k) (hc : 0 ≤ c)
    (hs : Summable β)
    (hrec : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, β j * a j) :
    ∀ k, a k ≤ c + ∑' j, β j := by
  have hbound := quadratic_sequence_bound_positive a β c ha (fun j _ => hβ j) hc
    ((summable_nat_add_iff 1).mpr hs) hrec
  have hseries : β 0 + (∑' j : ℕ, β (j + 1)) = ∑' j, β j := by
    simpa using hs.sum_add_tsum_nat_add 1
  intro k
  linarith [hbound k, hβ 0]
