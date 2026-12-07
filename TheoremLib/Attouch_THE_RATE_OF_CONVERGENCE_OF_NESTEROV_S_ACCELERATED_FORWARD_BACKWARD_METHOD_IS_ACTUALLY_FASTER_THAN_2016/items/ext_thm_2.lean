import Mathlib

namespace AttouchRate

private theorem quadratic_le_sqrt_add {M B c : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (h : M ^ 2 ≤ c + B * M) : M ≤ Real.sqrt c + B := by
  have hsqrt : 0 ≤ Real.sqrt c := Real.sqrt_nonneg _
  have hsquare : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc
  nlinarith

/-- Discrete boundedness lemma for a quadratic recursive estimate. -/
theorem discrete_boundedness_lemma (a b : ℕ → ℝ) (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : 0 ≤ c)
    (hrec : ∀ k, (a k)^2 ≤ c + ∑ j ∈ Finset.Icc 1 k, b j * a j)
    (hsum : Summable b) :
    BddAbove (Set.range a) ∧
      (∀ k : ℕ, a k ≤ Real.sqrt c + ∑ j ∈ Finset.Icc 1 k, b j) := by
  have hBtsum : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, b j ≤ ∑' j, b j := by
    intro k
    exact hsum.sum_le_tsum _ (fun j _ => hb j)
  have hpoint : ∀ k : ℕ, a k ≤ Real.sqrt c + ∑ j ∈ Finset.Icc 1 k, b j := by
    intro k
    let s : Finset ℝ := (Finset.range (k + 1)).image a
    have hs : s.Nonempty := by
      refine ⟨a 0, Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
      exact Finset.mem_range.mpr (Nat.zero_lt_succ _)
    let M : ℝ := s.max' hs
    have hMmem : M ∈ s := Finset.max'_mem s hs
    obtain ⟨r, hr_range, hrM⟩ := Finset.mem_image.mp hMmem
    have hrle : r ≤ k := by
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_range)
    have hmax : ∀ i : ℕ, i ≤ k → a i ≤ M := by
      intro i hi
      exact Finset.le_max' s (a i)
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)
    have hMnonneg : 0 ≤ M := by
      rw [← hrM]
      exact ha r
    have hsum_bound : ∑ j ∈ Finset.Icc 1 r, b j * a j ≤
        (∑ j ∈ Finset.Icc 1 k, b j) * M := by
      calc
        ∑ j ∈ Finset.Icc 1 r, b j * a j ≤ ∑ j ∈ Finset.Icc 1 r, b j * M := by
          apply Finset.sum_le_sum
          intro j hj
          exact mul_le_mul_of_nonneg_left
            (hmax j (le_trans (Finset.mem_Icc.mp hj).2 hrle)) (hb j)
        _ = (∑ j ∈ Finset.Icc 1 r, b j) * M := by
          rw [Finset.sum_mul]
        _ ≤ (∑ j ∈ Finset.Icc 1 k, b j) * M := by
          apply mul_le_mul_of_nonneg_right _ hMnonneg
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.Icc_subset_Icc (by omega) hrle
          · intro j _ hj
            exact hb j
    have hquad : M ^ 2 ≤ c + (∑ j ∈ Finset.Icc 1 k, b j) * M := by
      calc
        M ^ 2 = (a r) ^ 2 := by rw [hrM]
        _ ≤ c + ∑ j ∈ Finset.Icc 1 r, b j * a j := hrec r
        _ ≤ c + (∑ j ∈ Finset.Icc 1 k, b j) * M := by
          simpa [add_comm] using add_le_add_left hsum_bound c
    have hBnonneg : 0 ≤ ∑ j ∈ Finset.Icc 1 k, b j := by
      exact Finset.sum_nonneg (fun j _ => hb j)
    exact (hmax k le_rfl).trans (quadratic_le_sqrt_add hBnonneg hc hquad)
  refine ⟨?_, hpoint⟩
  rw [bddAbove_def]
  refine ⟨Real.sqrt c + ∑' j, b j, ?_⟩
  rintro y ⟨k, rfl⟩
  exact (hpoint k).trans (add_le_add_right (hBtsum k) _)

end AttouchRate
