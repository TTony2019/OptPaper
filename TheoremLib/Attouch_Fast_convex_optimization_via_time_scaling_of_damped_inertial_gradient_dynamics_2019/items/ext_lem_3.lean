import Mathlib

namespace AttouchChbaniRiahi2019

/-- The discrete Gronwall estimate of Lemma 8.4. -/
theorem discrete_gronwall_from_one
    (a b : ℕ → ℝ) (c : ℝ)
    (_ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : 0 ≤ c)
    (hsum : Summable b)
    (hbound : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, b j * a j) :
    ∀ k, a k ≤ c + ∑' j, (Set.Ici (1 : ℕ)).indicator b j := by
  let b₁ : ℕ → ℝ := (Set.Ici (1 : ℕ)).indicator b
  have hb₁ : ∀ j, 0 ≤ b₁ j := fun j => Set.indicator_nonneg (fun i _ => hb i) j
  have hsum₁ : Summable b₁ := hsum.indicator _
  intro k
  by_cases hk : k = 0
  · subst k
    have h0 := hbound 0
    simp at h0
    have ha0c : a 0 ≤ c := by
      nlinarith [_ha 0, hc]
    have htsum_nonneg : 0 ≤ ∑' j, b₁ j := tsum_nonneg hb₁
    change a 0 ≤ c + ∑' j, b₁ j
    linarith
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    let S : Finset ℕ := Finset.Icc 1 k
    let B : ℝ := ∑ j ∈ S, b j
    let T : Finset ℝ := insert c (S.image a)
    let M : ℝ := T.max' (by simp [T])
    have hc_le_M : c ≤ M := by
      apply Finset.le_max'
      simp [T]
    have ha_le_M : ∀ ⦃i⦄, i ∈ S → a i ≤ M := by
      intro i hi
      apply Finset.le_max'
      simp only [T, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨i, hi, rfl⟩
    have hk_mem_S : k ∈ S := by
      simp [S, hk1]
    have hak_le_M : a k ≤ M := ha_le_M hk_mem_S
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      exact Finset.sum_nonneg fun j _ => hb j
    have hM_nonneg : 0 ≤ M := hc.trans hc_le_M
    have hM_sq : M ^ 2 ≤ c ^ 2 + B * M := by
      have hM_mem : M ∈ T := by
        dsimp [M]
        exact Finset.max'_mem _ _
      rcases (by simpa [T] using hM_mem) with hMc | ⟨i, hi, hai⟩
      · rw [hMc]
        nlinarith [mul_nonneg hB_nonneg hc]
      ·
        have hi_bounds : 1 ≤ i ∧ i ≤ k := by simpa [S] using hi
        have hsum_bound :
            ∑ j ∈ Finset.Icc 1 i, b j * a j ≤
              ∑ j ∈ Finset.Icc 1 i, b j * M := by
          apply Finset.sum_le_sum
          intro j hj
          have hj_bounds : 1 ≤ j ∧ j ≤ i := Finset.mem_Icc.mp hj
          have hjS : j ∈ S := by
            exact Finset.mem_Icc.mpr ⟨hj_bounds.1, hj_bounds.2.trans hi_bounds.2⟩
          exact mul_le_mul_of_nonneg_left (ha_le_M hjS) (hb j)
        have hsubset : Finset.Icc 1 i ⊆ S := by
          intro j hj
          have hj_bounds : 1 ≤ j ∧ j ≤ i := Finset.mem_Icc.mp hj
          exact Finset.mem_Icc.mpr ⟨hj_bounds.1, hj_bounds.2.trans hi_bounds.2⟩
        have hsum_extend :
            ∑ j ∈ Finset.Icc 1 i, b j * M ≤ ∑ j ∈ S, b j * M := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro j _ _
          exact mul_nonneg (hb j) hM_nonneg
        calc
          M ^ 2 = a i ^ 2 := by rw [hai]
          _ ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 i, b j * a j := hbound i
          _ ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 i, b j * M := by
            gcongr
          _ ≤ c ^ 2 + ∑ j ∈ S, b j * M := by
            gcongr
          _ = c ^ 2 + B * M := by
            rw [← Finset.sum_mul]
    have hM_le_cB : M ≤ c + B := by
      by_cases hMc : M ≤ c
      · linarith
      · have hcM : c < M := lt_of_not_ge hMc
        have hdiff_nonneg : 0 ≤ M - c := by linarith
        have hM_pos : 0 < M := by linarith
        have hfactor : (M - c) * (M + c) ≤ B * M := by
          nlinarith [hM_sq]
        have hleft : (M - c) * M ≤ (M - c) * (M + c) := by
          apply mul_le_mul_of_nonneg_left
          linarith
          exact hdiff_nonneg
        have hcancel : M * (M - c) ≤ M * B := by
          calc
            M * (M - c) = (M - c) * M := by ring
            _ ≤ (M - c) * (M + c) := hleft
            _ ≤ B * M := hfactor
            _ = M * B := by ring
        have hdiff_le : M - c ≤ B := by
          nlinarith [hcancel, hM_pos]
        linarith
    have hB_le_tsum : B ≤ ∑' j, b₁ j := by
      calc
        B = ∑ j ∈ S, b₁ j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact (Set.indicator_of_mem (Finset.mem_Icc.mp hj).1 b).symm
        _ ≤ ∑' j, b₁ j := hsum₁.sum_le_tsum S (fun j _ => hb₁ j)
    have hcB_le : c + B ≤ c + ∑' j, b₁ j := by linarith
    exact hak_le_M.trans (hM_le_cB.trans hcB_le)

/-- A bound by the full series, for callers that already include the index zero. -/
theorem discrete_gronwall
    (a b : ℕ → ℝ) (c : ℝ)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : 0 ≤ c)
    (hsum : Summable b)
    (hbound : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, b j * a j) :
    ∀ k, a k ≤ c + ∑' j, b j := by
  intro k
  refine (discrete_gronwall_from_one a b c ha hb hc hsum hbound k).trans
    (add_le_add_right ?_ c)
  exact (hsum.indicator (Set.Ici (1 : ℕ))).tsum_le_tsum
    (fun j => Set.indicator_le_self' (fun i _ => hb i) j) hsum

end AttouchChbaniRiahi2019
