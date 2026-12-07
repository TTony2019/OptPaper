import Mathlib

/-! Lemma A.8: the discrete quadratic estimate. -/
theorem discreteQuadraticEstimate (c : ℝ) (a beta : ℕ → ℝ)
    (hc : 0 ≤ c) (ha : ∀ k, 0 ≤ a k) (hbeta : ∀ k, 0 ≤ beta k)
    (hsum : Summable beta)
    (hrec : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, beta j * a j) :
    ∀ k, a k ≤ c + ∑' j : ℕ, beta (j + 1) := by
  intro k
  let B : ℝ := ∑' j : ℕ, beta (j + 1)
  have hsum_tail : Summable (fun j : ℕ => beta (j + 1)) :=
    hsum.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hB_nonneg : 0 ≤ B := tsum_nonneg (fun j => hbeta (j + 1))
  let S : Finset ℝ := (Finset.Icc 0 k).image a
  have hzero_mem : 0 ∈ Finset.Icc 0 k := by simp
  have ha0_mem : a 0 ∈ S := Finset.mem_image.mpr ⟨0, hzero_mem, rfl⟩
  have hS : S.Nonempty := ⟨a 0, ha0_mem⟩
  let M : ℝ := S.max' hS
  have hmax_mem : M ∈ S := Finset.max'_mem S hS
  rcases Finset.mem_image.mp hmax_mem with ⟨m0, hm0, hm0eq⟩
  have hm0eq' : a m0 = M := hm0eq
  have hM_nonneg : 0 ≤ M := by
    rw [← hm0eq']
    exact ha m0
  have ha_le_M : ∀ m, m ∈ Finset.Icc 0 k → a m ≤ M := by
    intro m hm
    have hamS : a m ∈ S := Finset.mem_image.mpr ⟨m, hm, rfl⟩
    exact Finset.le_max' S (a m) hamS
  have hkIcc : k ∈ Finset.Icc 0 k := by simp
  have hak_le_M : a k ≤ M := ha_le_M k hkIcc
  have hsum_le : ∀ m, m ∈ Finset.Icc 0 k →
      ∑ j ∈ Finset.Icc 1 m, beta j * a j ≤ M * B := by
    intro m hm
    have hterm : ∑ j ∈ Finset.Icc 1 m, beta j * a j ≤
        ∑ j ∈ Finset.Icc 1 m, beta j * M := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le_m : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hm_le_k : m ≤ k := (Finset.mem_Icc.mp hm).2
      have hjIcc : j ∈ Finset.Icc 0 k :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le j, le_trans hj_le_m hm_le_k⟩
      exact mul_le_mul_of_nonneg_left (ha_le_M j hjIcc) (hbeta j)
    have hpartial : ∑ j ∈ Finset.Icc 1 m, beta j ≤ B := by
      have hinterval : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := by
        ext j
        simp
      rw [hinterval, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      simpa only [Nat.add_comm 1] using
        hsum_tail.sum_le_tsum (Finset.range m) (fun j _ => hbeta (j + 1))
    calc
      ∑ j ∈ Finset.Icc 1 m, beta j * a j ≤
          ∑ j ∈ Finset.Icc 1 m, beta j * M := hterm
      _ = M * ∑ j ∈ Finset.Icc 1 m, beta j := by
        rw [Finset.mul_sum]
        simp_rw [mul_comm M]
      _ ≤ M * B := mul_le_mul_of_nonneg_left hpartial hM_nonneg
  have hquad : M ^ 2 ≤ c ^ 2 + M * B := by
    have hsum_m0 := hsum_le m0 hm0
    have hrec_m0 : a m0 ^ 2 ≤ c ^ 2 + M * B :=
      le_trans (hrec m0) (by
        simpa [add_comm] using add_le_add_left hsum_m0 (c ^ 2))
    simpa [hm0eq'] using hrec_m0
  have hM_bound : M ≤ c + B := by
    by_contra hnot
    have hgt : c + B < M := lt_of_not_ge hnot
    have hleft : 0 < M - (c + B) := sub_pos.mpr hgt
    have hM_pos : 0 < M := by linarith
    have hright : 0 < M + c := add_pos_of_pos_of_nonneg hM_pos hc
    have hfac_pos : 0 < (M - (c + B)) * (M + c) := mul_pos hleft hright
    have hcB_nonneg : 0 ≤ c * B := mul_nonneg hc hB_nonneg
    have hfactor : (M - (c + B)) * (M + c) =
        M ^ 2 - M * B - c ^ 2 - c * B := by ring
    have hfac_le : (M - (c + B)) * (M + c) ≤ 0 := by
      rw [hfactor]
      nlinarith [hquad, hcB_nonneg]
    linarith
  exact hak_le_M.trans hM_bound
