import Mathlib
import Foundation.Analysis.Sequences

/-- Lemma A.4 from Attouch, Chbani, Peypouquet and Redont (2018).
Both sums start at index one. -/
theorem discrete_gronwall_A4_positive_indices (a b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hs : Summable b)
    (hrec : ∀ k, a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, b j * a j) :
    ∀ k, a k ≤ c + ∑' j : ℕ, b (j + 1) := by
  let bPos : ℕ → ℝ := fun j => if j = 0 then 0 else b j
  have htail : (fun j : ℕ => bPos (j + 1)) = (fun j : ℕ => b (j + 1)) := by
    funext j
    simp [bPos]
  have hsPos : Summable bPos := by
    apply (summable_nat_add_iff 1).mp
    rw [htail]
    exact (summable_nat_add_iff 1).mpr hs
  have hbPos (j : ℕ) : 0 ≤ bPos j := by
    by_cases hj : j = 0
    · simp [bPos, hj]
    · simpa [bPos, hj] using hb j
  have hsum (k : ℕ) :
      (∑ j ∈ Finset.Icc 1 k, bPos j * a j) = ∑ j ∈ Finset.Icc 1 k, b j * a j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj₀ : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
    simp [bPos, hj₀]
  have hrecPos (k : ℕ) : a k ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 k, bPos j * a j := by
    rw [hsum]
    exact hrec k
  have htsum : (∑' j, bPos j) = ∑' j : ℕ, b (j + 1) := by
    have h := hsPos.tsum_eq_zero_add
    rw [htail] at h
    simpa [bPos] using h
  simpa only [htsum] using discrete_gronwall_A4 a bPos c hc ha hbPos hsPos hrecPos
