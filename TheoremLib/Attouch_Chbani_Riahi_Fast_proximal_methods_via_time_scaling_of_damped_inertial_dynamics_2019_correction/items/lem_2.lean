import Mathlib

set_option maxHeartbeats 3000000

/-- Summability lemma A.3 with the recurrence required wherever its quotient is defined. -/
theorem weighted_recurrence_summable (α θ : ℝ) (a ω : ℕ → ℝ) (hα : 1 < α)
    (ha : ∀ k, 0 ≤ a k) (hω : ∀ k, 0 ≤ ω k)
    (hrec : ∀ k : ℕ, (k : ℝ) + α - θ ≠ 0 →
      a (k + 1) ≤ ((k : ℝ) - θ) / ((k : ℝ) + α - θ) * a k + ω k)
    (hs : Summable (fun k : ℕ => (k : ℝ) * ω k)) : Summable a := by
  obtain ⟨N, hN⟩ := exists_nat_gt θ
  let M : ℕ := max 1 N
  have hMone : 1 ≤ M := le_max_left _ _
  have hMθ : θ < (M : ℝ) := by
    apply lt_of_lt_of_le hN
    exact_mod_cast (le_max_right 1 N)
  let d : ℕ → ℝ := fun i => ((M + i : ℕ) : ℝ) + α - θ
  have hd_pos : ∀ i : ℕ, 0 < d i := by
    intro i
    have hMi : M ≤ M + i := Nat.le_add_right _ _
    have hMir : (M : ℝ) ≤ ((M + i : ℕ) : ℝ) := by exact_mod_cast hMi
    dsimp [d]
    linarith
  have hstep : ∀ i : ℕ,
      d i * a (M + i + 1) + (α - 1) * a (M + i) ≤
        (d i - 1) * a (M + i) + d i * ω (M + i) := by
    intro i
    have h := mul_le_mul_of_nonneg_left
      (hrec (M + i) (ne_of_gt (hd_pos i))) (hd_pos i).le
    have hcancel : d i *
        ((((M + i : ℕ) : ℝ) - θ) / d i * a (M + i) + ω (M + i)) =
        (((M + i : ℕ) : ℝ) - θ) * a (M + i) + d i * ω (M + i) := by
      field_simp [ne_of_gt (hd_pos i)]
    rw [hcancel] at h
    nlinarith [h]
  have htel : ∀ n : ℕ,
      d n * a (M + n + 1) + (α - 1) * (∑ i ∈ Finset.range (n + 1), a (M + i)) ≤
        (d 0 - 1) * a M + (∑ i ∈ Finset.range (n + 1), d i * ω (M + i)) := by
    intro n
    induction n with
    | zero =>
        simpa [Finset.sum_range_one, d, Nat.cast_add] using hstep 0
    | succ n ih =>
        have hs := hstep (n + 1)
        have hdshift : d (n + 1) - 1 = d n := by
          dsimp [d]
          push_cast
          ring
        rw [hdshift] at hs
        simp only [Finset.sum_range_succ, Nat.add_assoc] at ih ⊢
        simp only [Nat.add_assoc] at hs
        nlinarith
  let C : ℝ := 1 + |α - θ|
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hweight : ∀ i : ℕ, d i * ω (M + i) ≤ C * (((M + i : ℕ) : ℝ) * ω (M + i)) := by
    intro i
    have hMi : M ≤ M + i := Nat.le_add_right _ _
    have hKone : (1 : ℝ) ≤ ((M + i : ℕ) : ℝ) := by exact_mod_cast (le_trans hMone hMi)
    have habs : α - θ ≤ |α - θ| := le_abs_self _
    have hKnonneg : 0 ≤ ((M + i : ℕ) : ℝ) := by positivity
    have hbound : d i ≤ C * ((M + i : ℕ) : ℝ) := by
      dsimp [d, C]
      nlinarith [mul_le_mul_of_nonneg_left hKone (abs_nonneg (α - θ))]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hbound (hω (M + i))
  have hshifted : Summable (fun i : ℕ => ((M + i : ℕ) : ℝ) * ω (M + i)) :=
    by simpa [Nat.add_comm] using (summable_nat_add_iff M).mpr hs
  have hmajor : Summable (fun i : ℕ => C * (((M + i : ℕ) : ℝ) * ω (M + i))) :=
    hshifted.mul_left C
  have hmajor_nonneg : ∀ i : ℕ, 0 ≤ C * (((M + i : ℕ) : ℝ) * ω (M + i)) := by
    intro i
    exact mul_nonneg hCnonneg (mul_nonneg (by positivity) (hω _))
  have hbound : ∀ r : ℕ, (∑ i ∈ Finset.range r, a (M + i)) ≤
      ((d 0 - 1) * a M + ∑' i, C * (((M + i : ℕ) : ℝ) * ω (M + i))) / (α - 1) := by
    intro r
    have hα' : 0 < α - 1 := by linarith
    have herr : (∑ i ∈ Finset.range r, d i * ω (M + i)) ≤
        (∑ i ∈ Finset.range r, C * (((M + i : ℕ) : ℝ) * ω (M + i))) :=
      Finset.sum_le_sum fun i hi => hweight i
    have hsum : (∑ i ∈ Finset.range r, C * (((M + i : ℕ) : ℝ) * ω (M + i))) ≤
        ∑' i, C * (((M + i : ℕ) : ℝ) * ω (M + i)) :=
      hmajor.sum_le_tsum (Finset.range r) (by intro i _; exact hmajor_nonneg i)
    cases r with
    | zero =>
        have hd0 : 0 ≤ d 0 - 1 := by
          dsimp [d]
          norm_num
          linarith [hMθ, hα]
        have htsum : 0 ≤ ∑' i, C * (((M + i : ℕ) : ℝ) * ω (M + i)) := by
          simpa using hsum
        exact div_nonneg (add_nonneg (mul_nonneg hd0 (ha M)) htsum) hα'.le
    | succ n =>
        have ht := htel n
        have hend : 0 ≤ d n * a (M + n + 1) := mul_nonneg (hd_pos n).le (ha _)
        apply (le_div_iff₀ hα').mpr
        nlinarith
  have htail : Summable (fun i : ℕ => a (M + i)) :=
    summable_of_sum_range_le (fun i => ha (M + i)) hbound
  have htail' : Summable (fun i : ℕ => a (i + M)) := by
    simpa [Nat.add_comm] using htail
  exact (summable_nat_add_iff (f := a) M).mp htail'
