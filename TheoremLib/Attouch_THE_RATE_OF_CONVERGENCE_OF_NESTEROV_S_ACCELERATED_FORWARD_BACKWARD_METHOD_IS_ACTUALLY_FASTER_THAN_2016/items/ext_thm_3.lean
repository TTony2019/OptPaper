import Mathlib

namespace AttouchRate

/-- A bounded-below sequence with summably bounded upward increments converges. -/
theorem one_sided_summable_increments_converges (u b : ℕ → ℝ)
    (hlower : ∃ m, ∀ k, m ≤ u k) (hb : ∀ k, 0 ≤ b k)
    (hsum : Summable b) (hinc : ∀ k, u (k + 1) - u k ≤ b k) :
    ∃ l : ℝ, Filter.Tendsto u Filter.atTop (nhds l) := by
  rcases hlower with ⟨m, hm⟩
  let t : ℕ → ℝ := fun n => ∑' k, b (k + n)
  have ht0 : Filter.Tendsto t Filter.atTop (nhds 0) := by
    simpa [t] using (tendsto_sum_nat_add b)
  have htrec : ∀ n, t n = b n + t (n + 1) := by
    intro n
    have hs := ((summable_nat_add_iff n).2 hsum).sum_add_tsum_nat_add 1
    dsimp [t]
    convert hs.symm using 1
    all_goals simp [Nat.add_comm]
    apply tsum_congr
    intro i
    congr 1
    omega
  have ht_nonneg : ∀ n, 0 ≤ t n := by
    intro n
    dsimp [t]
    exact tsum_nonneg (fun k => hb (k + n))
  let v : ℕ → ℝ := fun n => u n + t n
  have hanti : Antitone v := by
    apply antitone_nat_of_succ_le
    intro n
    rw [show v (n + 1) = u (n + 1) + t (n + 1) by rfl,
      show v n = u n + t n by rfl, htrec n]
    linarith [hinc n]
  have hbelow : BddBelow (Set.range v) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp [v]
    linarith [hm n, ht_nonneg n]
  have hv : Filter.Tendsto v Filter.atTop (nhds (⨅ n, v n)) :=
    tendsto_atTop_ciInf hanti hbelow
  refine ⟨⨅ n, v n, ?_⟩
  have huv : u = fun n => v n - t n := by
    funext n
    dsimp [v]
    ring
  rw [huv]
  simpa using hv.sub ht0

end AttouchRate
