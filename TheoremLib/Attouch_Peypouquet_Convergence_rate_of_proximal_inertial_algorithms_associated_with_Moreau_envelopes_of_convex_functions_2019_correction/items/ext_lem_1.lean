import Mathlib

/-- Weighted summability for sequences with hypotheses on all natural indices. -/
theorem weighted_summability_rate (τ ε : ℕ → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (hε : ∀ k, 0 ≤ ε k)
    (hmono : Antitone ε) (hdiv : ¬ Summable τ)
    (hsum : Summable (fun k => τ k * ε k)) :
    Filter.Tendsto (fun k => (∑ i ∈ Finset.Icc 1 k, τ i) * ε k) Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun k => τ k * ε k
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (hτ k) (hε k)
  have hsum_g : Summable g := by simpa [g] using hsum
  have hτ_partial : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, τ i)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hτ).mp hdiv
  have hε_zero : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro b hb
      filter_upwards [] with k
      exact lt_of_lt_of_le hb (hε k)
    · intro a ha
      obtain ⟨K, hK⟩ :=
        (hτ_partial.eventually_gt_atTop ((∑' i, g i) / a)).exists
      have hεK : ε K < a := by
        by_contra hnot
        have haK : a ≤ ε K := le_of_not_gt hnot
        have hprefix : a * (∑ i ∈ Finset.range K, τ i) ≤ ∑' i, g i := by
          calc
            a * (∑ i ∈ Finset.range K, τ i) = ∑ i ∈ Finset.range K, a * τ i := by
              rw [Finset.mul_sum]
            _ ≤ ∑ i ∈ Finset.range K, g i := by
              apply Finset.sum_le_sum
              intro i hi
              have hiK : i ≤ K := Nat.le_of_lt (Finset.mem_range.mp hi)
              calc
                a * τ i ≤ ε K * τ i := mul_le_mul_of_nonneg_right haK (hτ i)
                _ = τ i * ε K := mul_comm _ _
                _ ≤ τ i * ε i := mul_le_mul_of_nonneg_left (hmono hiK) (hτ i)
                _ = g i := rfl
            _ ≤ ∑' i, g i := hsum_g.sum_le_tsum _ (fun i _ => hg_nonneg i)
        have hlarge : (∑' i, g i) / a < ∑ i ∈ Finset.range K, τ i := hK
        have ha0 : 0 < a := ha
        nlinarith [div_lt_iff₀ ha0 |>.mp hlarge]
      filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk => hmono hk⟩] with k hk
      exact lt_of_le_of_lt hk hεK
  have hblock : ∀ N k : ℕ, N + 1 ≤ k →
      (∑ i ∈ Finset.Icc (N + 1) k, τ i) * ε k ≤
        ∑' j : ℕ, g (j + (N + 1)) := by
    intro N k hNk
    have hshift : Summable (fun j : ℕ => g (j + (N + 1))) := by
      simpa [Function.comp_def, Nat.add_comm] using
        hsum_g.comp_injective (by
          intro a b hab
          exact Nat.add_right_cancel hab)
    calc
      (∑ i ∈ Finset.Icc (N + 1) k, τ i) * ε k =
          ∑ i ∈ Finset.Icc (N + 1) k, τ i * ε k := by rw [Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.Icc (N + 1) k, g i := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
        exact mul_le_mul_of_nonneg_left (hmono hik) (hτ i)
      _ = ∑ j ∈ Finset.range ((k + 1) - (N + 1)), g (j + (N + 1)) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        simp [Nat.add_comm]
      _ ≤ ∑' j : ℕ, g (j + (N + 1)) :=
        hshift.sum_le_tsum _ (fun j _ => hg_nonneg _)
  have hsplit : ∀ N k : ℕ, N + 1 ≤ k →
      (∑ i ∈ Finset.Icc 1 k, τ i) =
        (∑ i ∈ Finset.Icc 1 N, τ i) + ∑ i ∈ Finset.Icc (N + 1) k, τ i := by
    intro N k hNk
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
      ← Finset.Ico_add_one_right_eq_Icc]
    symm
    exact Finset.sum_Ico_consecutive τ (by omega) (by omega)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [] with k
    exact lt_of_lt_of_le hb (mul_nonneg (Finset.sum_nonneg fun i _ => hτ i) (hε k))
  · intro δ hδ
    have htail : Filter.Tendsto (fun N : ℕ => ∑' j : ℕ, g (j + N))
        Filter.atTop (nhds 0) := tendsto_sum_nat_add g
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (htail.eventually (eventually_lt_nhds (by linarith : (0 : ℝ) < δ / 2)))
    let N := M
    have hR : ∑' j : ℕ, g (j + (N + 1)) < δ / 2 := by
      exact hM (N + 1) (by omega)
    let A : ℝ := ∑ i ∈ Finset.Icc 1 N, τ i
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => hτ i
    by_cases hA : A = 0
    · filter_upwards [Filter.eventually_atTop.2 ⟨N + 1, fun k hk => hk⟩] with k hk
      have hmain : (∑ i ∈ Finset.Icc 1 k, τ i) * ε k ≤ A * ε k +
          ∑' j : ℕ, g (j + (N + 1)) := by
        rw [hsplit N k hk, add_mul]
        simpa [A] using add_le_add_left (hblock N k hk)
          ((∑ i ∈ Finset.Icc 1 N, τ i) * ε k)
      rw [hA] at hmain
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
      have hq_pos : 0 < δ / (2 * A) := div_pos hδ (by positivity)
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
        (hε_zero.eventually (eventually_lt_nhds hq_pos))
      filter_upwards [Filter.eventually_atTop.2 ⟨max (N + 1) K, fun k hk => hk⟩] with k hk
      have hkN : N + 1 ≤ k := le_trans (le_max_left _ _) hk
      have hkK : K ≤ k := le_trans (le_max_right _ _) hk
      have hAk : A * ε k < δ / 2 := by
        have := mul_lt_mul_of_pos_left (hK k hkK) hA_pos
        calc
          A * ε k < A * (δ / (2 * A)) := this
          _ = δ / 2 := by field_simp
      have hmain : (∑ i ∈ Finset.Icc 1 k, τ i) * ε k ≤ A * ε k +
          ∑' j : ℕ, g (j + (N + 1)) := by
        rw [hsplit N k hkN, add_mul]
        simpa [A] using add_le_add_left (hblock N k hkN)
          ((∑ i ∈ Finset.Icc 1 N, τ i) * ε k)
      linarith

/-- The weighted summability rate with hypotheses only on the paper's positive indices. -/
theorem weighted_summability_rate_positive (τ ε : ℕ → ℝ)
    (hτ : ∀ k ≥ 1, 0 ≤ τ k) (hε : ∀ k ≥ 1, 0 ≤ ε k)
    (hmono : AntitoneOn ε (Set.Ici 1))
    (hdiv : ¬ Summable (fun k : ℕ => τ (k + 1)))
    (hsum : Summable (fun k : ℕ => τ (k + 1) * ε (k + 1))) :
    Filter.Tendsto (fun k => (∑ i ∈ Finset.Icc 1 k, τ i) * ε k) Filter.atTop (nhds 0) := by
  let extend (f : ℕ → ℝ) (k : ℕ) := f (max 1 k)
  have heq (f : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) : extend f k = f k := by
    simp [extend, max_eq_right hk]
  have hτ' : ∀ k, 0 ≤ extend τ k := fun k => hτ _ (le_max_left 1 k)
  have hε' : ∀ k, 0 ≤ extend ε k := fun k => hε _ (le_max_left 1 k)
  have hmono' : Antitone (extend ε) := by
    intro i j hij
    exact hmono (Set.mem_Ici.mpr (le_max_left 1 i)) (Set.mem_Ici.mpr (le_max_left 1 j))
      (max_le_max le_rfl hij)
  have hdiv' : ¬ Summable (extend τ) := by
    intro h
    apply hdiv
    simpa only [heq τ _ (Nat.succ_le_succ (Nat.zero_le _))] using
      (summable_nat_add_iff 1).mpr h
  have hsum' : Summable (fun k => extend τ k * extend ε k) := by
    apply (summable_nat_add_iff 1).mp
    exact hsum.congr (fun k => by
      rw [heq τ _ (Nat.succ_le_succ (Nat.zero_le k)),
        heq ε _ (Nat.succ_le_succ (Nat.zero_le k))])
  apply (weighted_summability_rate (extend τ) (extend ε) hτ' hε' hmono' hdiv' hsum').congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  have hpref : (∑ i ∈ Finset.Icc 1 k, extend τ i) = ∑ i ∈ Finset.Icc 1 k, τ i :=
    Finset.sum_congr rfl (fun i hi => heq τ i (Finset.mem_Icc.mp hi).1)
  rw [hpref, heq ε k hk]
