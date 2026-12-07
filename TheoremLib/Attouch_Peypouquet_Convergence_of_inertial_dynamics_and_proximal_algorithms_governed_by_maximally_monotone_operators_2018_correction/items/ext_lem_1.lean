import Mathlib.Tactic
import Foundation.Hilbert.WeakConvergence

open Filter Topology

private theorem opial_for_divergent_time_sequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Set H) (hS : S.Nonempty) (x : ℝ → H)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (nhds l))
    (hcluster : ∀ u : H, ∀ φ : ℕ → ℝ, StrictMono φ → Tendsto φ atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop
        (nhds (toWeakSpace ℝ H u)) → u ∈ S)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    ∃ z ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop
      (nhds (toWeakSpace ℝ H z)) := by
  refine opial_lemma hS (fun n ↦ x (t n)) ?_ ?_
  · intro z hz
    rcases hdist z hz with ⟨l, hl⟩
    exact ⟨l, by simpa [Function.comp_def] using hl.comp ht⟩
  · intro z hz
    rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφweak⟩
    let a : ℕ → ℝ := t ∘ φ
    have ha : Tendsto a atTop atTop := by
      simpa [a, Function.comp_def] using ht.comp hφ.tendsto_atTop
    rcases strictMono_subseq_of_tendsto_atTop ha with ⟨ρ, hρ, haρ⟩
    let ψ : ℕ → ℝ := a ∘ ρ
    have hψ : Tendsto ψ atTop atTop := by
      simpa [ψ] using ha.comp hρ.tendsto_atTop
    have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (x (ψ n))) atTop
        (nhds (toWeakSpace ℝ H z)) := by
      simpa [ψ, a, Function.comp_def] using hφweak.comp hρ.tendsto_atTop
    exact hcluster z ψ (by simpa [ψ, a] using haρ) hψ hweak

private theorem interleave_tendsto_atTop (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n : ℕ ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  rcases (eventually_atTop.1 (ht.eventually (eventually_ge_atTop R))) with ⟨M, hM⟩
  refine ⟨2 * max N M, ?_⟩
  intro k hk
  have hdiv : max N M ≤ k / 2 := by omega
  by_cases he : Even k
  · simp [he]
    exact le_trans hN (Nat.cast_le.2 (le_trans (le_max_left _ _) hdiv))
  · simp [he]
    exact hM _ (le_trans (le_max_right _ _) hdiv)

private theorem real_tendsto_atTop_of_all_divergent_sequences {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ t : ℕ → ℝ, Tendsto t atTop atTop → Tendsto (f ∘ t) atTop (nhds a)) :
    Tendsto f atTop (nhds a) := by
  by_contra hf
  rw [Metric.tendsto_atTop] at hf
  push Not at hf
  rcases hf with ⟨ε, hε, hbad⟩
  choose s hs_ge hs_bad using hbad
  let t : ℕ → ℝ := fun n ↦ s n
  have ht : Tendsto t atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ⟨N, fun n hn ↦ le_trans (le_trans hN (Nat.cast_le.2 hn)) (hs_ge n)⟩
  have hconv := h t ht
  rw [Metric.tendsto_atTop] at hconv
  rcases hconv ε hε with ⟨N, hN⟩
  exact (not_lt_of_ge (hs_bad N)) (by simpa [Function.comp, t] using hN N le_rfl)

/-! Opial's continuous weak-convergence lemma; supplied by Foundation. -/
theorem opialContinuousPaperFormulation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) (x : ℝ → H)
    (hS : S.Nonempty)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t : ℝ => ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ u : H, ∀ φ : ℕ → ℝ, StrictMono φ → Filter.Tendsto φ Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => toWeakSpace ℝ H (x (φ n))) Filter.atTop
        (nhds (toWeakSpace ℝ H u)) → u ∈ S) :
    ∃ u ∈ S, Filter.Tendsto (fun t => toWeakSpace ℝ H (x t)) Filter.atTop
      (nhds (toWeakSpace ℝ H u)) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  obtain ⟨z, hzS, hz_nat⟩ :=
    opial_for_divergent_time_sequence S hS x hdist hcluster (fun n : ℕ ↦ (n : ℝ)) hnat
  have h_all_sequences : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (nhds (toWeakSpace ℝ H z)) := by
    intro t ht
    let q : ℕ → ℝ := fun n ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2)
    have hq : Tendsto q atTop atTop := by
      simpa [q] using interleave_tendsto_atTop t ht
    obtain ⟨w, hwS, hqweak⟩ :=
      opial_for_divergent_time_sequence S hS x hdist hcluster q hq
    have hEven : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro N
      exact ⟨N, fun n hn ↦ by omega⟩
    have hOdd : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro N
      exact ⟨N, fun n hn ↦ by omega⟩
    have hq_even : ∀ n : ℕ, q (2 * n) = (n : ℝ) := by
      intro n
      simp only [q, if_pos (even_two_mul n)]
      norm_cast
      omega
    have hq_odd : ∀ n : ℕ, q (2 * n + 1) = t n := by
      intro n
      simp only [q, if_neg (Nat.not_even_two_mul_add_one n)]
      congr 1
      omega
    have hnat_w : Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (x (n : ℝ))) atTop
        (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hEven using 1
      ext n
      simp [Function.comp, hq_even]
    have hzw : z = w :=
      (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz_nat hnat_w)
    have ht_w : Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop
        (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hOdd using 1
      ext n
      simp [Function.comp, hq_odd]
    simpa [hzw] using ht_w
  refine ⟨z, hzS, ?_⟩
  apply (weakConvergence_iff_forall_tendsto_inner_right x z).2
  intro v
  apply real_tendsto_atTop_of_all_divergent_sequences
  intro t ht
  simpa [Function.comp_def] using
    (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (t n)) z).1
      (h_all_sequences t ht) v
