import Mathlib
import Foundation.Hilbert.WeakConvergence

/- Inlined from `TheoremLib.Attouch_Newton_Like_Dynamics_and_Forward_Backward_Methods_for_Structured_Monotone_Inclusions_in_Hilbert_Spaces_2014.items.ext_def_4`. -/
section
open Filter

namespace AttouchNewton2014

/-- Characterization of weak trajectory convergence by inner products. -/
def WeakTrajectoryConverges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℝ → H) (xbar : H) : Prop :=
  ∀ y : H, Tendsto (fun t ↦ inner ℝ (x t) y) Filter.atTop (nhds (inner ℝ xbar y))

end AttouchNewton2014
end

/- Inlined from `TheoremLib.Attouch_Newton_Like_Dynamics_and_Forward_Backward_Methods_for_Structured_Monotone_Inclusions_in_Hilbert_Spaces_2014.items.def_5`. -/
section
open Filter

namespace AttouchNewton2014

/-- A weak sequential cluster point of a trajectory. -/
def IsWeakSequentialClusterPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℝ → H) (xbar : H) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t Filter.atTop Filter.atTop ∧
    ∀ y : H, Tendsto (fun n ↦ inner ℝ (x (t n)) y) Filter.atTop (nhds (inner ℝ xbar y))

end AttouchNewton2014
end

/- Inlined from `TheoremLib.Attouch_Newton_Like_Dynamics_and_Forward_Backward_Methods_for_Structured_Monotone_Inclusions_in_Hilbert_Spaces_2014.items.ext_lem_1`. -/
section
open Filter

namespace AttouchNewton2014

private theorem opial_for_time_sequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Set H) (hS : S.Nonempty) (x : ℝ → H)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (nhds l))
    (hcluster : ∀ z, IsWeakSequentialClusterPoint x z → z ∈ S)
    (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) :
    ∃ z ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) atTop
      (nhds (toWeakSpace ℝ H z)) := by
  refine opial_lemma hS (fun n ↦ x (τ n)) ?_ ?_
  · intro z hz
    rcases hdist z hz with ⟨l, hl⟩
    exact ⟨l, by simpa [Function.comp_def] using hl.comp hτ⟩
  · intro z hz
    rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφweak⟩
    apply hcluster z
    refine ⟨τ ∘ φ, ?_, ?_⟩
    · simpa [Function.comp_def] using hτ.comp hφ.tendsto_atTop
    · exact
        (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (τ (φ n))) z).1 hφweak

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

/-- Opial's lemma for trajectories, stated using the paper's cluster-point terminology. -/
theorem opial_trajectory_lemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (S : Set H) (hS : S.Nonempty) (x : ℝ → H)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ z, IsWeakSequentialClusterPoint x z → z ∈ S) :
    ∃ z ∈ S, WeakTrajectoryConverges x z := by
  have hnat_time : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  obtain ⟨z, hzS, hz_nat⟩ :=
    opial_for_time_sequence S hS x hdist hcluster (fun n : ℕ ↦ (n : ℝ)) hnat_time
  have h_all_sequences : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop (nhds (toWeakSpace ℝ H z)) := by
    intro t ht
    let q : ℕ → ℝ := fun n ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2)
    have hq : Tendsto q atTop atTop := by
      simpa [q] using interleave_tendsto_atTop t ht
    obtain ⟨w, hwS, hqweak⟩ := opial_for_time_sequence S hS x hdist hcluster q hq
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
    have hzw : z = w := by
      exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz_nat hnat_w)
    have ht_w : Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) atTop
        (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hOdd using 1
      ext n
      simp [Function.comp, hq_odd]
    simpa [hzw] using ht_w
  refine ⟨z, hzS, ?_⟩
  intro y
  apply real_tendsto_atTop_of_all_divergent_sequences
  intro t ht
  exact (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (t n)) z).1
    (h_all_sequences t ht) y

end AttouchNewton2014
end

namespace AttouchChbaniRiahi2019

open Filter
open scoped Topology

/-- Opial's lemma for continuous Hilbert-space trajectories. -/
theorem perturbed_inertial_trajectory_estimates
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Set H) (x : ℝ → H) (hS : S.Nonempty)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t => ‖x t - z‖) atTop (nhds l))
    (hcluster : ∀ z, (∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ y : H, Tendsto (fun n => inner ℝ (x (τ n)) y) atTop (nhds (inner ℝ z y))) →
      z ∈ S) :
    ∃ z ∈ S, ∀ y : H,
      Tendsto (fun t => inner ℝ (x t) y) atTop (nhds (inner ℝ z y)) :=
  AttouchNewton2014.opial_trajectory_lemma S hS x hdist hcluster

end AttouchChbaniRiahi2019
