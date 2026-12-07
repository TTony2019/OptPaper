import Foundation.Hilbert.WeakConvergence

/-- Opial's lemma (Lemma A.2), recalled from Foundation. -/
theorem opial_lemma_A2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Set H) (x : ℕ → H) (hS : S.Nonempty)
    (hcluster : ∀ z, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun n => toWeakSpace ℝ H (x (φ n))) Filter.atTop
        (nhds (toWeakSpace ℝ H z))) → z ∈ S)
    (hdist : ∀ z ∈ S, ∃ r : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds r)) :
    ∃ z ∈ S, Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop (nhds (toWeakSpace ℝ H z)) := by
  refine opial_lemma hS x hdist ?_
  intro z hz
  rw [isSequentialClusterPt_iff_exists_subseq_tendsto] at hz
  rcases hz with ⟨φ, hφ, hφt⟩
  exact hcluster z ⟨φ, hφ, by simpa only [Function.comp_apply] using hφt⟩
