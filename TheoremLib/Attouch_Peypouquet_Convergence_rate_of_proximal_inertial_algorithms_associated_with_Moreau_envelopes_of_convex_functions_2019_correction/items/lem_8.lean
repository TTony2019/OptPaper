import Mathlib
import Foundation.Hilbert.WeakConvergence

/-- Opial's weak-convergence lemma, in the form used in the paper. -/
theorem opial_sequence_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (S : Set H) (x : ℕ → H) (hne : S.Nonempty)
    (hdist : ∀ z ∈ S, ∃ r : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds r))
    (hcluster : ∀ z : H,
      IsSequentialClusterPt (fun n ↦ toWeakSpace ℝ H (x n))
        (toWeakSpace ℝ H z) → z ∈ S) :
    ∃ z ∈ S,
      Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H z)) := opial_lemma hne x hdist hcluster
