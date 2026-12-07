import Foundation.Hilbert.WeakConvergence

/-! Opial's discrete weak-convergence lemma; supplied by Foundation. -/
theorem opialDiscretePaperFormulation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) (x : ℕ → H)
    (hS : S.Nonempty)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun k : ℕ => ‖x k - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ u, IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H u) → u ∈ S) :
    ∃ u ∈ S, Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H u)) := opial_lemma hS x hdist hcluster
