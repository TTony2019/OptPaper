import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_5

namespace AttouchRate

/-- Opial's lemma. -/
theorem opialLemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℕ → H) (S : Set H) (hS : S.Nonempty)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ z, IsWeakClusterPoint x z → z ∈ S) :
    ∃ z ∈ S, WeaklyConverges x z := by
  have hcluster' : ∀ z : H,
      IsSequentialClusterPt (fun n ↦ toWeakSpace ℝ H (x n))
        (toWeakSpace ℝ H z) → z ∈ S := by
    intro z hz
    apply hcluster z
    rcases hz with ⟨e, he, heWeak⟩
    refine ⟨e, he, ?_⟩
    intro v
    exact (weakConvergence_iff_forall_tendsto_inner_right (x ∘ e) z).1
      (by simpa [Function.comp] using heWeak) v
  rcases opial_lemma hS x hdist hcluster' with ⟨z, hzS, hzWeak⟩
  refine ⟨z, hzS, ?_⟩
  intro v
  exact (weakConvergence_iff_forall_tendsto_inner_right x z).1 hzWeak v

end AttouchRate
