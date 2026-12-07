import Mathlib.Tactic
import Foundation.Hilbert.WeakConvergence
namespace AttouchFadiliKungurtsevHessianDamping2023
open Filter

/-- The sequential Opial lemma, supplied by Foundation. -/
recall opial_lemma

/-- The continuous-time Opial lemma (Lemma A.1). Values of the trajectory
before its initial time are arbitrary because all time filters tend to infinity. -/
theorem continuous_time_opial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : ℝ → H) (S : Set H) (hS : S.Nonempty)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t => ‖x t - z‖) atTop (nhds l))
    (hcluster : ∀ z, (∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (x (u n))) atTop (nhds (f z))) → z ∈ S) :
    ∃ z ∈ S, ∀ f : H →L[ℝ] ℝ, Tendsto (fun t => f (x t)) atTop (nhds (f z)) :=
  opial_lemma_continuous_weak x S hS hdist hcluster
end AttouchFadiliKungurtsevHessianDamping2023
