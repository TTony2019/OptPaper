import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_lem_2

/-- Opial's lemma for a continuous trajectory, retained as the Foundation result's
continuous-time formulation. -/
theorem continuous_opial_lemma (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (S : Set H) (x : ℝ → H) :
    S.Nonempty →
    (∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t : ℝ => ‖x t - z‖) Filter.atTop (nhds l)) →
    (∀ z : H,
      (∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop Filter.atTop ∧
        ∀ v : H, Filter.Tendsto (fun n => inner ℝ (x (u n)) v) Filter.atTop
          (nhds (inner ℝ z v))) → z ∈ S) →
    ∃ z ∈ S, ∀ v : H, Filter.Tendsto (fun t => inner ℝ (x t) v) Filter.atTop (nhds (inner ℝ z v)) := by
  intro hS hdist hcluster
  have hcluster' : ∀ z : H,
      AttouchNewton2014.IsWeakSequentialClusterPoint x z → z ∈ S := by
    intro z hz
    rcases hz with ⟨u, hu_atTop, hu_weak⟩
    exact hcluster z ⟨u, hu_atTop, hu_weak⟩
  simpa only [AttouchNewton2014.WeakTrajectoryConverges] using
    (AttouchNewton2014.opial_trajectory_lemma S hS x hdist hcluster')
