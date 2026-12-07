import Mathlib.Tactic
import Foundation.SetValued.Monotone
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.lem_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.lem_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_2

namespace AttouchSvaiter2011

open Filter Topology

/-- Corollary 3.6: under \(-\lambda\le\dot\lambda\le0\), weak cluster points are zeros. -/
theorem weak_cluster_points_are_zeros :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda dlambda : ℝ → ℝ) (x0 v0 : H),
      SetValuedOperator.IsMaximalMonotone T → IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) → Set.Nonempty T.zeros →
      Continuous lambda →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval v 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousTrajectory b lambda) →
      (∀ s t, s ≤ t → lambda t ≤ lambda s) →
      (∀ t, v t ∈ T (x t)) →
      Bornology.IsBounded (Set.range x) →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt lambda (dlambda t) t ∧ -lambda t ≤ dlambda t ∧ dlambda t ≤ 0) →
      Tendsto v atTop (𝓝 0) ∧ Bornology.IsBounded (Set.range x) ∧
      (∀ tseq : ℕ → ℝ, ∀ xbar, Tendsto tseq atTop atTop →
        Tendsto (fun n => toWeakSpace ℝ H (x (tseq n))) atTop
          (𝓝 (toWeakSpace ℝ H xbar)) → 0 ∈ T xbar) := by
  intro H _ _ _ T x v lambda dlambda x0 v0 hT hsol hderiv_xv hzeros hlambda_cont hlambda_pos
    hlambda_ac hxv_ac hlambda_traj_ac hlambda_anti hmem_all hx_range_bdd hderiv
  rcases hzeros with ⟨xhat, hxhat⟩
  have hdlambda_nonpos : ∃ d : ℝ → ℝ, ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      HasDerivAt lambda (d t) t ∧ d t ≤ 0 := by
    refine ⟨dlambda, ?_⟩
    filter_upwards [hderiv] with t ht
    intro ht0
    exact ⟨(ht ht0).1, (ht ht0).2.2⟩
  have hvlim : Tendsto v atTop (𝓝 0) :=
    (@velocity_tendsto_zero_of_lambda_nonincreasing H _ _ T lambda x v x0 v0 xhat
      hT.1 hlambda_cont hlambda_pos hlambda_ac hxv_ac hdlambda_nonpos hsol hderiv_xv
      (by simpa [SetValuedOperator.zeros] using hxhat) hlambda_anti).1
  refine ⟨hvlim, hx_range_bdd, ?_⟩
  intro tseq xbar htseq hxweak
  have hvseq : Tendsto (fun n => v (tseq n)) atTop (𝓝 0) := hvlim.comp htseq
  exact maximal_monotone_graph_weak_strong_closed T hT (fun n => x (tseq n))
    (fun n => v (tseq n)) xbar 0 hxweak hvseq (fun n => hmem_all (tseq n))

end AttouchSvaiter2011
