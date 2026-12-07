import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1

namespace BurkeVariableMetric

open scoped Pointwise
open SetValuedOperator

/-- The local hypotheses (H1)--(H4) used in the convergence analysis. -/
structure LocalConvergenceHypotheses (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : SetValuedOperator E E) (alg : VariableMetricProximalPoint E)
    (zbar : E) (J : E →L[ℝ] E) : Prop where
  operator_eq : T = alg.T
  inverse_quadratic_growth : SetValuedQuadraticGrowthAt T.inverse 0
  inverse_zero : T.inverse 0 = {zbar}
  inverse_derivative : ∃ J' : E →L[ℝ] E, J' = J ∧ ∀ eps : ℝ, 0 < eps → ∃ tau : ℝ,
    0 < tau ∧ ∀ w z, 0 < ‖w‖ → ‖w‖ ≤ tau → z ∈ T.inverse w → ‖z - zbar - J w‖ ≤ eps * ‖w‖
  approximation : LocalApproximationCriterion alg.T alg.maximal_monotone alg.z alg.w
    alg.approximation_error alg.lam (fun k => zero_lt_one.trans_le (alg.lambda_ge_one k))
  linear_convergence : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ k0, ∀ k ≥ k0, ‖alg.z (k + 1) - zbar‖ ≤ q * ‖alg.z k - zbar‖
  eventually_constant_lambda : ∃ k0 lam0, 2 * ‖J‖ < lam0 ∧ ∀ k ≥ k0, alg.lam k = lam0

/-- Criterion (L) expressed using the algorithm's single-valued displacement. -/
theorem LocalConvergenceHypotheses.local_criterion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : SetValuedOperator E E}
    {alg : VariableMetricProximalPoint E} {zbar : E} {J : E →L[ℝ] E}
    (h : LocalConvergenceHypotheses E T alg zbar J) :
    (∀ k, ‖alg.w k - alg.D k (alg.z k)‖ ≤ alg.approximation_error k * ‖alg.w k‖) ∧
      Summable alg.approximation_error := by
  refine ⟨?_, h.approximation.2⟩
  intro k
  obtain ⟨d, ⟨p, hp, rfl⟩, hd⟩ := h.approximation.1 k
  have hlam : 0 < alg.lam k := zero_lt_one.trans_le (alg.lambda_ge_one k)
  change p ∈ (alg.lam k • alg.T).resolvent (alg.z k) at hp
  have hp_eq : p = resolventMap alg.T alg.maximal_monotone (alg.lam k) hlam (alg.z k) :=
    resolvent_unique_of_monotone alg.maximal_monotone.1 hlam hp
      (resolventMap_mem alg.T alg.maximal_monotone (alg.lam k) hlam (alg.z k))
  simpa only [VariableMetricProximalPoint.D, hp_eq] using hd

end BurkeVariableMetric
