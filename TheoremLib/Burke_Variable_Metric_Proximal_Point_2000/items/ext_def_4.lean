import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_3
namespace BurkeVariableMetric
open scoped InnerProductSpace

/-- A direct metric is a two-sided inverse of the inverse metric. -/
def IsDirectMetricInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H B : E →L[ℝ] E) : Prop :=
  B.comp H = ContinuousLinearMap.id ℝ E ∧ H.comp B = ContinuousLinearMap.id ℝ E

/-- The companion identities at steps where the two successive inverses exist. -/
structure DirectQuasiNewtonUpdates (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {bfgsRun broydenRun : VariableMetricProximalPoint E}
    (bfgs : SymmetricBFGSUpdating E bfgsRun)
    (broyden : NonsymmetricBroydenUpdating E broydenRun) : Prop where
  direct_bfgs : ∀ (k : ℕ) (B Bnext : E →L[ℝ] E),
    IsDirectMetricInverse (bfgsRun.H k) B →
    IsDirectMetricInverse (bfgsRun.H (k + 1)) Bnext →
    let s := bfgsRun.z (k + 1) - bfgsRun.z k
    let y := bfgs.y k
    (0 < ⟪y, s⟫_ℝ → ⟪s, B s⟫_ℝ ≠ 0 → ∀ x,
      Bnext x = B x - (⟪s, B x⟫_ℝ / ⟪s, B s⟫_ℝ) • B s
        + (⟪y, x⟫_ℝ / ⟪y, s⟫_ℝ) • y) ∧
    (⟪y, s⟫_ℝ ≤ 0 → Bnext = B)
  direct_broyden : ∀ (k : ℕ) (A Anext : E →L[ℝ] E),
    IsDirectMetricInverse (broydenRun.H k) A →
    IsDirectMetricInverse (broydenRun.H (k + 1)) Anext →
    let s := broydenRun.z (k + 1) - broydenRun.z k
    let y := broyden.y k
    (⟪s, broydenRun.H k y⟫_ℝ ≠ 0 → ‖s‖ ≠ 0 → ∀ x,
      Anext x = A x + (⟪s, x⟫_ℝ / ‖s‖ ^ 2) • (y - A s)) ∧
    (⟪s, broydenRun.H k y⟫_ℝ = 0 → Anext = A)
end BurkeVariableMetric
