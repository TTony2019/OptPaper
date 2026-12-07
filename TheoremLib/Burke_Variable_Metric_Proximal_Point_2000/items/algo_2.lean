import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3

namespace BurkeVariableMetric
open scoped InnerProductSpace

/-- The BFGS inverse-metric update used by the symmetric strategy. -/
structure SymmetricBFGSUpdating (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E) where
  initial_symmetric : ∀ x y, ⟪alg.H 0 x, y⟫_ℝ = ⟪x, alg.H 0 y⟫_ℝ
  initial_positive_definite : ∀ x, x ≠ 0 → 0 < ⟪x, alg.H 0 x⟫_ℝ
  y : ℕ → E
  secant_difference : ∀ k, y k = alg.w k - alg.w (k + 1)
  bfgs_update : ∀ k x, if (⟪y k, alg.z (k + 1) - alg.z k⟫_ℝ) ≤ 0 then
      alg.H (k + 1) x = alg.H k x
    else alg.H (k + 1) x = alg.H k x
      + (⟪alg.z (k + 1) - alg.z k, x⟫_ℝ / ⟪y k, alg.z (k + 1) - alg.z k⟫_ℝ) •
          (alg.z (k + 1) - alg.z k - alg.H k (y k))
      + (⟪alg.z (k + 1) - alg.z k - alg.H k (y k), x⟫_ℝ /
          ⟪y k, alg.z (k + 1) - alg.z k⟫_ℝ) •
          (alg.z (k + 1) - alg.z k)
      - ((⟪alg.z (k + 1) - alg.z k - alg.H k (y k), y k⟫_ℝ *
          ⟪alg.z (k + 1) - alg.z k, x⟫_ℝ) /
          ⟪y k, alg.z (k + 1) - alg.z k⟫_ℝ ^ 2) • (alg.z (k + 1) - alg.z k)

end BurkeVariableMetric
