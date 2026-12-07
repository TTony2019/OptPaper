import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3

namespace BurkeVariableMetric
open scoped InnerProductSpace

/-- The non-symmetric Broyden inverse-metric updating strategy. -/
structure NonsymmetricBroydenUpdating (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E) where
  y : ℕ → E
  secant_difference : ∀ k, y k = alg.w k - alg.w (k + 1)
  initial_identity : ∀ x, alg.H 0 x = x
  broyden_update : ∀ k x, if (⟪alg.z (k + 1) - alg.z k, alg.H k (y k)⟫_ℝ) = 0 then
      alg.H (k + 1) x = alg.H k x
    else alg.H (k + 1) x = alg.H k x +
      (⟪alg.z (k + 1) - alg.z k, alg.H k x⟫_ℝ /
        ⟪alg.z (k + 1) - alg.z k, alg.H k (y k)⟫_ℝ) •
        (alg.z (k + 1) - alg.z k - alg.H k (y k))

end BurkeVariableMetric
