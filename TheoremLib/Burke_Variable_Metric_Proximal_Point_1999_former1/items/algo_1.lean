import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_def_1

namespace BurkeQian

/-- Admissible variable-metric proximal point runs in Euclidean space, with
criteria (G) and (L) measured against the same residual of `T` at parameter `c k`.
This specifies run data and does not assert existence of a run. -/
structure VariableMetricProximalPoint {N : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))) where
  z : ℕ → EuclideanSpace ℝ (Fin N)
  w : ℕ → EuclideanSpace ℝ (Fin N)
  d : ℕ → EuclideanSpace ℝ (Fin N)
  H : ℕ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)
  c : ℕ → ℝ
  eps : ℕ → ℝ
  delta : ℕ → ℝ
  c_ge_one : ∀ k, 1 ≤ c k
  eps_nonneg : ∀ k, 0 ≤ eps k
  delta_nonneg : ∀ k, 0 ≤ delta k
  step : ∀ k, z (k + 1) = z k + H k (w k)
  isResidual : ∀ k, d k ∈ proximalResidual T (c k) (z k)
  absolute_error : ∀ k, ‖w k - d k‖ ≤ eps k
  relative_error : ∀ k, ‖w k - d k‖ ≤ delta k * ‖w k‖
  eps_summable : Summable eps
  delta_summable : Summable delta

end BurkeQian
