import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.def_1

namespace BurkeQian

universe u

/-- Numerical helper for the acceptance parameter preceding equation (6). -/
noncomputable def acceptanceParameter {E : Type u} [NormedAddCommGroup E]
    (d z zbar : E) : ℝ := ‖d‖ / (2 * ‖z - zbar‖ + 3 * ‖d‖)

/-- Numerical helper for equation (6); source data are carried by `MetricAcceptanceData`. -/
def SatisfiesMetricAcceptance {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E →L[ℝ] E) (d z zbar : E) : Prop :=
  ‖(H - ContinuousLinearMap.id ℝ E) d‖ ≤ acceptanceParameter d z zbar * ‖d‖

/-- An iterate, a solution, and a residual of the same operator, as used in (6). -/
structure MetricAcceptanceData {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : SetValuedOperator E E) (c : ℝ) where
  z : E
  zbar : E
  d : E
  isSolution : 0 ∈ T zbar
  isResidual : d ∈ proximalResidual T c z

/-- The paper's parameter, on solution and residual data for `T` and `c`. -/
noncomputable def MetricAcceptanceData.acceptanceParameter {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SetValuedOperator E E} {c : ℝ} (data : MetricAcceptanceData T c) : ℝ :=
  BurkeQian.acceptanceParameter data.d data.z data.zbar

/-- Equation (6), on solution and residual data for the same operator `T`. -/
def MetricAcceptanceData.SatisfiesMetricAcceptance {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SetValuedOperator E E} {c : ℝ} (data : MetricAcceptanceData T c)
    (H : E →L[ℝ] E) : Prop :=
  BurkeQian.SatisfiesMetricAcceptance H data.d data.z data.zbar

end BurkeQian
