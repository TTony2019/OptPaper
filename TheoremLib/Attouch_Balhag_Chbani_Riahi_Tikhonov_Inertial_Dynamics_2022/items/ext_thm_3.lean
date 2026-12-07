import Mathlib
import Foundation.Differentiation.ODE

/-! Item `ext_thm_3`: the paper's non-autonomous ODE theory (classical
  solutions, local Lipschitz hypotheses, maximal classical solutions, and the
  local Cauchy--Lipschitz existence/continuation theorem) is supplied
  canonically by `Foundation.Differentiation.ODE` under `_nonautonomous`
  names (keep_both decision: the module's autonomous API keeps the unsuffixed
  names); this file recalls them.  The 17 private proof helpers are ported as
  private declarations inside `ODE.lean` and dropped here.  Downstream items
  use the `_nonautonomous` names. -/

recall IsClassicalSolutionOn_nonautonomous

recall IsLocallyLipschitzInState_nonautonomous

recall IsUniformLocallyLipschitzInState_nonautonomous

recall IsMaximalClassicalSolution_nonautonomous

recall locallyLipschitz_ode_continuation_nonautonomous
