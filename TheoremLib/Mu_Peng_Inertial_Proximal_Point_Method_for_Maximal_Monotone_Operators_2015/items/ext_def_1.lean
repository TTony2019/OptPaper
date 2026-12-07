import Mathlib.Tactic
import Foundation.SetValued.Monotone

/-!
# Set-valued operator

The paper works with set-valued operators on finite-dimensional real spaces. We use the
Foundation notion, stated for a general real inner product space.
-/

/-- A set-valued operator `T : H ⇉ H` assigns to each `x : H` a set of values `T x`. -/
recall SetValuedOperator
