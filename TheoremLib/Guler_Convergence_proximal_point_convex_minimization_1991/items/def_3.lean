import Mathlib.Tactic
import Foundation.SetValued.Monotone
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_2

/-! Paper definition: maximal monotone operator. -/

/-- The graph stores the input first and the value second. -/
recall SetValuedOperator.mem_graph {X Y : Type*}
    (A : SetValuedOperator X Y) (x : X) (w : Y) :
    (x, w) ∈ A.graph ↔ w ∈ A x

recall SetValuedOperator.IsMaximalMonotone

namespace Guler1991

/-- A solution (zero) of a set-valued operator. -/
def IsSolution {H : Type*} [Zero H] (A : SetValuedOperator H H) (x : H) : Prop :=
  0 ∈ A x

end Guler1991
