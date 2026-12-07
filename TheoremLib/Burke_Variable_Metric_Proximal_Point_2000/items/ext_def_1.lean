import Mathlib
import Foundation.SetValued.Resolvent

open scoped Pointwise

namespace BurkeVariableMetric

/-- The proximal point map `P_k = (I + lambda_k T)^{-1}`. -/
def proximalPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : SetValuedOperator E E) (lam : ℝ) (hT : SetValuedOperator.IsMaximalMonotone T) (hlam : 0 < lam) :
    SetValuedOperator E E :=
  (lam • T).resolvent

/-- The proximal displacement map `D_k = P_k - I`. -/
def proximalDisplacement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : SetValuedOperator E E) (lam : ℝ) (hT : SetValuedOperator.IsMaximalMonotone T) (hlam : 0 < lam) :
    SetValuedOperator E E :=
  fun z => {d | ∃ p ∈ proximalPoint T lam hT hlam z, d = p - z}

end BurkeVariableMetric
