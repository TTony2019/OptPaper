import Mathlib
import Foundation.Analysis.ExtendedRealFunctions

namespace AttouchRate

/-- The minimizers of an extended-real-valued function. -/
def argminSet {H : Type*} (f : H → EReal) : Set H :=
  {x | ∀ y, f x ≤ f y}

/-- The attained minimum value at a specified minimizer. -/
noncomputable def minimumValue {H : Type*} (f : H → EReal) (x : H)
    (_hx : x ∈ argminSet f) : EReal := f x

end AttouchRate
