import Mathlib

/-! The paper's `AsymptoticallyEquivalent` (asymptotic equivalence at positive
infinity, ratio tending to 1) is supplied canonically by mathlib's
`Asymptotics.IsEquivalent`, and its `IsLittleOAtTop` (`q = o(ε)` at positive
infinity) by `Asymptotics.IsLittleO`; this file recalls them. -/
recall Asymptotics.IsEquivalent

recall Asymptotics.IsLittleO
