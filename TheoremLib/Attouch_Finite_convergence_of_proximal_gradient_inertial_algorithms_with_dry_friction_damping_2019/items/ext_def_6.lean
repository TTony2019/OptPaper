import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Analysis.Semicontinuity

namespace Attouch2019

/-- A proper lower-semicontinuous extended-real-valued function. -/
structure ProperLsc {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [SMul ℝ H]
    (u : H → EReal) : Prop where
  proper : ERealFunction.IsProper u
  lowerSemicontinuous : LowerSemicontinuous u

end Attouch2019
