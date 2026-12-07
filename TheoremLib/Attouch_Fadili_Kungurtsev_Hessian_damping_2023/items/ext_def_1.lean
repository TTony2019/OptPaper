import Foundation.Convex.Subdifferential

namespace AttouchFadiliKungurtsevHessianDamping2023

open ERealFunction

/-- The objective is proper, lower semicontinuous, and has a convex epigraph. -/
def IsGamma0 {H R : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    [CoeTC R EReal] (f : H → R) : Prop :=
  let fE : H → EReal := fun x => f x
  IsProper fE ∧ LowerSemicontinuous fE ∧ Convex ℝ (epigraph fE)

/-- The domain consists of the points with a nonempty convex subdifferential. -/
def convexSubdifferentialDomain {H R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CoeTC R EReal] (f : H → R) : Set H := SetValuedOperator.dom (subdifferential f)

end AttouchFadiliKungurtsevHessianDamping2023
