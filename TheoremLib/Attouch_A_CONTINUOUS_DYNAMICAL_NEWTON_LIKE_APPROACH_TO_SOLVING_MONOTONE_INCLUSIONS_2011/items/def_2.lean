import Mathlib.Tactic
import Foundation.SetValued.Basic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_1

namespace AttouchSvaiter2011

/-- The data and differential inclusion defining a strong global solution. -/
def IsStrongGlobalSolution {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : SetValuedOperator H H) (lambda : ℝ → ℝ) (x v : ℝ → H)
    (x0 v0 : H) : Prop :=
  Continuous x ∧ Continuous v ∧
  (∀ b : ℝ, 0 < b → AbsolutelyContinuousTrajectory b x ∧ AbsolutelyContinuousTrajectory b v) ∧
  (∀ t, 0 ≤ t → v t ∈ T (x t)) ∧
  (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
    (lambda t) • deriv x t + deriv v t + v t = 0) ∧
  x 0 = x0 ∧ v 0 = v0

end AttouchSvaiter2011
