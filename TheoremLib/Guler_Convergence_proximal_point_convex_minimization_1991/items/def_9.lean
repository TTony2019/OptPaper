import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_6
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_8

namespace Guler1991

/-- The two uniform asymptotic-equality conditions from Definition 5.2. -/
def AsymptoticallyEqual {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (C : Set H)
    (U : ContractiveEvolutionSystem C) (S : ContractiveSemigroup C) : Prop :=
  (∀ x s ε, 0 < ε → ∃ T : NNReal, ∀ t ≥ T, ∀ h : NNReal,
    ‖((U.toFun (t + h) s x : C) : H) - S.toFun h (U.toFun t s x)‖ < ε) ∧
  (∀ x ε, 0 < ε → ∃ T : NNReal, ∀ t ≥ T, ∀ h : NNReal,
    ‖((U.toFun (t + h) t (S.toFun t x) : C) : H) - S.toFun (t + h) x‖ < ε)

/-- A contractive evolution system is an asymptotic semigroup if it is asymptotically equal
to some contractive semigroup on the same set. -/
def IsAsymptoticSemigroup {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (C : Set H)
    (U : ContractiveEvolutionSystem C) : Prop :=
  ∃ S : ContractiveSemigroup C, AsymptoticallyEqual C U S

end Guler1991
