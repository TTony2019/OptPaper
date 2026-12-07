import Mathlib

namespace Guler1991

/-- Definition 5.1: a contractive evolution system on `C`. -/
structure ContractiveEvolutionSystem {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (C : Set H) where
  convex : Convex ℝ C
  toFun : NNReal → NNReal → C → C
  identity : ∀ t x, toFun t t x = x
  composition : ∀ r s t x, r ≤ s → s ≤ t → toFun t s (toFun s r x) = toFun t r x
  contractive : ∀ s t x y, s ≤ t → ‖(toFun t s x : H) - toFun t s y‖ ≤ ‖(x : H) - y‖

end Guler1991
