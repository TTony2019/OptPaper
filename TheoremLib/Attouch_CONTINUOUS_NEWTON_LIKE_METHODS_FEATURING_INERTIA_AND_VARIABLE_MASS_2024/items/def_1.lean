import Mathlib

namespace AttouchContinuousNewton

/-- The vector VM-DIN-AVD equation. -/
def VMDINAVD {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (ε α : ℝ → ℝ) (β : ℝ) (x : ℝ → E)
    (hessVel : ℝ → E) : Prop :=
  (∀ y : E, HasGradientAt f (grad y) y) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t →
    ε t • deriv (deriv x) t + α t • deriv x t + β • hessVel t + grad (x t) = 0) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → hessVel t = deriv (fun s => grad (x s)) t)

end AttouchContinuousNewton
