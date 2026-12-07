import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_1

namespace AttouchContinuousNewton

/-- The continuous Newton equation `β ∇²f(x_N)x_N' + ∇f(x_N) = 0`. -/
def ContinuousNewton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (β : ℝ) (xN : ℝ → E) (hessVelN : ℝ → E) : Prop :=
  (∀ y : E, HasGradientAt f (grad y) y) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → β • hessVelN t + grad (xN t) = 0) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → hessVelN t = deriv (fun s => grad (xN s)) t)

/-- The Levenberg--Marquardt equation from the paper. -/
def LevenbergMarquardt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (α : ℝ → ℝ) (β : ℝ) (xLM : ℝ → E)
    (hessVelLM : ℝ → E) : Prop :=
  (∀ y : E, HasGradientAt f (grad y) y) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → α t • deriv xLM t + β • hessVelLM t + grad (xLM t) = 0) ∧
  (∀ ⦃t : ℝ⦄, 0 ≤ t → hessVelLM t = deriv (fun s => grad (xLM s)) t)

end AttouchContinuousNewton
