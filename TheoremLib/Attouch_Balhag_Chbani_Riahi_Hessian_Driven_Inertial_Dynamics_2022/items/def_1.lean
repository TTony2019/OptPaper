import Mathlib

namespace AttouchBalhagChbaniRiahi2022

/-- The inertial gradient system `(IGS)_{γ,β,b}` at time `t`.
The Hessian of `f` acts on the velocity via the Fréchet derivative of `gradient f`. -/
def IGSAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℝ → H) (f : H → ℝ) (γ β b : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv x) t + γ t • deriv x t +
    β t • (fderiv ℝ (gradient f) (x t)) (deriv x t) +
    b t • gradient f (x t) = 0

/-- The inertial gradient system holds at every time. -/
def IGS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℝ → H) (f : H → ℝ) (γ β b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IGSAt x f γ β b t

/-- A function has the rate `O(r)` at positive infinity. -/
def HasRate (u r : ℝ → ℝ) : Prop := Asymptotics.IsBigO Filter.atTop u r

/-- Tail integrability of a real-valued quantity. -/
def TailIntegrable (t₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn u (Set.Ici t₀)

end AttouchBalhagChbaniRiahi2022
