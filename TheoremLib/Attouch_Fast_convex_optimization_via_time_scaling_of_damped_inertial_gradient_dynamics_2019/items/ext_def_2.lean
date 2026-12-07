import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1

namespace AttouchChbaniRiahi2019

/-- The forced inertial gradient equation. -/
def IsPerturbedIGS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (g x v : ℝ → H) : Prop :=
  ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t ∧
    ∃ a grad : H, HasDerivWithinAt v a (Set.Ici t0) t ∧
      HasGradientAt Φ grad (x t) ∧ a + γ t • v t + β t • grad = g t

/-- The forcing condition `(H)_g`. -/
def Hg {H : Type*} [NormedAddCommGroup H] (t0 : ℝ) (γ : ℝ → ℝ) (g : ℝ → H) : Prop :=
  H0 t0 γ ∧ MeasureTheory.IntegrableOn (fun t => Gamma t0 γ t * ‖g t‖) (Set.Ici t0)

end AttouchChbaniRiahi2019
