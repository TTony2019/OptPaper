import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1

namespace AttouchBalhagChbaniRiahi2022

/-- A classical solution of `(IGS)`, with a differentiable gradient path. -/
def IsClassicalIGSSolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ β b : ℝ → ℝ) : Prop :=
  let times := Set.Ici t₀
  let velocity := derivWithin x times
  ContDiffOn ℝ 2 x times ∧
    DifferentiableOn ℝ (fun t => gradient f (x t)) times ∧
    ∀ t ∈ times,
      Filter.Eventually (fun y => DifferentiableAt ℝ f y) (nhds (x t)) ∧
      DifferentiableAt ℝ (gradient f) (x t) ∧
      derivWithin velocity times t + γ t • velocity t +
        β t • (fderiv ℝ (gradient f) (x t)) (velocity t) +
        b t • gradient f (x t) = 0

end AttouchBalhagChbaniRiahi2022
