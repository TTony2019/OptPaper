import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3

/-- The perturbed inertial-gradient equation with forcing term `g`. -/
def IsPerturbedInertialGradientTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ)
    (x forcing : ℝ → H) : Prop :=
  let I := Set.Ici t₀
  let v := derivWithin x I
  ContDiffOn ℝ 2 x I ∧
    ∀ t ∈ I, DifferentiableAt ℝ Φ (x t) ∧
      derivWithin v I t + γ t • v t + gradient Φ (x t) = forcing t

theorem isPerturbedInertialGradientTrajectory_zero_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (x : ℝ → H) :
    IsPerturbedInertialGradientTrajectory t₀ γ Φ x (fun _ => 0) ↔
      IsInertialGradientTrajectory t₀ γ Φ x := Iff.rfl
