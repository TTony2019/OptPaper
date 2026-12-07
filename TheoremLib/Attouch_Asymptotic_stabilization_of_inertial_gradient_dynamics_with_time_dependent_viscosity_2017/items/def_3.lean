import Mathlib

/-- The inertial-gradient equation `x¨ + γ x˙ + ∇Φ(x) = 0`. -/
def IsInertialGradientTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ)
    (x : ℝ → H) : Prop :=
  let I := Set.Ici t₀
  let v := derivWithin x I
  ContDiffOn ℝ 2 x I ∧
    ∀ t ∈ I, DifferentiableAt ℝ Φ (x t) ∧
      derivWithin v I t + γ t • v t + gradient Φ (x t) = 0
