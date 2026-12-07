import Mathlib

/-- The general equation `p x¨ + q x˙ + r ∇Φ(x) = 0`. -/
def IsGeneralSecondOrderGradientTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (p q r : ℝ → ℝ) (Φ : H → ℝ)
    (x : ℝ → H) : Prop :=
  let I := Set.Ici t₀
  let v := derivWithin x I
  ContinuousOn p I ∧ ContinuousOn q I ∧ ContinuousOn r I ∧
  ContDiffOn ℝ 2 x I ∧
  (∀ t ∈ I, 0 ≤ p t ∧ 0 ≤ q t ∧ 0 ≤ r t) ∧
  ∀ t ∈ I, DifferentiableAt ℝ Φ (x t) ∧
    p t • derivWithin v I t + q t • v t + r t • gradient Φ (x t) = 0
