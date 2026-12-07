import Mathlib

namespace AttouchFadiliKungurtsevHessianDamping2023

/-- The first-order variable in the implicit perturbed dynamics. -/
def implicitFirstOrderVariable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x dx : ℝ → H) (β : ℝ → ℝ) : ℝ → H := fun t => x t + β t • dx t

/-- The paper's implicit perturbed dynamics on the positive-time ray starting at `t₀`.
The supplied velocity and acceleration are derivatives within this ray. -/
def IsImplicitPerturbedTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α t₀ : ℝ) (β : ℝ → ℝ) (f : H → ℝ) (e x dx ddx : ℝ → H) : Prop :=
  0 < t₀ ∧ ∀ t ∈ Set.Ici t₀,
    HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
    HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t ∧
    DifferentiableAt ℝ f (implicitFirstOrderVariable x dx β t) ∧
    ddx t + (α / t) • dx t + gradient f (implicitFirstOrderVariable x dx β t) + e t = 0

/-- The compatibility predicate used by existing proofs, including frozen Theorem 10. -/
def IsImplicitPerturbedDynamics {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α β : ℝ → ℝ) (gradf : H → H) (e x dx ddx : ℝ → H) : Prop :=
  (∀ t, HasDerivAt x (dx t) t) ∧ (∀ t, HasDerivAt dx (ddx t) t) ∧
  ∀ t, 0 < t → ddx t + (α t / t) • dx t + gradf (x t + β t • dx t) + e t = 0 ∧
    implicitFirstOrderVariable x dx β t = x t + β t • dx t

end AttouchFadiliKungurtsevHessianDamping2023
