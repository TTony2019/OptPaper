import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2

namespace AttouchBalhagChbaniRiahi2022

/-- Ambient-time auxiliary vector used by existing derivative calculations.
See `lyapunovVelocityOn` for the domain of equation (1). -/
noncomputable def lyapunovVelocity {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x grad : ℝ → H) (z : H) (β σ : ℝ → ℝ) (t : ℝ) : H :=
  x t - z + (σ t)⁻¹ • (deriv x t + β t • grad t)

/-- Ambient-time energy expression used by existing derivative calculations.
See `lyapunovEnergyOn` for the domain of equation (1). -/
noncomputable def lyapunovEnergy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ) (x grad : ℝ → H) (z : H) (b c θ σ ξ β : ℝ → ℝ) (t : ℝ) : ℝ :=
  c t ^ 2 * b t * (f (x t) - f z) + θ t * σ t ^ 2 / 2 * ‖lyapunovVelocity x grad z β σ t‖ ^ 2 +
    ξ t / 2 * ‖x t - z‖ ^ 2

/-- Ambient-time coefficient conditions retained for existing callers.
See `LyapunovConditionsOn` for the conditions on the trajectory interval. -/
def LyapunovConditions (γ β b c θ σ ξ : ℝ → ℝ) : Prop :=
  (∀ t, deriv (fun s => β s * θ s * σ s) t - θ t * b t * σ t ≤ 0) ∧
  (∀ t, deriv (fun s => c s ^ 2 * b s + β s * θ s * σ s) t - θ t * b t * σ t ≤ 0) ∧
  (∀ t, b t * (c t ^ 2 - θ t) + β t * θ t * (σ t - γ t) + deriv (fun s => β s * θ s) t = 0) ∧
  (∀ t, deriv (fun s => θ s * σ s) t + θ t * σ t * (σ t - γ t) + ξ t = 0) ∧
  (∀ t, deriv (fun s => θ s * σ s ^ 2 + ξ s) t ≤ 0) ∧
  (∀ t, deriv θ t + 2 * (σ t - γ t) * θ t ≤ 0) ∧
  ∀ t, β t * (β t * deriv θ t + 2 * (deriv β t - b t) * θ t) ≤ 0

/-- The auxiliary vector at a time on the trajectory, with a defined velocity,
gradient, and reciprocal. -/
noncomputable def lyapunovVelocityOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (z : H) (β σ : ℝ → ℝ)
    (t : Set.Ici t₀) (_hx : DifferentiableWithinAt ℝ x (Set.Ici t₀) t)
    (_hf : DifferentiableAt ℝ f (x t)) (_hσ : σ t ≠ 0) : H :=
  x t - z + (σ t)⁻¹ • (derivWithin x (Set.Ici t₀) t + β t • gradient f (x t))

/-- Equation (1), evaluated on the trajectory interval at a fixed minimizer. -/
noncomputable def lyapunovEnergyOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (z : H) (_hz : z ∈ Optimization.argminSet f)
    (b c θ σ ξ β : ℝ → ℝ) (t : Set.Ici t₀)
    (hx : DifferentiableWithinAt ℝ x (Set.Ici t₀) t)
    (hf : DifferentiableAt ℝ f (x t)) (hσ : σ t ≠ 0) : ℝ :=
  c t ^ 2 * b t * (f (x t) - f z) +
    θ t * σ t ^ 2 / 2 * ‖lyapunovVelocityOn t₀ f x z β σ t hx hf hσ‖ ^ 2 +
    ξ t / 2 * ‖x t - z‖ ^ 2

/-- Conditions (i)–(vii) on the trajectory interval, using right derivatives
at its left endpoint. Only the functions appearing under derivatives are
required to be differentiable there. -/
def LyapunovConditionsOn (t₀ : ℝ) (γ β b c θ σ ξ : ℝ → ℝ) : Prop :=
  let I := Set.Ici t₀
  let F₁ := fun s => β s * θ s * σ s
  let F₂ := fun s => c s ^ 2 * b s + F₁ s
  let F₃ := fun s => β s * θ s
  let F₄ := fun s => θ s * σ s
  let F₅ := fun s => θ s * σ s ^ 2 + ξ s
  DifferentiableOn ℝ F₁ I ∧ DifferentiableOn ℝ F₂ I ∧
    DifferentiableOn ℝ F₃ I ∧ DifferentiableOn ℝ F₄ I ∧
    DifferentiableOn ℝ F₅ I ∧ DifferentiableOn ℝ θ I ∧ DifferentiableOn ℝ β I ∧
    ∀ t ∈ I,
      derivWithin F₁ I t - θ t * b t * σ t ≤ 0 ∧
      derivWithin F₂ I t - θ t * b t * σ t ≤ 0 ∧
      b t * (c t ^ 2 - θ t) + β t * θ t * (σ t - γ t) + derivWithin F₃ I t = 0 ∧
      derivWithin F₄ I t + θ t * σ t * (σ t - γ t) + ξ t = 0 ∧
      derivWithin F₅ I t ≤ 0 ∧
      derivWithin θ I t + 2 * (σ t - γ t) * θ t ≤ 0 ∧
      β t * (β t * derivWithin θ I t + 2 * (derivWithin β I t - b t) * θ t) ≤ 0

end AttouchBalhagChbaniRiahi2022
