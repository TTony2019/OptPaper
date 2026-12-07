import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3

namespace AttouchBalhagChbaniRiahi2022

/-- The data and four Section 4 growth hypotheses. -/
def Section4Hypotheses (r m : ℝ) (γ β b : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  0 < r ∧ r ≤ 1 / 3 ∧ 2 * r ≤ m ∧ m ≤ 1 - r ∧
  let times := Set.Ici t₀
  let σ := fun t => m * γ t + derivWithin b times t / (3 * b t)
  let ξ₀ := fun t => ((1 - 2 * (r + m)) * γ t + σ t) * σ t - derivWithin σ times t
  let w := fun t =>
    b t - derivWithin β times t + β t * σ t + (1 - 2 * r - 2 * m) * γ t * β t
  let θ := fun t => (pGamma t₀ γ t) ^ (2 * r) * (b t) ^ (-2 / 3 : ℝ)
  let weighted := fun t => θ t * (w t + β t * σ t)
  (∀ t ∈ times, 0 < b t ∧ IntervalIntegrable γ MeasureTheory.volume t₀ t) ∧
  DifferentiableOn ℝ b times ∧ DifferentiableOn ℝ β times ∧
  DifferentiableOn ℝ σ times ∧ DifferentiableOn ℝ ξ₀ times ∧
  DifferentiableOn ℝ weighted times ∧
  (∀ t ∈ times, 0 ≤ ξ₀ t) ∧
  (∀ t ∈ times, 0 ≤ ξ₀ t * (2 * σ t - (m + r) * γ t) -
    derivWithin ξ₀ times t / 2 + (m - (1 - r)) * γ t * σ t ^ 2) ∧
  (∀ t ∈ times, 0 ≤ b t - derivWithin β times t + β t * (σ t - γ t)) ∧
  (∀ t ∈ times, derivWithin weighted times t ≤ θ t * b t * σ t)

end AttouchBalhagChbaniRiahi2022
