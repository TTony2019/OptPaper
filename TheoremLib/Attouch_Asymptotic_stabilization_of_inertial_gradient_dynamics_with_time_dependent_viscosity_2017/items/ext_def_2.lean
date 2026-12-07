import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2

/-- Integrability of the reciprocal integrating factor on the forward half-line. -/
def DampingH0 (t₀ : ℝ) (p : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀)

/-- The eventual upper bound by 3/2 for the damping times the tail kernel. -/
def DampingH1 (t₀ : ℝ) (γ : ℝ → ℝ) (Γ : Set.Ici t₀ → ℝ) : Prop :=
  ∃ t₁ ≥ t₀, ∀ t : Set.Ici t₀, t₁ ≤ (t : ℝ) → γ t * Γ t ≤ 3 / 2

/-- The eventual upper bound strictly below 3/2. -/
def DampingH1Plus (t₀ : ℝ) (γ : ℝ → ℝ) (Γ : Set.Ici t₀ → ℝ) : Prop :=
  ∃ t₁ ≥ t₀, ∃ m < 3 / 2, ∀ t : Set.Ici t₀, t₁ ≤ (t : ℝ) → γ t * Γ t ≤ m

/-- The nonnegative tail kernel has infinite integral. -/
def DampingH2 (t₀ : ℝ) (Γ : Set.Ici t₀ → ℝ) : Prop :=
  (∫⁻ t in Set.Ici t₀, ENNReal.ofReal (if ht : t₀ ≤ t then Γ ⟨t, ht⟩ else 0)) = ⊤

/-- The four independently usable predicates, evaluated on the paper's data. -/
structure DampingHypotheses (t₀ : ℝ) (γ p : ℝ → ℝ) : Prop where
  continuous : ContinuousOn γ (Set.Ici t₀)
  nonnegative : ∀ t ≥ t₀, 0 ≤ γ t
  integrating_factor : ∀ t : Set.Ici t₀, p t = integratingFactor t₀ γ continuous nonnegative t
  h₀ : DampingH0 t₀ p
  h₁ : DampingH1 t₀ γ (integratingFactorGamma t₀ γ continuous nonnegative p integrating_factor h₀)
  h₁plus : DampingH1Plus t₀ γ
    (integratingFactorGamma t₀ γ continuous nonnegative p integrating_factor h₀)
  h₂ : DampingH2 t₀ (integratingFactorGamma t₀ γ continuous nonnegative p integrating_factor h₀)
