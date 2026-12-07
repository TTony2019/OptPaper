import Mathlib
import Foundation.Differentiation.ODE
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_1

/-- The tail kernel for the paper's integrating factor. The reciprocal-tail
integrability condition is explicit. -/
noncomputable def integratingFactorGamma (t₀ : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀)) (hγ₀ : ∀ t ≥ t₀, 0 ≤ γ t)
    (p : ℝ → ℝ) (hp : ∀ t : Set.Ici t₀, p t = integratingFactor t₀ γ hγ hγ₀ t)
    (hIntegrable : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀)) :
    Set.Ici t₀ → ℝ :=
  Gamma t₀ p (fun s hs => by
    rw [hp ⟨s, hs⟩]
    exact Real.exp_pos _) hIntegrable

theorem integratingFactorGamma_nonneg (t₀ : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀)) (hγ₀ : ∀ t ≥ t₀, 0 ≤ γ t)
    (p : ℝ → ℝ) (hp : ∀ t : Set.Ici t₀, p t = integratingFactor t₀ γ hγ hγ₀ t)
    (hIntegrable : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (t : Set.Ici t₀) : 0 ≤ integratingFactorGamma t₀ γ hγ hγ₀ p hp hIntegrable t := by
  have hp₀ (s : ℝ) (hs : t₀ ≤ s) : 0 < p s := by
    rw [hp ⟨s, hs⟩]
    exact Real.exp_pos _
  unfold integratingFactorGamma Gamma
  apply mul_nonneg (hp₀ t t.property).le
  apply MeasureTheory.integral_nonneg
  intro s
  change 0 ≤ (if (t : ℝ) ≤ s then (p s)⁻¹ else 0)
  split_ifs with hs
  · exact inv_nonneg.mpr (hp₀ s (t.property.trans hs)).le
  · exact le_rfl
