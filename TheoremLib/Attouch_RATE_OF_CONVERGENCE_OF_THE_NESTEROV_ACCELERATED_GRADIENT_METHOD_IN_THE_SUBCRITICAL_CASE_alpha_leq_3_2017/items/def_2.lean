import Mathlib
import Foundation.Analysis.ExtendedRealFunctions

/-- Data for the structured problem `min (Phi + Psi)`. -/
structure StructuredMinimizationProblem (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  Phi : H → ℝ
  Psi : H → EReal
  gradPhi : H → H
  gradPhi_isGradient : ∀ x, HasGradientAt Phi (gradPhi x) x
  Phi_convex : ConvexOn ℝ Set.univ Phi
  /-- Extended-real convexity. -/
  Psi_convex : ∀ x y (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
    Psi ((1 - θ) • x + θ • y) ≤ (1 - (θ : EReal)) * Psi x + (θ : EReal) * Psi y
  Psi_proper : ERealFunction.IsProper Psi
  Psi_lowerSemicontinuous : LowerSemicontinuous Psi
  lipschitz_constant : ℝ
  lipschitz_pos : 0 < lipschitz_constant
  gradPhi_lipschitz : LipschitzWith ⟨lipschitz_constant, by linarith⟩ gradPhi

/-- The extended-real objective of a structured minimization problem. -/
noncomputable def StructuredMinimizationProblem.objective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) : H → EReal := fun x => (P.Phi x : EReal) + P.Psi x
