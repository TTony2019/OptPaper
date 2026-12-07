import Mathlib.Analysis.Calculus.Deriv.Basic
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.asm_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory

/-- The total variation objective in (2.3a), written using the two partial
derivatives of the image intensity. -/
noncomputable def totalVariationObjective
    (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in Ω,
    Real.sqrt
      ((deriv (fun x => u x p.2) p.1) ^ 2 +
        (deriv (fun y => u p.1 y) p.2) ^ 2)

/-- The two constraints (2.3b) and (2.3c), together with the requirement that
the prescribed noise standard deviation is positive. -/
def totalVariationConstraintSet
    (Ω : Set (ℝ × ℝ)) (u₀ : ℝ → ℝ → ℝ) (σ : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop :=
  0 < σ ∧
    (∫ p in Ω, u p.1 p.2) = (∫ p in Ω, u₀ p.1 p.2) ∧
    (∫ p in Ω, (1 / 2 : ℝ) * (u p.1 p.2 - u₀ p.1 p.2) ^ 2) = σ ^ 2

/-- The total-variation constrained minimization problem (2.3): `u` obeys
the two prescribed image constraints and minimizes total variation among all
images obeying those constraints. -/
def TotalVariationConstrainedMinimizationProblem
    (Ω : Set (ℝ × ℝ)) (u₀ u : ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧
    (∫ p in Ω, u p.1 p.2) = (∫ p in Ω, u₀ p.1 p.2) ∧
    (∫ p in Ω, (1 / 2 : ℝ) * (u p.1 p.2 - u₀ p.1 p.2) ^ 2) = σ ^ 2 ∧
    ∀ v : ℝ → ℝ → ℝ,
      (∫ p in Ω, v p.1 p.2) = (∫ p in Ω, u₀ p.1 p.2) →
      (∫ p in Ω, (1 / 2 : ℝ) * (v p.1 p.2 - u₀ p.1 p.2) ^ 2) = σ ^ 2 →
        (∫ p in Ω,
            Real.sqrt
              ((deriv (fun x => u x p.2) p.1) ^ 2 +
                (deriv (fun y => u p.1 y) p.2) ^ 2)) ≤
          ∫ p in Ω,
            Real.sqrt
              ((deriv (fun x => v x p.2) p.1) ^ 2 +
                (deriv (fun y => v p.1 y) p.2) ^ 2)

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
