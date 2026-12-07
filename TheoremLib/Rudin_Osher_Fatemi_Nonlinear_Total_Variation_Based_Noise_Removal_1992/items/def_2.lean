import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.def_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory

/-- The two-dimensional Laplacian `u_xx + u_yy` used in (2.2a). -/
noncomputable def imageLaplacian (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x' => deriv (fun x'' => u x'' y) x') x +
    deriv (fun y' => deriv (fun y'' => u x y'') y') y

/-- The least-squares bending energy in (2.2a), integrated over the image domain. -/
noncomputable def classicalLeastSquaresEnergy
    (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ p in Ω, imageLaplacian u p.1 p.2 ^ 2 ∂volume

/-- The prescribed mean and squared-deviation constraints (2.2b-c). -/
def satisfiesClassicalLeastSquaresConstraints
    (Ω : Set (ℝ × ℝ)) (u₀ u : ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  (∫ p in Ω, u p.1 p.2 ∂volume) = (∫ p in Ω, u₀ p.1 p.2 ∂volume) ∧
    (∫ p in Ω, (u p.1 p.2 - u₀ p.1 p.2) ^ 2 ∂volume) = σ ^ 2

/-- The Phillips-Twomey constrained least-squares problem (2.2): among images
with the observed mean and prescribed squared `L²` deviation from `u₀`, the
clean image `u` minimizes the integral of `(u_xx + u_yy)²`. -/
def ClassicalConstrainedLeastSquaresMinimizer
    (Ω : Set (ℝ × ℝ)) (u₀ u : ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  satisfiesClassicalLeastSquaresConstraints Ω u₀ u σ ∧
    ∀ v : ℝ → ℝ → ℝ,
      satisfiesClassicalLeastSquaresConstraints Ω u₀ v σ →
        classicalLeastSquaresEnergy Ω u ≤ classicalLeastSquaresEnergy Ω v

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
