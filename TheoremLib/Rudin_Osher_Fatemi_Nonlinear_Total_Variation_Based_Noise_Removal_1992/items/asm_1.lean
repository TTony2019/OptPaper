import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.def_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory

/-- The statistical assumptions on the additive noise used in Section 2.
The spatial statistics are computed with normalized Lebesgue measure on the
image domain `Ω`: the noise has mean zero and standard deviation the given
positive number `σ`. -/
def WhiteNoiseStatistics
    (Ω : Set (ℝ × ℝ)) (u₀ u n : ℝ → ℝ → ℝ) (σ : ℝ) : Prop :=
  let mean :=
    (volume Ω).toReal⁻¹ * ∫ p in Ω, n p.1 p.2
  ObservedCleanImageModel Ω u₀ u n ∧
    IntegrableOn (fun p : ℝ × ℝ => n p.1 p.2) Ω ∧
    IntegrableOn (fun p : ℝ × ℝ => (n p.1 p.2) ^ 2) Ω ∧
    mean = 0 ∧
    0 < σ ∧
    Real.sqrt
      ((volume Ω).toReal⁻¹ * ∫ p in Ω, (n p.1 p.2 - mean) ^ 2) = σ

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
