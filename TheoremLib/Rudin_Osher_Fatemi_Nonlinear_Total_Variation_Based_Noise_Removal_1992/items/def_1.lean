import Mathlib.Data.Real.Basic

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

/-- The additive-noise image model (2.1): on the image domain `Ω`, the observed
intensity `u₀` is the sum of the desired clean intensity `u` and noise `n`. -/
def ObservedCleanImageModel
    (Ω : Set (ℝ × ℝ)) (u₀ u n : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ Ω → u₀ x y = u x y + n x y

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
