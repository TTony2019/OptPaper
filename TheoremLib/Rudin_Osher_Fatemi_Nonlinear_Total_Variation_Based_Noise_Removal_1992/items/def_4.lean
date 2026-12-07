import Mathlib
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.def_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

/-- The signal-to-noise ratio (3.1): the centered energy of a clean image `u`
divided by the energy of its additive noise `n`, where `uBar` is the mean of
all signal pixels. -/
noncomputable def signalToNoiseRatio
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (u n : ι → κ → ℝ) : ℝ :=
  let uBar :=
    (∑ i, ∑ j, u i j) /
      ((Fintype.card ι * Fintype.card κ : ℕ) : ℝ)
  (∑ i, ∑ j, (u i j - uBar) ^ 2) /
    (∑ i, ∑ j, (n i j) ^ 2)

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
