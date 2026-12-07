import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.prop_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory

/-- An image approached by the evolution at large times, relative to a chosen
topology on images over `Ω`.  No independent denoising criterion is imposed:
being such a limit is precisely what makes the image the denoised output of
this evolution. -/
def DenoisedEvolutionLimit
    (Ω : Set (ℝ × ℝ)) (imageTopology : TopologicalSpace (Ω → ℝ))
    (u : ℝ → ℝ → ℝ → ℝ) : Type :=
  letI := imageTopology
  { uDenoised : Ω → ℝ //
    Filter.Tendsto (fun t p => u t p.val.1 p.val.2) Filter.atTop
      (nhds uDenoised) }

/-- The parabolic gradient-descent denoising evolution (2.5).

The time-dependent image satisfies the total-variation gradient-flow equation
for positive time, starts from the prescribed image `uInitial`, and has zero
derivative along the outward unit normal on the boundary.  Its mean is
preserved whenever the initial and observed images have the same mean.  In the
chosen topology on images over `Ω`, the evolution approaches a denoised image
at large times. -/
structure ParabolicGradientDescentDenoisingEvolution
    (Ω : Set (ℝ × ℝ)) (u₀ uInitial : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (Λ : ℝ)
    (outwardNormal : (ℝ × ℝ) → (ℝ × ℝ))
    (imageTopology : TopologicalSpace (Ω → ℝ)) : Prop where
  evolution_equation :
    ∀ t : ℝ, 0 < t → ∀ p : ℝ × ℝ, p ∈ Ω →
      HasDerivAt (fun s : ℝ => u s p.1 p.2)
        (imageDivergence (normalizedImageSpatialGradient (u t)) p -
          Λ * (u t p.1 p.2 - u₀ p.1 p.2)) t
  initial_condition :
    ∀ p : ℝ × ℝ, p ∈ Ω → u 0 p.1 p.2 = uInitial p.1 p.2
  outward_unit_normal :
    ∀ p : ℝ × ℝ, p ∈ frontier Ω →
      (outwardNormal p).1 ^ 2 + (outwardNormal p).2 ^ 2 = 1 ∧
        ∃ r : ℝ, 0 < r ∧
          ∀ q : ℝ × ℝ, q ∈ Ω → dist q p < r →
            (outwardNormal p).1 * (q.1 - p.1) +
                (outwardNormal p).2 * (q.2 - p.2) ≤ 0
  neumann_boundary_condition :
    ∀ t : ℝ, 0 < t → ∀ p : ℝ × ℝ, p ∈ frontier Ω →
      let g := imageSpatialGradient (u t) p
      g.1 * (outwardNormal p).1 + g.2 * (outwardNormal p).2 = 0
  mean_preservation :
    (∫ p in Ω, uInitial p.1 p.2) = (∫ p in Ω, u₀ p.1 p.2) →
      ∀ t : ℝ, 0 ≤ t →
        (∫ p in Ω, u t p.1 p.2) = (∫ p in Ω, u₀ p.1 p.2)
  approaches_denoised_image :
    Nonempty (DenoisedEvolutionLimit Ω imageTopology u)

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
