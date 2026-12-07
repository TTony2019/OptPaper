import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.def_3

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

/-- The spatial gradient of a scalar image, expressed through its two partial
derivatives. -/
noncomputable def imageSpatialGradient
    (u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun x => u x p.2) p.1, deriv (fun y => u p.1 y) p.2)

/-- The normalized spatial gradient occurring in the first variation of total
variation. -/
noncomputable def normalizedImageSpatialGradient
    (u : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let g := imageSpatialGradient u p
  let magnitude := Real.sqrt (g.1 ^ 2 + g.2 ^ 2)
  (g.1 / magnitude, g.2 / magnitude)

/-- The planar divergence of a vector field. -/
noncomputable def imageDivergence
    (F : (ℝ × ℝ) → (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => (F (x, p.2)).1) p.1 +
    deriv (fun y => (F (p.1, y)).2) p.2

/-- The Euler--Lagrange system (2.4) for fixed Lagrange multipliers `Λ₁` and
`Λ₂`.  The interior equation is imposed throughout `Ω`.  On the whole
boundary, `outwardNormal` is required to be the outward unit normal and the
corresponding normal derivative of `u` vanishes. -/
def eulerLagrangeEquations
    (Ω : Set (ℝ × ℝ)) (u₀ u : ℝ → ℝ → ℝ) (Λ₁ Λ₂ : ℝ)
    (outwardNormal : (ℝ × ℝ) → (ℝ × ℝ)) : Prop :=
  (∀ p : ℝ × ℝ, p ∈ Ω →
    -imageDivergence (normalizedImageSpatialGradient u) p - Λ₁ -
        Λ₂ * (u p.1 p.2 - u₀ p.1 p.2) = 0) ∧
  (∀ p : ℝ × ℝ, p ∈ frontier Ω →
    (outwardNormal p).1 ^ 2 + (outwardNormal p).2 ^ 2 = 1 ∧
      (∃ r : ℝ, 0 < r ∧
        ∀ q : ℝ × ℝ, q ∈ Ω → dist q p < r →
          (outwardNormal p).1 * (q.1 - p.1) +
              (outwardNormal p).2 * (q.2 - p.2) ≤ 0) ∧
      (let g := imageSpatialGradient u p
       g.1 * (outwardNormal p).1 + g.2 * (outwardNormal p).2 = 0))

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
