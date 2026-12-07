import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.prop_2
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.ext_thm_1

/-!
# Dynamic multiplier and gradient-projection interpretation

The paper's remark is:

"This gives us a dynamic value Λ(t), which appears to converge as t → ∞.
The theoretical justification for this approach comes from the fact that it
is merely the gradient-projection method of Rosen [14]."

Here "this" refers to computing the multiplier using (2.6) in the denoising
evolution (2.5), under the noise assumptions in `WhiteNoiseStatistics`.
The import of `prop_2` includes `asm_1` and `algo_1`; its declaration
`dynamicMultiplierCalculation` states the multiplier formula at steady state.

The definition `dynamicDenoisingMultiplier` below makes the dynamic value
explicit by evaluating the right-hand side of (2.6) on each image `u t`.
This is a definition of the proposed multiplier computation, not an assertion
that the steady-state identity holds along every evolution. The observational
and attributional parts of the remark remain text: "appears to converge"
does not supply a convergence theorem or its hypotheses. Declaring that a
finite limit exists using `Filter.Tendsto` would strengthen that observation.

The identification with Rosen's method is an attribution in the source.
The imported `rosenGradientProjectionMethod` gives a finite-dimensional
first-order projected direction. It does not specify Rosen's complete update
or restoration step, nor establish correspondence with this PDE.

There is also an interface gap for a mathematical statement about the dynamic
evolution: `ParabolicGradientDescentDenoisingEvolution` takes a scalar
multiplier, and `dynamicMultiplierCalculation` assumes that evolution with
the scalar value `Λ t`. These interfaces do not specify an evolution using
`Λ s` at each time `s`. They are preserved unchanged in this item.

The theorem scaffold below records a restricted, first-order consequence at
one feasible and regular time: the formula makes the velocity tangent to the
fidelity and mean constraints. It does not identify the complete evolution
with Rosen's method or assert convergence of the multiplier. The original
method-identification claim still requires an attributed specification of
Rosen's update and its applicability to this PDE.
-/

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory
open scoped InnerProductSpace

namespace DynamicProjectionPrerequisites

/-- Algebraic normalization of the printed half-weighted fidelity constraint. -/
lemma fidelity_normalization {S σ : ℝ}
    (hσ : 0 < σ) (hlevel : (1 / 2 : ℝ) * S = σ ^ 2) :
    S = 2 * σ ^ 2 ∧ 0 < S := by
  have hsq : 0 < σ ^ 2 := by positivity
  constructor <;> nlinarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The proposed tangent direction is orthogonal to the fidelity normal. -/
lemma tangent_residual_orthogonal (r d : H) (hr : r ≠ 0) :
    ⟪r, d - (⟪r, d⟫_ℝ / ⟪r, r⟫_ℝ) • r⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right,
    div_mul_cancel₀ _ (inner_self_ne_zero.mpr hr), sub_self]

/-- Pythagoras against any vector tangent to the fidelity constraint. -/
lemma tangent_pythagoras (r d z : H) (hr : r ≠ 0)
    (hz : ⟪r, z⟫_ℝ = 0) :
    let v := d - (⟪r, d⟫_ℝ / ⟪r, r⟫_ℝ) • r
    ‖d - z‖ ^ 2 = ‖d - v‖ ^ 2 + ‖v - z‖ ^ 2 := by
  dsimp only
  let v : H := d - (⟪r, d⟫_ℝ / ⟪r, r⟫_ℝ) • r
  change ‖d - z‖ ^ 2 = ‖d - v‖ ^ 2 + ‖v - z‖ ^ 2
  have hnormal : d - v = (⟪r, d⟫_ℝ / ⟪r, r⟫_ℝ) • r := by
    dsimp [v]
    abel
  have hcross : ⟪d - v, v - z⟫_ℝ = 0 := by
    rw [hnormal, real_inner_smul_left, inner_sub_right]
    have hv := tangent_residual_orthogonal r d hr
    change ⟪r, v⟫_ℝ = 0 at hv
    rw [hv, hz]
    ring
  have hdecomp : d - z = (d - v) + (v - z) := by abel
  calc
    ‖d - z‖ ^ 2 = ‖(d - v) + (v - z)‖ ^ 2 := by rw [← hdecomp]
    _ = _ := by rw [norm_add_sq_real, hcross]; ring

/-- The same correction preserves the linearized mean constraint. -/
lemma tangent_mean_orthogonal (e r d : H)
    (her : ⟪e, r⟫_ℝ = 0) (hed : ⟪e, d⟫_ℝ = 0) :
    ⟪e, d - (⟪r, d⟫_ℝ / ⟪r, r⟫_ℝ) • r⟫_ℝ = 0 := by
  simp [inner_sub_right, real_inner_smul_right, her, hed]

end DynamicProjectionPrerequisites

/-- The dynamic value obtained by applying the multiplier formula (2.6) to
the image at time `t`. The domain, observed image, and noise parameter are
those of the constrained denoising problem; in its intended application,
`WhiteNoiseStatistics` supplies the assumption `0 < sigma`.

The dependency `dynamicMultiplierCalculation` states (2.6) at steady state.
Here its right-hand side defines a time-dependent function, as described in
the remark. This definition alone asserts neither convergence nor an
identification of the evolution with Rosen's method. -/
noncomputable def dynamicDenoisingMultiplier
    (domain : Set (ℝ × ℝ)) (observed : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (sigma : ℝ) : ℝ → ℝ :=
  fun t => -(1 : ℝ) / (2 * sigma ^ 2) *
    ∫ p in domain,
      Real.sqrt
          ((deriv (fun x => u t x p.2) p.1) ^ 2 +
            (deriv (fun y => u t p.1 y) p.2) ^ 2) -
        ((deriv (fun x => observed x p.2) p.1) *
              (deriv (fun x => u t x p.2) p.1) +
            (deriv (fun y => observed p.1 y) p.2) *
              (deriv (fun y => u t p.1 y) p.2)) /
          Real.sqrt
            ((deriv (fun x => u t x p.2) p.1) ^ 2 +
              (deriv (fun y => u t p.1 y) p.2) ^ 2)

/-- At a feasible regular time, the multiplier in (2.6) makes the proposed
velocity tangent to the fidelity and mean constraints in the integrated sense.
This is a restricted first-order tangency statement, not a theorem about
Rosen's full algorithm or long-time convergence. -/
theorem dynamicMultiplierTangentAtFeasibleTime
    (Ω : Set (ℝ × ℝ)) (u₀ uClean n : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (σ t : ℝ)
    (a₁ b₁ a₂ b₂ : ℝ)
    (hBounds₁ : a₁ < b₁) (hBounds₂ : a₂ < b₂)
    (hRectangle : Ω = Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)
    (hRegularity : ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧ closure Ω ⊆ U ∧
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ => u t p.1 p.2) U ∧
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ => u₀ p.1 p.2) U ∧
        ContDiffOn ℝ 1 (normalizedImageSpatialGradient (u t)) U)
    (hEdgeFlux :
      (∀ y ∈ Set.Ioo a₂ b₂, (normalizedImageSpatialGradient (u t) (a₁, y)).1 = 0) ∧
      (∀ y ∈ Set.Ioo a₂ b₂, (normalizedImageSpatialGradient (u t) (b₁, y)).1 = 0) ∧
      (∀ x ∈ Set.Ioo a₁ b₁, (normalizedImageSpatialGradient (u t) (x, a₂)).2 = 0) ∧
      (∀ x ∈ Set.Ioo a₁ b₁, (normalizedImageSpatialGradient (u t) (x, b₂)).2 = 0))
    (hNoise : WhiteNoiseStatistics Ω u₀ uClean n σ)
    (hConstraint : totalVariationConstraintSet Ω u₀ σ (u t))
    (ht : 0 < t) :
    let F := normalizedImageSpatialGradient (u t)
    let lam := dynamicDenoisingMultiplier Ω u₀ u σ t
    (∫ p in Ω,
      (u t p.1 p.2 - u₀ p.1 p.2) *
        (imageDivergence F p - lam * (u t p.1 p.2 - u₀ p.1 p.2))) = 0 ∧
    (∫ p in Ω,
      imageDivergence F p - lam * (u t p.1 p.2 - u₀ p.1 p.2)) = 0 := by
  let f : (ℝ × ℝ) → ℝ := fun p => u t p.1 p.2 - u₀ p.1 p.2
  let F := normalizedImageSpatialGradient (u t)
  let lam := dynamicDenoisingMultiplier Ω u₀ u σ t
  let B : (ℝ × ℝ) → ℝ := fun p =>
    Real.sqrt ((imageSpatialGradient (u t) p).1 ^ 2 +
      (imageSpatialGradient (u t) p).2 ^ 2) -
      ((imageSpatialGradient u₀ p).1 * (imageSpatialGradient (u t) p).1 +
        (imageSpatialGradient u₀ p).2 * (imageSpatialGradient (u t) p).2) /
        Real.sqrt ((imageSpatialGradient (u t) p).1 ^ 2 +
          (imageSpatialGradient (u t) p).2 ^ 2)
  change (∫ p in Ω, f p * (imageDivergence F p - lam * f p)) = 0 ∧
    (∫ p in Ω, imageDivergence F p - lam * f p) = 0
  have hBounded : Bornology.IsBounded Ω := by
    rw [hRectangle]
    exact (Metric.isBounded_Ioo a₁ b₁).prod (Metric.isBounded_Ioo a₂ b₂)
  have hOpen : IsOpen Ω := by
    rw [hRectangle]
    exact isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨U, hUOpen, hClosure, hu, hu₀, hF⟩ := hRegularity
  have hInt (g : (ℝ × ℝ) → ℝ) (hg : ContinuousOn g U) : IntegrableOn g Ω :=
    (hg.mono hClosure).integrableOn_of_subset_isCompact
      hBounded.isCompact_closure hOpen.measurableSet subset_closure
      hBounded.measure_lt_top.ne
  have hIntU : IntegrableOn (fun p : ℝ × ℝ => u t p.1 p.2) Ω :=
    hInt _ hu.continuousOn
  have hIntU₀ : IntegrableOn (fun p : ℝ × ℝ => u₀ p.1 p.2) Ω :=
    hInt _ hu₀.continuousOn
  have hIntF : IntegrableOn f Ω := hInt _ (hu.continuousOn.sub hu₀.continuousOn)
  have hIntSq : IntegrableOn (fun p => (f p) ^ 2) Ω :=
    hInt _ ((hu.continuousOn.sub hu₀.continuousOn).pow 2)
  have hIntFD : IntegrableOn (fun p => f p * imageDivergence F p) Ω := by
    have h := DynamicMultiplierPrerequisites.product_field_reduction Ω U
      (u t) u₀ F hBounded hOpen hUOpen hClosure hu hu₀ hF
    exact h.2.2.1
  have hIntD : IntegrableOn (imageDivergence F) Ω := by
    have h := DynamicMultiplierPrerequisites.product_field_reduction Ω U
      (fun _ _ => 1) (fun _ _ => 0) F hBounded hOpen hUOpen hClosure
      contDiffOn_const contDiffOn_const hF
    simpa using h.2.2.1
  obtain ⟨hMass, hDenominator⟩ :=
    DynamicMultiplierPrerequisites.variance_mass Ω u₀ (u t) σ hConstraint
  have hGreen : (∫ p in Ω, f p * imageDivergence F p) =
      -(∫ p in Ω,
        ((imageSpatialGradient (u t) p).1 - (imageSpatialGradient u₀ p).1) *
            (F p).1 +
          ((imageSpatialGradient (u t) p).2 - (imageSpatialGradient u₀ p).2) *
            (F p).2) :=
    DynamicMultiplierPrerequisites.green_identity Ω (u t) u₀ F
      a₁ b₁ a₂ b₂ hBounds₁ hBounds₂ hRectangle hBounded hOpen
      ⟨U, hUOpen, hClosure, hu, hu₀, hF⟩
      hEdgeFlux.1 hEdgeFlux.2.1 hEdgeFlux.2.2.1 hEdgeFlux.2.2.2
  have hIntegrand : (∫ p in Ω,
        ((imageSpatialGradient (u t) p).1 - (imageSpatialGradient u₀ p).1) *
            (F p).1 +
          ((imageSpatialGradient (u t) p).2 - (imageSpatialGradient u₀ p).2) *
            (F p).2) = ∫ p in Ω, B p := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p =>
      DynamicMultiplierPrerequisites.normalized_algebra
        (imageSpatialGradient (u t) p) (imageSpatialGradient u₀ p)
  have hLam : lam * (2 * σ ^ 2) = -(∫ p in Ω, B p) := by
    change (-(1 : ℝ) / (2 * σ ^ 2) * ∫ p in Ω, B p) * (2 * σ ^ 2) = _
    have hσ : σ ≠ 0 := ne_of_gt hConstraint.1
    field_simp [hDenominator, hσ]
  have hCoeff : (∫ p in Ω, f p * imageDivergence F p) =
      lam * ∫ p in Ω, (f p) ^ 2 := by
    rw [hGreen, hIntegrand, hMass]
    exact hLam.symm
  have hZeroDiv : (∫ p in Ω, imageDivergence F p) = 0 := by
    rw [hRectangle]
    exact DynamicMultiplierPrerequisites.rectangle_zero_flux_divergence
      a₁ b₁ a₂ b₂ F hBounds₁ hBounds₂
      ⟨U, hUOpen, hRectangle ▸ hClosure, hF⟩
      hEdgeFlux.1 hEdgeFlux.2.1 hEdgeFlux.2.2.1 hEdgeFlux.2.2.2
  have hMean : (∫ p in Ω, f p) = 0 := by
    change (∫ p in Ω, u t p.1 p.2 - u₀ p.1 p.2) = 0
    rw [integral_sub hIntU hIntU₀]
    exact sub_eq_zero.mpr hConstraint.2.1
  constructor
  · calc
      (∫ p in Ω, f p * (imageDivergence F p - lam * f p)) =
          ∫ p in Ω, f p * imageDivergence F p - lam * (f p) ^ 2 := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun p => by ring
      _ = (∫ p in Ω, f p * imageDivergence F p) -
          lam * ∫ p in Ω, (f p) ^ 2 := by
            rw [integral_sub hIntFD (hIntSq.const_mul lam), integral_const_mul]
      _ = 0 := sub_eq_zero.mpr hCoeff
  · calc
      (∫ p in Ω, imageDivergence F p - lam * f p) =
          (∫ p in Ω, imageDivergence F p) - lam * ∫ p in Ω, f p := by
            rw [integral_sub hIntD (hIntF.const_mul lam), integral_const_mul]
      _ = 0 := by rw [hZeroDiv, hMean, mul_zero, sub_zero]

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
