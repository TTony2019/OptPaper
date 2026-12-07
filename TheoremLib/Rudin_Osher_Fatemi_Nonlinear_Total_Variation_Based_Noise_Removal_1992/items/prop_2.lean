import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TheoremLib.Rudin_Osher_Fatemi_Nonlinear_Total_Variation_Based_Noise_Removal_1992.items.algo_1

namespace RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992

open MeasureTheory

namespace DynamicMultiplierPrerequisites

/-- Eliminate the time derivative at a steady state, then weight the equation
by the residual. The derivative comparison uses `HasDerivAt.unique`. -/
lemma stationary_weighting
    (Ω : Set (ℝ × ℝ)) (u₀ : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (lam t : ℝ)
    (hEvolutionEquation : ∀ p : ℝ × ℝ, p ∈ Ω →
      HasDerivAt (fun s : ℝ => u s p.1 p.2)
        (imageDivergence (normalizedImageSpatialGradient (u t)) p -
          lam * (u t p.1 p.2 - u₀ p.1 p.2)) t)
    (hSteady : ∀ p : ℝ × ℝ, p ∈ Ω →
      HasDerivAt (fun s : ℝ => u s p.1 p.2) 0 t) :
    ∀ p : ℝ × ℝ, p ∈ Ω →
      imageDivergence (normalizedImageSpatialGradient (u t)) p =
          lam * (u t p.1 p.2 - u₀ p.1 p.2) ∧
        (u t p.1 p.2 - u₀ p.1 p.2) *
            imageDivergence (normalizedImageSpatialGradient (u t)) p =
          lam * (u t p.1 p.2 - u₀ p.1 p.2) ^ 2 := by
  intro p hp
  have hDerivative := (hEvolutionEquation p hp).unique (hSteady p hp)
  have hEquation : imageDivergence (normalizedImageSpatialGradient (u t)) p =
      lam * (u t p.1 p.2 - u₀ p.1 p.2) := sub_eq_zero.mp hDerivative
  refine ⟨hEquation, ?_⟩
  rw [hEquation]
  ring

/-- The quadratic constraint gives the residual mass and a nonzero denominator.
The integral rescaling uses `MeasureTheory.integral_const_mul`. -/
lemma variance_mass
    (Ω : Set (ℝ × ℝ)) (u₀ v : ℝ → ℝ → ℝ) (σ : ℝ)
    (hConstraint : totalVariationConstraintSet Ω u₀ σ v) :
    (∫ p in Ω, (v p.1 p.2 - u₀ p.1 p.2) ^ 2) = 2 * σ ^ 2 ∧
      2 * σ ^ 2 ≠ 0 := by
  obtain ⟨hσ, _, hVariance⟩ := hConstraint
  rw [integral_const_mul] at hVariance
  constructor
  · linarith
  · positivity

/-- Integrate the weighted stationary equation. The existing APIs
`MeasureTheory.integral_congr_ae` and `MeasureTheory.integral_const_mul`
do not require integrability hypotheses for this identity. -/
lemma weighted_integral
    (Ω : Set (ℝ × ℝ)) (hΩ : MeasurableSet Ω)
    (f D : (ℝ × ℝ) → ℝ) (lam : ℝ)
    (hEquation : ∀ p : ℝ × ℝ, p ∈ Ω → D p = lam * f p) :
    (∫ p in Ω, f p * D p) = lam * ∫ p in Ω, (f p) ^ 2 := by
  calc
    (∫ p in Ω, f p * D p) = ∫ p in Ω, lam * (f p) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hΩ] with p hp
      rw [hEquation p hp]
      ring
    _ = lam * ∫ p in Ω, (f p) ^ 2 := integral_const_mul _ _

/-- The normalized-gradient algebra, including the zero-gradient case.
`Real.sq_sqrt` applies to the nonnegative sum of squares. -/
lemma normalized_algebra (g h : ℝ × ℝ) :
    let r := Real.sqrt (g.1 ^ 2 + g.2 ^ 2)
    (g.1 - h.1) * (g.1 / r) + (g.2 - h.2) * (g.2 / r) =
      r - (h.1 * g.1 + h.2 * g.2) / r := by
  dsimp only
  have hSquare := Real.sq_sqrt (show 0 ≤ g.1 ^ 2 + g.2 ^ 2 by positivity)
  by_cases hr : Real.sqrt (g.1 ^ 2 + g.2 ^ 2) = 0
  · simp [hr]
  · field_simp
    nlinarith [hSquare]

/-- Normalization preserves zero normal flux, including at a zero gradient. -/
lemma normalized_flux (g n : ℝ × ℝ)
    (hFlux : g.1 * n.1 + g.2 * n.2 = 0) :
    let r := Real.sqrt (g.1 ^ 2 + g.2 ^ 2)
    (g.1 / r) * n.1 + (g.2 / r) * n.2 = 0 := by
  dsimp only
  calc
    _ = (g.1 * n.1 + g.2 * n.2) / Real.sqrt (g.1 ^ 2 + g.2 ^ 2) := by ring
    _ = 0 := by rw [hFlux, zero_div]

private lemma coordinate_hasDerivAt
    {U : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 ∧
      HasDerivAt (fun y => f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 := by
  have hd := (hf.differentiableOn_one p hp).differentiableAt (hU.mem_nhds hp)
  constructor
  · exact hd.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  · exact hd.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

private lemma continuous_coordinate_derivatives
    {U : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun p => deriv (fun x => f (x, p.2)) p.1) U ∧
      ContinuousOn (fun p => deriv (fun y => f (p.1, y)) p.2) U := by
  have hc := hf.continuousOn_fderiv_of_isOpen hU (le_refl 1)
  constructor
  · apply (hc.clm_apply (continuousOn_const (c := (1, 0)))).congr
    intro p hp
    exact (coordinate_hasDerivAt hU hf hp).1.deriv
  · apply (hc.clm_apply (continuousOn_const (c := (0, 1)))).congr
    intro p hp
    exact (coordinate_hasDerivAt hU hf hp).2.deriv

/-- The product field `(v - w) F` is C¹, its coordinate divergence obeys
the product rule, and both summands and the divergence are integrable on the
bounded open domain. All regularity is assumed on a neighborhood of its closure.

The coordinate-calculus APIs are `ContDiffOn.differentiableOn_one`,
`HasDerivAt.sub`, and `HasDerivAt.mul`. Compact integrability uses the existing
`ContinuousOn.integrableOn_of_subset_isCompact`; no duplicate API is introduced. -/
lemma product_field_reduction
    (Ω U : Set (ℝ × ℝ)) (v w : ℝ → ℝ → ℝ)
    (F : (ℝ × ℝ) → (ℝ × ℝ))
    (hBounded : Bornology.IsBounded Ω) (hOpen : IsOpen Ω)
    (hUOpen : IsOpen U) (hClosure : closure Ω ⊆ U)
    (hv : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2) U)
    (hw : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) U)
    (hF : ContDiffOn ℝ 1 F U) :
    let H : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
      ((v p.1 p.2 - w p.1 p.2) * (F p).1,
        (v p.1 p.2 - w p.1 p.2) * (F p).2)
    let A : (ℝ × ℝ) → ℝ := fun p =>
      (v p.1 p.2 - w p.1 p.2) * imageDivergence F p
    let C : (ℝ × ℝ) → ℝ := fun p =>
      ((imageSpatialGradient v p).1 - (imageSpatialGradient w p).1) * (F p).1 +
        ((imageSpatialGradient v p).2 - (imageSpatialGradient w p).2) * (F p).2
    ContDiffOn ℝ 1 H U ∧
      (∀ p : ℝ × ℝ, p ∈ U → imageDivergence H p = A p + C p) ∧
      IntegrableOn A Ω ∧ IntegrableOn C Ω ∧ IntegrableOn (imageDivergence H) Ω := by
  let H : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
    ((v p.1 p.2 - w p.1 p.2) * (F p).1,
      (v p.1 p.2 - w p.1 p.2) * (F p).2)
  let A : (ℝ × ℝ) → ℝ := fun p =>
    (v p.1 p.2 - w p.1 p.2) * imageDivergence F p
  let C : (ℝ × ℝ) → ℝ := fun p =>
    ((imageSpatialGradient v p).1 - (imageSpatialGradient w p).1) * (F p).1 +
      ((imageSpatialGradient v p).2 - (imageSpatialGradient w p).2) * (F p).2
  change ContDiffOn ℝ 1 H U ∧
    (∀ p ∈ U, imageDivergence H p = A p + C p) ∧
    IntegrableOn A Ω ∧ IntegrableOn C Ω ∧ IntegrableOn (imageDivergence H) Ω
  have hH : ContDiffOn ℝ 1 H U :=
    ((hv.sub hw).mul hF.fst).prodMk ((hv.sub hw).mul hF.snd)
  have hvD := continuous_coordinate_derivatives hUOpen hv
  have hwD := continuous_coordinate_derivatives hUOpen hw
  have hFD₁ := (continuous_coordinate_derivatives hUOpen hF.fst).1
  have hFD₂ := (continuous_coordinate_derivatives hUOpen hF.snd).2
  have hAC : ContinuousOn A U :=
    (hv.continuousOn.sub hw.continuousOn).mul (hFD₁.add hFD₂)
  have hCC : ContinuousOn C U :=
    ((hvD.1.sub hwD.1).mul hF.continuousOn.fst).add
      ((hvD.2.sub hwD.2).mul hF.continuousOn.snd)
  have hDC : ContinuousOn (imageDivergence H) U :=
    (continuous_coordinate_derivatives hUOpen hH.fst).1.add
      (continuous_coordinate_derivatives hUOpen hH.snd).2
  have hInt : ∀ f : (ℝ × ℝ) → ℝ, ContinuousOn f U → IntegrableOn f Ω := by
    intro f hf
    exact (hf.mono hClosure).integrableOn_of_subset_isCompact
      hBounded.isCompact_closure hOpen.measurableSet subset_closure
      hBounded.measure_lt_top.ne
  refine ⟨hH, ?_, hInt A hAC, hInt C hCC, hInt _ hDC⟩
  intro p hp
  obtain ⟨hvx, hvy⟩ := coordinate_hasDerivAt hUOpen hv hp
  obtain ⟨hwx, hwy⟩ := coordinate_hasDerivAt hUOpen hw hp
  have hFx := (coordinate_hasDerivAt hUOpen hF.fst hp).1
  have hFy := (coordinate_hasDerivAt hUOpen hF.snd hp).2
  dsimp only [H, A, C, imageDivergence, imageSpatialGradient]
  have hdx := ((hvx.differentiableAt.hasDerivAt.sub
    hwx.differentiableAt.hasDerivAt).mul hFx.differentiableAt.hasDerivAt).deriv
  have hdy := ((hvy.differentiableAt.hasDerivAt.sub
    hwy.differentiableAt.hasDerivAt).mul hFy.differentiableAt.hasDerivAt).deriv
  dsimp only [Pi.mul_def, Pi.sub_def] at hdx hdy
  rw [hdx, hdy]
  ring

/-- Rectangle version of zero-flux Gauss–Green. The four edge conditions are
imposed on open edges; their endpoints have zero one-dimensional measure. The
intended proof applies `integral_divergence_prod_Icc_of_hasFDerivAt_of_le` on
the closed box and transfers its integral to the open box. -/
lemma rectangle_zero_flux_divergence
    (a₁ b₁ a₂ b₂ : ℝ) (H : (ℝ × ℝ) → (ℝ × ℝ))
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hRegularity : ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧
        closure (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) ⊆ U ∧
        ContDiffOn ℝ 1 H U)
    (hLeft : ∀ y ∈ Set.Ioo a₂ b₂, (H (a₁, y)).1 = 0)
    (hRight : ∀ y ∈ Set.Ioo a₂ b₂, (H (b₁, y)).1 = 0)
    (hBottom : ∀ x ∈ Set.Ioo a₁ b₁, (H (x, a₂)).2 = 0)
    (hTop : ∀ x ∈ Set.Ioo a₁ b₁, (H (x, b₂)).2 = 0) :
    (∫ p in (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂),
      imageDivergence H p) = 0 := by
  obtain ⟨U, hUOpen, hClosure, hH⟩ := hRegularity
  let f : (ℝ × ℝ) → ℝ := fun p => (H p).1
  let g : (ℝ × ℝ) → ℝ := fun p => (H p).2
  have hBox : Set.Icc (a₁, a₂) (b₁, b₂) ⊆ U := by
    have hc : Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂ ⊆ U := by
      simpa only [closure_prod_eq, closure_Ioo h₁.ne, closure_Ioo h₂.ne]
        using hClosure
    simpa only [Set.Icc_prod_Icc] using hc
  have hf : ContDiffOn ℝ 1 f U := hH.fst
  have hg : ContDiffOn ℝ 1 g U := hH.snd
  have hDerivF : ∀ p ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
      HasFDerivAt f (fderiv ℝ f p) p := by
    intro p hp
    exact (hf.differentiableOn_one p (hClosure (subset_closure hp))).differentiableAt
      (hUOpen.mem_nhds (hClosure (subset_closure hp))) |>.hasFDerivAt
  have hDerivG : ∀ p ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
      HasFDerivAt g (fderiv ℝ g p) p := by
    intro p hp
    exact (hg.differentiableOn_one p (hClosure (subset_closure hp))).differentiableAt
      (hUOpen.mem_nhds (hClosure (subset_closure hp))) |>.hasFDerivAt
  have hInt : IntegrableOn
      (fun p => fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1))
      (Set.Icc (a₁, a₂) (b₁, b₂)) := by
    have hc := (hf.continuousOn_fderiv_of_isOpen hUOpen (le_refl 1)).clm_apply
      (continuousOn_const (c := (1, 0))) |>.add
        ((hg.continuousOn_fderiv_of_isOpen hUOpen (le_refl 1)).clm_apply
          (continuousOn_const (c := (0, 1))))
    exact (hc.mono hBox).integrableOn_of_subset_isCompact
      isCompact_Icc (isClosed_Icc.measurableSet) (Set.Subset.rfl)
        isCompact_Icc.isBounded.measure_lt_top.ne
  have hDiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) (a₁, a₂) (b₁, b₂)
    ⟨h₁.le, h₂.le⟩ (hf.continuousOn.mono hBox) (hg.continuousOn.mono hBox)
    hDerivF hDerivG hInt
  have edgeIntegralZero (a b : ℝ) (hab : a < b) (k : ℝ → ℝ)
      (hk : ∀ x ∈ Set.Ioo a b, k x = 0) : (∫ x in a..b, k x) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume b] with x hxb hx
    rw [Set.uIoc_of_le hab.le] at hx
    exact hk x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hBoundary :
      (((∫ x in a₁..b₁, g (x, b₂)) - ∫ x in a₁..b₁, g (x, a₂)) +
          ∫ y in a₂..b₂, f (b₁, y)) - ∫ y in a₂..b₂, f (a₁, y) = 0 := by
    rw [edgeIntegralZero a₁ b₁ h₁ _ hTop,
      edgeIntegralZero a₁ b₁ h₁ _ hBottom,
      edgeIntegralZero a₂ b₂ h₂ _ hRight,
      edgeIntegralZero a₂ b₂ h₂ _ hLeft]
    ring
  have hClosed : (∫ p in Set.Icc (a₁, a₂) (b₁, b₂),
      imageDivergence H p) = 0 := by
    have hEq : ∀ p ∈ Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
        fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) =
          imageDivergence H p := by
      intro p hp
      have hpU := hClosure (subset_closure hp)
      rw [← (coordinate_hasDerivAt hUOpen hf hpU).1.deriv,
        ← (coordinate_hasDerivAt hUOpen hg hpU).2.deriv]
      rfl
    have hAE : (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ : Set (ℝ × ℝ))
        =ᵐ[volume] Set.Icc (a₁, a₂) (b₁, b₂) := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      simpa only [← Set.Icc_prod_Icc] using
        (Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))
          (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))))
    calc
      _ = ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂, imageDivergence H p :=
        (setIntegral_congr_set hAE).symm
      _ = ∫ p in Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂,
          fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
          with p hp
        exact (hEq p hp).symm
      _ = ∫ p in Set.Icc (a₁, a₂) (b₁, b₂),
          fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) :=
        setIntegral_congr_set hAE
      _ = 0 := hDiv.trans hBoundary
  exact (setIntegral_congr_set (by
    rw [Measure.volume_eq_prod ℝ ℝ]
    simpa only [← Set.Icc_prod_Icc] using
      (Measure.set_prod_ae_eq (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))
        (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))))).trans hClosed

/-- Green identity on a rectangle, using the zero-flux rectangle lemma for the
product field. The scalar images and vector field are C¹ near the closed box. -/
lemma green_identity
    (Ω : Set (ℝ × ℝ)) (v w : ℝ → ℝ → ℝ)
    (F : (ℝ × ℝ) → (ℝ × ℝ))
    (a₁ b₁ a₂ b₂ : ℝ) (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hRectangle : Ω = Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂)
    (hBounded : Bornology.IsBounded Ω) (hOpen : IsOpen Ω)
    (hRegularity : ∃ U : Set (ℝ × ℝ),
      IsOpen U ∧ closure Ω ⊆ U ∧
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ => v p.1 p.2) U ∧
        ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) U ∧
        ContDiffOn ℝ 1 F U)
    (hLeft : ∀ y ∈ Set.Ioo a₂ b₂, (F (a₁, y)).1 = 0)
    (hRight : ∀ y ∈ Set.Ioo a₂ b₂, (F (b₁, y)).1 = 0)
    (hBottom : ∀ x ∈ Set.Ioo a₁ b₁, (F (x, a₂)).2 = 0)
    (hTop : ∀ x ∈ Set.Ioo a₁ b₁, (F (x, b₂)).2 = 0) :
    (∫ p in Ω, (v p.1 p.2 - w p.1 p.2) * imageDivergence F p) =
      -(∫ p in Ω,
        ((imageSpatialGradient v p).1 - (imageSpatialGradient w p).1) * (F p).1 +
          ((imageSpatialGradient v p).2 - (imageSpatialGradient w p).2) * (F p).2) := by
  obtain ⟨U, hUOpen, hClosure, hv, hw, hF⟩ := hRegularity
  let H : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
    ((v p.1 p.2 - w p.1 p.2) * (F p).1,
      (v p.1 p.2 - w p.1 p.2) * (F p).2)
  let A : (ℝ × ℝ) → ℝ := fun p =>
    (v p.1 p.2 - w p.1 p.2) * imageDivergence F p
  let C : (ℝ × ℝ) → ℝ := fun p =>
    ((imageSpatialGradient v p).1 - (imageSpatialGradient w p).1) * (F p).1 +
      ((imageSpatialGradient v p).2 - (imageSpatialGradient w p).2) * (F p).2
  obtain ⟨hH, hProduct, hA, hC, _⟩ :=
    product_field_reduction Ω U v w F hBounded hOpen hUOpen hClosure hv hw hF
  have hZero : (∫ p in Ω, imageDivergence H p) = 0 :=
    hRectangle ▸ rectangle_zero_flux_divergence a₁ b₁ a₂ b₂ H h₁ h₂
      ⟨U, hUOpen, hRectangle ▸ hClosure, hH⟩
      (by intro y hy; exact mul_eq_zero_of_right _ (hLeft y hy))
      (by intro y hy; exact mul_eq_zero_of_right _ (hRight y hy))
      (by intro x hx; exact mul_eq_zero_of_right _ (hBottom x hx))
      (by intro x hx; exact mul_eq_zero_of_right _ (hTop x hx))
  have hAdd : (∫ p in Ω, imageDivergence H p) =
      (∫ p in Ω, A p) + ∫ p in Ω, C p := by
    calc
      _ = ∫ p in Ω, A p + C p := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hOpen.measurableSet] with p hp
        exact hProduct p (hClosure (subset_closure hp))
      _ = _ := integral_add hA hC
  change (∫ p in Ω, A p) = -(∫ p in Ω, C p)
  linarith

end DynamicMultiplierPrerequisites

/-- At a steady state on a rectangle, under spatial C¹ regularity near its
closure, the multiplier is given by formula (2.6). -/
theorem dynamicMultiplierCalculation
    (Ω : Set (ℝ × ℝ))
    (u₀ uClean n uInitial : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) (Λ : ℝ → ℝ) (σ t : ℝ)
    (outwardNormal : (ℝ × ℝ) → (ℝ × ℝ))
    (imageTopology : TopologicalSpace (Ω → ℝ))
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
    (hEvolutionEquation : ∀ p : ℝ × ℝ, p ∈ Ω →
      HasDerivAt (fun s : ℝ => u s p.1 p.2)
        (imageDivergence (normalizedImageSpatialGradient (u t)) p -
          Λ t * (u t p.1 p.2 - u₀ p.1 p.2)) t)
    (hOutwardNormal : ∀ p : ℝ × ℝ, p ∈ frontier Ω →
      (outwardNormal p).1 ^ 2 + (outwardNormal p).2 ^ 2 = 1 ∧
        ∃ r : ℝ, 0 < r ∧
          ∀ q : ℝ × ℝ, q ∈ Ω → dist q p < r →
            (outwardNormal p).1 * (q.1 - p.1) +
              (outwardNormal p).2 * (q.2 - p.2) ≤ 0)
    (hNeumann : ∀ p : ℝ × ℝ, p ∈ frontier Ω →
      let g := imageSpatialGradient (u t) p
      g.1 * (outwardNormal p).1 + g.2 * (outwardNormal p).2 = 0)
    (ht : 0 < t)
    (hSteady : ∀ p : ℝ × ℝ, p ∈ Ω →
      HasDerivAt (fun s : ℝ => u s p.1 p.2) 0 t) :
    Λ t = -(1 : ℝ) / (2 * σ ^ 2) *
      ∫ p in Ω,
        Real.sqrt
            ((deriv (fun x => u t x p.2) p.1) ^ 2 +
              (deriv (fun y => u t p.1 y) p.2) ^ 2) -
          ((deriv (fun x => u₀ x p.2) p.1) *
                (deriv (fun x => u t x p.2) p.1) +
              (deriv (fun y => u₀ p.1 y) p.2) *
                (deriv (fun y => u t p.1 y) p.2)) /
            Real.sqrt
              ((deriv (fun x => u t x p.2) p.1) ^ 2 +
                (deriv (fun y => u t p.1 y) p.2) ^ 2) := by
  let f : (ℝ × ℝ) → ℝ := fun p => u t p.1 p.2 - u₀ p.1 p.2
  let F := normalizedImageSpatialGradient (u t)
  let B : (ℝ × ℝ) → ℝ := fun p =>
    Real.sqrt ((imageSpatialGradient (u t) p).1 ^ 2 +
      (imageSpatialGradient (u t) p).2 ^ 2) -
      ((imageSpatialGradient u₀ p).1 * (imageSpatialGradient (u t) p).1 +
        (imageSpatialGradient u₀ p).2 * (imageSpatialGradient (u t) p).2) /
        Real.sqrt ((imageSpatialGradient (u t) p).1 ^ 2 +
          (imageSpatialGradient (u t) p).2 ^ 2)
  obtain ⟨hMass, hDenominator⟩ :=
    DynamicMultiplierPrerequisites.variance_mass Ω u₀ (u t) σ hConstraint
  have hStationary := DynamicMultiplierPrerequisites.stationary_weighting
    Ω u₀ u (Λ t) t hEvolutionEquation hSteady
  have hFlux : ∀ p : ℝ × ℝ, p ∈ frontier Ω →
      (F p).1 * (outwardNormal p).1 + (F p).2 * (outwardNormal p).2 = 0 := by
    intro p hp
    exact DynamicMultiplierPrerequisites.normalized_flux
      (imageSpatialGradient (u t) p) (outwardNormal p)
      (hNeumann p hp)
  have hMeasurable : MeasurableSet Ω := by
    rw [hRectangle]
    exact measurableSet_Ioo.prod measurableSet_Ioo
  have hWeighted : (∫ p in Ω, f p * imageDivergence F p) =
      Λ t * (2 * σ ^ 2) := by
    calc
      _ = Λ t * ∫ p in Ω, (f p) ^ 2 :=
        DynamicMultiplierPrerequisites.weighted_integral Ω hMeasurable f
          (imageDivergence F) (Λ t) (fun p hp => (hStationary p hp).1)
      _ = Λ t * (2 * σ ^ 2) := by rw [show (∫ p in Ω, (f p) ^ 2) =
          2 * σ ^ 2 from hMass]
  have hGreen : (∫ p in Ω, f p * imageDivergence F p) =
      -(∫ p in Ω,
        ((imageSpatialGradient (u t) p).1 - (imageSpatialGradient u₀ p).1) *
            (F p).1 +
          ((imageSpatialGradient (u t) p).2 - (imageSpatialGradient u₀ p).2) *
            (F p).2) := by
    have hBounded : Bornology.IsBounded Ω := by
      rw [hRectangle]
      exact (Metric.isBounded_Ioo a₁ b₁).prod (Metric.isBounded_Ioo a₂ b₂)
    have hOpen : IsOpen Ω := by
      rw [hRectangle]
      exact isOpen_Ioo.prod isOpen_Ioo
    exact DynamicMultiplierPrerequisites.green_identity Ω (u t) u₀ F
      a₁ b₁ a₂ b₂ hBounds₁ hBounds₂ hRectangle hBounded hOpen
      hRegularity hEdgeFlux.1 hEdgeFlux.2.1 hEdgeFlux.2.2.1 hEdgeFlux.2.2.2
  have hIntegrand : (∫ p in Ω,
        ((imageSpatialGradient (u t) p).1 - (imageSpatialGradient u₀ p).1) *
            (F p).1 +
          ((imageSpatialGradient (u t) p).2 - (imageSpatialGradient u₀ p).2) *
            (F p).2) = ∫ p in Ω, B p := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun p =>
      DynamicMultiplierPrerequisites.normalized_algebra
        (imageSpatialGradient (u t) p) (imageSpatialGradient u₀ p)
  have hRelation : Λ t * (2 * σ ^ 2) = -(∫ p in Ω, B p) := by
    rw [← hWeighted, hGreen, hIntegrand]
  change Λ t = -(1 : ℝ) / (2 * σ ^ 2) * ∫ p in Ω, B p
  calc
    Λ t = (-(∫ p in Ω, B p)) / (2 * σ ^ 2) :=
      (eq_div_iff hDenominator).2 hRelation
    _ = -(1 : ℝ) / (2 * σ ^ 2) * ∫ p in Ω, B p := by ring

end RudinOsherFatemiNonlinearTotalVariationBasedNoiseRemoval1992
