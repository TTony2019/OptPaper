import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Set MeasureTheory
open scoped ENNReal

namespace OsherSethian1988

/-- The total variation of a real function on an interval.  Mathlib's
`eVariationOn` takes values in the extended nonnegative reals, so infinite
variation is represented without an auxiliary boundedness hypothesis. -/
noncomputable def intervalTotalVariation (v : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ :=
  eVariationOn v I

/-- The total variation is the supremum of the variation sums over finite
strictly increasing partitions whose points belong to the interval. -/
theorem intervalTotalVariation_eq_iSup_strictPartitions (v : ℝ → ℝ) (I : Set ℝ) :
    intervalTotalVariation v I =
      ⨆ p : (m : ℕ) ×
          {x : ℕ → ℝ // StrictMonoOn x (Iic m) ∧ ∀ i ∈ Iic m, x i ∈ I},
        ∑ i ∈ Finset.range p.1,
          edist (v (p.2.1 (i + 1))) (v (p.2.1 i)) := by
  exact eVariationOn.eVariationOn_eq_strictMonoOn v I

/-- A real function belongs to `BV(I)` exactly when its total variation on
`I` is finite. -/
def boundedVariationOnInterval (v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  intervalTotalVariation v I ≠ ∞

/-- The divergence of a vector field on the space-time plane. -/
noncomputable def spaceTimeDivergence (φ : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  ((fderiv ℝ φ z) (1, 0)).1 + ((fderiv ℝ φ z) (0, 1)).2

/-- Test vector fields used in the distributional definition of variation:
they are continuously differentiable, compactly supported in the interior of
the domain, and have pointwise norm at most one. -/
def IsDistributionalVariationTestField
    (Q : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧
    HasCompactSupport φ ∧
    Function.support φ ⊆ interior Q ∧
    ∀ z, ‖φ z‖ ≤ 1

/-- Distributional total variation on a planar domain.  This is the supremum
of `|∫ u div φ|` over compactly supported `C¹` vector fields bounded by one. -/
noncomputable def spaceTimeDistributionalVariation
    (u : ℝ × ℝ → ℝ) (Q : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  ⨆ φ : {φ : ℝ × ℝ → ℝ × ℝ // IsDistributionalVariationTestField Q φ},
    ENNReal.ofReal |∫ z in Q, u z * spaceTimeDivergence φ z|

/-- The space-time rectangle with spatial endpoints `x₀`, `x₁` and temporal
endpoints `t₀`, `t₁`. -/
def spaceTimeRectangle (x₀ x₁ t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  Icc x₀ x₁ ×ˢ Icc t₀ t₁

/-- A function is in `BV` on a nondegenerate space-time rectangle when it is
integrable there and its distributional total variation is finite. -/
def boundedVariationOnSpaceTimeRectangle
    (u : ℝ × ℝ → ℝ) (x₀ x₁ t₀ t₁ : ℝ) : Prop :=
  x₀ < x₁ ∧ t₀ < t₁ ∧
    IntegrableOn u (spaceTimeRectangle x₀ x₁ t₀ t₁) ∧
    spaceTimeDistributionalVariation u (spaceTimeRectangle x₀ x₁ t₀ t₁) ≠ ∞

end OsherSethian1988
