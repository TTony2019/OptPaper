import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Filter
open scoped Topology ENNReal

namespace Paper2Lean.OsherSethian

/-- Auxiliary limit estimate for canonical partition variation, with a converging
upper bound. The proof uses `eVariationOn.lowerSemicontinuous_aux`. -/
lemma variation_le_of_pointwise_tendsto_of_tendsto_bound
    {A : Set ℝ} {fSeq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {cSeq : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hpointwise : ∀ x ∈ A, Tendsto (fun n => fSeq n x) atTop (𝓝 (f x)))
    (hceiling : Tendsto cSeq atTop (𝓝 c))
    (hbound : ∀ n, eVariationOn (fSeq n) A ≤ cSeq n)
    (hfinite : c < ⊤) :
    eVariationOn f A ≤ c := by
  by_contra h
  obtain ⟨v, hcv, hv⟩ := exists_between (lt_of_not_ge h)
  have hlow := eVariationOn.lowerSemicontinuous_aux hpointwise hv
  have hupp := hceiling.eventually_lt_const hcv
  obtain ⟨n, hn, hc⟩ := (hlow.and hupp).exists
  exact (not_lt_of_ge (hbound n)) (hc.trans hn)

/-- Restricted BV approximation bridge for real tangent-angle representatives
on `[0,S]` over `[0,T]`. Variation is Mathlib's canonical partition variation.

The supplied smooth family has an initial-time variation bound, pointwise
convergence including all spatial endpoints and time zero, and convergence of
its initial variations to the finite initial variation of the limit. The
conclusion transfers that bound to every limit slice. The C¹ hypothesis fixes
the approximation class; the limiting argument itself only needs convergence.

This restricted variant does not construct approximants, prove the curve PDE
estimate, identify variation with a curvature integral, or assert the complete
Kruz'kov extension cited by the paper. -/
theorem kruzkov_bv_variation_extension
    {S T : ℝ} (hS : 0 < S) (hT : 0 < T)
    (θ : ℝ → ℝ → ℝ) (θSeq : ℕ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ n, ∀ t ∈ Set.Icc 0 T,
      ContDiffOn ℝ 1 (θSeq n t) (Set.Icc 0 S))
    (hpointwise : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 S,
      Tendsto (fun n => θSeq n t s) atTop (𝓝 (θ t s)))
    (hinitial : eVariationOn (θ 0) (Set.Icc 0 S) < ⊤)
    (hstrict : Tendsto (fun n => eVariationOn (θSeq n 0) (Set.Icc 0 S))
      atTop (𝓝 (eVariationOn (θ 0) (Set.Icc 0 S))))
    (hestimate : ∀ n, ∀ t ∈ Set.Icc 0 T,
      eVariationOn (θSeq n t) (Set.Icc 0 S) ≤
        eVariationOn (θSeq n 0) (Set.Icc 0 S)) :
    ∀ t ∈ Set.Icc 0 T,
      eVariationOn (θ t) (Set.Icc 0 S) ≤ eVariationOn (θ 0) (Set.Icc 0 S) ∧
      eVariationOn (θ t) (Set.Icc 0 S) < ⊤ := by
  intro t ht
  have hle := variation_le_of_pointwise_tendsto_of_tendsto_bound
    (hpointwise t ht) hstrict (fun n => hestimate n t ht) hinitial
  exact ⟨hle, hle.trans_lt hinitial⟩

end Paper2Lean.OsherSethian
