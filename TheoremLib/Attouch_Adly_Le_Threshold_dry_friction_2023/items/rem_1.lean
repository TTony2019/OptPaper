import Foundation.Analysis.Sequences
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_6

/-! Remark 4.1. Weighted summability implies vanishing, and reciprocal scalar
errors show that the implication is strict. Vanishing is sufficient for the
convergence conclusions of Theorem 4.2 under its other hypotheses. -/

recall summable_weighted_norm_tendsto_zero

/-- The reciprocal error vanishes, even though its weighted series diverges. -/
theorem rem_1_inverse_error :
    (∀ k : ℕ, 1 ≤ k → ‖(k : ℝ)⁻¹‖ = 1 / (k : ℝ)) ∧
    Filter.Tendsto (fun k : ℕ => ‖(k : ℝ)⁻¹‖) Filter.atTop (nhds 0) ∧
    ¬ Summable (fun k : ℕ => (k : ℝ) * ‖(k : ℝ)⁻¹‖) := by
  have hnorm (k : ℕ) : ‖(k : ℝ)⁻¹‖ = (k : ℝ)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨fun k _ => (hnorm k).trans (one_div _).symm, ?_, ?_⟩
  · simpa only [hnorm] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · intro hsum
    have hweighted : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * ‖(k : ℝ)⁻¹‖ = 1 := by
      filter_upwards [Filter.eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
      rw [hnorm, mul_inv_cancel₀ hkpos.ne']
    exact zero_ne_one
      (tendsto_nhds_unique_of_eventuallyEq hsum.tendsto_atTop_zero tendsto_const_nhds hweighted)

/-- The convex and bounded finite-dimensional KL convergence cases for
IPAHDD-C1-pert require only vanishing norms of the errors. -/
theorem rem_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y e : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ)
    (L r h γ β : ℝ) (hL : HasDifferentiableLipschitzGradient f L grad) (hLpos : 0 < L)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ v : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) v (prox v))
    (he : Filter.Tendsto (fun k => ‖e k‖) Filter.atTop (nhds 0))
    (hgen : ∀ k : ℕ, 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
          (h / (1 + γ * h)) • e k)) :
    ((ConvexOn ℝ Set.univ f ∧ ∃ xmin, ∀ z, f xmin ≤ f z) →
      ∃ xlim, (∀ z, f xlim ≤ f z) ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k))
        Filter.atTop (nhds (toWeakSpace ℝ H xlim))) ∧
    (∀ [FiniteDimensional ℝ H], HasKLProperty f grad →
      Bornology.IsBounded (Set.range x) → ∃ xLim : H,
      Filter.Tendsto x Filter.atTop (nhds xLim) ∧ IsCriticalPoint grad xLim) :=
  (thm_6 x y e f grad prox φ L r h γ β hL hLpos hdf hr hbdd hparams hlam hprox he hgen).2.2.2
