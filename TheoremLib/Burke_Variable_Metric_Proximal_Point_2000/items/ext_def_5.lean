import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
namespace BurkeVariableMetric
open scoped InnerProductSpace
/-- Convex proximal and bundle objects used by Chen--Fukushima. -/
structure ChenFukushimaObjects (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E → EReal
  lam : ℝ
  lambda_pos : 0 < lam
  proper : ERealFunction.IsProper f
  p : E → E
  proximal_minimizer : ∀ z u, lam * f (p z) + (1 / 2 : ℝ) * ‖p z - z‖ ^ 2 ≤
    lam * f u + (1 / 2 : ℝ) * ‖u - z‖ ^ 2
  D : E → E
  displacement : ∀ z, D z = p z - z
  moreauValue : E → EReal
  moreau_value_eq : ∀ z, moreauValue z = lam * f (p z) + (1 / 2 : ℝ) * ‖p z - z‖ ^ 2
  bundleModel : ℕ → ℕ → E → EReal
  innerMinimizer : ℕ → ℕ → E
  outerPoint : ℕ → E
  subgradient : ℕ → ℕ → E
  bundle_subgradient : ∀ (k i : ℕ), innerMinimizer k i ∈ ERealFunction.dom f ∧
    ∀ u : E, f (innerMinimizer k i) +
      (↑⟪subgradient k i, u - innerMinimizer k i⟫_ℝ : EReal) ≤ f u
  bundle_model_eq : ∀ (k j : ℕ) (hj : 0 < j) (u : E),
    bundleModel k j u =
      (Finset.range j).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hj)) fun i =>
        f (innerMinimizer k i) +
          (↑⟪subgradient k i, u - innerMinimizer k i⟫_ℝ : EReal)
  inner_minimizes_bundle : ∀ (k j : ℕ), 0 < j → ∀ u : E,
    lam * bundleModel k j (innerMinimizer k j) +
    (1 / 2 : ℝ) * ‖innerMinimizer k j - outerPoint k‖ ^ 2 ≤
      lam * bundleModel k j u + (1 / 2 : ℝ) * ‖u - outerPoint k‖ ^ 2
  approximateProximal : ℕ → E
  w : ℕ → E
  chosen_inner_index : ℕ → ℕ
  chosen_inner_index_pos : ∀ k, 0 < chosen_inner_index k
  approximate_proximal_eq : ∀ k, approximateProximal k = innerMinimizer k (chosen_inner_index k)
  approximate_displacement : ∀ k, w k = approximateProximal k - outerPoint k
end BurkeVariableMetric
