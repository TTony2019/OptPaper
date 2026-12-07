import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_6
namespace BurkeVariableMetric
open scoped InnerProductSpace
/-- State of the Chen--Fukushima proximal quasi-Newton algorithm. -/
structure ChenFukushimaAlgorithm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (data : ChenFukushimaObjects E) where
  z : ℕ → E
  w : ℕ → E
  pA : ℕ → E
  H : ℕ → E →L[ℝ] E
  tau : ℕ → ℝ
  sigma : ℝ
  gamma : ℝ
  rho : ℝ
  parameters : sigma ∈ Set.Ioo 0 1 ∧ gamma ∈ Set.Ioo 0 1 ∧ rho ∈ Set.Ioo 0 1
  M : ℝ
  M_large_enough : data.f (z 0) ≤ (M : EReal)
  sigmaK : ℕ → ℝ
  sigma_bounds : ∀ k, sigma < sigmaK k ∧ sigmaK k < 1
  eta : ℕ → ℝ
  eta_initial : eta 1 = ‖w 0‖
  m : ℕ → ℕ
  approximate_proximal : ∀ k, pA k = data.approximateProximal k
  outer_point : ∀ k, z k = data.outerPoint k
  approximate_displacement : ∀ k, w k = pA k - z k
  symmetric_positive_definite : ∀ (k : ℕ) (x y : E), ⟪H k x, y⟫_ℝ = ⟪x, H k y⟫_ℝ ∧ (x ≠ 0 → 0 < ⟪x, H k x⟫_ℝ)
  inner_stopping : ∀ k, data.f (pA k) ≤ data.f (z k) - sigmaK k *
    (data.f (z k) - data.bundleModel k (data.chosen_inner_index k) (pA k))
  unit_step : ∀ k, 0 < k → ‖w k‖ ≤ rho * eta k →
      data.f (pA k + (H k (w k) - w k)) ≤ (M : EReal) →
      tau k = 1 ∧ eta (k + 1) = ‖w k‖
  failed_unit_step : ∀ k, 0 < k →
    ¬ (‖w k‖ ≤ rho * eta k ∧ data.f (pA k + (H k (w k) - w k)) ≤ (M : EReal)) →
    eta (k + 1) = eta k
  backtracking : ∀ k,
    (k = 0 ∨
      ¬ (‖w k‖ ≤ rho * eta k ∧ data.f (pA k + (H k (w k) - w k)) ≤ (M : EReal))) →
    tau k = gamma ^ (m k) ∧
    data.f (pA k + gamma ^ (m k) • (H k (w k) - w k)) ≤
      data.f (z k) - ((gamma ^ (m k) * sigma / data.lam * ‖w k‖ ^ 2 : ℝ) : EReal) ∧
    ∀ q : ℕ, q < m k → ¬ data.f (pA k + gamma ^ q • (H k (w k) - w k)) ≤
      data.f (z k) - ((gamma ^ q * sigma / data.lam * ‖w k‖ ^ 2 : ℝ) : EReal)
  update : ∀ k, z (k + 1) = pA k + (tau k) • (H k (w k) - w k)
end BurkeVariableMetric
