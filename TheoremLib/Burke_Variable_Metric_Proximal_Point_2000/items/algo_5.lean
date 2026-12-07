import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_6
namespace BurkeVariableMetric
open scoped InnerProductSpace

/-- The Chen--Fukushima run data used by Step 3, with each bundle ending at
its accepted index. -/
structure ChenFukushimaAcceptedRun (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  f : E → EReal
  proper : ERealFunction.IsProper f
  convex_epigraph : Convex ℝ (ERealFunction.epigraph f)
  lam : ℝ
  lambda_pos : 0 < lam
  z : ℕ → E
  w : ℕ → E
  H : ℕ → E →L[ℝ] E
  sigma : ℝ
  gamma : ℝ
  rho : ℝ
  parameters : sigma ∈ Set.Ioo 0 1 ∧ gamma ∈ Set.Ioo 0 1 ∧ rho ∈ Set.Ioo 0 1
  M : ℝ
  initial_ceiling : f (z 0) ≤ (M : EReal)
  sigmaK : ℕ → ℝ
  sigma_bounds : ∀ k, sigma < sigmaK k ∧ sigmaK k < 1
  acceptedIndex : ℕ → ℕ
  accepted_index_pos : ∀ k, 0 < acceptedIndex k
  innerPoint : ∀ k, Fin (acceptedIndex k + 1) → E
  subgradient : ∀ k, Fin (acceptedIndex k) → E
  cut_support : ∀ k (i : Fin (acceptedIndex k)),
    innerPoint k i.castSucc ∈ ERealFunction.dom f ∧
      ∀ u, f (innerPoint k i.castSucc) +
        (↑⟪subgradient k i, u - innerPoint k i.castSucc⟫_ℝ : EReal) ≤ f u
  bundleModel : ℕ → ℕ → E → EReal
  bundle_model_eq : ∀ k j (hj : 0 < j) (hle : j ≤ acceptedIndex k) u,
    bundleModel k j u =
      (Finset.univ : Finset (Fin j)).sup' ⟨⟨0, hj⟩, Finset.mem_univ _⟩ fun i =>
        f (innerPoint k (i.castLE hle).castSucc) +
          (↑⟪subgradient k (i.castLE hle), u - innerPoint k (i.castLE hle).castSucc⟫_ℝ : EReal)
  inner_minimizes_bundle : ∀ k j, 0 < j → ∀ hle : j ≤ acceptedIndex k, ∀ u,
    let v := innerPoint k ⟨j, Nat.lt_succ_of_le hle⟩
    lam * bundleModel k j v + (1 / 2 : ℝ) * ‖v - z k‖ ^ 2 ≤
      lam * bundleModel k j u + (1 / 2 : ℝ) * ‖u - z k‖ ^ 2
  pA : ℕ → E
  accepted_point : ∀ k, pA k = innerPoint k (Fin.last (acceptedIndex k))
  inner_stopping : ∀ k, f (pA k) ≤ f (z k) - sigmaK k *
    (f (z k) - bundleModel k (acceptedIndex k) (pA k))
  approximate_displacement : ∀ k, w k = pA k - z k
  symmetric_positive_definite : ∀ k x y, ⟪H k x, y⟫_ℝ = ⟪x, H k y⟫_ℝ ∧
    (x ≠ 0 → 0 < ⟪x, H k x⟫_ℝ)
  tau : ℕ → ℝ
  eta : ℕ → ℝ
  eta_initial : eta 1 = ‖w 0‖
  m : ℕ → ℕ
  unit_step : ∀ k, 0 < k → ‖w k‖ ≤ rho * eta k →
    f (pA k + (H k (w k) - w k)) ≤ (M : EReal) →
    tau k = 1 ∧ eta (k + 1) = ‖w k‖
  failed_unit_step : ∀ k, 0 < k →
    ¬ (‖w k‖ ≤ rho * eta k ∧ f (pA k + (H k (w k) - w k)) ≤ (M : EReal)) →
    eta (k + 1) = eta k
  backtracking : ∀ k,
    (k = 0 ∨ ¬ (‖w k‖ ≤ rho * eta k ∧ f (pA k + (H k (w k) - w k)) ≤ (M : EReal))) →
    tau k = gamma ^ (m k) ∧
    f (pA k + gamma ^ (m k) • (H k (w k) - w k)) ≤
      f (z k) - ((gamma ^ (m k) * sigma / lam * ‖w k‖ ^ 2 : ℝ) : EReal) ∧
    ∀ q : ℕ, q < m k → ¬ f (pA k + gamma ^ q • (H k (w k) - w k)) ≤
      f (z k) - ((gamma ^ q * sigma / lam * ‖w k‖ ^ 2 : ℝ) : EReal)
  update : ∀ k, z (k + 1) = pA k + (tau k) • (H k (w k) - w k)

/-- BFGS candidate update and safeguard for Step 3 of a Chen--Fukushima run. -/
structure ChenFukushimaBFGSStep (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (alg : ChenFukushimaAcceptedRun E) where
  epsilon : ℝ
  epsilon_range : 0 < epsilon ∧ epsilon < alg.rho / 10
  hatH : ℕ → E →L[ℝ] E
  initial_identity : ∀ x, alg.H 0 x = x ∧ hatH 0 x = x
  bfgs_update : ∀ k x,
    let y := alg.w k - alg.w (k + 1)
    let s := alg.z (k + 1) - alg.z k
    if ⟪y, s⟫_ℝ > 0 then
      hatH (k + 1) x = hatH k x
        + (⟪s, x⟫_ℝ / ⟪y, s⟫_ℝ) • (s - hatH k y)
        + (⟪s - hatH k y, x⟫_ℝ / ⟪y, s⟫_ℝ) • s
        - ((⟪s - hatH k y, y⟫_ℝ * ⟪s, x⟫_ℝ) / ⟪y, s⟫_ℝ ^ 2) • s
    else hatH (k + 1) x = hatH k x
  safeguarded_update : ∀ k x,
    let wnext := alg.w (k + 1)
    if ‖wnext - hatH (k + 1) wnext‖ ≤ ((alg.rho - epsilon) / 2) * ‖wnext‖ then
      alg.H (k + 1) x = hatH (k + 1) x
    else alg.H (k + 1) x = x
end BurkeVariableMetric
