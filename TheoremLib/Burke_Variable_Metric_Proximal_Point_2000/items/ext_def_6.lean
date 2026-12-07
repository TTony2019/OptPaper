import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
namespace BurkeVariableMetric
/-- Termination criteria and rate parameters in the Chen--Fukushima method. -/
structure ChenFukushimaCriteria (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (data : ChenFukushimaObjects E) where
  delta : ℕ → ℝ
  rho : ℝ
  sigma : ℕ → ℝ
  innerPoint : ℕ → ℕ → E
  outerPoint : ℕ → E
  outer_point_eq : ∀ k, outerPoint k = data.outerPoint k
  inner_point_eq : ∀ k j, innerPoint k j = data.innerMinimizer k j
  /-- The first stopping test uses a finite objective value at the outer point. -/
  outer_in_domain : ∀ k, outerPoint k ∈ ERealFunction.dom data.f
  first_criterion : ∀ k, data.f (innerPoint k (data.chosen_inner_index k)) ≤ data.f (outerPoint k) -
    sigma k * (data.f (outerPoint k) - data.bundleModel k (data.chosen_inner_index k)
      (innerPoint k (data.chosen_inner_index k)))
  second_criterion : ∀ k, data.f (innerPoint k (data.chosen_inner_index k)) ≤
    data.bundleModel k (data.chosen_inner_index k) (innerPoint k (data.chosen_inner_index k)) +
      (delta k ^ 2 / (2 * data.lam)) * ‖innerPoint k (data.chosen_inner_index k) - outerPoint k‖ ^ 2
  H : ℕ → E →L[ℝ] E
  J : E →L[ℝ] E
  deltaBound : ℝ
  epsilonBar : ℝ
  beta : ℕ → ℝ
  /-- Real division extends the quotient by zero when the displacement vanishes. -/
  beta_eq : ∀ k, beta k =
    ‖(H k - (ContinuousLinearMap.id ℝ E + data.lam⁻¹ • J)) (data.w k)‖ / ‖data.w k‖
  delta_le_bound : ∀ k, delta k ≤ deltaBound
  delta_bound_lt : deltaBound < 1 / 2
  theorem_six_parameters : ∃ k0 : ℕ, ∀ k ≥ k0,
    epsilonBar + beta k + (1 + ‖J‖ / data.lam) * deltaBound ≤ rho * (1 - deltaBound)
end BurkeVariableMetric
