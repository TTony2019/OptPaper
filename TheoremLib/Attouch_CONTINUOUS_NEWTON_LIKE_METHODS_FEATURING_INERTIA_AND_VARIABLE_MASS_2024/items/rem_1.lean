import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.thm_1

namespace AttouchContinuousNewton

/-- The rigorous smooth part of Remark 2.2: the momentum formulation needs no
Lipschitz Hessian and no global Lipschitz bound on the gradient. A nonsmooth
extension is only suggested in the paper and is not asserted here. -/
theorem first_order_reformulation_supports_nonsmooth_extension
    (f : ℝ → ℝ) (grad α ε : ℝ → ℝ) (β : ℝ) (x₀ v₀ : ℝ)
    (hA : Assumption1 f grad α ε) (hβ : 0 < β) :
    ∃ q : ℝ → ℝ × ℝ,
      q 0 = (x₀, ε 0 * v₀ + β * grad x₀) ∧
      deriv (fun t => (q t).1) 0 = v₀ ∧ NewtonMomentumEquation grad ε α β q ∧
      ∀ w : ℝ → ℝ × ℝ, w 0 = (x₀, ε 0 * v₀ + β * grad x₀) →
        NewtonMomentumEquation grad ε α β w → ∀ t, 0 ≤ t → w t = q t :=
  theorem_2_1_global_solution f grad α ε β x₀ v₀ hA hβ

end AttouchContinuousNewton
