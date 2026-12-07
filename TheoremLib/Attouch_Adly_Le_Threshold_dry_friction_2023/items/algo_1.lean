import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2
import Mathlib.Analysis.Calculus.Gradient.Basic

open scoped Gradient

/-- IPAHDD-C1 with freely initialized `x 0` and `x 1`. The recurrence uses `k + 1`
as the paper's update index. -/
def algo_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (f φ : H → ℝ)
    (_hf : Differentiable ℝ f) (hφ : φ.toEReal ∈ Γ₀(H))
    (h γ β : ℝ) (hstep : 0 < h / (1 + γ * h)) : Prop :=
  let prox := ERealFunction.scaledProximityOperator φ.toEReal hφ ⟨h / (1 + γ * h), hstep⟩
  ∀ k : ℕ,
    y (k + 1) = h⁻¹ • (x (k + 1) - x k) + β • (∇ f) (x k) ∧
    x (k + 2) = x (k + 1) - (β * h) • (∇ f) (x (k + 1)) + h • prox
      ((1 + γ * h)⁻¹ • y (k + 1) + (((γ * β - 1) * h) / (1 + γ * h)) •
        (∇ f) (x (k + 1)))
