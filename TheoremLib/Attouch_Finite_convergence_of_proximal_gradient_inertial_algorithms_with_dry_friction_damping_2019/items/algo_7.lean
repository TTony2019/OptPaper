import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_2
import Mathlib
namespace Attouch2019
/-- Variant Nesterov-velocity IPGDF update rule. -/
def IsIPGDFNVVariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ f : H → ℝ) (prox : ℝ → H → H) (grad : H → H) (h α : ℝ) (x : ℕ → H) : Prop :=
  IsProximalMap φ prox ∧
  ∀ (k : ℕ), k ≥ 1 →
    let c := (k : ℝ) / (k + α)
    let y := x k + (c / h) • (x k - x (k - 1))
    0 < h * c ∧ HasGradientAt f (grad y) y ∧
    x (k + 1) = x k + h • prox (h * c) (y - x k - (h * c) • grad y)
end Attouch2019
