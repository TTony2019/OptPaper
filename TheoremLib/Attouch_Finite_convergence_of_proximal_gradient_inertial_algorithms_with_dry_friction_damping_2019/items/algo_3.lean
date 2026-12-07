import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_2
import Mathlib
namespace Attouch2019
/-- Perturbed IPGDF update rule. -/
def IsIPGDFPerturbed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ f : H → ℝ) (prox : ℝ → H → H) (grad : H → H) (e : ℕ → H) (h γ : ℝ) (x : ℕ → H) : Prop :=
  IsProximalMap φ prox ∧
  0 < h / (1 + h * γ) ∧
  ∀ (k : ℕ), k ≥ 1 →
    HasGradientAt f (grad (x k)) (x k) ∧
    x (k + 1) = x k + h • prox (h / (1 + h * γ))
    ((h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - (h / (1 + h * γ)) • grad (x k) + (h / (1 + h * γ)) • e k)
end Attouch2019
