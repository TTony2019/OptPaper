import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_2
import Mathlib
namespace Attouch2019
/-- Inertial proximal-proximal dry-friction update rule. -/
def IsIPPDF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (f : H → EReal) (proxφ proxf : ℝ → H → H) (h γ lam : ℝ) (x : ℕ → H) : Prop :=
  IsProximalMap φ proxφ ∧
  (∀ μ z, 0 < μ → IsExtendedProximalPoint f μ z (proxf μ z)) ∧
  0 < h / (1 + h * γ) ∧ 0 < lam ∧
  ∀ (k : ℕ), k ≥ 1 →
    x (k + 1) = x k + h • proxφ (h / (1 + h * γ))
    ((h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - (h / (lam * (1 + h * γ))) • (x k - proxf lam (x k)))
end Attouch2019
