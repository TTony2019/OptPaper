import Mathlib
import Foundation.SetValued.Monotone
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_2

namespace Guler1991

theorem monotone_norm_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H) (hA : A.IsMonotone) (ρ : ℝ) (hρ : 0 < ρ)
    {x₁ x₂ y₁ y₂ : H} (hy₁ : y₁ ∈ A x₁) (hy₂ : y₂ ∈ A x₂) :
    ‖x₁ - x₂‖ ≤ ‖x₁ - x₂ + ρ • (y₁ - y₂)‖ := by
  have hmono : 0 ≤ inner ℝ (y₁ - y₂) (x₁ - x₂) := hA y₁ hy₁ y₂ hy₂
  have hcross : 0 ≤ inner ℝ (x₁ - x₂) (ρ • (y₁ - y₂)) := by
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonneg hρ.le hmono
  have hsquare := norm_add_sq_real (x₁ - x₂) (ρ • (y₁ - y₂))
  have hcross2 : 0 ≤ 2 * inner ℝ (x₁ - x₂) (ρ • (y₁ - y₂)) := by
    exact mul_nonneg (by norm_num) hcross
  have hsq : 0 ≤ ‖ρ • (y₁ - y₂)‖ ^ 2 := sq_nonneg _
  have hsquared : ‖x₁ - x₂‖ ^ 2 ≤ ‖x₁ - x₂ + ρ • (y₁ - y₂)‖ ^ 2 := by
    rw [norm_add_sq_real]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquared

end Guler1991
