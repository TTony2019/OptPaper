import Mathlib
import Foundation.SetValued.Monotone
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_3
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_2

namespace Guler1991

theorem monotone_two_parameter_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H) (hA : A.IsMonotone) (ρ μ : ℝ) (hρ : 0 ≤ ρ) (hμ : 0 ≤ μ)
    {x₁ x₂ y₁ y₂ : H} (hy₁ : y₁ ∈ A x₁) (hy₂ : y₂ ∈ A x₂) :
    (ρ + μ) * ‖x₁ - x₂‖ ≤ ρ * ‖x₂ + μ • y₂ - x₁‖ + μ * ‖x₁ + ρ • y₁ - x₂‖ := by
  by_cases hρ0 : ρ = 0
  · subst ρ
    simp
  by_cases hμ0 : μ = 0
  · subst μ
    simpa [norm_sub_rev]
  have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
  have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
  have hsumpos : 0 < ρ + μ := add_pos hρpos hμpos
  have hsumne : ρ + μ ≠ 0 := ne_of_gt hsumpos
  let τ : ℝ := ρ * μ / (ρ + μ)
  have hτpos : 0 < τ := by
    dsimp [τ]
    exact div_pos (mul_pos hρpos hμpos) hsumpos
  have hbase : ‖x₁ - x₂‖ ≤ ‖x₁ - x₂ + τ • (y₁ - y₂)‖ :=
    monotone_norm_estimate A hA τ hτpos hy₁ hy₂
  have hcoeff : (ρ + μ) * τ = ρ * μ := by
    dsimp [τ]
    field_simp
  have hscaled :
      (ρ + μ) * ‖x₁ - x₂‖ ≤
        ‖(ρ + μ) • (x₁ - x₂) + (ρ * μ) • (y₁ - y₂)‖ := by
    calc
      (ρ + μ) * ‖x₁ - x₂‖ ≤ (ρ + μ) * ‖x₁ - x₂ + τ • (y₁ - y₂)‖ :=
        mul_le_mul_of_nonneg_left hbase hsumpos.le
      _ = ‖(ρ + μ) • (x₁ - x₂ + τ • (y₁ - y₂))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsumpos]
      _ = ‖(ρ + μ) • (x₁ - x₂) + (ρ * μ) • (y₁ - y₂)‖ := by
        rw [smul_add, smul_smul, hcoeff]
  have hvector :
      (ρ + μ) • (x₁ - x₂) + (ρ * μ) • (y₁ - y₂) =
        μ • (x₁ + ρ • y₁ - x₂) - ρ • (x₂ + μ • y₂ - x₁) := by
    module
  calc
    (ρ + μ) * ‖x₁ - x₂‖ ≤
        ‖(ρ + μ) • (x₁ - x₂) + (ρ * μ) • (y₁ - y₂)‖ := hscaled
    _ = ‖μ • (x₁ + ρ • y₁ - x₂) - ρ • (x₂ + μ • y₂ - x₁)‖ := by rw [hvector]
    _ ≤ ‖μ • (x₁ + ρ • y₁ - x₂)‖ + ‖ρ • (x₂ + μ • y₂ - x₁)‖ := norm_sub_le _ _
    _ = ρ * ‖x₂ + μ • y₂ - x₁‖ + μ * ‖x₁ + ρ • y₁ - x₂‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, abs_of_nonneg hμ, add_comm]

end Guler1991
