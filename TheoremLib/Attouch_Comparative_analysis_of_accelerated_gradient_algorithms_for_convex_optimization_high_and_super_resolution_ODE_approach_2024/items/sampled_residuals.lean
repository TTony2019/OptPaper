import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.analytic_jets
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.algo_2

namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem nag_actual_sampled_residual_zero (α h : ℝ) (g : H → H) (X : ℝ → H)
    (x y : ℕ → H) (hstep : 0 < h) (hNAG : IsNAG α (h ^ 2) g x y)
    (hsample : ∀ j : ℕ, x j = X (h * ((j : ℝ) - α / 2)))
    (k : ℕ) (hk : 1 ≤ k) (ht : 0 < h * ((k : ℝ) - α / 2)) :
    nagActualResidual α g X (h * ((k : ℝ) - α / 2)) h = 0 := by
  let t : ℝ := h * ((k : ℝ) - α / 2)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hh : h ≠ 0 := ne_of_gt hstep
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hplus : X (t + h) = x (k + 1) := by
    rw [hsample (k + 1), Nat.cast_add, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hminus : X (t - h) = x (k - 1) := by
    rw [hsample (k - 1), Nat.cast_sub hk, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hd : t + α * h / 2 = h * k := by dsimp [t]; ring
  have hm : α * h / (t + α * h / 2) = α / (k : ℝ) := by
    rw [hd]
    field_simp
  have hc : (α / t) * h⁻¹ =
      (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * (α / (k : ℝ)) := by
    field_simp
    dsimp [t]
    ring
  have hw := (hNAG k hk).1
  have hu := (hNAG k hk).2
  have hlook : lookahead α X t h = y k := by
    rw [lookahead, hm, ← hsample k, hminus, ← hw]
  have hraw :
      x (k + 1) - (2 : ℝ) • x k + x (k - 1) +
        (α / (k : ℝ)) • (x k - x (k - 1)) +
        (h ^ 2) • g (y k) = 0 := by
    rw [hu, hw]
    module
  change nagActualResidual α g X t h = 0
  rw [nagActualResidual, centeredDifference, backwardDifference, hlook, hplus, hminus, ← hsample k]
  simp only [smul_smul, hc]
  calc
    _ = ((1 + α * h / (2 * t)) * (h ^ 2)⁻¹) •
        (x (k + 1) - (2 : ℝ) • x k + x (k - 1) +
          (α / (k : ℝ)) • (x k - x (k - 1)) + (h ^ 2) • g (y k)) := by
      have hcoef : (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * h ^ 2 =
          1 + α * h / (2 * t) := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hh), mul_one]
      simp only [smul_add, smul_smul, hcoef]
    _ = 0 := by rw [hraw, smul_zero]

theorem rag_actual_sampled_residual_zero (α h : ℝ) (g : H → H) (Y : ℝ → H)
    (y w : ℕ → H) (hstep : 0 < h) (hRAG : IsRAG α (h ^ 2) g y w)
    (hsample : ∀ j : ℕ, y j = Y (h * ((j : ℝ) + 1 - α / 2)))
    (k : ℕ) (hk : 2 ≤ k) (ht : 0 < h * ((k : ℝ) + 1 - α / 2)) :
    ragActualResidual α g Y (h * ((k : ℝ) + 1 - α / 2)) h = 0 := by
  let t : ℝ := h * ((k : ℝ) + 1 - α / 2)
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hh : h ≠ 0 := ne_of_gt hstep
  have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk1 : 1 ≤ k := by omega
  have hplus : Y (t + h) = y (k + 1) := by
    rw [hsample (k + 1), Nat.cast_add, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hminus : Y (t - h) = y (k - 1) := by
    rw [hsample (k - 1), Nat.cast_sub hk1, Nat.cast_one]
    congr 1
    dsimp [t]
    ring
  have hc : (α / t) * h⁻¹ =
      (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * (α / ((k : ℝ) + 1)) := by
    field_simp
    dsimp [t]
    ring
  have hd : (1 + α * h / (2 * t)) * (1 - α / ((k : ℝ) + 1)) =
      1 - α * h / (2 * t) := by
    field_simp
    dsimp [t]
    ring
  have hw := (hRAG k hk1).1
  have hwprev := (hRAG (k - 1) (by omega)).1
  have hy := (hRAG k hk1).2
  rw [Nat.cast_add, Nat.cast_one] at hy
  have hraw :
      y (k + 1) - (2 : ℝ) • y k + y (k - 1) +
        (α / ((k : ℝ) + 1)) • (y k - y (k - 1)) +
        (h ^ 2) • g (y k) +
        ((h ^ 2) * (1 - α / ((k : ℝ) + 1))) •
          (g (y k) - g (y (k - 1))) = 0 := by
    rw [hy, hw, hwprev]
    module
  change ragActualResidual α g Y t h = 0
  unfold ragActualResidual centeredDifference backwardDifference
  rw [hplus, hminus, ← hsample k]
  simp only [smul_smul, hc]
  calc
    _ = ((1 + α * h / (2 * t)) * (h ^ 2)⁻¹) •
        (y (k + 1) - (2 : ℝ) • y k + y (k - 1) +
          (α / ((k : ℝ) + 1)) • (y k - y (k - 1)) +
          (h ^ 2) • g (y k) +
          ((h ^ 2) * (1 - α / ((k : ℝ) + 1))) •
            (g (y k) - g (y (k - 1)))) := by
      have hcoef : (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ * h ^ 2 =
          1 + α * h / (2 * t) := by
        rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hh), mul_one]
      have hdiff : (1 + α * h / (2 * t)) * (h ^ 2)⁻¹ *
          (h ^ 2 * (1 - α / ((k : ℝ) + 1))) = 1 - α * h / (2 * t) := by
        rw [← mul_assoc, hcoef, hd]
      simp only [smul_add, smul_smul, hcoef, hdiff]
    _ = 0 := by rw [hraw, smul_zero]

end Comparative2024
