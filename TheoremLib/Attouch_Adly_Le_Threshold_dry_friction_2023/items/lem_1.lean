import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_1
import Foundation.SetValued.Basic

open scoped InnerProductSpace

/-- Lemma 1.1: the radius-`r` ball is contained in `∂φ(0)`, hence the prox threshold is zero. -/
theorem lem_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r lam : ℝ) (φ : H → ℝ) (prox : H → H)
    (hdf : DryFriction r φ) (hlam : 0 < lam)
    (hprox : ∀ x ξ, lam * φ (prox x) + ‖x - prox x‖ ^ 2 / 2 ≤ lam * φ ξ + ‖x - ξ‖ ^ 2 / 2) :
    Metric.closedBall (0 : H) r ⊆ ERealFunction.subdifferential φ 0 ∧
    ∀ x, ‖x‖ ≤ lam * r → prox x = 0 := by
  rcases hdf with ⟨_, _, hφ0, _, hfriction⟩
  constructor
  · intro v hv
    rw [ERealFunction.mem_subdifferential_iff]
    intro ξ
    have hvnorm : ‖v‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have hreal : ⟪ξ - 0, v⟫_ℝ ≤ φ ξ := by
      calc
        ⟪ξ - 0, v⟫_ℝ ≤ ‖ξ - 0‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ ‖ξ - 0‖ * r := mul_le_mul_of_nonneg_left hvnorm (norm_nonneg _)
        _ = r * ‖ξ‖ := by simp [mul_comm]
        _ ≤ φ ξ := hfriction ξ
    change ((⟪ξ - 0, v⟫_ℝ + φ 0 : ℝ) : EReal) ≤ (φ ξ : EReal)
    rw [hφ0, add_zero]
    exact EReal.coe_le_coe_iff.mpr hreal
  · intro x hx
    have hmin : lam * φ (prox x) + ‖x - prox x‖ ^ 2 / 2 ≤ ‖x‖ ^ 2 / 2 := by
      simpa [hφ0] using hprox x 0
    have hphi : lam * r * ‖prox x‖ ≤ lam * φ (prox x) := by
      nlinarith [mul_le_mul_of_nonneg_left (hfriction (prox x)) hlam.le]
    have hinner : ⟪x, prox x⟫_ℝ ≤ lam * r * ‖prox x‖ := by
      calc
        ⟪x, prox x⟫_ℝ ≤ ‖x‖ * ‖prox x‖ := real_inner_le_norm _ _
        _ ≤ (lam * r) * ‖prox x‖ :=
          mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ = lam * r * ‖prox x‖ := by ring
    have hsq : ‖prox x‖ ^ 2 ≤ 0 := by
      nlinarith [norm_sub_sq_real x (prox x)]
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖prox x‖] : ‖prox x‖ = 0)
