import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2

open ERealFunction

private theorem dry_friction_closedBall_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ) (r : ℝ)
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r) :
    Metric.closedBall (0 : H) r ⊆ subdifferential (fun x => (phi x : EReal)) 0 := by
  have hclosed : IsClosed (subdifferential (fun x => (phi x : EReal)) 0) := by
    rw [subdifferential]
    change IsClosed {u : H | ∀ y, (inner ℝ (y - 0) u : EReal) + (phi 0 : EReal) ≤ (phi y : EReal)}
    rw [show {u : H | ∀ y, (inner ℝ (y - 0) u : EReal) + (phi 0 : EReal) ≤ (phi y : EReal)} =
      ⋂ y : H, {u : H | inner ℝ (y - 0) u + phi 0 ≤ phi y} by
        ext u
        simp [← EReal.coe_add]]
    apply isClosed_iInter
    intro y
    exact isClosed_le (by fun_prop) continuous_const
  rw [← closure_ball (0 : H) hr.ne']
  exact closure_minimal hDF.ball_subset hclosed

/-- A proximal step vanishes inside the dry-friction ball. -/
theorem proximal_zero_of_mem_dry_friction_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ) (r lam : ℝ) (x : H)
    (hDF : HasDryFrictionAtRadius phi r) (hf_phi : phi.toEReal ∈ Γ₀(H))
    (hlam : 0 < lam) (hx : ‖x‖ ≤ lam * r) :
    Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi] x = 0 := by
  have hsub : lam⁻¹ • x ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
    by_cases hr : 0 < r
    · apply dry_friction_closedBall_subset phi r hDF hr
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hlam)]
      calc
        lam⁻¹ * ‖x‖ ≤ lam⁻¹ * (lam * r) :=
          mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hlam.le)
        _ = r := by field_simp
    · have hrle : r ≤ 0 := le_of_not_gt hr
      have hlamr : lam * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam.le hrle
      have hnorm : ‖x‖ = 0 := le_antisymm (hx.trans hlamr) (norm_nonneg x)
      have hx0 : x = 0 := norm_eq_zero.mp hnorm
      subst x
      simpa using interior_subset hDF.toHasDryFriction.interior_subdifferential
  have hscaled : ∀ eta : H, inner ℝ x eta ≤ lam * phi eta := by
    intro eta
    have hs := hsub eta
    change (inner ℝ (eta - 0) (lam⁻¹ • x) : EReal) + (phi 0 : EReal) ≤ (phi eta : EReal) at hs
    rw [real_inner_comm, add_comm] at hs
    change (phi eta : EReal) ≥ (phi 0 : EReal) + (inner ℝ (lam⁻¹ • x) (eta - 0) : EReal) at hs
    simp only [hDF.toHasDryFriction.value_at_zero, sub_zero, inner_smul_left,
      map_inv₀] at hs
    simp at hs
    norm_cast at hs
    calc
      inner ℝ x eta = lam * (lam⁻¹ * inner ℝ x eta) := by
        rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
      _ ≤ lam * phi eta := mul_le_mul_of_nonneg_left hs hlam.le
  have hquad (a b : H) :
      ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * inner ℝ a b + ‖b‖ ^ 2 := by
    simpa [real_inner_comm] using norm_sub_sq_real a b
  let γ : PosReal := ⟨lam, hlam⟩
  have hzero_min : ∀ eta, lam * phi 0 + (1 / 2) * ‖x - 0‖ ^ 2 ≤
      lam * phi eta + (1 / 2) * ‖x - eta‖ ^ 2 := by
    intro eta
    rw [hDF.toHasDryFriction.value_at_zero, sub_zero, hquad]
    have heta := hscaled eta
    have hsq : 0 ≤ ‖eta‖ ^ 2 := sq_nonneg ‖eta‖
    nlinarith
  have hγf (y : H) : ((γ • phi.toEReal) y : EReal) = (((lam * phi y : ℝ) : EReal)) := by
    simp [γ, Function.toEReal_apply, EReal.coe_mul]
  have hp0 : IsProxPoint (γ • phi.toEReal) x 0 := by
    rw [IsProxPoint, proximalPoints, mem_argmin_iff, isMinOn_univ_iff]
    intro eta
    change ((γ • phi.toEReal) 0 : EReal) + ((((1 / 2 : ℝ) * ‖x - 0‖ ^ 2 : ℝ) : EReal)) ≤
      ((γ • phi.toEReal) eta : EReal) + ((((1 / 2 : ℝ) * ‖x - eta‖ ^ 2 : ℝ) : EReal))
    rw [hγf 0, hγf eta]
    exact_mod_cast hzero_min eta
  exact (eq_proximityOperator_of_isProxPoint (f := γ • phi.toEReal)
    (hasUniqueProxPoint_of_mem_gammaZero (smul_mem_gammaZero phi.toEReal hf_phi γ)) hp0).symm
