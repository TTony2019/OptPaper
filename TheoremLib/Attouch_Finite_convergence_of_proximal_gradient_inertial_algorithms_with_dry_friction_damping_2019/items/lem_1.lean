import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_2
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_7

open scoped InnerProductSpace

open ERealFunction

namespace Attouch2019

private theorem mem_subdifferential_zero_of_norm_le_of_ball
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball 0 r ⊆ subdifferential φ 0) {p : H}
    (hp : ‖p‖ ≤ r) : p ∈ subdifferential φ 0 := by
  have hclosed : IsClosed (subdifferential φ 0) := by
    rw [subdifferential]
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro y
    change IsClosed {u : H | (⟪y - 0, u⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ y : EReal)}
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
    exact isClosed_le (continuous_const.inner continuous_id |>.add continuous_const)
      continuous_const
  have hpclosedBall : p ∈ Metric.closedBall 0 r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hp
  have hpclosure : p ∈ closure (Metric.ball 0 r) := by
    rw [closure_ball (0 : H) (ne_of_gt hr)]
    exact hpclosedBall
  exact closure_minimal hball hclosed hpclosure

/-- Lemma 1.2: the proximal map vanishes inside the dry-friction threshold. -/
theorem proximal_eq_zero_of_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (subd : H → Set H) (_hsubd : ∀ x, subd x = subdifferential φ x)
    (hconv : ConvexOn ℝ Set.univ φ) (_hcont : Continuous φ) {r lam : ℝ}
    (hDF : HasDryFriction φ subd r) (hlam : 0 < lam)
    (x : H) (hx : ‖x‖ ≤ lam * r) : IsProximalPoint φ lam x 0 := by
  rcases hDF with ⟨_, hr, hball⟩
  have hp_norm : ‖lam⁻¹ • x‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    calc
      lam⁻¹ * ‖x‖ ≤ lam⁻¹ * (lam * r) :=
        mul_le_mul_of_nonneg_left hx (le_of_lt (inv_pos.mpr hlam))
      _ = r := by field_simp [ne_of_gt hlam]
  apply (proximal_optimality_iff φ hconv hlam x 0).mpr
  refine ⟨lam⁻¹ • x,
    mem_subdifferential_zero_of_norm_le_of_ball φ hr hball hp_norm, ?_⟩
  simp [smul_smul, ne_of_gt hlam]

end Attouch2019
