import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.algo_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_3

namespace AttouchChbaniRiahi2019

noncomputable def inertialTheta (θ gprev g : ℝ) : ℝ :=
  1 / g + θ * (1 / gprev - 1 / g - 1)

theorem inertial_forward_coefficient (θ g gnext : ℝ) :
    1 / g + (1 - θ) * (1 + 1 / gnext - 1 / g) =
      1 + inertialTheta θ g gnext := by
  unfold inertialTheta
  ring

/-- One step of (60), with the error from the discretized evolution equation. -/
structure InexactInertialProximalStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → EReal) (xkm1 xk next error : H)
    (gprev g gnext lam θ ε : ℝ) : Prop where
  hgprev : gprev ≠ 0
  hg : g ≠ 0
  hgnext : gnext ≠ 0
  hθ : θ ∈ Set.Icc 0 1
  hε : 0 ≤ ε
  denominator_ne_zero : 1 + inertialTheta θ g gnext ≠ 0
  beta_pos : 0 < lam / (g * (1 + inertialTheta θ g gnext))
  inclusion :
    (lam / (g * (1 + inertialTheta θ g gnext)))⁻¹ •
      (xk + (inertialTheta θ gprev g / (1 + inertialTheta θ g gnext)) • (xk - xkm1)
        - next - (-(1 / (g * (1 + inertialTheta θ g gnext)))) • error) ∈
      epsilonSubdifferentialEReal Φ ε next

/-- The inexact recurrence on the entire index range (k \geq 1). -/
structure IsInexactInertialProximalTrajectory
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → EReal) (x error : ℕ → H) (g lam ε : ℕ → ℝ) (θ : ℝ) : Prop where
  no_neg_infinity : ∀ z, Φ z ≠ ⊥
  finite_somewhere : ∃ z, Φ z ≠ ⊤
  lower_semicontinuous : LowerSemicontinuous Φ
  convex_epigraph : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)}
  step : ∀ k ≥ 1,
    InexactInertialProximalStep Φ (x (k - 1)) (x k) (x (k + 1)) (error k)
      (g (k - 1)) (g k) (g (k + 1)) (lam k) θ (ε k)

private theorem inertial_smul_eq_zero_iff
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {c : ℝ} (hc : c ≠ 0) (w : H) : c • w = 0 ↔ w = 0 := by
  constructor
  · intro hw
    have h := congrArg (fun u : H => c⁻¹ • u) hw
    simpa [smul_smul, hc] using h
  · rintro rfl
    exact smul_zero _

/-- The second-difference inclusion, its divided form, and (59) are equivalent. -/
theorem exact_inertial_proximal_forms
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → EReal) (xkm1 xk next : H) (θ gprev g gnext lam : ℝ)
    (hg : g ≠ 0) (hd : 1 + inertialTheta θ g gnext ≠ 0) :
    let a := inertialTheta θ gprev g
    let d := 1 + inertialTheta θ g gnext
    (∃ u ∈ epsilonSubdifferentialEReal Φ 0 next,
      next - (2 : ℝ) • xk + xkm1 +
        (g * (1 - θ) * (1 + 1 / gnext - 1 / g)) • (next - xk) +
        (g * θ * (1 + 1 / g - 1 / gprev)) • (xk - xkm1) + lam • u = 0) ↔
    (∃ u ∈ epsilonSubdifferentialEReal Φ 0 next,
      d • (next - xk) - a • (xk - xkm1) + (lam / g) • u = 0) ∧
    (∃ u ∈ epsilonSubdifferentialEReal Φ 0 next,
      next + (lam / (g * d)) • u = xk + (a / d) • (xk - xkm1)) := by
  dsimp only
  let a := inertialTheta θ gprev g
  let d := 1 + inertialTheta θ g gnext
  have hd' : d ≠ 0 := hd
  have hforward : g * d = 1 + g * (1 - θ) * (1 + 1 / gnext - 1 / g) := by
    rw [show d = _ from (inertial_forward_coefficient θ g gnext).symm]
    field_simp <;> ring
  have hbackward : g * a = 1 - g * θ * (1 + 1 / g - 1 / gprev) := by
    unfold a inertialTheta
    field_simp
    ring
  have hfirst (u : H) :
      g • (d • (next - xk) - a • (xk - xkm1) + (lam / g) • u) =
        next - (2 : ℝ) • xk + xkm1 +
          (g * (1 - θ) * (1 + 1 / gnext - 1 / g)) • (next - xk) +
          (g * θ * (1 + 1 / g - 1 / gprev)) • (xk - xkm1) + lam • u := by
    simp only [smul_add, smul_sub, smul_smul, hforward, hbackward]
    rw [show g * (lam / g) = lam by field_simp]
    module
  have hsecond (u : H) :
      d • (next + (lam / (g * d)) • u - (xk + (a / d) • (xk - xkm1))) =
        d • (next - xk) - a • (xk - xkm1) + (lam / g) • u := by
    simp only [smul_add, smul_sub, smul_smul]
    rw [show d * (lam / (g * d)) = lam / g by field_simp [hg, hd'] <;> ring,
      show d * (a / d) = a by field_simp [hd']]
    abel
  constructor
  · rintro ⟨u, hu, heq⟩
    have hdivided := (inertial_smul_eq_zero_iff hg _).mp ((hfirst u).trans heq)
    exact ⟨⟨u, hu, hdivided⟩, ⟨u, hu,
      sub_eq_zero.mp ((inertial_smul_eq_zero_iff hd _).mp ((hsecond u).trans hdivided))⟩⟩
  · rintro ⟨⟨u, hu, heq⟩, _⟩
    exact ⟨u, hu, (hfirst u).symm.trans ((inertial_smul_eq_zero_iff hg _).mpr heq)⟩

/-- With zero error and tolerance, an inexact step satisfies the exact inclusion (59). -/
theorem InexactInertialProximalStep.exact_of_zero_error
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal} {xkm1 xk next : H} {gprev g gnext lam θ : ℝ}
    (h : InexactInertialProximalStep Φ xkm1 xk next 0 gprev g gnext lam θ 0) :
    let β := lam / (g * (1 + inertialTheta θ g gnext))
    ∃ u ∈ epsilonSubdifferentialEReal Φ 0 next,
      next + β • u = xk + (inertialTheta θ gprev g / (1 + inertialTheta θ g gnext)) •
        (xk - xkm1) := by
  dsimp only
  let β := lam / (g * (1 + inertialTheta θ g gnext))
  let y := xk + (inertialTheta θ gprev g / (1 + inertialTheta θ g gnext)) • (xk - xkm1)
  change ∃ u ∈ epsilonSubdifferentialEReal Φ 0 next, next + β • u = y
  refine ⟨β⁻¹ • (y - next), by simpa only [smul_zero, sub_zero] using h.inclusion, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (ne_of_gt h.beta_pos), one_smul]
  abel

end AttouchChbaniRiahi2019
