import Mathlib.Tactic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.algo_1

open scoped InnerProductSpace

namespace AttouchSvaiter2011

/-- Proposition 7.2: the Lipschitz-Hessian Taylor estimate along a Newton step. -/
theorem newton_armijo_taylor_estimate :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → ℝ) (x s : H) (t lambda L : ℝ),
      (htaylor :
        f (x + t • s) ≤ f x + t * ⟪s, gradient f x⟫_ℝ +
          (t ^ 2 / 2) * ⟪fderiv ℝ (gradient f) x s, s⟫_ℝ +
          (L * t ^ 3 / 6) * ‖s‖ ^ 3) →
      (hnewton :
        (fderiv ℝ (gradient f) x + lambda • ContinuousLinearMap.id ℝ H) s = -(gradient f x)) →
      (hessian_nonneg : 0 ≤ ⟪fderiv ℝ (gradient f) x s, s⟫_ℝ) →
      0 < lambda → 0 ≤ t → t ≤ 1 →
      f (x + t • s) ≤ f x + (t / 2) * (⟪s, gradient f x⟫_ℝ) +
        (t ^ 2 * ‖s‖ ^ 2 / 2) * (-lambda + t * L * ‖s‖ / 3) := by
  intro H _ _ _ f x s t lambda L htaylor hnewton hessian_nonneg
    hlambda ht0 ht1
  let G : ℝ := ⟪s, gradient f x⟫_ℝ
  let Q : ℝ := ⟪fderiv ℝ (gradient f) x s, s⟫_ℝ
  let N : ℝ := ‖s‖ ^ 2
  have hN : 0 ≤ N := by
    dsimp [N]
    exact sq_nonneg ‖s‖
  have hQ : Q = -G - lambda * N := by
    have hinner := congrArg (fun v : H => ⟪v, s⟫_ℝ) hnewton
    dsimp [G, Q, N]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
      inner_neg_left] at hinner
    have hcomm : ⟪gradient f x, s⟫_ℝ = G := by
      dsimp [G]
      rw [real_inner_comm]
    rw [hcomm] at hinner
    simp only [starRingEnd_apply] at hinner
    rw [star_trivial lambda, real_inner_self_eq_norm_sq] at hinner
    linarith
  have hQnonneg : 0 ≤ Q := by
    simpa [Q] using hessian_nonneg
  have hlambdaN : 0 ≤ lambda * N := mul_nonneg (le_of_lt hlambda) hN
  have hG : G ≤ 0 := by
    nlinarith [hQ, hQnonneg, hlambdaN]
  have h95 :
      f (x + t • s) ≤ f x + (t - t ^ 2 / 2) * G +
        (t ^ 2 * N / 2) * (-lambda + t * L * ‖s‖ / 3) := by
    rw [show ⟪s, gradient f x⟫_ℝ = G by rfl,
      show ⟪fderiv ℝ (gradient f) x s, s⟫_ℝ = Q by rfl] at htaylor
    rw [hQ] at htaylor
    convert htaylor using 1 <;> dsimp [N] <;> ring
  have hfactor : 0 ≤ t * (1 - t) / 2 := by
    exact div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (by norm_num)
  have hcoeff : (t - t ^ 2 / 2) * G ≤ (t / 2) * G := by
    have hnonpos : (t * (1 - t) / 2) * G ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfactor hG
    nlinarith
  calc
    f (x + t • s) ≤ f x + (t - t ^ 2 / 2) * G +
        (t ^ 2 * N / 2) * (-lambda + t * L * ‖s‖ / 3) := h95
    _ ≤ f x + (t / 2) * G +
        (t ^ 2 * N / 2) * (-lambda + t * L * ‖s‖ / 3) := by linarith
    _ = f x + (t / 2) * (⟪s, gradient f x⟫_ℝ) +
        (t ^ 2 * ‖s‖ ^ 2 / 2) * (-lambda + t * L * ‖s‖ / 3) := by rfl

end AttouchSvaiter2011
