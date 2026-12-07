import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Gradient.Basic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.algo_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_5

open scoped InnerProductSpace

namespace AttouchSvaiter2011

private theorem armijo_dyadic_predecessor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a : NewtonArmijoAlgorithm H) (k : ℕ) (hk : a.step k < 1) :
    ∃ m : ℕ, a.step k < (2 : ℝ)⁻¹ ^ m ∧
      2 * a.step k = (2 : ℝ)⁻¹ ^ m ∧ 2 * a.step k ≤ 1 := by
  rcases a.step_mem k with ⟨n, hn⟩
  cases n with
  | zero =>
      norm_num at hn
      linarith
  | succ m =>
      have hs : a.step k = (2 : ℝ)⁻¹ ^ (m + 1) := by simpa using hn.symm
      refine ⟨m, ?_, ?_, ?_⟩
      · rw [hs, pow_succ]
        have hp : 0 < ((2 : ℝ)⁻¹ ^ m) := by positivity
        nlinarith
      · rw [hs, pow_succ]
        ring
      · rw [hs, pow_succ]
        calc
          2 * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ ^ m := by ring
          _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)

private theorem armijo_sufficient_of_taylor
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a : NewtonArmijoAlgorithm H) (k : ℕ)
    (rho L t : ℝ) (hrho : 0 < rho) (hL : 0 < L)
    (hdir : a.directions k ≠ 0)
    (htaylor :
      a.objective (a.x k + t • a.directions k) ≤
        a.objective (a.x k) + t * ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ +
          (t ^ 2 / 2) * ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k),
            a.directions k⟫_ℝ +
          (L * t ^ 3 / 6) * ‖a.directions k‖ ^ 3)
    (hnewton :
      (fderiv ℝ (gradient a.objective) (a.x k) + rho • ContinuousLinearMap.id ℝ H)
        (a.directions k) = -(gradient a.objective (a.x k)))
    (hessian_nonneg :
      0 ≤ ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k), a.directions k⟫_ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (htbound : t ≤ 3 * rho / (L * ‖a.directions k‖)) :
    a.objective (a.x k + t • a.directions k) ≤
      a.objective (a.x k) + a.beta * t *
        ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ := by
  have hnorm : 0 < ‖a.directions k‖ := norm_pos_iff.mpr hdir
  have hdenom : 0 < L * ‖a.directions k‖ := mul_pos hL hnorm
  have hbracket : -rho + t * L * ‖a.directions k‖ / 3 ≤ 0 := by
    have hmul : t * (L * ‖a.directions k‖) ≤ 3 * rho :=
      (le_div_iff₀ hdenom).mp (by simpa [mul_assoc] using htbound)
    nlinarith
  have hcoeff : 0 ≤ t ^ 2 * ‖a.directions k‖ ^ 2 / 2 := by positivity
  have hrem :
      (t ^ 2 * ‖a.directions k‖ ^ 2 / 2) *
        (-rho + t * L * ‖a.directions k‖ / 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff hbracket
  have hest := newton_armijo_taylor_estimate
    (a.objective) (a.x k) (a.directions k) t rho L
      htaylor hnewton hessian_nonneg hrho ht0 ht1
  have hG : ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ ≤ 0 := by
    let G : ℝ := ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ
    let Q : ℝ := ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k), a.directions k⟫_ℝ
    let N : ℝ := ‖a.directions k‖ ^ 2
    have hinner := congrArg (fun v : H => ⟪v, a.directions k⟫_ℝ) hnewton
    have hQ : Q = -G - rho * N := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, inner_add_left, inner_smul_left,
        inner_neg_left] at hinner
      simp only [starRingEnd_apply] at hinner
      rw [star_trivial rho, real_inner_self_eq_norm_sq] at hinner
      have hinner' : Q + rho * N = -G := by
        simpa [G, Q, N, real_inner_comm] using hinner
      linarith [hinner']
    have hQnonneg : 0 ≤ Q := by simpa [Q] using hessian_nonneg
    have hNpos : 0 < N := by
      dsimp [N]
      positivity
    change G ≤ 0
    nlinarith
  have hbeta : a.beta < 1 / 2 := a.beta_mem.2
  have hlinear :
      (t / 2) * ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ ≤
        a.beta * t * ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ := by
    have hfac : 0 ≤ t * (1 / 2 - a.beta) :=
      mul_nonneg ht0 (by linarith)
    nlinarith
  calc
    a.objective (a.x k + t • a.directions k) ≤
        a.objective (a.x k) + (t / 2) *
          ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ +
          (t ^ 2 * ‖a.directions k‖ ^ 2 / 2) *
            (-rho + t * L * ‖a.directions k‖ / 3) := hest
    _ ≤ a.objective (a.x k) + (t / 2) *
          ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ := by linarith
    _ ≤ a.objective (a.x k) + a.beta * t *
          ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ := by linarith

/-- Proposition 7.3: a non-full accepted Newton--Armijo step has the stated bound. -/
theorem armijo_rejected_step_bound :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (a : NewtonArmijoAlgorithm H) (k : ℕ) (rho L : ℝ),
      a.lambda = (fun _ => rho) →
      (∀ y z, ‖fderiv ℝ (gradient a.objective) y - fderiv ℝ (gradient a.objective) z‖ ≤
        L * ‖y - z‖) →
      0 < rho → 0 < L → a.step k < 1 →
      a.directions k ≠ 0 →
      (fderiv ℝ (gradient a.objective) (a.x k) + rho • ContinuousLinearMap.id ℝ H)
        (a.directions k) = -(gradient a.objective (a.x k)) →
      0 ≤ ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k), a.directions k⟫_ℝ →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        a.objective (a.x k + t • a.directions k) ≤
          a.objective (a.x k) + t * ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ +
            (t ^ 2 / 2) * ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k),
              a.directions k⟫_ℝ +
            (L * t ^ 3 / 6) * ‖a.directions k‖ ^ 3) →
      1 / 2 ≥ a.step k ∧
        3 * rho / (2 * L * ‖a.directions k‖) ≤ a.step k ∧
        3 * rho / L ≤ ‖a.directions k‖ := by
  intro H _ _ _ a k rho L _ _ hrho hL hk hdir hnewton hessian_nonneg htaylor
  rcases armijo_dyadic_predecessor a k hk with ⟨m, hlt, hpred, hpred_le⟩
  have hpred_nonneg : 0 ≤ 2 * a.step k := by
    rw [hpred]
    positivity
  have hthreshold : 3 * rho / (L * ‖a.directions k‖) ≤ 2 * a.step k := by
    by_contra hnot
    have hstrict : 2 * a.step k < 3 * rho / (L * ‖a.directions k‖) := lt_of_not_ge hnot
    have hsufficient := armijo_sufficient_of_taylor a k rho L (2 * a.step k)
      hrho hL hdir (htaylor (2 * a.step k) hpred_nonneg hpred_le) hnewton hessian_nonneg
      hpred_nonneg hpred_le (le_of_lt hstrict)
    have hrejected := a.armijo_maximal k m hlt
    rw [hpred] at hsufficient
    exact (not_lt_of_ge hsufficient) hrejected
  have hnorm : 0 < ‖a.directions k‖ := norm_pos_iff.mpr hdir
  have hdenom : 0 < L * ‖a.directions k‖ := mul_pos hL hnorm
  refine ⟨by linarith, ?_, ?_⟩
  · have hhalf : (3 * rho / (L * ‖a.directions k‖)) / 2 ≤ a.step k := by linarith
    have heq : 3 * rho / (2 * L * ‖a.directions k‖) =
        (3 * rho / (L * ‖a.directions k‖)) / 2 := by
      field_simp
    rw [heq]
    exact hhalf
  · have hthreshold_one : 3 * rho / (L * ‖a.directions k‖) ≤ 1 := by linarith
    have hmul : 3 * rho ≤ L * ‖a.directions k‖ := by
      simpa using (div_le_iff₀ hdenom).mp hthreshold_one
    apply (div_le_iff₀ hL).mpr
    nlinarith

end AttouchSvaiter2011
