import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Gradient.Basic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.algo_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_5
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_6
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_5

open scoped InnerProductSpace

namespace AttouchSvaiter2011

open Filter Topology
open ERealFunction

/-!
Theorem 7.1, with the proof route used in the paper made explicit.

The external theorem in `ext_thm_5` is the inexact proximal-point theorem.
Its error is the actual Newton residual, rather than an independently chosen
sequence satisfying an unrelated zero-error proximal recursion.  The
summability input below is split into the estimates proved in the paper:
the per-step decrease used in (96), the numerical non-full-step lower bound
from Proposition 7.3, and the full-step Taylor remainder bound.  The external
lemma then derives finiteness of the non-full-step set and square summability
of the directions before applying Rockafellar's theorem.  The Newton equation
and the analytic estimates remain explicit because `NewtonArmijoAlgorithm`
predates the fields needed to derive them internally.
-/

/-- Theorem 7.1: the Newton--Armijo iterates converge weakly to a minimizer. -/
theorem armijo_newton_converges_weakly_to_minimizer :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → ℝ) (a : NewtonArmijoAlgorithm H) (lambda : ℝ)
      (hconvex : ConvexOn ℝ Set.univ f)
      (hmin : ∃ xstar, ∀ y, f xstar ≤ f y)
      (hderiv : ∀ y h : H, HasDerivAt (fun r : ℝ => f (y + r • h))
        (⟪gradient f y, h⟫_ℝ) 0)
      (_hFderiv : ∀ y, HasFDerivAt (gradient f) (fderiv ℝ (gradient f) y) y)
      (L : ℝ) (hL : 0 < L) (hLipschitz : ∀ y z,
        ‖fderiv ℝ (gradient f) y - fderiv ℝ (gradient f) z‖ ≤ L * ‖y - z‖)
      (hcontinuous : Continuous f)
      (hlambda : 0 < lambda)
      (halambda : a.lambda = (fun _ => lambda))
      (haobjective : a.objective = f)
      (hnewton : ∀ k, (fderiv ℝ (gradient f) (a.x k) +
        lambda • ContinuousLinearMap.id ℝ H) (a.directions k) =
          -(gradient f (a.x k)))
      (hhessian_nonneg : ∀ y h, 0 ≤
        ⟪fderiv ℝ (gradient f) y h, h⟫_ℝ)
      (htaylor : ∀ k t, 0 ≤ t → t ≤ 1 →
        f (a.x k + t • a.directions k) ≤
          f (a.x k) + t * ⟪a.directions k, gradient f (a.x k)⟫_ℝ +
            (t ^ 2 / 2) *
              ⟪fderiv ℝ (gradient f) (a.x k) (a.directions k),
                a.directions k⟫_ℝ +
            (L * t ^ 3 / 6) * ‖a.directions k‖ ^ 3)
      (hgradient_remainder : ∀ k, a.step k = 1 →
        ‖gradient f (a.x (k + 1)) - gradient f (a.x k) -
          fderiv ℝ (gradient f) (a.x k) (a.directions k)‖ ≤
            (L / 2) * ‖a.directions k‖ ^ 2),
      ∃ xbar, (∀ y, f xbar ≤ f y) ∧
        Tendsto (fun n => toWeakSpace ℝ H (a.x n)) atTop
          (𝓝 (toWeakSpace ℝ H xbar)) := by
  intro H _ _ _ f a lambda hconvex hmin hderiv _hFderiv L hL hLipschitz
    hcontinuous hlambda halambda haobjective hnewton hhessian_nonneg htaylor
    hgradient_remainder
  let F : H → EReal := fun y => (f y : EReal)
  have hF_real : ∀ y, F y = (f y : EReal) := by
    intro y
    rfl
  have hFproper : ERealFunction.IsProper F := by
    simpa [F] using ERealFunction.isProper_coe_real f
  have hFlsc : LowerSemicontinuous F := by
    simpa [F] using (continuous_coe_real_ereal.comp hcontinuous).lowerSemicontinuous
  rcases hmin with ⟨xstar, hxstar⟩
  have hFminset : Set.Nonempty {y | ∀ z, F y ≤ F z} := by
    refine ⟨xstar, ?_⟩
    intro y
    rw [hF_real, hF_real]
    exact EReal.coe_le_coe_iff.mpr (hxstar y)
  have hFepigraph : Convex ℝ (ERealFunction.epigraph F) := by
    rw [show ERealFunction.epigraph F =
      {p : H × ℝ | p.1 ∈ Set.univ ∧ f p.1 ≤ p.2} by
      ext p
      constructor <;> intro hp
      · rw [ERealFunction.mem_epigraph_iff] at hp
        exact ⟨trivial, EReal.coe_le_coe_iff.mp (by simpa [hF_real] using hp)⟩
      · rw [ERealFunction.mem_epigraph_iff]
        simpa [hF_real] using (EReal.coe_le_coe_iff.mpr hp.2)]
    exact (convexOn_iff_convex_epigraph (𝕜 := ℝ) (E := H) (s := Set.univ)
      (f := f)).mp hconvex
  let e : ℕ → H := fun n =>
    gradient f (a.x (n + 1)) + lambda • (a.x (n + 1) - a.x n)
  have hstep_le_one : ∀ k, a.step k ≤ 1 := by
    intro k
    rcases a.step_mem k with ⟨n, hn⟩
    rw [← hn]
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hstep_nonneg : ∀ k, 0 ≤ a.step k := by
    intro k
    rcases a.step_mem k with ⟨n, hn⟩
    rw [← hn]
    positivity
  have hdescent : ∀ k, f (a.x (k + 1)) ≤ f (a.x k) -
      a.beta * a.step k * lambda * ‖a.directions k‖ ^ 2 := by
    intro k
    let G : ℝ := ⟪a.directions k, gradient f (a.x k)⟫_ℝ
    let N : ℝ := ‖a.directions k‖ ^ 2
    have hnewton' :
        fderiv ℝ (gradient f) (a.x k) (a.directions k) +
          lambda • a.directions k = -(gradient f (a.x k)) := by
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply] using hnewton k
    have hinner := congrArg (fun v : H =>
      ⟪v, a.directions k⟫_ℝ) hnewton'
    simp only [inner_add_left, inner_smul_left, inner_neg_left] at hinner
    simp only [starRingEnd_apply] at hinner
    rw [star_trivial lambda, real_inner_self_eq_norm_sq] at hinner
    have hinner' :
        ⟪fderiv ℝ (gradient f) (a.x k) (a.directions k), a.directions k⟫_ℝ +
          lambda * N = -G := by
      simpa [G, N, real_inner_comm] using hinner
    have hG : G ≤ -lambda * N := by
      have hQ := hhessian_nonneg (a.x k) (a.directions k)
      nlinarith [hinner']
    have hArmijo : f (a.x k + a.step k • a.directions k) ≤
        f (a.x k) + a.beta * a.step k * G := by
      simpa [haobjective, G] using a.armijo_accepts k
    have hcoef : 0 ≤ a.beta * a.step k :=
      mul_nonneg a.beta_mem.1.le (hstep_nonneg k)
    have hmul := mul_le_mul_of_nonneg_left hG hcoef
    calc
      f (a.x (k + 1)) = f (a.x k + a.step k • a.directions k) := by
        rw [a.update k]
      _ ≤ f (a.x k) + a.beta * a.step k * G := hArmijo
      _ ≤ f (a.x k) - a.beta * a.step k * lambda * N := by
        dsimp [G, N] at hmul ⊢
        nlinarith
  have hnonfull_q_lower : ∀ k, a.step k < 1 →
      9 * a.beta * lambda ^ 3 / (2 * L ^ 2) ≤
        a.beta * a.step k * lambda * ‖a.directions k‖ ^ 2 := by
    intro k hk
    have hdir_nonzero : a.directions k ≠ 0 := by
      intro hzero
      have hgradzero : gradient f (a.x k) = 0 := by
        have hnewton' := hnewton k
        rw [hzero] at hnewton'
        have hzneg : -(gradient f (a.x k)) = 0 := by
          simpa only [map_zero, smul_zero, add_zero] using hnewton'.symm
        exact neg_eq_zero.mp hzneg
      have hreject := a.armijo_maximal k 0 hk
      rw [haobjective, hzero, hgradzero] at hreject
      norm_num at hreject
    have hnewton_obj :
        (fderiv ℝ (gradient a.objective) (a.x k) +
          lambda • ContinuousLinearMap.id ℝ H) (a.directions k) =
            -(gradient a.objective (a.x k)) := by
      simpa [haobjective] using hnewton k
    have hhessian_obj :
        0 ≤ ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k),
          a.directions k⟫_ℝ := by
      simpa [haobjective] using hhessian_nonneg (a.x k) (a.directions k)
    have htaylor_obj : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        a.objective (a.x k + t • a.directions k) ≤
          a.objective (a.x k) + t *
              ⟪a.directions k, gradient a.objective (a.x k)⟫_ℝ +
            (t ^ 2 / 2) *
              ⟪fderiv ℝ (gradient a.objective) (a.x k) (a.directions k),
                a.directions k⟫_ℝ +
            (L * t ^ 3 / 6) * ‖a.directions k‖ ^ 3 := by
      intro t ht0 ht1
      simpa [haobjective] using htaylor k t ht0 ht1
    have hLipschitz_obj : ∀ y z,
        ‖fderiv ℝ (gradient a.objective) y - fderiv ℝ (gradient a.objective) z‖ ≤
          L * ‖y - z‖ := by
      intro y z
      simpa [haobjective] using hLipschitz y z
    obtain ⟨_, hstep_bound, hdir_bound⟩ := armijo_rejected_step_bound a k lambda L
      halambda hLipschitz_obj hlambda hL hk hdir_nonzero hnewton_obj hhessian_obj
      htaylor_obj
    have hdenom : 0 < 2 * L * ‖a.directions k‖ := by
      have : 0 < ‖a.directions k‖ := norm_pos_iff.mpr hdir_nonzero
      positivity
    have hstep_mul : 3 * lambda ≤
        (2 * L * ‖a.directions k‖) * a.step k :=
      by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (div_le_iff₀ hdenom).mp hstep_bound
    have hdir_mul : 3 * lambda ≤ L * ‖a.directions k‖ := by
      simpa [mul_comm] using (div_le_iff₀ hL).mp hdir_bound
    have hstep_scaled := mul_le_mul_of_nonneg_right hstep_mul
      (mul_nonneg (mul_nonneg a.beta_mem.1.le hlambda.le)
        (norm_nonneg (a.directions k)))
    have hdir_scaled := mul_le_mul_of_nonneg_left hdir_mul
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) a.beta_mem.1.le)
        (sq_nonneg lambda))
    have hscale : 9 * a.beta * lambda ^ 3 ≤
        (2 * L ^ 2) *
          (a.beta * a.step k * lambda * ‖a.directions k‖ ^ 2) := by
      nlinarith [hstep_scaled, hdir_scaled]
    apply (div_le_iff₀ (by positivity : 0 < 2 * L ^ 2)).mpr
    simpa [mul_comm] using hscale
  have hfull_residual_bound : ∀ k, a.step k = 1 →
      ‖e k‖ ≤ (L / 2) * ‖a.directions k‖ ^ 2 := by
    intro k hk
    have hx : a.x (k + 1) = a.x k + a.directions k := by
      rw [a.update k, hk]
      simp
    have hnewton' :
        fderiv ℝ (gradient f) (a.x k) (a.directions k) +
          lambda • a.directions k = -(gradient f (a.x k)) := by
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply] using hnewton k
    have hcancel : lambda • a.directions k =
        -(gradient f (a.x k)) -
          fderiv ℝ (gradient f) (a.x k) (a.directions k) := by
      calc
        lambda • a.directions k =
            (fderiv ℝ (gradient f) (a.x k) (a.directions k) +
              lambda • a.directions k) -
              fderiv ℝ (gradient f) (a.x k) (a.directions k) := by abel
        _ = -(gradient f (a.x k)) -
            fderiv ℝ (gradient f) (a.x k) (a.directions k) := by rw [hnewton']
    have hresidual_eq : e k =
        gradient f (a.x (k + 1)) - gradient f (a.x k) -
          fderiv ℝ (gradient f) (a.x k) (a.directions k) := by
      dsimp [e]
      rw [hx]
      rw [show (a.x k + a.directions k) - a.x k = a.directions k by abel]
      rw [hcancel]
      abel
    rw [hresidual_eq]
    exact hgradient_remainder k hk
  have he : Summable (fun n => ‖e n‖) :=
    newton_residual_summable_of_descent e a.directions a.step
      (fun k => f (a.x k)) a.beta lambda L (f xstar)
      a.beta_mem.1 hlambda hL hstep_nonneg hstep_le_one hdescent
      (fun k => hxstar (a.x k)) hnonfull_q_lower hfull_residual_bound
  obtain ⟨xbar, hxbar, hweak⟩ :=
    inexact_proximal_point_convergence_with_summable_errors F a.x e hFproper
      hFepigraph hFlsc hFminset lambda hlambda he
      (newton_residual_inexact_proximal_step f F a.x lambda hconvex hderiv hF_real)
  have hxbar_real : ∀ y, f xbar ≤ f y := by
    intro y
    apply EReal.coe_le_coe_iff.mp
    simpa [F] using hxbar y
  exact ⟨xbar, hxbar_real, hweak⟩

end AttouchSvaiter2011
