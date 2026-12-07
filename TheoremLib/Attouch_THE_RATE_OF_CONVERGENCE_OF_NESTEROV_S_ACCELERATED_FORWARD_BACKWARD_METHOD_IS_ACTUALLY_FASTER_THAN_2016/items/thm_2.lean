import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_4
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_5
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.thm_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_5
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_4
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_5

namespace AttouchRate

/-- The objective in Hypothesis (H) never attains `-∞`. -/
theorem objective_ne_bot {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hyp : HypothesisH H) (u : H) :
    hyp.psi u + (hyp.phi u : EReal) ≠ ⊥ := by
  exact EReal.add_ne_bot_iff.2 ⟨hyp.psi_proper.1 u, by simp⟩

private theorem descent_along_run {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (k : ℕ) (hk : 1 ≤ k)
    (v : H) :
    let G := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
    hyp.psi (alg.x (k + 1)) + (hyp.phi (alg.x (k + 1)) : EReal) ≤
      hyp.psi v + (hyp.phi v : EReal) + (inner ℝ G (alg.y k - v) : EReal) -
        (hyp.s / 2 * ‖G‖ ^ 2 : ℝ) := by
  let hpsi : ∀ ⦃u v : H⦄ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
      hyp.psi (t • u + (1 - t) • v) ≤
        (t : EReal) * hyp.psi u + (1 - t : EReal) * hyp.psi v := by
    intro u v t ht0 ht1
    simpa only [add_comm, EReal.coe_sub, EReal.coe_one] using hyp.psi_convex v u t ht0 ht1
  let hp := ProximalMapping.ofProper hyp.s_pos hyp.psi_proper hyp.psi_lsc hpsi
  let y := alg.y k
  let u := y - hyp.s • hyp.gradPhi y
  have hgrad : HasGradientAt hyp.phi (hyp.gradPhi y) y :=
    hasGradientAt_iff_hasFDerivAt.mpr (hyp.gradPhi_is_gradient y)
  have hprox : hp.prox u = alg.proximal_mapping.prox u :=
    alg.proximal_mapping.unique u _ (hp.optimality u)
  have hG : forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping y =
      hyp.s⁻¹ • (y - hp.prox u) := by
    unfold forwardBackwardResidual
    rw [hgrad.gradient]
    change hyp.s⁻¹ • (y - alg.proximal_mapping.prox u) = _
    rw [hprox]
  have hdesc := forward_backward_descent_inequality hyp.psi hyp.phi hyp.gradPhi hyp.L hyp.s
    hyp.psi_proper hyp.psi_lsc hpsi hyp.phi_convex hyp.gradPhi_is_gradient hyp.L_pos
    ⟨hyp.s_pos, hyp.s_le_inv_L⟩ hyp.grad_lipschitz v y
  change hyp.psi (y - hyp.s • (hyp.s⁻¹ • (y - hp.prox u))) +
    (hyp.phi (y - hyp.s • (hyp.s⁻¹ • (y - hp.prox u))) : EReal) ≤ _ at hdesc
  change _ ≤ hyp.psi v + (hyp.phi v : EReal) +
    (inner ℝ (forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping y) (y - v) : EReal) -
      (hyp.s / 2 * ‖forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping y‖ ^ 2 : ℝ)
  rw [← hG] at hdesc
  rw [accelerated_update_eq_residual alg k hk]
  exact hdesc

/-- A proximal forward--backward step does not increase the distance to an
objective minimizer.  This is the extended-real version of the elementary
descent comparison used in Theorem 3. -/
private theorem postprox_distance_le_extrapolated_distance {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H)
    (alpha : ℝ) (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha)
    (halpha : 3 < alpha) (xstar : H)
    (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖alg.x (k + 1) - xstar‖ ^ 2 ≤ ‖alg.y k - xstar‖ ^ 2 := by
  let F : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
  let G : H := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
  have hxstar_min : ∀ u, F xstar ≤ F u := by
    simpa [F, argminSet] using hxstar
  rcases hyp.psi_proper.2 with ⟨u, hu⟩
  have hFu_top : F u ≠ ⊤ := by
    have hpsi_top : hyp.psi u ≠ ⊤ :=
      ne_of_lt hu
    exact EReal.add_ne_top hpsi_top (by simp)
  have hFstar_top : F xstar ≠ ⊤ := by
    intro htop
    rw [htop] at hxstar_min
    exact (not_le_of_gt (lt_top_iff_ne_top.mpr hFu_top)) (hxstar_min u)
  have hFstar_bot : F xstar ≠ ⊥ := by
    simpa [F] using objective_ne_bot hyp xstar
  have hFstar_real : F xstar = ((F xstar).toReal : EReal) :=
    (EReal.coe_toReal hFstar_top hFstar_bot).symm
  have hupdate : alg.x (k + 1) = alg.y k - hyp.s • G :=
    accelerated_update_eq_residual alg k (by omega)
  have hdes := descent_along_run hyp alpha alg k hk xstar
  change F (alg.x (k + 1)) ≤
    F xstar + (inner ℝ G (alg.y k - xstar) : EReal) -
      (hyp.s / 2 * ‖G‖ ^ 2 : ℝ) at hdes
  have hdes' : F (alg.x (k + 1)) ≤
      ((F xstar).toReal + (inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2) : ℝ) := by
    calc
      F (alg.x (k + 1)) ≤ F xstar + (inner ℝ G (alg.y k - xstar) : EReal) -
          (hyp.s / 2 * ‖G‖ ^ 2 : ℝ) := hdes
      _ = ((F xstar).toReal +
          (inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2) : ℝ) := by
        rw [hFstar_real]
        norm_cast
        simp
        ring
  have hnext_bot : F (alg.x (k + 1)) ≠ ⊥ := by
    simpa [F] using objective_ne_bot hyp (alg.x (k + 1))
  have hnext_top : F (alg.x (k + 1)) ≠ ⊤ := by
    intro htop
    rw [htop] at hdes'
    exact (not_le_of_gt (EReal.coe_lt_top _)) hdes'
  have hnext_real : F (alg.x (k + 1)) = ((F (alg.x (k + 1))).toReal : EReal) :=
    (EReal.coe_toReal hnext_top hnext_bot).symm
  have hmin_real : (F xstar).toReal ≤ (F (alg.x (k + 1))).toReal := by
    have hmin := hxstar_min (alg.x (k + 1))
    rw [hFstar_real, hnext_real] at hmin
    exact_mod_cast hmin
  have hdes_real : (F (alg.x (k + 1))).toReal ≤
      (F xstar).toReal + (inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2) := by
    rw [hnext_real] at hdes'
    exact_mod_cast hdes'
  have hq : 0 ≤ inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2 := by
    linarith
  have hnorm : ‖alg.y k - hyp.s • G - xstar‖ ^ 2 =
      ‖alg.y k - xstar‖ ^ 2 - 2 * hyp.s * inner ℝ G (alg.y k - xstar) +
        hyp.s ^ 2 * ‖G‖ ^ 2 := by
    rw [show alg.y k - hyp.s • G - xstar = (alg.y k - xstar) - hyp.s • G by abel]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hyp.s_pos.le, real_inner_comm]
    ring
  rw [hupdate, hnorm]
  have hq_scaled := mul_nonneg hyp.s_pos.le hq
  nlinarith

/-- Every post-proximal iterate has finite objective value. -/
private theorem postprox_objective_finite_tail {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (n : ℕ) :
    hyp.psi (alg.x (n + 2)) + (hyp.phi (alg.x (n + 2)) : EReal) ≠ ⊤ := by
  have hupdate := alg.update (n + 1) (by omega)
  rw [show n + 2 = (n + 1) + 1 by omega, hupdate]
  let u := alg.y (n + 1) - hyp.s • gradient hyp.phi (alg.y (n + 1))
  have hsub := alg.proximal_mapping.optimality u
  rw [ERealFunction.mem_subdifferential_iff] at hsub
  obtain ⟨v, hv⟩ := hyp.psi_proper.2
  apply EReal.add_ne_top _ (EReal.coe_ne_top _)
  intro htop
  have hc := hsub v
  rw [htop] at hc
  exact (not_le_of_gt hv) (by simpa only [EReal.top_add_coe, add_comm] using hc)

/-- The real one-step estimate, restricted to the finite post-proximal tail.
The restriction is essential: the two prescribed initial iterates need not be
in the effective domain of the extended-real objective. -/
private theorem tail_one_step_recurrence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha)
    (F : H → EReal) (hF : ∀ u, F u = hyp.psi u + (hyp.phi u : EReal))
    (xstar : H) (hFstar_real : F xstar = ((F xstar).toReal : EReal))
    (hF_tail_real : ∀ n : ℕ,
      F (alg.x (n + 2)) = ((F (alg.x (n + 2))).toReal : EReal))
    (theta : ℕ → ℝ)
    (htheta : ∀ n, theta n = (F (alg.x (n + 2))).toReal - (F xstar).toReal) :
    ∀ k : ℕ, 2 ≤ k →
      theta (k - 1) + ‖alg.x (k + 1) - alg.x k‖ ^ 2 / (2 * hyp.s) ≤
        theta (k - 2) +
          (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) *
            (‖alg.x k - alg.x (k - 1)‖ ^ 2 / (2 * hyp.s)) := by
  intro k hk
  let G := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
  have hk1 : 1 ≤ k := by omega
  have hupdate : alg.x (k + 1) = alg.y k - hyp.s • G :=
    accelerated_update_eq_residual alg k (by omega)
  have hextra : alg.y k - alg.x k =
      (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) • (alg.x k - alg.x (k - 1)) := by
    rw [alg.extrapolation k hk1]
    abel
  have hs0 : hyp.s ≠ 0 := ne_of_gt hyp.s_pos
  have hq : 0 < (k : ℝ) + alpha - 1 := by
    have hkR : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [alg.alpha_pos]
  have hq0 : (k : ℝ) + alpha - 1 ≠ 0 := ne_of_gt hq
  have hdesc := descent_along_run hyp alpha alg k hk1 (alg.x k)
  dsimp only at hdesc
  rw [← hF (alg.x (k + 1)), ← hF (alg.x k)] at hdesc
  have htail_next : F (alg.x (k + 1)) = ((F (alg.x (k + 1))).toReal : EReal) := by
    have hindex : k - 1 + 2 = k + 1 := by omega
    simpa only [hindex] using hF_tail_real (k - 1)
  have htail_cur : F (alg.x k) = ((F (alg.x k)).toReal : EReal) := by
    have hindex : k - 2 + 2 = k := by omega
    simpa only [hindex] using hF_tail_real (k - 2)
  rw [htail_next, htail_cur] at hdesc
  norm_cast at hdesc
  have hcancel :
      inner ℝ G (alg.y k - alg.x k) - hyp.s / 2 * ‖G‖ ^ 2 +
          ‖alg.x (k + 1) - alg.x k‖ ^ 2 / (2 * hyp.s) =
        ‖alg.y k - alg.x k‖ ^ 2 / (2 * hyp.s) := by
    rw [hupdate]
    have hsub : alg.y k - hyp.s • G - alg.x k =
        (alg.y k - alg.x k) - hyp.s • G := by abel
    rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_eq_abs, abs_of_pos hyp.s_pos]
    field_simp [hs0]
    ring
  have h17 : (F (alg.x (k + 1))).toReal +
      ‖alg.x (k + 1) - alg.x k‖ ^ 2 / (2 * hyp.s) ≤
      (F (alg.x k)).toReal + ‖alg.y k - alg.x k‖ ^ 2 / (2 * hyp.s) := by
    linarith
  have hnorm : ‖alg.y k - alg.x k‖ ^ 2 =
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) *
        ‖alg.x k - alg.x (k - 1)‖ ^ 2 := by
    rw [hextra, norm_smul, Real.norm_eq_abs, mul_pow]
    congr 1
    rw [sq_abs]
    field_simp [hq0]
  rw [hnorm] at h17
  have hreassoc :
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) *
          ‖alg.x k - alg.x (k - 1)‖ ^ 2 / (2 * hyp.s) =
        (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) *
          (‖alg.x k - alg.x (k - 1)‖ ^ 2 / (2 * hyp.s)) := by ring
  rw [hreassoc] at h17
  rw [htheta (k - 1), htheta (k - 2)]
  rw [show k - 1 + 2 = k + 1 by omega, show k - 2 + 2 = k by omega]
  linarith

/-- Real form of the descent comparison on the finite post-proximal tail.
The objective terms are converted before exposing the residual binder in the
extended-real descent theorem. -/
private theorem tail_real_forward_backward_descent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H)
    (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha)
    (F : H → EReal) (hF : ∀ u, F u = hyp.psi u + (hyp.phi u : EReal))
    (k : ℕ) (hk : 2 ≤ k) (v : H)
    (hnext : F (alg.x (k + 1)) = ((F (alg.x (k + 1))).toReal : EReal))
    (hv : F v = ((F v).toReal : EReal)) :
    (F (alg.x (k + 1))).toReal ≤ (F v).toReal +
      inner ℝ (forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k))
        (alg.y k - v) - hyp.s / 2 *
          ‖forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)‖ ^ 2 := by
  let G := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
  have hk1 : 1 ≤ k := by omega
  have hupdate : alg.x (k + 1) = alg.y k - hyp.s • G :=
    accelerated_update_eq_residual alg k (by omega)
  have hdesc := descent_along_run hyp alpha alg k hk1 v
  dsimp only at hdesc
  rw [← hF (alg.x (k + 1)), ← hF v, hnext, hv] at hdesc
  exact_mod_cast hdesc

/-- The `z`-iterate update on the finite post-proximal tail.  This is kept
local because the realification boundary is specific to Theorem 3. -/
private theorem tail_z_update {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha)
    (halpha : 3 < alpha) (k : ℕ) (hk : 2 ≤ k) :
    zSequence alg.x alg.y alpha (by linarith) (k + 1) =
      zSequence alg.x alg.y alpha (by linarith) k -
        (hyp.s * (((k : ℝ) + alpha - 1) / (alpha - 1))) •
          forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k) := by
  let G := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
  have hk1 : 1 ≤ k := by omega
  have hupdate : alg.x (k + 1) = alg.y k - hyp.s • G :=
    accelerated_update_eq_residual alg k (by omega)
  have hznext := zSequence_eq_iterate alg.x alg.y alpha (by linarith) (k + 1)
    (Nat.succ_le_succ (Nat.zero_le k))
    (alg.extrapolation (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
  rw [hupdate] at hznext
  rw [hznext, zSequence]
  have ha0 : alpha - 1 ≠ 0 := by linarith
  have hq : (((k : ℝ) + alpha - 1) / (alpha - 1)) =
      1 + (k : ℝ) / (alpha - 1) := by
    field_simp [ha0]
    ring
  push_cast
  dsimp only [G]
  rw [hq]
  module

/-- Squared-norm form of the tail `z` update. -/
private theorem tail_z_norm_square {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha)
    (xstar : H) (halpha : 3 < alpha) (k : ℕ) (hk : 2 ≤ k) :
    ((alpha - 1)^2 / (2 * hyp.s * ((k : ℝ) + alpha - 1)^2)) *
        (‖zSequence alg.x alg.y alpha (by linarith) k - xstar‖^2 -
          ‖zSequence alg.x alg.y alpha (by linarith) (k + 1) - xstar‖^2) =
      ((alpha - 1) / ((k : ℝ) + alpha - 1)) *
        inner ℝ (forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k))
          (zSequence alg.x alg.y alpha (by linarith) k - xstar) -
        hyp.s / 2 * ‖forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)‖^2 := by
  let z := zSequence alg.x alg.y alpha (by linarith)
  let G := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
  let q : ℝ := (k : ℝ) + alpha - 1
  let c : ℝ := hyp.s * (q / (alpha - 1))
  have hs0 : hyp.s ≠ 0 := ne_of_gt hyp.s_pos
  have ha10 : alpha - 1 ≠ 0 := by linarith
  have hq : 0 < q := by
    have hkR : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [q]
    linarith
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hznext := tail_z_update hyp alpha alg halpha k hk
  change z (k + 1) = z k - c • G at hznext
  have hsub : z (k + 1) - xstar = (z k - xstar) - c • G := by
    rw [hznext]
    abel
  change ((alpha - 1)^2 / (2 * hyp.s * q^2)) *
      (‖z k - xstar‖^2 - ‖z (k + 1) - xstar‖^2) =
    ((alpha - 1) / q) * inner ℝ G (z k - xstar) - hyp.s / 2 * ‖G‖^2
  have hn : ‖z k - xstar - c • G‖^2 =
      ‖z k - xstar‖^2 - 2 * inner ℝ (z k - xstar) (c • G) + ‖c • G‖^2 := by
    rw [norm_sub_sq_real]
  rw [hsub, hn, inner_smul_right, real_inner_comm,
    norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hyp.s_pos (div_pos hq (by linarith)))]
  dsimp only [c]
  field_simp [hs0, ha10, hq0]
  ring

/-- Weighted combination of the two finite-tail descent comparisons. -/
private theorem tail_two_point_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha)
    (F : H → EReal) (hF : ∀ u, F u = hyp.psi u + (hyp.phi u : EReal))
    (xstar : H) (hFstar_real : F xstar = ((F xstar).toReal : EReal))
    (hF_tail_real : ∀ n : ℕ,
      F (alg.x (n + 2)) = ((F (alg.x (n + 2))).toReal : EReal))
    (theta : ℕ → ℝ)
    (htheta : ∀ n, theta n = (F (alg.x (n + 2))).toReal - (F xstar).toReal)
    (halpha : 3 < alpha) (k : ℕ) (hk : 2 ≤ k) :
    theta (k - 1) ≤ ((k : ℝ) / ((k : ℝ) + alpha - 1)) * theta (k - 2) +
      ((alpha - 1) / ((k : ℝ) + alpha - 1)) *
        inner ℝ (forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k))
          (zSequence alg.x alg.y alpha (by linarith) k - xstar) -
        hyp.s / 2 * ‖forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)‖ ^ 2 := by
  let G := forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)
  let q : ℝ := (k : ℝ) + alpha - 1
  have hkR : 2 ≤ (k : ℝ) := by exact_mod_cast hk
  have ha1 : 0 < alpha - 1 := by linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq0 : q ≠ 0 := ne_of_gt hq
  have ha10 : alpha - 1 ≠ 0 := ne_of_gt ha1
  have hkq : 0 ≤ (k : ℝ) / q := div_nonneg (by positivity) hq.le
  have haq : 0 ≤ (alpha - 1) / q := div_nonneg ha1.le hq.le
  have hnext : F (alg.x (k + 1)) = ((F (alg.x (k + 1))).toReal : EReal) := by
    simpa only [show k - 1 + 2 = k + 1 by omega] using hF_tail_real (k - 1)
  have hcur : F (alg.x k) = ((F (alg.x k)).toReal : EReal) := by
    simpa only [show k - 2 + 2 = k by omega] using hF_tail_real (k - 2)
  have hx := tail_real_forward_backward_descent hyp alpha alg F hF k hk
    (alg.x k) hnext hcur
  have hs := tail_real_forward_backward_descent hyp alpha alg F hF k hk
    xstar hnext hFstar_real
  change (F (alg.x (k + 1))).toReal ≤ (F (alg.x k)).toReal +
    inner ℝ G (alg.y k - alg.x k) - hyp.s / 2 * ‖G‖ ^ 2 at hx
  change (F (alg.x (k + 1))).toReal ≤ (F xstar).toReal +
    inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2 at hs
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hx hkq)
    (mul_le_mul_of_nonneg_left hs haq)
  have hcoef : (k : ℝ) / q + (alpha - 1) / q = 1 := by
    dsimp [q] at hq0 ⊢
    field_simp [hq0]
    ring
  have hvec : ((k : ℝ) / q) • (alg.y k - alg.x k) +
      ((alpha - 1) / q) • (alg.y k - xstar) =
        ((alpha - 1) / q) • (zSequence alg.x alg.y alpha (by linarith) k - xstar) := by
    have hy : ((alpha - 1) / q) * (q / (alpha - 1)) = 1 := by
      field_simp [hq0, ha10]
    have hx' : ((alpha - 1) / q) * ((k : ℝ) / (alpha - 1)) = (k : ℝ) / q := by
      field_simp [hq0, ha10]
    have hz : ((alpha - 1) / q) • zSequence alg.x alg.y alpha (by linarith) k =
        alg.y k - ((k : ℝ) / q) • alg.x k := by
      rw [zSequence, smul_sub, smul_smul, smul_smul, hy, hx', one_smul]
    calc
      ((k : ℝ) / q) • (alg.y k - alg.x k) +
          ((alpha - 1) / q) • (alg.y k - xstar) =
          ((((k : ℝ) / q) + (alpha - 1) / q) • alg.y k -
            ((k : ℝ) / q) • alg.x k) - ((alpha - 1) / q) • xstar := by module
      _ = (alg.y k - ((k : ℝ) / q) • alg.x k) - ((alpha - 1) / q) • xstar := by
        rw [hcoef, one_smul]
      _ = ((alpha - 1) / q) • zSequence alg.x alg.y alpha (by linarith) k -
          ((alpha - 1) / q) • xstar := by rw [hz]
      _ = ((alpha - 1) / q) • (zSequence alg.x alg.y alpha (by linarith) k - xstar) := by
        rw [smul_sub]
  have hinner : ((k : ℝ) / q) * inner ℝ G (alg.y k - alg.x k) +
      ((alpha - 1) / q) * inner ℝ G (alg.y k - xstar) =
        ((alpha - 1) / q) * inner ℝ G (zSequence alg.x alg.y alpha (by linarith) k - xstar) := by
    rw [← inner_smul_right, ← inner_smul_right, ← inner_add_right, hvec, inner_smul_right]
  have hsum' : (F (alg.x (k + 1))).toReal ≤
      ((k : ℝ) / q) * (F (alg.x k)).toReal +
        ((alpha - 1) / q) * (F xstar).toReal +
        ((k : ℝ) / q) * inner ℝ G (alg.y k - alg.x k) +
        ((alpha - 1) / q) * inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2 := by
    have hscale (t : ℝ) : ((k : ℝ) / q) * t + ((alpha - 1) / q) * t = t := by
      rw [← add_mul, hcoef, one_mul]
    calc
      (F (alg.x (k + 1))).toReal = ((k : ℝ) / q) * (F (alg.x (k + 1))).toReal +
          ((alpha - 1) / q) * (F (alg.x (k + 1))).toReal := by
            rw [← add_mul, hcoef, one_mul]
      _ ≤ ((k : ℝ) / q) * ((F (alg.x k)).toReal + inner ℝ G (alg.y k - alg.x k) - hyp.s / 2 * ‖G‖ ^ 2) +
          ((alpha - 1) / q) * ((F xstar).toReal + inner ℝ G (alg.y k - xstar) - hyp.s / 2 * ‖G‖ ^ 2) := hsum
      _ = ((k : ℝ) / q) * (F (alg.x k)).toReal + ((alpha - 1) / q) * (F xstar).toReal +
          ((k : ℝ) / q) * inner ℝ G (alg.y k - alg.x k) + ((alpha - 1) / q) * inner ℝ G (alg.y k - xstar) -
            (((k : ℝ) / q) * (hyp.s / 2 * ‖G‖ ^ 2) + ((alpha - 1) / q) * (hyp.s / 2 * ‖G‖ ^ 2)) := by ring
      _ = _ := by rw [hscale]
  rw [htheta (k - 1), htheta (k - 2)]
  rw [show k - 1 + 2 = k + 1 by omega, show k - 2 + 2 = k by omega]
  dsimp only [G, q] at hsum' hinner ⊢
  have hstarcoef : ((alpha - 1) / ((k : ℝ) + alpha - 1)) * (F xstar).toReal -
      (F xstar).toReal = -((k : ℝ) / ((k : ℝ) + alpha - 1)) * (F xstar).toReal := by
    calc
      ((alpha - 1) / ((k : ℝ) + alpha - 1)) * (F xstar).toReal - (F xstar).toReal =
          (((k : ℝ) / ((k : ℝ) + alpha - 1) + (alpha - 1) / ((k : ℝ) + alpha - 1)) *
            (F xstar).toReal - (F xstar).toReal) -
              ((k : ℝ) / ((k : ℝ) + alpha - 1)) * (F xstar).toReal := by ring
      _ = -((k : ℝ) / ((k : ℝ) + alpha - 1)) * (F xstar).toReal := by
        rw [show (k : ℝ) / ((k : ℝ) + alpha - 1) + (alpha - 1) / ((k : ℝ) + alpha - 1) = 1 by
          simpa [q] using hcoef]
        ring
  linarith [hsum', hinner, hstarcoef]

/-- The scalar weighted-velocity estimate, with the first usable recurrence
at index two.  This is the tail-indexed form of the calculation in Fact 4. -/
private theorem tail_weighted_d_step (d theta : ℕ → ℝ) (alpha : ℝ)
    (hd : ∀ k, 0 ≤ d k) (htheta : ∀ k, 0 ≤ theta k) (halpha : 3 < alpha)
    (hrec : ∀ k : ℕ, 2 ≤ k → theta (k - 1) + d k ≤ theta (k - 2) +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1)) :
    ∀ n : ℕ,
      2 * ((n : ℝ) + 2) * d (n + 2) + ((n : ℝ) + 2)^2 * d (n + 2) -
          ((n : ℝ) + 1)^2 * d (n + 1) ≤
        ((n : ℝ) + 2)^2 * theta n - ((n : ℝ) + 3)^2 * theta (n + 1) +
          3 * ((n : ℝ) + 2) * theta n := by
  intro n
  let k : ℕ := n + 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hq : 0 < ((k : ℝ) + 1)^2 := sq_pos_of_pos (by linarith)
  have hden : 0 < ((k : ℝ) + alpha - 1)^2 := sq_pos_of_pos (by
    have : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith)
  have hbase : ((k : ℝ) + 1)^2 ≤ ((k : ℝ) + alpha - 1)^2 := by
    have : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hfrac : ((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2 ≤
      ((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2 := by
    apply (div_le_div_iff₀ hden hq).2
    exact mul_le_mul_of_nonneg_left hbase (sq_nonneg _)
  have hrec' : theta (k - 1) + d k ≤ theta (k - 2) +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1) := by
    calc
      theta (k - 1) + d k ≤ theta (k - 2) +
          (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1) := hrec k hk
      _ ≤ theta (k - 2) + (((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1) := by
        gcongr
        exact hd (k - 1)
  have hmul := mul_le_mul_of_nonneg_left hrec' hq.le
  have hcancel : ((k : ℝ) + 1)^2 *
      ((((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1)) =
        ((k : ℝ) - 1)^2 * d (k - 1) := by
    field_simp [ne_of_gt hq]
  have hclear : ((k : ℝ) + 1)^2 * d k - ((k : ℝ) - 1)^2 * d (k - 1) ≤
      ((k : ℝ) + 1)^2 * (theta (k - 2) - theta (k - 1)) := by
    rw [show ((k : ℝ) + 1)^2 * (theta (k - 1) + d k) =
      ((k : ℝ) + 1)^2 * theta (k - 1) + ((k : ℝ) + 1)^2 * d k by ring,
      show ((k : ℝ) + 1)^2 * (theta (k - 2) +
        (((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1)) =
        ((k : ℝ) + 1)^2 * theta (k - 2) + ((k : ℝ) - 1)^2 * d (k - 1) by
          rw [mul_add, hcancel]] at hmul
    nlinarith
  have hlin : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
  have htheta_mul := mul_le_mul_of_nonneg_right hlin (htheta (k - 2))
  dsimp [k] at hclear htheta_mul ⊢
  push_cast at hclear htheta_mul ⊢
  norm_num [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hclear htheta_mul ⊢
  nlinarith [hd (n + 2)]

/-- Finite telescope for `tail_weighted_d_step`.  The terminal objective term
is retained so it can subsequently be dropped using nonnegativity. -/
private theorem tail_weighted_d_partial (d theta : ℕ → ℝ)
    (hstep : ∀ n : ℕ,
      2 * ((n : ℝ) + 2) * d (n + 2) + ((n : ℝ) + 2)^2 * d (n + 2) -
          ((n : ℝ) + 1)^2 * d (n + 1) ≤
        ((n : ℝ) + 2)^2 * theta n - ((n : ℝ) + 3)^2 * theta (n + 1) +
          3 * ((n : ℝ) + 2) * theta n) :
    ∀ K : ℕ,
      2 * (∑ i ∈ Finset.range (K + 1), ((i : ℝ) + 2) * d (i + 2)) +
          ((K : ℝ) + 2)^2 * d (K + 2) - d 1 ≤
        4 * theta 0 - ((K : ℝ) + 3)^2 * theta (K + 1) +
          3 * (∑ i ∈ Finset.range (K + 1), ((i : ℝ) + 2) * theta i) := by
  intro K
  induction K with
  | zero =>
      have hs := hstep 0
      norm_num [Finset.sum_range_succ] at hs ⊢
      nlinarith
  | succ K ih =>
      have hs := hstep (K + 1)
      simp only [Finset.sum_range_succ] at ih ⊢
      push_cast at ih hs ⊢
      nlinarith

/-- A shifted Lyapunov telescope.  The finite-tail formulation is needed
because the prescribed first two iterates need not have finite objective. -/
private theorem tail_weighted_objective_summable (theta E : ℕ → ℝ)
    (s alpha : ℝ) (halpha : 3 < alpha) (hs : 0 < s)
    (htheta : ∀ n, 0 ≤ theta n) (hE : ∀ n, 0 ≤ E n)
    (hrec : ∀ n, E (n + 1) + 2 * s * ((alpha - 3) / (alpha - 1)) *
      ((n : ℝ) + 2) * theta n ≤ E n) :
    Summable (fun n : ℕ => (n : ℝ) * theta n) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * theta n
  let c : ℝ := 2 * s * ((alpha - 3) / (alpha - 1))
  have hc : 0 < c := by
    dsimp [c]
    have ha3 : 0 < alpha - 3 := by linarith
    have ha1 : 0 < alpha - 1 := by linarith
    positivity
  have hfnn : ∀ n, 0 ≤ f n := fun n =>
    mul_nonneg (Nat.cast_nonneg n) (htheta n)
  have hstep : ∀ n, c * f n + E (n + 1) ≤ E n := by
    intro n
    have hr := hrec n
    dsimp [c, f]
    nlinarith [htheta n]
  have hpartial : ∀ n : ℕ,
      c * (∑ i ∈ Finset.range (n + 1), f i) + E (n + 1) ≤ E 0 := by
    intro n
    induction n with
    | zero =>
        simpa [f] using hstep 0
    | succ n ih =>
        rw [Finset.sum_range_succ]
        nlinarith [hstep (n + 1)]
  have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, f i ≤ E 0 / c := by
    intro m
    cases m with
    | zero =>
        simp
        exact div_nonneg (hE 0) hc.le
    | succ n =>
        apply (le_div_iff₀ hc).2
        have hb : c * (∑ i ∈ Finset.range (n + 1), f i) ≤ E 0 := by
          linarith [hpartial n, hE (n + 1)]
        simpa [mul_comm] using hb
  simpa [f] using summable_of_sum_range_le hfnn hrange

/-- The scaled tail velocity plus the adjacent scaled objective gap has a
finite limit.  This is the shifted version of Lemma 2, needed because only
the objective values from index two onwards are known to be finite. -/
private theorem tail_scaled_velocity_objective_limit_exists
    (d theta : ℕ → ℝ) (alpha : ℝ) (hd : ∀ n, 0 ≤ d n)
    (htheta : ∀ n, 0 ≤ theta n) (halpha : 3 < alpha)
    (hrec : ∀ k : ℕ, 2 ≤ k → theta (k - 1) + d k ≤ theta (k - 2) +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1))
    (hsum : Summable (fun n : ℕ => (n : ℝ) * theta n)) :
    ∃ l : ℝ, Filter.Tendsto (fun n : ℕ =>
      ((n : ℝ) + 2)^2 * d (n + 2) + ((n : ℝ) + 3)^2 * theta (n + 1))
      Filter.atTop (nhds l) := by
  let u : ℕ → ℝ := fun n =>
    ((n : ℝ) + 2)^2 * d (n + 2) + ((n : ℝ) + 3)^2 * theta (n + 1)
  let b : ℕ → ℝ := fun n => (2 * (n : ℝ) + 7) * theta (n + 2)
  have hlower : ∃ m : ℝ, ∀ n, m ≤ u n := by
    refine ⟨0, fun n => ?_⟩
    dsimp [u]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hd (n + 2)))
      (mul_nonneg (sq_nonneg _) (htheta (n + 1)))
  have hb : ∀ n, 0 ≤ b n := by
    intro n
    dsimp [b]
    exact mul_nonneg (by positivity) (htheta (n + 2))
  have htail : Summable (fun n : ℕ => ((n : ℝ) + 2) * theta (n + 2)) := by
    have h := (summable_nat_add_iff 2).2 hsum
    simpa [Nat.cast_add] using h
  have hbsum : Summable b := by
    have hthetaTail : Summable (fun n : ℕ => theta (n + 2)) := by
      apply Summable.of_norm_bounded_eventually_nat htail
      filter_upwards [] with n
      rw [Real.norm_eq_abs, abs_of_nonneg (htheta (n + 2))]
      have hn : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact le_mul_of_one_le_left (htheta (n + 2)) hn
    have hbsum0 := (htail.mul_left 2).add (hthetaTail.mul_left 3)
    apply hbsum0.congr
    intro n
    dsimp [b]
    push_cast
    ring
  have hinc : ∀ n, u (n + 1) - u n ≤ b n := by
    intro n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden : 0 < (n : ℝ) + alpha + 2 := by linarith
    have hratio : ((n : ℝ) + 3)^2 / ((n : ℝ) + alpha + 2)^2 ≤ 1 := by
      apply (div_le_iff₀ (sq_pos_of_pos hden)).2
      nlinarith
    have hcoeff : ((n : ℝ) + 3)^2 *
        ((((n : ℝ) + 2)^2 / ((n : ℝ) + alpha + 2)^2) * d (n + 2)) ≤
        ((n : ℝ) + 2)^2 * d (n + 2) := by
      have hnd : 0 ≤ ((n : ℝ) + 2)^2 * d (n + 2) :=
        mul_nonneg (sq_nonneg _) (hd (n + 2))
      calc
        ((n : ℝ) + 3)^2 *
            ((((n : ℝ) + 2)^2 / ((n : ℝ) + alpha + 2)^2) * d (n + 2)) =
            (((n : ℝ) + 3)^2 / ((n : ℝ) + alpha + 2)^2) *
              (((n : ℝ) + 2)^2 * d (n + 2)) := by ring
        _ ≤ 1 * (((n : ℝ) + 2)^2 * d (n + 2)) :=
          mul_le_mul_of_nonneg_right hratio hnd
        _ = ((n : ℝ) + 2)^2 * d (n + 2) := by ring
    have hr := hrec (n + 3) (by omega)
    norm_num [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hr
    rw [show n + 3 - 2 = n + 1 by omega,
      show (n : ℝ) + 3 - 1 = (n : ℝ) + 2 by ring,
      show (n : ℝ) + 3 + alpha - 1 = (n : ℝ) + alpha + 2 by ring] at hr
    have hmul := mul_le_mul_of_nonneg_left hr (sq_nonneg ((n : ℝ) + 3))
    dsimp [u, b]
    norm_num [Nat.cast_add, Nat.cast_one]
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
    linarith only [hmul, hcoeff]
  exact one_sided_summable_increments_converges u b hlower hb hbsum hinc

/-- A nonnegative convergent sequence with a summable harmonic weighting has
zero limit.  This tail-indexed version is used for the finite objective tail. -/
private theorem tail_harmonic_weighted_limit_eq_zero {u : ℕ → ℝ} {l : ℝ}
    (hu : ∀ k, 0 ≤ u k)
    (hlim : Filter.Tendsto u Filter.atTop (nhds l))
    (hsum : Summable (fun k => u k / ((k : ℝ) + 3))) :
    l = 0 := by
  have hl_nonneg : 0 ≤ l := by
    apply ge_of_tendsto hlim
    filter_upwards [] with k
    exact hu k
  by_contra hne
  have hl : 0 < l := lt_of_le_of_ne hl_nonneg (Ne.symm hne)
  have h_eventual : ∀ᶠ k : ℕ in Filter.atTop, l / 2 ≤ u k := by
    have hnear : ∀ᶠ k : ℕ in Filter.atTop, u k ∈ Set.Ioi (l / 2) :=
      hlim (Ioi_mem_nhds (by linarith))
    filter_upwards [hnear] with k hk
    exact le_of_lt hk
  have hmajor : ∀ᶠ k : ℕ in Filter.atTop,
      (l / 2) / ((k : ℝ) + 3) ≤ u k / ((k : ℝ) + 3) := by
    filter_upwards [h_eventual] with k hk
    exact (div_le_div_iff_of_pos_right (by positivity)).2 hk
  have hscaled : Summable (fun k : ℕ => (l / 2) / ((k : ℝ) + 3)) :=
    Summable.of_norm_bounded_eventually_nat hsum (by
      filter_upwards [hmajor] with k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact hk)
  have hharmonic : Summable (fun k : ℕ => 1 / ((k : ℝ) + 3)) := by
    have hscale := hscaled.mul_left (l / 2)⁻¹
    convert hscale using 1
    ext k
    field_simp [ne_of_gt (by linarith : l / 2 > 0)]
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 3).mp (by simpa [Nat.cast_add] using hharmonic)

set_option maxHeartbeats 800000 in
/-- Theorem 3: the generated sequence converges weakly to a minimizer. -/
theorem accelerated_weak_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H) (alpha : ℝ)
    (alg : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 < alpha) :
    ∃ z ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)), WeaklyConverges alg.x z := by
  let F : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
  have hF_not_bot : ∀ u : H, F u ≠ ⊥ := by
    intro u
    simpa [F] using objective_ne_bot hyp u
  rcases hyp.minimizers_nonempty with ⟨xstar, hxstar⟩
  have hxstarF : xstar ∈ argminSet F := by
    simpa [F] using hxstar
  have hF_tail_top : ∀ n : ℕ, F (alg.x (n + 2)) ≠ ⊤ :=
    postprox_objective_finite_tail hyp alpha alg
  have hF_tail_real : ∀ n : ℕ,
      F (alg.x (n + 2)) = ((F (alg.x (n + 2))).toReal : EReal) := by
    intro n
    exact (EReal.coe_toReal (hF_tail_top n) (hF_not_bot _)).symm
  have hFstar_top : F xstar ≠ ⊤ := by
    rcases hyp.psi_proper.2 with ⟨u, hu⟩
    have hFu_top : F u ≠ ⊤ := by
      have hpsi_top : hyp.psi u ≠ ⊤ :=
        ne_of_lt hu
      exact EReal.add_ne_top hpsi_top (by simp [F])
    intro htop
    have hmin := hxstarF u
    rw [htop] at hmin
    exact (not_le_of_gt (lt_top_iff_ne_top.mpr hFu_top)) hmin
  have hFstar_real : F xstar = ((F xstar).toReal : EReal) :=
    (EReal.coe_toReal hFstar_top (hF_not_bot _)).symm
  let theta : ℕ → ℝ := fun n => (F (alg.x (n + 2))).toReal - (F xstar).toReal
  have htheta_nonneg : ∀ n : ℕ, 0 ≤ theta n := by
    intro n
    have hmin := hxstarF (alg.x (n + 2))
    rw [hFstar_real, hF_tail_real n] at hmin
    have hmin_real : (F xstar).toReal ≤ (F (alg.x (n + 2))).toReal := by
      exact_mod_cast hmin
    dsimp [theta]
    linarith
  let d : ℕ → ℝ := fun k => ‖alg.x (k + 1) - alg.x k‖ ^ 2 / (2 * hyp.s)
  have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := by
    intro k
    dsimp [d]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hyp.s_pos.le)
  have htail_recurrence : ∀ k : ℕ, 2 ≤ k →
      theta (k - 1) + d k ≤ theta (k - 2) +
        (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    simpa only [d, Nat.sub_add_cancel hk1] using tail_one_step_recurrence hyp alpha alg F
      (by intro u; rfl) xstar hFstar_real hF_tail_real theta (by intro n; rfl) k hk
  have ha1 : 0 < alpha - 1 := by linarith
  let z : ℕ → H := zSequence alg.x alg.y alpha (by linarith)
  let E : ℕ → ℝ := fun n =>
    (2 * hyp.s / (alpha - 1)) * ((n : ℝ) + alpha)^2 * theta n +
      (alpha - 1) * ‖z (n + 2) - xstar‖^2
  have hE_nonneg : ∀ n, 0 ≤ E n := by
    intro n
    dsimp [E]
    apply add_nonneg
    · exact mul_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hyp.s_pos.le) ha1.le)
          (sq_nonneg _))
        (htheta_nonneg n)
    · exact mul_nonneg ha1.le (sq_nonneg _)
  have hEnergyRec : ∀ n, E (n + 1) +
      2 * hyp.s * ((alpha - 3) / (alpha - 1)) * ((n : ℝ) + 2) * theta n ≤ E n := by
    intro n
    let k : ℕ := n + 2
    let q : ℝ := (k : ℝ) + alpha - 1
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hq : 0 < q := by
      dsimp [q]
      have : 2 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hscl : 0 < 2 * hyp.s * q^2 / (alpha - 1) := by
      exact div_pos (mul_pos (mul_pos (by norm_num) hyp.s_pos) (sq_pos_of_pos hq)) ha1
    have htwo := tail_two_point_descent hyp alpha alg F (by intro u; rfl)
      xstar hFstar_real hF_tail_real theta (by intro i; rfl) halpha k hk
    have hnorm := tail_z_norm_square hyp alpha alg xstar (by linarith) k hk
    have htwo' : theta (n + 1) ≤ ((k : ℝ) / q) * theta n +
        ((alpha - 1) / q) *
          inner ℝ (forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k))
            (z k - xstar) - hyp.s / 2 *
              ‖forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)‖^2 := by
      dsimp [k, q] at htwo ⊢
      norm_num [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at htwo ⊢
      simpa [z] using htwo
    have hmul := mul_le_mul_of_nonneg_left htwo' hscl.le
    have hs0 : hyp.s ≠ 0 := ne_of_gt hyp.s_pos
    have hq0 : q ≠ 0 := ne_of_gt hq
    have ha10 : alpha - 1 ≠ 0 := ne_of_gt ha1
    have hnorm' : ((alpha - 1)^2 / (2 * hyp.s * q^2)) *
        (‖z k - xstar‖^2 - ‖z (k + 1) - xstar‖^2) =
        ((alpha - 1) / q) *
          inner ℝ (forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k))
            (z k - xstar) - hyp.s / 2 *
              ‖forwardBackwardResidual hyp.phi alg.differentiable_phi alg.proximal_mapping (alg.y k)‖^2 := by
      simpa [z, q] using hnorm
    have hmain : 2 * hyp.s * q^2 / (alpha - 1) * theta (n + 1) +
        (alpha - 1) * ‖z (k + 1) - xstar‖^2 ≤
        2 * hyp.s * (k : ℝ) * q / (alpha - 1) * theta n +
          (alpha - 1) * ‖z k - xstar‖^2 := by
      field_simp [hs0, hq0, ha10] at hmul hnorm' ⊢
      nlinarith [hmul, hnorm']
    have hident : ((n : ℝ) + alpha)^2 =
        (k : ℝ) * q + (alpha - 3) * (k : ℝ) + (alpha - 2)^2 := by
      dsimp [k, q]
      push_cast
      ring
    have hdrop : 0 ≤ (alpha - 2)^2 * theta n :=
      mul_nonneg (sq_nonneg _) (htheta_nonneg n)
    dsimp [E]
    rw [show ((↑(n + 1) : ℝ) + alpha)^2 = q^2 by
      dsimp [q, k]
      push_cast
      ring]
    field_simp [hs0, hq0, ha10] at hmain ⊢
    have hcoeff : 2 * hyp.s * ((n : ℝ) + alpha)^2 * theta n =
        2 * hyp.s * (k : ℝ) * q * theta n +
          2 * hyp.s * (alpha - 3) * (k : ℝ) * theta n +
            2 * hyp.s * (alpha - 2)^2 * theta n := by
      rw [hident]
      ring
    have hdrop' : 0 ≤ 2 * hyp.s * (alpha - 2)^2 * theta n := by
      nlinarith [hdrop, hyp.s_pos]
    dsimp [k] at hmain hcoeff ⊢
    push_cast at hmain hcoeff ⊢
    nlinarith [hmain, hcoeff, hdrop']
  have hsumTheta : Summable (fun n : ℕ => (n : ℝ) * theta n) :=
    tail_weighted_objective_summable theta E hyp.s alpha halpha hyp.s_pos
      htheta_nonneg hE_nonneg hEnergyRec
  have hsumThetaShiftWeight : Summable (fun n : ℕ =>
      ((n : ℝ) + 1) * theta (n + 1)) := by
    have h := (summable_nat_add_iff 1).2 hsumTheta
    simpa [Nat.cast_add] using h
  have hsumThetaShift : Summable (fun n : ℕ => theta (n + 1)) := by
    apply Summable.of_norm_bounded_eventually_nat hsumThetaShiftWeight
    filter_upwards [] with n
    rw [Real.norm_eq_abs, abs_of_nonneg (htheta_nonneg (n + 1))]
    have hn : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_mul_of_one_le_left (htheta_nonneg (n + 1)) hn
  have hsumTheta0 : Summable theta := by
    rw [← summable_nat_add_iff 1]
    exact hsumThetaShift
  have hsumThetaTail : Summable (fun n : ℕ => ((n : ℝ) + 2) * theta n) := by
    have h := hsumTheta.add (hsumTheta0.mul_left 2)
    apply h.congr
    intro n
    ring
  have hDStep := tail_weighted_d_step d theta alpha hd_nonneg htheta_nonneg halpha
    htail_recurrence
  have hDPartial := tail_weighted_d_partial d theta hDStep
  let C : ℝ := (d 1 + 4 * theta 0 +
    3 * ∑' i : ℕ, ((i : ℝ) + 2) * theta i) / 2
  have hC : 0 ≤ C := by
    dsimp [C]
    have htsum : 0 ≤ ∑' i : ℕ, ((i : ℝ) + 2) * theta i :=
      tsum_nonneg fun i => mul_nonneg (by positivity) (htheta_nonneg i)
    nlinarith [hd_nonneg 1, htheta_nonneg 0]
  have hsumD : Summable (fun n : ℕ => ((n : ℝ) + 2) * d (n + 2)) := by
    refine summable_of_sum_range_le (c := C) (fun n => ?_) (fun N => ?_)
    · exact mul_nonneg (by positivity) (hd_nonneg (n + 2))
    · cases N with
      | zero => simpa using hC
      | succ K =>
          have hp := hDPartial K
          have htheta_sum : ∑ i ∈ Finset.range (K + 1),
              ((i : ℝ) + 2) * theta i ≤ ∑' i : ℕ, ((i : ℝ) + 2) * theta i :=
            Summable.sum_le_tsum (Finset.range (K + 1))
              (fun i _ => mul_nonneg (by positivity) (htheta_nonneg i)) hsumThetaTail
          have hdterm : 0 ≤ ((K : ℝ) + 2)^2 * d (K + 2) :=
            mul_nonneg (sq_nonneg _) (hd_nonneg (K + 2))
          have hthetaterm : 0 ≤ ((K : ℝ) + 3)^2 * theta (K + 1) :=
            mul_nonneg (sq_nonneg _) (htheta_nonneg (K + 1))
          dsimp [C]
          nlinarith
  have hsumVelSq : Summable (fun n : ℕ =>
      ((n : ℝ) + 2) * ‖alg.x (n + 3) - alg.x (n + 2)‖^2) := by
    have h := hsumD.mul_left (2 * hyp.s)
    apply h.congr
    intro n
    dsimp [d]
    field_simp [ne_of_gt hyp.s_pos]
  have htheta_zero : Filter.Tendsto theta Filter.atTop (nhds 0) :=
    hsumTheta0.tendsto_atTop_zero
  have hvelocity := accelerated_rates_velocity hyp alg halpha xstar hxstar
  have hshift := hvelocity.comp (Filter.tendsto_add_atTop_nat 2)
  have hscaledVelZero : Filter.Tendsto (fun n : ℕ =>
      ((n : ℝ) + 2)^2 * ‖alg.x (n + 3) - alg.x (n + 2)‖^2)
      Filter.atTop (nhds 0) := by
    have hs := hshift.pow 2
    have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, mul_pow, hzero,
      Nat.add_assoc] using hs
  have hdistance_step : ∀ (w : H), w ∈ argminSet F → ∀ k : ℕ, 1 ≤ k →
      let h : ℕ → ℝ := fun j => ‖alg.x j - w‖ ^ 2
      ((k : ℝ) + alpha - 1) * (h (k + 1) - h k) -
          ((k : ℝ) - 1) * (h k - h (k - 1)) ≤
        2 * ((k : ℝ) + alpha - 1) * ‖alg.x k - alg.x (k - 1)‖ ^ 2 := by
    intro w hw k hk h
    have hpostw := postprox_distance_le_extrapolated_distance hyp alpha alg halpha
      w (by simpa [F] using hw) k hk
    have hq : 0 < (k : ℝ) + alpha - 1 := by
      have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hq0 : (k : ℝ) + alpha - 1 ≠ 0 := ne_of_gt hq
    have hr0 : 0 ≤ ((k : ℝ) - 1) / ((k : ℝ) + alpha - 1) := by
      have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_nonneg (sub_nonneg.mpr hkR) hq.le
    have hr1 : ((k : ℝ) - 1) / ((k : ℝ) + alpha - 1) ≤ 1 := by
      apply (div_le_one₀ hq).2
      linarith
    have hextra : alg.y k - w = (alg.x k - w) +
        (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) • (alg.x k - alg.x (k - 1)) := by
      rw [alg.extrapolation k hk]
      abel
    have hinner : 2 * inner ℝ (alg.x k - w) (alg.x k - alg.x (k - 1)) =
        h k - h (k - 1) + ‖alg.x k - alg.x (k - 1)‖ ^ 2 := by
      dsimp [h]
      have heq : alg.x (k - 1) - w =
          (alg.x k - w) - (alg.x k - alg.x (k - 1)) := by abel
      rw [heq, norm_sub_sq_real (alg.x k - w) (alg.x k - alg.x (k - 1))]
      ring
    have hnorm : ‖alg.y k - w‖ ^ 2 = h k +
        (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) ^ 2 *
            ‖alg.x k - alg.x (k - 1)‖ ^ 2 +
        (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) *
          (2 * inner ℝ (alg.x k - w) (alg.x k - alg.x (k - 1))) := by
      rw [hextra, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs]
      have habs : |((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)| =
          ((k : ℝ) - 1) / ((k : ℝ) + alpha - 1) := abs_of_nonneg hr0
      rw [habs]
      dsimp [h]
      ring
    have hcoef : (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) ^ 2 +
        ((k : ℝ) - 1) / ((k : ℝ) + alpha - 1) ≤ 2 := by
      nlinarith [sq_nonneg (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1) - 1)]
    rw [hnorm, hinner] at hpostw
    have hcoef_mul := mul_le_mul_of_nonneg_right hcoef
      (sq_nonneg ‖alg.x k - alg.x (k - 1)‖)
    have hstep : h (k + 1) - h k ≤
        (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) * (h k - h (k - 1)) +
          2 * ‖alg.x k - alg.x (k - 1)‖ ^ 2 := by
      change h (k + 1) ≤ _ at hpostw
      linarith only [hpostw, hcoef_mul]
    have hmul := mul_le_mul_of_nonneg_left hstep hq.le
    rw [mul_add, ← mul_assoc,
      show ((k : ℝ) + alpha - 1) * (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) =
        (k : ℝ) - 1 by field_simp] at hmul
    linarith only [hmul]
  have hdistance_increment : ∀ (w : H), w ∈ argminSet F →
      let h : ℕ → ℝ := fun j => ‖alg.x j - w‖ ^ 2
      let delta : ℕ → ℝ := fun n =>
        ((n : ℝ) + 1) * (h (n + 2) - h (n + 1)) + (alpha - 1) * h (n + 2)
      ∀ n, delta (n + 1) - delta n ≤
        2 * ((n : ℝ) + alpha + 1) * ‖alg.x (n + 2) - alg.x (n + 1)‖ ^ 2 := by
    intro w hw h delta n
    have hs := hdistance_step w hw (n + 2) (by omega)
    rw [show n + 2 - 1 = n + 1 by omega] at hs
    dsimp [h, delta]
    norm_num [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hs ⊢
    linarith
  have hvelocity_majorant_summable : Summable (fun n : ℕ =>
      2 * ((n : ℝ) + alpha + 1) * ‖alg.x (n + 2) - alg.x (n + 1)‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    apply (hsumVelSq.mul_left (alpha + 2)).of_norm_bounded_eventually_nat
    filter_upwards [] with n
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hcoef : 2 * ((n : ℝ) + alpha + 2) ≤
        (alpha + 2) * ((n : ℝ) + 2) := by
      nlinarith [mul_nonneg hn (show 0 ≤ alpha by linarith)]
    have hweight : 0 ≤ 2 * ((n : ℝ) + alpha + 2) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by push_cast; linarith) (sq_nonneg _))]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖alg.x (n + 3) - alg.x (n + 2)‖)
    linarith only [hmul]
  have hscaledVelPrevious : Filter.Tendsto (fun n : ℕ =>
      ((n : ℝ) + 1)^2 * ‖alg.x (n + 2) - alg.x (n + 1)‖^2)
      Filter.atTop (nhds 0) := by
    have hshift := hscaledVelZero.comp (Filter.tendsto_sub_atTop_nat 1)
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have h2 : n - 1 + 2 = n + 1 := by omega
    have h3 : n - 1 + 3 = n + 2 := by omega
    rw [h2, h3, Nat.cast_sub hn]
    ring
  have hscaledVelPrevious_bdd : ∃ M : ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1)^2 * ‖alg.x (n + 2) - alg.x (n + 1)‖^2 ≤ M := by
    rcases hscaledVelPrevious.bddAbove_range with ⟨M, hM⟩
    exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
  have hz_eq (n : ℕ) : z (n + 2) = alg.x (n + 2) +
      (((n : ℝ) + 1) / (alpha - 1)) • (alg.x (n + 2) - alg.x (n + 1)) := by
    change zSequence alg.x alg.y alpha (by linarith) (n + 2) = _
    rw [zSequence_eq_iterate alg.x alg.y alpha (by linarith) (n + 2) (by omega)
      (alg.extrapolation (n + 2) (by omega))]
    rw [show n + 2 - 1 = n + 1 by omega]
    congr 2
    push_cast
    ring
  have hdelta_id (w : H) (n : ℕ) :
      let h : ℕ → ℝ := fun j => ‖alg.x j - w‖ ^ 2
      ((n : ℝ) + 1) * (h (n + 2) - h (n + 1)) + (alpha - 1) * h (n + 2) =
        (alpha - 1) * ‖z (n + 2) - w‖^2 -
          (((n : ℝ) + 1) + ((n : ℝ) + 1)^2 / (alpha - 1)) *
            ‖alg.x (n + 2) - alg.x (n + 1)‖^2 := by
    intro h
    let v : H := alg.x (n + 2) - alg.x (n + 1)
    let a : ℝ := ((n : ℝ) + 1) / (alpha - 1)
    have hinner : 2 * inner ℝ (alg.x (n + 2) - w) v =
        h (n + 2) - h (n + 1) + ‖v‖ ^ 2 := by
      dsimp [h]
      have heq : alg.x (n + 1) - w = (alg.x (n + 2) - w) - v := by
        dsimp [v]
        abel
      rw [heq, norm_sub_sq_real (alg.x (n + 2) - w) v]
      ring
    rw [hz_eq n]
    change _ = (alpha - 1) * ‖alg.x (n + 2) + a • v - w‖^2 - _
    rw [show alg.x (n + 2) + a • v - w = (alg.x (n + 2) - w) + a • v by abel,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ a from div_nonneg (by positivity) ha1.le)]
    rw [show 2 * (a * inner ℝ (alg.x (n + 2) - w) v) =
      a * (2 * inner ℝ (alg.x (n + 2) - w) v) by ring, hinner]
    dsimp [h]
    dsimp [a]
    field_simp [ne_of_gt ha1]
    ring
  have hdelta_lower : ∀ (w : H), w ∈ argminSet F →
      let h : ℕ → ℝ := fun j => ‖alg.x j - w‖ ^ 2
      let delta : ℕ → ℝ := fun n =>
        ((n : ℝ) + 1) * (h (n + 2) - h (n + 1)) + (alpha - 1) * h (n + 2)
      ∃ m : ℝ, ∀ n, m ≤ delta n := by
    intro w hw h delta
    rcases hscaledVelPrevious_bdd with ⟨M, hM⟩
    have ha : 0 < alpha - 1 := by linarith
    have hM0 : 0 ≤ M := by
      have h0 := hM 0
      norm_num at h0
      exact le_trans (sq_nonneg _) h0
    refine ⟨-(1 + (alpha - 1)⁻¹) * M, ?_⟩
    intro n
    let v : H := alg.x (n + 2) - alg.x (n + 1)
    have hden : 0 < ((n : ℝ) + 1)^2 := sq_pos_of_pos (by positivity)
    have hfrac1 : ((n : ℝ) + 1) / ((n : ℝ) + 1)^2 ≤ 1 := by
      apply (div_le_one₀ hden).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
    have hfrac2 : ((n : ℝ) + 1)^2 / ((n : ℝ) + 1)^2 ≤ 1 := by
      rw [div_self (ne_of_gt hden)]
    have hrem : (((n : ℝ) + 1) + ((n : ℝ) + 1)^2 / (alpha - 1)) * ‖v‖^2 ≤
        (1 + (alpha - 1)⁻¹) * M := by
      calc
        (((n : ℝ) + 1) + ((n : ℝ) + 1)^2 / (alpha - 1)) * ‖v‖^2 =
            (((n : ℝ) + 1) / ((n : ℝ) + 1)^2 +
              (((n : ℝ) + 1)^2 / ((n : ℝ) + 1)^2) / (alpha - 1)) *
                (((n : ℝ) + 1)^2 * ‖v‖^2) := by
              field_simp [ne_of_gt hden]
        _ ≤ (1 + (alpha - 1)⁻¹) * (((n : ℝ) + 1)^2 * ‖v‖^2) := by
               have hcoeff := add_le_add hfrac1 (div_le_div_of_nonneg_right hfrac2 ha.le)
               rw [one_div] at hcoeff
               exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ ≤ (1 + (alpha - 1)⁻¹) * M := by
              apply mul_le_mul_of_nonneg_left (hM n)
              exact add_nonneg (by norm_num) (inv_nonneg.mpr ha.le)
    change ((n : ℝ) + 1) * (h (n + 2) - h (n + 1)) + (alpha - 1) * h (n + 2) ≥ _
    rw [hdelta_id w n]
    change _ ≤ (alpha - 1) * ‖z (n + 2) - w‖^2 -
      (((n : ℝ) + 1) + ((n : ℝ) + 1)^2 / (alpha - 1)) * ‖v‖^2
    have hnonneg : 0 ≤ (alpha - 1) * ‖z (n + 2) - w‖^2 :=
      mul_nonneg ha.le (sq_nonneg _)
    nlinarith
  have hF_convex : ∀ (u v : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
      F ((1 - t) • u + t • v) ≤
        ((1 - t : ℝ) : EReal) * F u + (t : EReal) * F v := by
    intro u v t ht0 ht1
    have hpsi := hyp.psi_convex u v t ht0 ht1
    have hphi := hyp.phi_convex.2 (Set.mem_univ u) (Set.mem_univ v)
      (sub_nonneg.mpr ht1) ht0 (by ring : 1 - t + t = 1)
    have hphi' : (hyp.phi ((1 - t) • u + t • v) : EReal) ≤
        ((1 - t) * hyp.phi u + t * hyp.phi v : ℝ) := by
      exact_mod_cast hphi
    have ha : 0 ≤ ((1 - t : ℝ) : EReal) := by exact_mod_cast sub_nonneg.mpr ht1
    have hb : 0 ≤ (t : EReal) := by exact_mod_cast ht0
    dsimp only [F]
    rw [EReal.left_distrib_of_nonneg_of_ne_top ha (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top hb (EReal.coe_ne_top _)]
    push_cast at hphi'
    simpa only [add_add_add_comm] using add_le_add hpsi hphi'
  have hF_lsc : LowerSemicontinuous F := by
    apply hyp.psi_lsc.add'
      (continuous_coe_real_ereal.comp hyp.phi_continuously_differentiable.continuous).lowerSemicontinuous
    intro u
    exact EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hF_lim : Filter.Tendsto (F ∘ alg.x) Filter.atTop (nhds (F xstar)) := by
    apply (Filter.tendsto_add_atTop_iff_nat 2).mp
    have hr : Filter.Tendsto (fun n : ℕ => (F (alg.x (n + 2))).toReal)
        Filter.atTop (nhds (F xstar).toReal) := by
      simpa only [zero_add, theta, sub_add_cancel] using htheta_zero.add_const (F xstar).toReal
    rw [hFstar_real]
    apply ((continuous_coe_real_ereal.tendsto _).comp hr).congr
    intro n
    exact (hF_tail_real n).symm
  apply opialLemma alg.x (argminSet F) ⟨xstar, hxstarF⟩
  · intro w hw
    let h : ℕ → ℝ := fun j => ‖alg.x j - w‖ ^ 2
    let delta : ℕ → ℝ := fun n =>
      ((n : ℝ) + 1) * (h (n + 2) - h (n + 1)) + (alpha - 1) * h (n + 2)
    let b : ℕ → ℝ := fun n =>
      2 * ((n : ℝ) + alpha + 1) * ‖alg.x (n + 2) - alg.x (n + 1)‖ ^ 2
    obtain ⟨l, hl⟩ := one_sided_summable_increments_converges delta b
      (hdelta_lower w hw) (fun n => by
        dsimp [b]
        exact mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) (sq_nonneg _))
      hvelocity_majorant_summable (hdistance_increment w hw)
    have hrem_zero : Filter.Tendsto (fun n : ℕ =>
        (((n : ℝ) + 1) + ((n : ℝ) + 1)^2 / (alpha - 1)) *
          ‖alg.x (n + 2) - alg.x (n + 1)‖^2) Filter.atTop (nhds 0) := by
      apply squeeze_zero'
      · exact Filter.Eventually.of_forall (fun n => by positivity)
      · exact Filter.Eventually.of_forall (fun n => by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          have hcoeff : (n : ℝ) + 1 ≤ ((n : ℝ) + 1)^2 := by nlinarith
          calc
            _ ≤ (((n : ℝ) + 1)^2 + ((n : ℝ) + 1)^2 / (alpha - 1)) *
                ‖alg.x (n + 2) - alg.x (n + 1)‖^2 :=
              mul_le_mul_of_nonneg_right (add_le_add_left hcoeff _) (sq_nonneg _)
            _ = (1 + (alpha - 1)⁻¹) *
                (((n : ℝ) + 1)^2 * ‖alg.x (n + 2) - alg.x (n + 1)‖^2) := by
              rw [div_eq_mul_inv]
              ring)
      · simpa only [mul_zero] using hscaledVelPrevious.const_mul (1 + (alpha - 1)⁻¹)
    have hz_sq : Filter.Tendsto (fun n : ℕ => ‖z (n + 2) - w‖^2)
        Filter.atTop (nhds (l / (alpha - 1))) := by
      have hs := (hl.add hrem_zero).div_const (alpha - 1)
      rw [add_zero] at hs
      apply hs.congr
      intro n
      apply (div_eq_iff (ne_of_gt ha1)).2
      have he := hdelta_id w n
      change delta n = _ at he
      linarith only [he]
    have hz_norm : Filter.Tendsto (fun n : ℕ => ‖z (n + 2) - w‖)
        Filter.atTop (nhds (Real.sqrt (l / (alpha - 1)))) := by
      apply ((Real.continuous_sqrt.tendsto _).comp hz_sq).congr
      intro n
      exact Real.sqrt_sq (norm_nonneg _)
    have hclose_sq : Filter.Tendsto (fun n : ℕ => ‖alg.x (n + 2) - z (n + 2)‖^2)
        Filter.atTop (nhds 0) := by
      have hs := hscaledVelPrevious.div_const ((alpha - 1)^2)
      rw [zero_div] at hs
      apply hs.congr
      intro n
      rw [hz_eq n, show alg.x (n + 2) - (alg.x (n + 2) +
        (((n : ℝ) + 1) / (alpha - 1)) • (alg.x (n + 2) - alg.x (n + 1))) =
        -((((n : ℝ) + 1) / (alpha - 1)) • (alg.x (n + 2) - alg.x (n + 1))) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      ring
    have hclose : Filter.Tendsto (fun n : ℕ => ‖alg.x (n + 2) - z (n + 2)‖)
        Filter.atTop (nhds 0) := by
      have hs := (Real.continuous_sqrt.tendsto _).comp hclose_sq
      rw [Real.sqrt_zero] at hs
      apply hs.congr
      intro n
      exact Real.sqrt_sq (norm_nonneg _)
    refine ⟨Real.sqrt (l / (alpha - 1)), (Filter.tendsto_add_atTop_iff_nat 2).mp ?_⟩
    have hlower := hz_norm.sub hclose
    have hupper := hz_norm.add hclose
    rw [sub_zero] at hlower
    rw [add_zero] at hupper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · exact Filter.Eventually.of_forall (fun n => by
        have ht := norm_add_le (z (n + 2) - alg.x (n + 2)) (alg.x (n + 2) - w)
        rw [show z (n + 2) - alg.x (n + 2) + (alg.x (n + 2) - w) = z (n + 2) - w by abel,
          norm_sub_rev (z (n + 2)) (alg.x (n + 2))] at ht
        linarith)
    · exact Filter.Eventually.of_forall (fun n => by
        have ht := norm_add_le (alg.x (n + 2) - z (n + 2)) (z (n + 2) - w)
        rw [show alg.x (n + 2) - z (n + 2) + (z (n + 2) - w) = alg.x (n + 2) - w by abel] at ht
        linarith)
  · intro w hw
    rcases hw with ⟨e, he, hweak⟩
    have hlim := hF_lim.comp he.tendsto_atTop
    have hlow := weak_lower_semicontinuous_convex F hF_not_bot hF_convex hF_lsc
      (alg.x ∘ e) w hweak
    have hlim' : Filter.Tendsto (fun n : ℕ => F ((alg.x ∘ e) n))
        Filter.atTop (nhds (F xstar)) := hlim
    rw [hlim'.liminf_eq] at hlow
    exact fun u => hlow.trans (hxstarF u)

end AttouchRate
