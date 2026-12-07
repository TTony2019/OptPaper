import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3

namespace AttouchRate

/- The following is the purely scalar part of Fact 4.  Keeping it separate
from the forward--backward calculation makes the denominator comparison used
in (18) explicit. -/
private theorem weighted_d_step (d theta : ℕ → ℝ) (alpha : ℝ)
    (hd : ∀ k, 0 ≤ d k) (htheta : ∀ k, 1 ≤ k → 0 ≤ theta k) (halpha : 3 < alpha)
    (hrec : ∀ k, 1 ≤ k → theta (k + 1) + d k ≤ theta k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1)) :
    ∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) * d k + (k : ℝ)^2 * d k - ((k : ℝ) - 1)^2 * d (k - 1) ≤
        (k : ℝ)^2 * theta k - ((k : ℝ) + 1)^2 * theta (k + 1) +
          3 * (k : ℝ) * theta k := by
  intro k hk
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have ha : 0 < alpha - 3 := by linarith
  have hq : 0 < ((k : ℝ) + 1)^2 := sq_pos_of_pos (by linarith)
  have hden : 0 < ((k : ℝ) + alpha - 1)^2 := sq_pos_of_pos (by linarith)
  have hnum : 0 ≤ ((k : ℝ) - 1)^2 := sq_nonneg _
  have hbase : ((k : ℝ) + 1)^2 ≤ ((k : ℝ) + alpha - 1)^2 := by
    nlinarith
  have hfrac : ((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2 ≤
      ((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2 := by
    apply (div_le_div_iff₀ hden hq).2
    exact mul_le_mul_of_nonneg_left hbase hnum
  have hrec' : theta (k + 1) + d k ≤ theta k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1) := by
    calc
      theta (k + 1) + d k ≤ theta k +
          (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1) := hrec k hk
      _ ≤ theta k + (((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1) := by
        gcongr
        exact hd (k - 1)
  have hmul := mul_le_mul_of_nonneg_left hrec' hq.le
  have hcancel : ((k : ℝ) + 1)^2 *
      ((((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1)) =
      ((k : ℝ) - 1)^2 * d (k - 1) := by
    field_simp [ne_of_gt hq]
  have hmul' : ((k : ℝ) + 1)^2 * theta (k + 1) + ((k : ℝ) + 1)^2 * d k ≤
      ((k : ℝ) + 1)^2 * theta k + ((k : ℝ) - 1)^2 * d (k - 1) := by
    calc
      ((k : ℝ) + 1)^2 * theta (k + 1) + ((k : ℝ) + 1)^2 * d k =
          ((k : ℝ) + 1)^2 * (theta (k + 1) + d k) := by ring
      _ ≤ ((k : ℝ) + 1)^2 *
          (theta k + (((k : ℝ) - 1)^2 / ((k : ℝ) + 1)^2) * d (k - 1)) := hmul
      _ = ((k : ℝ) + 1)^2 * theta k + ((k : ℝ) - 1)^2 * d (k - 1) := by
        rw [mul_add, hcancel]
  have hclear : ((k : ℝ) + 1)^2 * d k - ((k : ℝ) - 1)^2 * d (k - 1) ≤
      ((k : ℝ) + 1)^2 * (theta k - theta (k + 1)) := by
    nlinarith
  have hlin : 2 * (k : ℝ) + 1 ≤ 3 * (k : ℝ) := by linarith
  have htheta_mul := mul_le_mul_of_nonneg_right hlin (htheta k hk)
  nlinarith [hd k]

/- The finite telescope behind Fact 4.  The zero term in `range (K+1)` is
harmless, and this formulation avoids any endpoint coercions from `Icc`. -/
private theorem weighted_d_partial (d theta : ℕ → ℝ)
    (htheta : ∀ n, 1 ≤ n → 0 ≤ theta n)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      2 * (k : ℝ) * d k + (k : ℝ)^2 * d k - ((k : ℝ) - 1)^2 * d (k - 1) ≤
        (k : ℝ)^2 * theta k - ((k : ℝ) + 1)^2 * theta (k + 1) +
          3 * (k : ℝ) * theta k) :
    ∀ K, 1 ≤ K →
      2 * (∑ i ∈ Finset.range (K + 1), (i : ℝ) * d i) + (K : ℝ)^2 * d K ≤
        theta 1 + 3 * (∑ i ∈ Finset.range (K + 1), (i : ℝ) * theta i) := by
  intro K hK
  have hstrong : ∀ K : ℕ, 1 ≤ K →
      2 * (∑ i ∈ Finset.range (K + 1), (i : ℝ) * d i) + (K : ℝ)^2 * d K ≤
        theta 1 - ((K : ℝ) + 1)^2 * theta (K + 1) +
          3 * (∑ i ∈ Finset.range (K + 1), (i : ℝ) * theta i) := by
    intro K hK
    induction K with
    | zero => omega
    | succ K ih =>
      by_cases hK0 : K = 0
      · subst K
        have hs := hstep 1 (by omega)
        simp [Finset.sum_range_succ] at hs ⊢
        nlinarith
      · have hK : 1 ≤ K := by omega
        have hi := ih hK
        have hs := hstep (K + 1) (by omega)
        simp only [Finset.sum_range_succ] at hi ⊢
        norm_num at hs
        push_cast at hi hs ⊢
        nlinarith
  nlinarith [hstrong K hK, htheta (K + 1) (by omega)]

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) {alpha : ℝ}
  (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 < alpha)
  (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "E" => lyapunovEnergy hyp run halpha.le xstar hxstar
local notation "G" => forwardBackwardResidual hyp.phi run.differentiable_phi run.proximal_mapping
local notation "gap" => (fun k : ℕ => EReal.toReal (Θ (run.x k)) - EReal.toReal (Θ xstar))
local notation "d" => (fun k : ℕ => ‖run.x (k + 1) - run.x k‖ ^ 2 / (2 * hyp.s))

private lemma objective_ne_bot (u : H) : Θ u ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨hyp.psi_proper.1 u, EReal.coe_ne_bot _⟩

include hxstar in
private lemma minimum_lt_top : Θ xstar < ⊤ := by
  obtain ⟨u, hu⟩ := hyp.psi_proper.2
  exact (hxstar u).trans_lt (EReal.add_lt_top hu.ne (EReal.coe_ne_top _))

private lemma objective_eq_coe (u : H) (hu : Θ u < ⊤) :
    ((Θ u).toReal : EReal) = Θ u :=
  EReal.coe_toReal hu.ne (objective_ne_bot hyp u)

private lemma energy_eq_top_of_objective_eq_top (k : ℕ) (hk : 1 ≤ k)
    (htop : Θ (run.x k) = ⊤) : E k hk = ⊤ := by
  have hmin := objective_eq_coe hyp xstar (minimum_lt_top hyp xstar hxstar)
  have ha : 0 < alpha - 1 := by linarith
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkpos : 0 < (k : ℝ) + alpha - 2 := by linarith
  have hw : 0 < (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2 :=
    mul_pos (div_pos (mul_pos (by norm_num) hyp.s_pos) ha) (sq_pos_of_pos hkpos)
  unfold lyapunovEnergy minimumValue
  change (((2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2 : ℝ) : EReal) *
      (Θ (run.x k) - Θ xstar) + _ = ⊤
  rw [htop, ← hmin, EReal.top_sub_coe, EReal.coe_mul_top_of_pos hw, EReal.top_add_coe]

include hxstar in
/-- Nonnegativity of a finite objective gap along the run. -/
theorem objective_gap_nonneg_along_iterates (k : ℕ) (hk : Θ (run.x k) < ⊤) :
    0 ≤ gap k := by
  apply sub_nonneg.mpr
  apply EReal.coe_le_coe_iff.mp
  rw [objective_eq_coe hyp xstar (minimum_lt_top hyp xstar hxstar),
    objective_eq_coe hyp (run.x k) hk]
  exact hxstar (run.x k)

private lemma residual_eq_descent_residual (y : H) :
    let prox := ProximalMapping.ofProper hyp.s_pos hyp.psi_proper hyp.psi_lsc
      (by intro u v t ht0 ht1; simpa only [add_comm] using hyp.psi_convex v u t ht0 ht1)
    G y = hyp.s⁻¹ • (y - prox.prox (y - hyp.s • hyp.gradPhi y)) := by
  intro prox
  have hgrad : HasGradientAt hyp.phi (hyp.gradPhi y) y :=
    hasGradientAt_iff_hasFDerivAt.mpr (hyp.gradPhi_is_gradient y)
  let u := y - hyp.s • hyp.gradPhi y
  have heq : prox.prox u = run.proximal_mapping.prox u :=
    run.proximal_mapping.unique u _ (prox.optimality u)
  unfold forwardBackwardResidual
  rw [hgrad.gradient]
  change hyp.s⁻¹ • (y - run.proximal_mapping.prox u) = hyp.s⁻¹ • (y - prox.prox u)
  rw [heq]

private theorem real_forward_backward_descent (k : ℕ) (hk : 1 ≤ k) (v : H)
    (hnext : Θ (run.x (k + 1)) < ⊤) (hv : Θ v < ⊤) :
    (Θ (run.x (k + 1))).toReal ≤ (Θ v).toReal +
      inner ℝ (G (run.y k)) (run.y k - v) - hyp.s / 2 * ‖G (run.y k)‖ ^ 2 := by
  have hconv (u v : H) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
      hyp.psi (r • u + (1 - r) • v) ≤
        (r : EReal) * hyp.psi u + (1 - r : EReal) * hyp.psi v := by
    simpa only [add_comm, EReal.coe_sub, EReal.coe_one] using hyp.psi_convex v u r hr0 hr1
  have h := forward_backward_descent_inequality hyp.psi hyp.phi hyp.gradPhi hyp.L hyp.s
    hyp.psi_proper hyp.psi_lsc (fun {u v r} => hconv u v r) hyp.phi_convex
    hyp.gradPhi_is_gradient hyp.L_pos ⟨hyp.s_pos, hyp.s_le_inv_L⟩ hyp.grad_lipschitz v (run.y k)
  change Θ (run.y k - hyp.s • _) ≤ Θ v + _ - _ at h
  rw [← residual_eq_descent_residual hyp run (run.y k),
    ← accelerated_update_eq_residual run k hk, ← objective_eq_coe hyp _ hnext,
    ← objective_eq_coe hyp _ hv, ← EReal.coe_add, ← EReal.coe_sub] at h
  exact EReal.coe_le_coe_iff.mp h

/- Equation (18) on the finite part of the objective's domain. -/
private theorem velocity_recurrence (k : ℕ) (hk : 1 ≤ k)
    (hcur : Θ (run.x k) < ⊤) (hnext : Θ (run.x (k + 1)) < ⊤) :
    gap (k + 1) + d k ≤ gap k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1) := by
  let g := G (run.y k)
  have hupdate : run.x (k + 1) = run.y k - hyp.s • g :=
    accelerated_update_eq_residual run k hk
  have hextra : run.y k - run.x k =
      (((k : ℝ) - 1) / ((k : ℝ) + alpha - 1)) • (run.x k - run.x (k - 1)) := by
    rw [run.extrapolation k hk]
    abel
  have hs0 : hyp.s ≠ 0 := hyp.s_pos.ne'
  have hq : 0 < (k : ℝ) + alpha - 1 := by
    have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    have : 0 < alpha := run.alpha_pos
    linarith
  have hdesc := real_forward_backward_descent hyp run k hk (run.x k) hnext hcur
  change (Θ (run.x (k + 1))).toReal ≤ (Θ (run.x k)).toReal +
    inner ℝ g (run.y k - run.x k) - hyp.s / 2 * ‖g‖ ^ 2 at hdesc
  have hcancel :
      inner ℝ g (run.y k - run.x k) - hyp.s / 2 * ‖g‖ ^ 2 + d k =
        ‖run.y k - run.x k‖ ^ 2 / (2 * hyp.s) := by
    change _ + ‖run.x (k + 1) - run.x k‖ ^ 2 / (2 * hyp.s) = _
    rw [hupdate]
    have hsub : run.y k - hyp.s • g - run.x k =
        (run.y k - run.x k) - hyp.s • g := by abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm,
      norm_smul, Real.norm_eq_abs, abs_of_pos hyp.s_pos]
    field_simp [hs0]
    <;> ring
  have hnorm : ‖run.y k - run.x k‖ ^ 2 =
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) *
        ‖run.x k - run.x (k - 1)‖ ^ 2 := by
    rw [hextra, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  rw [hnorm, mul_div_assoc] at hcancel
  dsimp only at hcancel ⊢
  have hindex : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simp only [hindex]
  linarith only [hdesc, hcancel]

private lemma coe_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ((∑ i ∈ Finset.range N, f i : ℝ) : EReal) =
      ∑ i ∈ Finset.range N, (f i : EReal) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, EReal.coe_add, ih]

/-- Fact 4 with the corrected constant for the unnormalized squared velocities. -/
theorem weighted_velocity_summable :
    (⨆ N : ℕ, ((∑ i ∈ Finset.range N,
      ((i + 1 : ℕ) : ℝ) * ‖run.x (i + 2) - run.x (i + 1)‖ ^ 2 : ℝ) : EReal)) ≤
      ((2 * (alpha - 1) / (alpha - 3) : ℝ) : EReal) * E 1 le_rfl := by
  have ha : 0 < alpha - 1 := by linarith
  have ha3 : 0 < alpha - 3 := by linarith
  have hs : 0 < hyp.s := hyp.s_pos
  by_cases hfirst : Θ (run.x 1) < ⊤
  · let e : ℝ := (2 * hyp.s / (alpha - 1)) * ((1 : ℝ) + alpha - 2)^2 * gap 1 +
        (alpha - 1) * ‖zSequence run.x run.y alpha (by linarith) 1 - xstar‖ ^ 2
    have he : E 1 le_rfl = (e : EReal) := by
      unfold lyapunovEnergy minimumValue
      change (((2 * hyp.s / (alpha - 1)) * (((1 : ℕ) : ℝ) + alpha - 2) ^ 2 : ℝ) : EReal) *
        (Θ (run.x 1) - Θ xstar) + _ = _
      rw [← objective_eq_coe hyp _ hfirst,
        ← objective_eq_coe hyp _ (minimum_lt_top hyp xstar hxstar),
        ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
      norm_num [e]
    have hmono := (energy_nonincreasing_and_converges hyp run halpha.le xstar hxstar).1
    have hEbound (n : ℕ) : E (n + 1) (by omega) ≤ E 1 le_rfl := by
      induction n with
      | zero => exact le_rfl
      | succ n => exact (hmono (n + 1) (by omega)).trans ‹_›
    have hfinite (k : ℕ) (hk : 1 ≤ k) : Θ (run.x k) < ⊤ := by
      by_contra! h
      have htop := energy_eq_top_of_objective_eq_top hyp run halpha xstar hxstar k hk
        (top_le_iff.mp h)
      have hb := hEbound (k - 1)
      simp only [Nat.sub_add_cancel hk, htop, he] at hb
      exact (EReal.coe_ne_top e) (top_le_iff.mp hb)
    have hgap (k : ℕ) (hk : 1 ≤ k) : 0 ≤ gap k :=
      objective_gap_nonneg_along_iterates hyp run xstar hxstar k (hfinite k hk)
    let B : ℝ := (alpha - 1) / (2 * hyp.s * (alpha - 3)) * e
    have hsum (N : ℕ) : ∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * gap (i + 1) ≤ B := by
      have hb := (le_iSup (fun N : ℕ => ∑ i ∈ Finset.range N,
        (((i + 1 : ℕ) : ℝ) : EReal) * (Θ (run.x (i + 1)) - minimumValue Θ xstar hxstar)) N).trans
          (weighted_objective_error_summable hyp run halpha xstar hxstar)
      rw [he, ← EReal.coe_mul] at hb
      apply EReal.coe_le_coe_iff.mp
      rw [coe_sum_range]
      convert hb using 1
      apply Finset.sum_congr rfl
      intro i _
      unfold minimumValue
      rw [← objective_eq_coe hyp (run.x (i + 1)) (hfinite (i + 1) (by omega)),
        ← objective_eq_coe hyp xstar (minimum_lt_top hyp xstar hxstar),
        ← EReal.coe_sub, ← EReal.coe_mul]
      simp only [EReal.toReal_coe]
    have hB0 : 0 ≤ B := by simpa using hsum 0
    have hgap1 : gap 1 ≤ B := by simpa using hsum 1
    have hd (k : ℕ) : 0 ≤ d k := div_nonneg (sq_nonneg _) (by positivity)
    have hstep := weighted_d_step d gap alpha hd hgap halpha
      (fun k hk => velocity_recurrence hyp run xstar k hk (hfinite k hk)
        (hfinite (k + 1) (by omega)))
    have hv (N : ℕ) : 2 * (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * d (i + 1)) ≤ 4 * B := by
      cases N with
      | zero => simp; linarith only [hB0]
      | succ N =>
        have hp := weighted_d_partial d gap hgap hstep (N + 1) (by omega)
        rw [Finset.sum_range_succ' (fun i : ℕ => (i : ℝ) * d i),
          Finset.sum_range_succ' (fun i : ℕ => (i : ℝ) * gap i)] at hp
        simp only [Nat.cast_zero, zero_mul, add_zero] at hp
        have hend : 0 ≤ ((N + 1 : ℕ) : ℝ)^2 * d (N + 1) :=
          mul_nonneg (sq_nonneg _) (hd _)
        linarith only [hp, hend, hgap1, hsum (N + 1)]
    apply iSup_le
    intro N
    rw [he, ← EReal.coe_mul]
    apply EReal.coe_le_coe_iff.mpr
    have hscale : (∑ i ∈ Finset.range N,
        ((i + 1 : ℕ) : ℝ) * ‖run.x (i + 2) - run.x (i + 1)‖ ^ 2) =
        (2 * hyp.s) * (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) * d (i + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = 2 * hyp.s * (((i + 1 : ℕ) : ℝ) *
        (‖run.x (i + 2) - run.x (i + 1)‖ ^ 2 / (2 * hyp.s)))
      field_simp [hs.ne']
    have hconstant : hyp.s * (4 * B) = 2 * (alpha - 1) / (alpha - 3) * e := by
      dsimp [B]
      field_simp [hs.ne', ha3.ne']
      <;> ring
    rw [hscale, ← hconstant]
    nth_rw 1 [mul_comm (2 : ℝ) hyp.s]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hv N) hs.le
  · rw [energy_eq_top_of_objective_eq_top hyp run halpha xstar hxstar 1 le_rfl
      (top_le_iff.mp (not_lt.mp hfirst)), EReal.coe_mul_top_of_pos (by positivity)]
    exact le_top

end

end AttouchRate

