import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.thm_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.thm_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_6

namespace AttouchRate

open private inexact_energy_drift summable_perturbation_of_weighted_error from TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_6
open private harmonic_weighted_limit_eq_zero from TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.thm_1
open private inexactProximalMapping from TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_2

/-- A summable perturbation can be absorbed into the tail of a scalar energy.
This is deliberately stated without a global objective-minimizer hypothesis:
the inexact proof only has real objective gaps along its generated sequence. -/
private theorem sequence_gap_tail_correction_local {E e q : ℕ → ℝ}
    (he : Summable e)
    (hstep : ∀ n, E (n + 1) + q n ≤ E n + e n) :
    ∃ F : ℕ → ℝ,
      (∀ n, F n = E n + ∑' j : ℕ, if n ≤ j then e j else 0) ∧
      ∀ n, F (n + 1) + q n ≤ F n := by
  let tail : ℕ → ℝ := fun n => ∑' j : ℕ, if n ≤ j then e j else 0
  have htail_succ : ∀ n, tail n = e n + tail (n + 1) := by
    intro n
    let f : ℕ → ℝ := fun j => if n ≤ j then e j else 0
    have hf : Summable f := by
      convert he.indicator {j : ℕ | n ≤ j} using 1
      funext j
      simp [f, Set.indicator_apply]
    calc
      tail n = ∑' j : ℕ, f j := rfl
      _ = f n + ∑' j : ℕ, (if j = n then 0 else f j) :=
        hf.tsum_eq_add_tsum_ite n
      _ = e n + tail (n + 1) := by
        congr 1
        · simp [f]
        · apply tsum_congr
          intro j
          by_cases hj : j = n
          · subst j
            simp
          · have hiff : n ≤ j ↔ n + 1 ≤ j := by omega
            simp [f, hj, hiff]
  refine ⟨fun n => E n + tail n, ?_, ?_⟩
  · intro n
    rfl
  · intro n
    calc
      E (n + 1) + tail (n + 1) + q n =
          (E (n + 1) + q n) + tail (n + 1) := by ring
      _ ≤ (E n + e n) + tail (n + 1) := by
        linarith [hstep n]
      _ = E n + tail n := by rw [htail_succ n]; ring

/-- The weighted error assumption supplies the pointwise vanishing estimate
needed when passing from the perturbed inclusion to a limiting subgradient
relation. -/
private theorem weighted_error_tends_to_zero_local {H : Type*} [NormedAddCommGroup H]
    (g : ℕ → H) (hg : Summable (fun k : ℕ => (k : ℝ) * ‖g k‖)) :
    Filter.Tendsto (fun k : ℕ => (k : ℝ) * ‖g k‖) Filter.atTop (nhds 0) := by
  exact hg.tendsto_atTop_zero

/-- Weighted summability also controls the unweighted norm error away from
the immaterial zeroth index. -/
private theorem norm_error_summable_local {H : Type*} [NormedAddCommGroup H]
    (g : ℕ → H) (hg : Summable (fun k : ℕ => (k : ℝ) * ‖g k‖)) :
    Summable (fun k : ℕ => ‖g k‖) := by
  apply hg.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hnorm : ‖‖g k‖‖ = ‖g k‖ := Real.norm_of_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (g k), hnorm]

/-- The weighted perturbation assumption in particular forces the errors
themselves to vanish.  This is the form used when taking weak cluster limits
of the inexact optimality relation. -/
private theorem error_tends_to_zero_local {H : Type*} [NormedAddCommGroup H]
    (g : ℕ → H) (hg : Summable (fun k : ℕ => (k : ℝ) * ‖g k‖)) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (norm_error_summable_local g hg).tendsto_atTop_zero

/-- First-order convexity estimate for the smooth term.  This local copy is
needed because the corresponding helper in the exact descent file is private. -/
private theorem inexact_phi_convex_first_order_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hyp : HypothesisH H) (a b : H) :
    hyp.phi b ≥ hyp.phi a + inner ℝ (hyp.gradPhi a) (b - a) := by
  let f : ℝ → ℝ := fun t => hyp.phi (a + t • (b - a))
  have hfconv : ConvexOn ℝ Set.univ f := by
    simpa only [f, AffineMap.coe_lineMap, Set.preimage_univ, Function.comp_apply,
      AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_comm] using
      hyp.phi_convex.comp_affineMap (AffineMap.lineMap a b)
  have hfderiv : HasDerivAt f (inner ℝ (hyp.gradPhi a) (b - a)) 0 := by
    have hline : HasFDerivAt (fun t : ℝ => a + t • (b - a))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (b - a)) 0 := by
      fun_prop
    have ha : HasFDerivAt hyp.phi (innerSL ℝ (hyp.gradPhi a))
        (a + (0 : ℝ) • (b - a)) := by
      convert hyp.gradPhi_is_gradient a using 1 <;> simp
    convert (ha.comp 0 hline).hasDerivAt using 1 <;> simp
  have hslope := hfconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hfderiv
  simp [f, slope] at hslope
  linarith

/-- Descent estimate obtained from Lipschitz continuity of the gradient. -/
private theorem inexact_phi_descent_lipschitz_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hyp : HypothesisH H) (a b : H) :
    hyp.phi b ≤ hyp.phi a + inner ℝ (hyp.gradPhi a) (b - a) +
      (hyp.L / 2) * ‖b - a‖ ^ 2 := by
  let d : H := b - a
  let f : ℝ → ℝ := fun t => hyp.phi (a + t • d)
  let q : ℝ → ℝ := fun t => f t - t * inner ℝ (hyp.gradPhi a) d -
    (hyp.L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hfderiv (t : ℝ) : HasDerivAt f (inner ℝ (hyp.gradPhi (a + t • d)) d) t := by
    have hline : HasFDerivAt (fun t : ℝ => a + t • d)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) t := by
      fun_prop
    convert ((hyp.gradPhi_is_gradient (a + t • d)).comp t hline).hasDerivAt using 1 <;> simp
  have hqderiv (t : ℝ) : HasDerivAt q
      (inner ℝ (hyp.gradPhi (a + t • d)) d - inner ℝ (hyp.gradPhi a) d -
        hyp.L * t * ‖d‖ ^ 2) t := by
    change HasDerivAt (fun r => f r - r * inner ℝ (hyp.gradPhi a) d -
      (hyp.L / 2) * r ^ 2 * ‖d‖ ^ 2) _ t
    convert ((hfderiv t).sub ((hasDerivAt_id t).mul_const (inner ℝ (hyp.gradPhi a) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (hyp.L / 2 * ‖d‖ ^ 2)) using 1
    · ext r
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp [id]
      ring
  have hqbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv q t ≤ 0 := by
    intro t ht
    rw [(hqderiv t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have hnorm : 0 ≤ ‖d‖ := norm_nonneg _
    have hl := hyp.grad_lipschitz (a + t • d) a
    have hdist : ‖(a + t • d) - a‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdist] at hl
    calc
      inner ℝ (hyp.gradPhi (a + t • d)) d - inner ℝ (hyp.gradPhi a) d -
          hyp.L * t * ‖d‖ ^ 2 ≤
          ‖hyp.gradPhi (a + t • d) - hyp.gradPhi a‖ * ‖d‖ - hyp.L * t * ‖d‖ ^ 2 := by
            rw [← inner_sub_left]
            gcongr
            exact real_inner_le_norm _ _
      _ ≤ 0 := by nlinarith
  have hq := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hqderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hqderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht => hqbound t (interior_subset ht)) 0 (by simp) 1 (by simp) (by linarith)
  dsimp [q, f, d] at hq
  norm_num at hq
  linarith

/-- The proximal relation for the perturbed input, rewritten as the concrete
subgradient inequality used by the inexact descent calculation. -/
private theorem inexact_proximal_subgradient_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {hyp : HypothesisH H} {alpha : ℝ}
    (alg : InexactAcceleratedForwardBackward hyp alpha)
    (k : ℕ) (hk : 1 ≤ k) (v : H) :
    hyp.psi (alg.x (k + 1)) ≤ hyp.psi v +
      (inner ℝ (hyp.s⁻¹ • (alg.y k - alg.x (k + 1)) - hyp.gradPhi (alg.y k) + alg.g k)
        (alg.x (k + 1) - v) : EReal) := by
  let p := inexactProximalMapping hyp
  have hs0 : hyp.s ≠ 0 := ne_of_gt hyp.s_pos
  let u : H := alg.y k - hyp.s • (hyp.gradPhi (alg.y k) - alg.g k)
  have hupdate : alg.x (k + 1) = p.prox u := by
    exact alg.update k hk
  have hopt (q : H) : hyp.psi (p.prox u) +
      (inner ℝ (hyp.s⁻¹ • (u - p.prox u)) (q - p.prox u) : EReal) ≤ hyp.psi q := by
    have h := ((ERealFunction.mem_subdifferential_iff hyp.psi (p.prox u) _).mp
      (p.optimality u)) q
    simpa only [add_comm, real_inner_comm] using h
  have hvec : hyp.s⁻¹ • (u - alg.x (k + 1)) =
      hyp.s⁻¹ • (alg.y k - alg.x (k + 1)) - hyp.gradPhi (alg.y k) + alg.g k := by
    dsimp [u]
    rw [show alg.y k - hyp.s • (hyp.gradPhi (alg.y k) - alg.g k) - alg.x (k + 1) =
      (alg.y k - alg.x (k + 1)) - hyp.s • (hyp.gradPhi (alg.y k) - alg.g k) by abel,
      smul_sub, smul_sub, ← mul_smul, inv_mul_cancel₀ hs0, one_smul]
    abel
  rw [hupdate] at hvec ⊢
  rw [show p.prox u - v = -(v - p.prox u) by abel, inner_neg_right,
    EReal.coe_neg, ← sub_eq_add_neg]
  apply (EReal.le_sub_iff_add_le (by simp) (by simp)).2
  simpa [hvec] using hopt v

/-- Combining the perturbed proximal inequality with smooth descent keeps the
error as the explicit term used by the Lyapunov calculation. -/
private theorem inexact_objective_descent_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hyp : HypothesisH H) (y z v g : H)
    (hsub : hyp.psi z ≤ hyp.psi v +
      (inner ℝ (hyp.s⁻¹ • (y - z) - hyp.gradPhi y + g) (z - v) : EReal)) :
    hyp.psi z + (hyp.phi z : EReal) ≤ hyp.psi v + (hyp.phi v : EReal) +
      (inner ℝ (hyp.s⁻¹ • (y - z)) (y - v) - hyp.s / 2 *
        ‖hyp.s⁻¹ • (y - z)‖ ^ 2 + inner ℝ g (z - v) : ℝ) := by
  let G : H := hyp.s⁻¹ • (y - z)
  have hs0 : hyp.s ≠ 0 := ne_of_gt hyp.s_pos
  have hfirst0 := inexact_phi_convex_first_order_local hyp y v
  have hfirst : hyp.phi y ≤ hyp.phi v + inner ℝ (hyp.gradPhi y) (y - v) := by
    rw [show v - y = -(y - v) by abel, inner_neg_right] at hfirst0
    linarith
  have hdesc := inexact_phi_descent_lipschitz_local hyp y z
  have hsmooth : hyp.phi z ≤ hyp.phi v + inner ℝ (hyp.gradPhi y) (z - v) +
      hyp.L / 2 * ‖z - y‖ ^ 2 := by
    rw [show z - v = (z - y) + (y - v) by abel, inner_add_right]
    linarith
  have hsmoothE : (hyp.phi z : EReal) ≤
      (hyp.phi v + inner ℝ (hyp.gradPhi y) (z - v) + hyp.L / 2 * ‖z - y‖ ^ 2 : ℝ) := by
    exact_mod_cast hsmooth
  have hinter : hyp.psi z + (hyp.phi z : EReal) ≤
      hyp.psi v + (hyp.phi v : EReal) + (inner ℝ G (z - v) : EReal) +
        (inner ℝ g (z - v) : EReal) + ((hyp.L / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := by
    calc
      hyp.psi z + (hyp.phi z : EReal) ≤
          (hyp.psi v + (inner ℝ (G - hyp.gradPhi y + g) (z - v) : EReal)) +
            (hyp.phi z : EReal) := by
              simpa [G, add_assoc, add_left_comm, add_comm] using add_le_add_right hsub (hyp.phi z : EReal)
      _ ≤ (hyp.psi v + (inner ℝ (G - hyp.gradPhi y + g) (z - v) : EReal)) +
          ((hyp.phi v + inner ℝ (hyp.gradPhi y) (z - v) + hyp.L / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := by
            simpa only [add_assoc, add_left_comm, add_comm] using
              add_le_add_left hsmoothE
                (hyp.psi v + (inner ℝ (G - hyp.gradPhi y + g) (z - v) : EReal))
      _ = _ := by
        have hinner : inner ℝ (G - hyp.gradPhi y + g) (z - v) +
            inner ℝ (hyp.gradPhi y) (z - v) = inner ℝ G (z - v) + inner ℝ g (z - v) := by
          rw [inner_add_left, inner_sub_left]
          ring
        have hinnerE : (inner ℝ (G - hyp.gradPhi y + g) (z - v) : EReal) +
            (inner ℝ (hyp.gradPhi y) (z - v) : EReal) =
              (inner ℝ G (z - v) : EReal) + (inner ℝ g (z - v) : EReal) := by
          exact_mod_cast hinner
        simp only [EReal.coe_add]
        rw [show (hyp.psi v + ↑(inner ℝ (G - hyp.gradPhi y + g) (z - v))) +
            (↑(hyp.phi v) + ↑(inner ℝ (hyp.gradPhi y) (z - v)) +
              ↑(hyp.L / 2 * ‖z - y‖ ^ 2 : ℝ)) =
            hyp.psi v + ↑(hyp.phi v) +
              (↑(inner ℝ (G - hyp.gradPhi y + g) (z - v)) +
                ↑(inner ℝ (hyp.gradPhi y) (z - v))) +
              ↑(hyp.L / 2 * ‖z - y‖ ^ 2 : ℝ) by abel]
        rw [hinnerE]
        abel
  have hLs : hyp.L * hyp.s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hyp.s_le_inv_L hyp.L_pos.le
    rw [mul_inv_cancel₀ (ne_of_gt hyp.L_pos)] at h
    nlinarith
  have hscalar : inner ℝ G (z - v) + hyp.L / 2 * ‖z - y‖ ^ 2 ≤
      inner ℝ G (y - v) - hyp.s / 2 * ‖G‖ ^ 2 := by
    have hsnonneg : 0 ≤ hyp.s := hyp.s_pos.le
    have hn : 0 ≤ ‖G‖ ^ 2 := sq_nonneg _
    have hz : z = y - hyp.s • G := by
      calc
        z = y - (y - z) := by abel
        _ = y - hyp.s • (hyp.s⁻¹ • (y - z)) := by
          rw [smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [hz, show y - hyp.s • G - v = (y - v) - hyp.s • G by abel,
      inner_sub_right, inner_smul_right,
      show y - hyp.s • G - y = (-hyp.s) • G by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (neg_nonpos.mpr hsnonneg),
      real_inner_self_eq_norm_sq]
    have hbound : 0 ≤ (1 - hyp.L * hyp.s) * ‖G‖ ^ 2 := by
      exact mul_nonneg (by linarith) hn
    nlinarith [hbound]
  calc
    hyp.psi z + (hyp.phi z : EReal) ≤ hyp.psi v + (hyp.phi v : EReal) +
        (inner ℝ G (z - v) : EReal) + (inner ℝ g (z - v) : EReal) +
          ((hyp.L / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := hinter
    _ = hyp.psi v + (hyp.phi v : EReal) +
        (inner ℝ G (z - v) + hyp.L / 2 * ‖z - y‖ ^ 2 + inner ℝ g (z - v) : ℝ) := by
          rw [EReal.coe_add, EReal.coe_add]
          abel
    _ ≤ hyp.psi v + (hyp.phi v : EReal) +
        (inner ℝ G (y - v) - hyp.s / 2 * ‖G‖ ^ 2 + inner ℝ g (z - v) : ℝ) := by
          gcongr
    _ = _ := by rfl

/-- Real form of the inexact descent inequality when the two objective values are finite. -/
private theorem inexact_real_descent_at_iterate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H)
    (alpha : ℝ) (alg : InexactAcceleratedForwardBackward hyp alpha)
    (k : ℕ) (hk : 1 ≤ k) (v : H) (nextValue comparisonValue : ℝ)
    (hnext : hyp.psi (alg.x (k + 1)) + (hyp.phi (alg.x (k + 1)) : EReal) =
      (nextValue : EReal))
    (hv : hyp.psi v + (hyp.phi v : EReal) = (comparisonValue : EReal)) :
    nextValue ≤ comparisonValue +
      inner ℝ (hyp.s⁻¹ • (alg.y k - alg.x (k + 1))) (alg.y k - v) -
        hyp.s / 2 * ‖hyp.s⁻¹ • (alg.y k - alg.x (k + 1))‖ ^ 2 +
          inner ℝ (alg.g k) (alg.x (k + 1) - v) := by
  have hsub := inexact_proximal_subgradient_local alg k hk v
  have hdes := inexact_objective_descent_local hyp (alg.y k) (alg.x (k + 1)) v (alg.g k) hsub
  rw [hnext, hv] at hdes
  have hdesR : nextValue ≤ comparisonValue +
      (inner ℝ (hyp.s⁻¹ • (alg.y k - alg.x (k + 1))) (alg.y k - v) -
        hyp.s / 2 * ‖hyp.s⁻¹ • (alg.y k - alg.x (k + 1))‖ ^ 2 +
          inner ℝ (alg.g k) (alg.x (k + 1) - v)) := by
    exact_mod_cast hdes
  linarith

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {hyp : HypothesisH H} {alpha : ℝ} (alg : InexactAcceleratedForwardBackward hyp alpha)
  (halpha : 3 < alpha)

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))

omit [CompleteSpace H] in
private theorem inexact_objective_finite {u : H} (hu : hyp.psi u ≠ ⊤) :
    Θ u ≠ ⊤ ∧ Θ u ≠ ⊥ :=
  ⟨(EReal.add_lt_top hu (EReal.coe_ne_top _)).ne, objective_ne_bot hyp u⟩

omit [CompleteSpace H] in
private theorem inexact_minimum_finite (w : H) (hw : w ∈ argminSet Θ) :
    Θ w ≠ ⊤ ∧ Θ w ≠ ⊥ := by
  obtain ⟨v, hv⟩ := hyp.psi_proper.2
  exact ⟨ne_of_lt ((hw v).trans_lt (lt_top_iff_ne_top.mpr
    (inexact_objective_finite (ne_of_lt hv)).1)), objective_ne_bot hyp w⟩

private theorem inexact_iterate_finite (n : ℕ) (hn : 2 ≤ n) :
    Θ (alg.x n) ≠ ⊤ ∧ Θ (alg.x n) ≠ ⊥ := by
  obtain ⟨v, hv⟩ := hyp.psi_proper.2
  have hsub := inexact_proximal_subgradient_local alg (n - 1) (by omega) v
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hsub
  exact inexact_objective_finite (ne_of_lt (hsub.trans_lt
    (EReal.add_lt_top (ne_of_lt hv) (EReal.coe_ne_top _))))

variable (w : H)
local notation "A" => (alpha - 1)
local notation "B" => (fun k : ℕ => (k : ℝ) + A)
private theorem one_lt_of_three_lt {alpha : ℝ} (h : 3 < alpha) : 1 < alpha := by linarith

local notation "Z" => (zSequence alg.x alg.y alpha (one_lt_of_three_lt halpha))
local notation "gap" => (fun k : ℕ => EReal.toReal (Θ (alg.x k)) - EReal.toReal (Θ w))
local notation "energy" => (fun k : ℕ =>
  (2 * hyp.s / A) * (B k - 1)^2 * gap k + A * ‖Z k - w‖^2)
local notation "err" => (fun k : ℕ => 2 * hyp.s * B k * inner ℝ (alg.g k) (Z (k + 1) - w))

private theorem inexact_gap_nonneg (hw : w ∈ argminSet Θ) (k : ℕ) (hk : 2 ≤ k) :
    0 ≤ gap k :=
  sub_nonneg.mpr (EReal.toReal_le_toReal (hw (alg.x k)) (inexact_minimum_finite w hw).2
    (inexact_iterate_finite alg k hk).1)

private theorem inexact_energy_step (hw : w ∈ argminSet Θ) (k : ℕ) (hk : 2 ≤ k) :
    energy (k + 1) + (2 * hyp.s / A) * (alpha - 3) * (k : ℝ) * gap k ≤ energy k + err k := by
  have hn : 1 ≤ k := by omega
  have hp := inexact_iterate_finite alg (k + 1) (by omega)
  refine (inexact_energy_drift alg w halpha k hn (inexact_gap_nonneg alg w hw k hk) ?_).2.2
  intro v hv
  have hf : Θ v ≠ ⊤ ∧ Θ v ≠ ⊥ := by
    rcases hv with rfl | rfl
    · exact inexact_iterate_finite alg k hk
    · exact inexact_minimum_finite _ hw
  have h := inexact_real_descent_at_iterate hyp alpha alg k hn v _ _
    (EReal.coe_toReal hp.1 hp.2).symm (EReal.coe_toReal hf.1 hf.2).symm
  rw [inner_sub_right (alg.g k)] at h
  dsimp only at h ⊢
  linarith only [h]


/-- The finite energy recursion bounds the auxiliary iterates via the discrete boundedness lemma. -/
private theorem inexact_z_tail_bound (hw : w ∈ argminSet Θ)
    (hg : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 2 ≤ k → ‖Z k - w‖ ≤ C := by
  have hA : 0 < A := by linarith
  have hs := hyp.s_pos
  let a : ℕ → ℝ := fun k => ‖Z (k + 2) - w‖
  let b : ℕ → ℝ := fun j => 2 * hyp.s * B (j + 1) * ‖alg.g (j + 1)‖ / A
  let c : ℝ := energy 2 / A
  have hB (k : ℕ) : 0 < B k := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hA
  have hb (j : ℕ) : 0 ≤ b j := by
    dsimp [b]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hB _).le) (norm_nonneg _)) hA.le
  have hgapTerm (k : ℕ) (hk : 2 ≤ k) :
      0 ≤ (2 * hyp.s / A) * (B k - 1)^2 * gap k :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (inexact_gap_nonneg alg w hw k hk)
  have hc : 0 ≤ c := by
    apply div_nonneg _ hA.le
    exact add_nonneg (hgapTerm 2 le_rfl) (mul_nonneg hA.le (sq_nonneg _))
  have hbsum : Summable b := by
    let K : ℝ := 2 * hyp.s * (1 + A) / A
    have hsum := ((summable_nat_add_iff 1).2 hg).mul_left K
    apply hsum.of_norm_bounded_eventually_nat
    filter_upwards [] with j
    rw [Real.norm_of_nonneg (hb j)]
    have hj : 1 ≤ (↑(j + 1) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
    have hbound : B (j + 1) ≤ (1 + A) * (↑(j + 1) : ℝ) := by
      change (↑(j + 1) : ℝ) + A ≤ _
      nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hj)]
    calc
      b j ≤ 2 * hyp.s * ((1 + A) * (↑(j + 1) : ℝ)) * ‖alg.g (j + 1)‖ / A := by
        unfold b
        gcongr
      _ = K * ((↑(j + 1) : ℝ) * ‖alg.g (j + 1)‖) := by dsimp [K]; ring
  have hrec (k : ℕ) :
      energy (k + 2) ≤ A * (c + ∑ j ∈ Finset.Icc 1 k, b j * a j) := by
    induction k with
    | zero =>
        simpa [c, mul_div_cancel₀ _ hA.ne']
    | succ k ih =>
        have hdrift := inexact_energy_step alg halpha w hw (k + 2) (by omega)
        have hD : 0 ≤ (2 * hyp.s / A) * (alpha - 3) * (↑(k + 2) : ℝ) * gap (k + 2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr halpha.le))
            (Nat.cast_nonneg _)) (inexact_gap_nonneg alg w hw _ (by omega))
        have herr : err (k + 2) ≤ A * (b (k + 1) * a (k + 1)) := by
          calc
            _ ≤ 2 * hyp.s * B (k + 2) * (‖alg.g (k + 2)‖ * ‖Z (k + 2 + 1) - w‖) :=
              mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
            _ = _ := by
              dsimp [b, a]
              rw [show k + 1 + 2 = k + 2 + 1 by omega]
              field_simp [hA.ne']
        have hset : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hset, Finset.sum_insert (by simp)]
        rw [show k + 1 + 2 = k + 2 + 1 by omega]
        linarith only [hdrift, hD, herr, ih]
  obtain ⟨⟨C, hC⟩, _⟩ := discrete_boundedness_lemma a b c (fun _ => norm_nonneg _) hb hc
    (fun k => (le_of_mul_le_mul_left
      (show A * (a k)^2 ≤ A * (c + ∑ j ∈ Finset.Icc 1 k, b j * a j) by
        exact (le_add_of_nonneg_left (hgapTerm (k + 2) (by omega))).trans (hrec k)) hA)) hbsum
  refine ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), ?_⟩
  intro k hk
  have h := hC ⟨k - 2, rfl⟩
  simpa [a, Nat.sub_add_cancel hk] using h


private theorem sum_of_dissipation {U D b : ℕ → ℝ}
    (hU : ∀ n, 0 ≤ U n) (hD : ∀ n, 0 ≤ D n) (hb : ∀ n, 0 ≤ b n)
    (hs : Summable b) (hstep : ∀ n, U (n + 1) + D n ≤ U n + b n) :
    Summable D := by
  have hpartial (N : ℕ) :
      U N + ∑ i ∈ Finset.range N, D i ≤ U 0 + ∑ i ∈ Finset.range N, b i := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith only [ih, hstep N]
  refine summable_of_sum_range_le (c := U 0 + ∑' n, b n) hD (fun N => ?_)
  have hsum := hs.sum_le_tsum (Finset.range N) (fun i _ => hb i)
  linarith only [hpartial N, hU N, hsum]

private theorem inexact_energy_limit_and_gap_sum (hw : w ∈ argminSet Θ)
    (hg : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    (∃ L : ℝ, Filter.Tendsto (fun n : ℕ => energy (n + 2)) Filter.atTop (nhds L)) ∧
    Summable (fun n : ℕ => (↑(n + 2) : ℝ) * gap (n + 2)) := by
  have hA : 0 < A := by linarith
  have hs := hyp.s_pos
  have hc : 0 < 2 * hyp.s / A * (alpha - 3) :=
    mul_pos (by positivity) (sub_pos.mpr halpha)
  obtain ⟨C, hC, hbound⟩ := inexact_z_tail_bound alg halpha w hw hg
  have hboundAll (n : ℕ) : ‖Z (n + 1) - w‖ ≤ max C ‖Z 1 - w‖ := by
    cases n with
    | zero => exact le_max_right _ _
    | succ n => exact (hbound _ (by omega)).trans (le_max_left _ _)
  have hesum : Summable err := by
    exact (summable_perturbation_of_weighted_error hyp.s alpha _ alg.g Z w
      (hC.trans (le_max_left _ _)) hboundAll hg).congr (fun n => by
        dsimp
        ring_nf)
  let b : ℕ → ℝ := fun n => |err (n + 2)|
  have hbsum : Summable b := ((summable_nat_add_iff 2).2 hesum).abs
  have hE (n : ℕ) : 0 ≤ energy (n + 2) :=
    add_nonneg (mul_nonneg (by positivity) (inexact_gap_nonneg alg w hw _ (by omega)))
      (mul_nonneg hA.le (sq_nonneg _))
  let D : ℕ → ℝ := fun n => 2 * hyp.s / A * (alpha - 3) * ((↑(n + 2) : ℝ) * gap (n + 2))
  have hD (n : ℕ) : 0 ≤ D n :=
    mul_nonneg hc.le (mul_nonneg (Nat.cast_nonneg _) (inexact_gap_nonneg alg w hw _ (by omega)))
  have hstep (n : ℕ) : energy (n + 1 + 2) + D n ≤ energy (n + 2) + b n := by
    have h := inexact_energy_step alg halpha w hw (n + 2) (by omega)
    rw [show n + 2 + 1 = n + 1 + 2 by omega] at h
    dsimp [D, b]
    rw [← mul_assoc]
    exact h.trans (add_le_add_right (le_abs_self _) _)
  refine ⟨one_sided_summable_increments_converges _ b ⟨0, hE⟩
    (fun n => abs_nonneg _) hbsum (fun n => by linarith only [hstep n, hD n]), ?_⟩
  have hd := (sum_of_dissipation hE hD (fun n => abs_nonneg _) hbsum hstep).mul_left
    (2 * hyp.s / A * (alpha - 3))⁻¹
  simpa only [D, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hd


include halpha in
private theorem inexact_scaled_velocity_bound (hw : w ∈ argminSet Θ)
    (hg : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → (k : ℝ) * ‖alg.x (k + 1) - alg.x k‖ ≤ C := by
  have hA : 0 < A := by linarith
  obtain ⟨C, hC, hZ⟩ := inexact_z_tail_bound alg halpha w hw hg
  let M := max C ‖alg.x 1 - w‖
  have hM : 0 ≤ M := hC.trans (le_max_left _ _)
  have hz (k : ℕ) : Z (k + 1) - alg.x (k + 1) =
      ((k : ℝ) / A) • (alg.x (k + 1) - alg.x k) := by
    rw [zSequence_eq_iterate alg.x alg.y alpha (one_lt_of_three_lt halpha) (k + 1) (by omega)
      (alg.extrapolation _ (by omega))]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    abel
  have hX (k : ℕ) : ‖alg.x (k + 1) - w‖ ≤ M := by
    induction k with
    | zero => exact le_max_right _ _
    | succ k ih =>
        let t : ℝ := ((↑(k + 1) : ℝ) / A)
        have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hA.le
        have hq : 0 < 1 + t := by linarith
        have he := hz (k + 1)
        change Z (k + 1 + 1) - alg.x (k + 1 + 1) =
          t • (alg.x (k + 1 + 1) - alg.x (k + 1)) at he
        have hcombine : (1 + t) • (alg.x (k + 1 + 1) - w) =
            (Z (k + 1 + 1) - w) + t • (alg.x (k + 1) - w) := by
          rw [show Z (k + 1 + 1) = alg.x (k + 1 + 1) +
            t • (alg.x (k + 1 + 1) - alg.x (k + 1)) by
              rw [← he]; abel]
          module
        have hnorm := norm_add_le (Z (k + 1 + 1) - w) (t • (alg.x (k + 1) - w))
        rw [← hcombine, norm_smul, norm_smul, Real.norm_of_nonneg hq.le,
          Real.norm_of_nonneg ht] at hnorm
        have hzM := (hZ (k + 1 + 1) (by omega)).trans (le_max_left C ‖alg.x 1 - w‖)
        exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_left ih ht]) hq
  refine ⟨A * (C + M), mul_nonneg hA.le (add_nonneg hC hM), ?_⟩
  intro k hk
  have hnorm := congrArg norm (hz k)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hA.le)] at hnorm
  have htri := norm_add_le (Z (k + 1) - w) (w - alg.x (k + 1))
  rw [sub_add_sub_cancel, norm_sub_rev w] at htri
  have hbound := htri.trans (add_le_add (hZ _ (by omega)) (hX k))
  calc
    _ = A * ((k : ℝ) / A * ‖alg.x (k + 1) - alg.x k‖) := by field_simp [hA.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm ▸ hbound) hA.le

private theorem inexact_velocity_step (k : ℕ) (hk : 2 ≤ k) :
    let d : ℕ → ℝ := fun n => ‖alg.x (n + 1) - alg.x n‖^2 / (2 * hyp.s)
    gap (k + 1) + d k ≤ gap k + (((k : ℝ) - 1) / B k)^2 * d (k - 1) +
      inner ℝ (alg.g k) (alg.x (k + 1) - alg.x k) := by
  let v := alg.x k
  let r := alg.y k - alg.x (k + 1)
  let u := alg.y k - v
  have hs := hyp.s_pos
  have hp := inexact_iterate_finite alg (k + 1) (by omega)
  have hv := inexact_iterate_finite alg k hk
  have h := inexact_real_descent_at_iterate hyp alpha alg k (by omega) v _ _
    (EReal.coe_toReal hp.1 hp.2).symm (EReal.coe_toReal hv.1 hv.2).symm
  have hnorm : ‖alg.x (k + 1) - v‖^2 =
      ‖u‖^2 - 2 * inner ℝ r u + ‖r‖^2 := by
    rw [show alg.x (k + 1) - v = u - r by dsimp [u, r]; abel, norm_sub_sq_real,
      real_inner_comm u r]
  have hlhs : inner ℝ (hyp.s⁻¹ • r) u - hyp.s / 2 * ‖hyp.s⁻¹ • r‖^2 =
      (‖u‖^2 - ‖alg.x (k + 1) - v‖^2) / (2 * hyp.s) := by
    rw [hnorm, inner_smul_left, RCLike.conj_to_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    field_simp [hs.ne']
    ring
  have hy : u = (((k : ℝ) - 1) / B k) • (alg.x k - alg.x (k - 1)) := by
    dsimp [u, v]
    rw [alg.extrapolation k (by omega), add_sub_cancel_left]
    congr 1
    ring
  change EReal.toReal (Θ (alg.x (k + 1))) ≤ EReal.toReal (Θ v) +
    inner ℝ (hyp.s⁻¹ • r) u - hyp.s / 2 * ‖hyp.s⁻¹ • r‖^2 +
    inner ℝ (alg.g k) (alg.x (k + 1) - v) at h
  rw [add_sub_assoc, hlhs, hy, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, sub_div] at h
  dsimp [v] at h
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  rw [mul_div_assoc] at h
  linarith only [h]


/- A single weighted recursion controls both scaled quantities. Its damping term gives
weighted velocity summability, and harmonic divergence forces its limit to be zero. -/
include halpha in
private theorem inexact_scaled_gap_and_velocity (hw : w ∈ argminSet Θ)
    (hg : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    Filter.Tendsto (fun n : ℕ => (↑(n + 2) : ℝ)^2 * gap (n + 2))
        Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => (↑(n + 2) : ℝ) * ‖alg.x (n + 2) - alg.x (n + 1)‖)
        Filter.atTop (nhds 0) := by
  have hs := hyp.s_pos
  let d : ℕ → ℝ := fun k => ‖alg.x (k + 1) - alg.x k‖^2 / (2 * hyp.s)
  let U : ℕ → ℝ := fun n => (↑(n + 2) : ℝ)^2 * (gap (n + 2) + d (n + 1))
  let D : ℕ → ℝ := fun n => (↑(n + 2) : ℝ) * d (n + 1)
  obtain ⟨C, hC, hvel⟩ := inexact_scaled_velocity_bound alg halpha w hw hg
  have hgapSum := (inexact_energy_limit_and_gap_sum alg halpha w hw hg).2
  let b : ℕ → ℝ := fun n => 3 * ((↑(n + 2) : ℝ) * gap (n + 2)) +
    (4 * C) * ((↑(n + 2) : ℝ) * ‖alg.g (n + 2)‖)
  have hgap (n : ℕ) : 0 ≤ gap (n + 2) := inexact_gap_nonneg alg w hw _ (by omega)
  have hd (k : ℕ) : 0 ≤ d k := by dsimp [d]; positivity
  have hU (n : ℕ) : 0 ≤ U n :=
    mul_nonneg (sq_nonneg _) (add_nonneg (hgap n) (hd _))
  have hD (n : ℕ) : 0 ≤ D n := mul_nonneg (Nat.cast_nonneg _) (hd _)
  have hb (n : ℕ) : 0 ≤ b n := by
    exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (hgap n)))
      (mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
  have hbsum : Summable b :=
    (hgapSum.mul_left 3).add (((summable_nat_add_iff 2).2 hg).mul_left (4 * C))
  have hstep (n : ℕ) : U (n + 1) + D n ≤ U n + b n := by
    let k : ℕ := n + 2
    let r : ℝ := k
    have hr : 2 ≤ r := by dsimp [r, k]; exact_mod_cast (show 2 ≤ n + 2 by omega)
    have hq : 0 < B k := by change 0 < r + (alpha - 1); linarith
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hrec := inexact_velocity_step alg w k hk
    change gap (k + 1) + d k ≤ gap k + ((r - 1) / B k)^2 * d (k - 1) +
      inner ℝ (alg.g k) (alg.x (k + 1) - alg.x k) at hrec
    have hratio : 0 ≤ (r + 1) * ((r - 1) / B k) ∧
        (r + 1) * ((r - 1) / B k) ≤ r - 1 := by
      have hmul : 0 ≤ r - 1 := by linarith
      refine ⟨mul_nonneg (by linarith) (div_nonneg hmul hq.le), ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ hq]
      rw [mul_comm (r - 1) (B k)]
      apply mul_le_mul_of_nonneg_right _ hmul
      change r + 1 ≤ r + (alpha - 1)
      linarith
    have hcoeff : (r + 1)^2 * ((r - 1) / B k)^2 + r ≤ r^2 := by
      rw [← mul_pow]
      nlinarith [mul_nonneg (sub_nonneg.mpr hratio.2)
        (add_nonneg (show 0 ≤ r - 1 by linarith) hratio.1)]
    have hobj : (r + 1)^2 * gap k ≤ r^2 * gap k + 3 * (r * gap k) := by
      nlinarith [mul_le_mul_of_nonneg_right (show (r + 1)^2 ≤ r^2 + 3 * r by nlinarith)
        (hgap n)]
    have herr : (r + 1)^2 * inner ℝ (alg.g k) (alg.x (k + 1) - alg.x k) ≤
        (4 * C) * (r * ‖alg.g k‖) := by
      calc
        _ ≤ (r + 1)^2 * (‖alg.g k‖ * ‖alg.x (k + 1) - alg.x k‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg _)
        _ ≤ (4 * r^2) * (‖alg.g k‖ * ‖alg.x (k + 1) - alg.x k‖) :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (r - 1)])
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (4 * (r * ‖alg.g k‖)) * (r * ‖alg.x (k + 1) - alg.x k‖) := by ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hvel k (by omega))
            (show 0 ≤ 4 * (r * ‖alg.g k‖) by positivity)
          convert h using 1 <;> ring
    have hmul := mul_le_mul_of_nonneg_left hrec (sq_nonneg (r + 1))
    have hvel' := mul_le_mul_of_nonneg_right hcoeff (hd (k - 1))
    have hineq : (r + 1)^2 * (gap (k + 1) + d k) + r * d (k - 1) ≤
        r^2 * (gap k + d (k - 1)) + 3 * (r * gap k) + (4 * C) * (r * ‖alg.g k‖) := by
      linarith only [hmul, hobj, hvel', herr]
    dsimp [U, D, b]
    rw [show n + 1 + 2 = k + 1 by rfl,
      show n + 1 + 1 = k by rfl, show n + 1 = k - 1 by rfl]
    push_cast
    simpa only [r, add_assoc] using hineq
  have hDsum := sum_of_dissipation hU hD hb hbsum hstep
  obtain ⟨l, hl⟩ := one_sided_summable_increments_converges U b ⟨0, hU⟩ hb hbsum
    (fun n => by linarith only [hstep n, hD n])
  have hUsum : Summable (fun n => U n / ((n : ℝ) + 1)) := by
    apply ((hgapSum.add hDsum).mul_left 2).of_norm_bounded_eventually_nat
    filter_upwards [] with n
    rw [Real.norm_of_nonneg (div_nonneg (hU n) (by positivity))]
    apply (div_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).2
    have hnonneg := add_nonneg (hgap n) (hd (n + 1))
    have hcoef : (↑(n + 2) : ℝ)^2 ≤ 2 * (↑(n + 2) : ℝ) * ((n : ℝ) + 1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hm := mul_le_mul_of_nonneg_right hcoef hnonneg
    dsimp [U, D]
    linarith only [hm]
  rw [harmonic_weighted_limit_eq_zero hU hl hUsum] at hl
  refine ⟨squeeze_zero (fun n => mul_nonneg (sq_nonneg _) (hgap n)) (fun n => ?_) hl, ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hd _)) (sq_nonneg _)
  have hvSq : Filter.Tendsto (fun n : ℕ =>
      ((↑(n + 2) : ℝ) * ‖alg.x (n + 2) - alg.x (n + 1)‖)^2)
      Filter.atTop (nhds 0) := by
    have ht := hl.const_mul (2 * hyp.s)
    rw [mul_zero] at ht
    apply squeeze_zero (fun n => sq_nonneg _) _ ht
    intro n
    have hn : (↑(n + 2) : ℝ)^2 * d (n + 1) ≤ U n :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hgap n)) (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * hyp.s by positivity)
    rw [mul_pow]
    convert hh using 1
    dsimp [d]
    field_simp [hs.ne']
  have ht := (Real.continuous_sqrt.tendsto _).comp hvSq
  rw [Real.sqrt_zero] at ht
  exact ht.congr fun n => Real.sqrt_sq (by positivity)

end

/-- Theorem 4: the scaled objective gap tends to zero. -/
theorem inexact_accelerated_rates_objective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H)
    (alpha : ℝ) (alg : InexactAcceleratedForwardBackward hyp alpha)
    (halpha : 3 < alpha)
    (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (herror : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    Filter.Tendsto (fun k : ℕ => (((k : ℝ) ^ 2 : ℝ) : EReal) *
      ((hyp.psi (alg.x k) + (hyp.phi (alg.x k) : EReal)) -
        minimumValue (fun u => hyp.psi u + (hyp.phi u : EReal)) xstar hxstar))
      Filter.atTop (nhds (0 : EReal)) := by
  let Θ : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
  have hs := (inexact_scaled_gap_and_velocity alg halpha xstar hxstar herror).1
  have hsE := (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hs
  apply (Filter.tendsto_add_atTop_iff_nat 2).mp
  rw [EReal.coe_zero] at hsE
  refine hsE.congr (fun n => ?_)
  have h1 := inexact_iterate_finite alg (n + 2) (by omega)
  have h2 := inexact_minimum_finite xstar hxstar
  change (((↑(n + 2) : ℝ)^2 * ((Θ (alg.x (n + 2))).toReal - (Θ xstar).toReal) : ℝ) : EReal) =
    ((↑(n + 2) : ℝ)^2 : EReal) * (Θ (alg.x (n + 2)) - Θ xstar)
  rw [EReal.coe_mul, EReal.coe_pow, EReal.coe_sub, EReal.coe_toReal h1.1 h1.2, EReal.coe_toReal h2.1 h2.2]

/-- Theorem 4: the scaled successive-iterate distance tends to zero. -/
theorem inexact_accelerated_rates_velocity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H)
    (alpha : ℝ) (alg : InexactAcceleratedForwardBackward hyp alpha)
    (halpha : 3 < alpha)
    (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (herror : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    Filter.Tendsto (fun k : ℕ => (k : ℝ) * ‖alg.x (k + 1) - alg.x k‖)
      Filter.atTop (nhds 0) := by
  have hs := (inexact_scaled_gap_and_velocity alg halpha xstar hxstar herror).2
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  apply squeeze_zero (fun n => by positivity) _ hs
  intro n
  simp only [Nat.add_assoc]
  exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (norm_nonneg _)

/-- Theorem 4: the iterates converge weakly to a minimizer. -/
theorem inexact_accelerated_weak_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hyp : HypothesisH H)
    (alpha : ℝ) (alg : InexactAcceleratedForwardBackward hyp alpha)
    (halpha : 3 < alpha)
    (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (herror : Summable (fun k : ℕ => (k : ℝ) * ‖alg.g k‖)) :
    ∃ z ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)), WeaklyConverges alg.x z := by
  let Θ : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
  let A := alpha - 1
  let Z := zSequence alg.x alg.y alpha (one_lt_of_three_lt halpha)
  have hA : 0 < A := by dsimp [A]; linarith
  have hneBot : ∀ u, Θ u ≠ ⊥ := objective_ne_bot hyp
  have hconvex : ∀ (u v : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
      Θ ((1 - t) • u + t • v) ≤
        ((1 - t : ℝ) : EReal) * Θ u + (t : EReal) * Θ v := by
    intro u v t ht0 ht1
    have hpsi := hyp.psi_convex u v t ht0 ht1
    have hphi := hyp.phi_convex.2 (Set.mem_univ u) (Set.mem_univ v)
      (sub_nonneg.mpr ht1) ht0 (by ring : 1 - t + t = 1)
    have hphi' : (hyp.phi ((1 - t) • u + t • v) : EReal) ≤
        ((1 - t) * hyp.phi u + t * hyp.phi v : ℝ) := by
      exact_mod_cast hphi
    have ha : 0 ≤ ((1 - t : ℝ) : EReal) := by exact_mod_cast sub_nonneg.mpr ht1
    have hb : 0 ≤ (t : EReal) := by exact_mod_cast ht0
    dsimp only [Θ]
    rw [EReal.left_distrib_of_nonneg_of_ne_top ha (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top hb (EReal.coe_ne_top _)]
    push_cast at hphi'
    simpa only [add_add_add_comm] using add_le_add hpsi hphi'
  have hlsc : LowerSemicontinuous Θ := by
    apply hyp.psi_lsc.add'
      (continuous_coe_real_ereal.comp hyp.phi_continuously_differentiable.continuous).lowerSemicontinuous
    intro u
    exact EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hgapZero (w : H) (hw : w ∈ argminSet Θ) :
      Filter.Tendsto (fun n : ℕ => (Θ (alg.x (n + 2))).toReal - (Θ w).toReal)
        Filter.atTop (nhds 0) := by
    have h := (inexact_scaled_gap_and_velocity alg halpha w hw herror).1
    apply squeeze_zero (fun n => inexact_gap_nonneg alg w hw _ (by omega)) _ h
    intro n
    apply le_mul_of_one_le_left (inexact_gap_nonneg alg w hw _ (by omega))
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hxlim : Filter.Tendsto (Θ ∘ alg.x) Filter.atTop (nhds (Θ xstar)) := by
    apply (Filter.tendsto_add_atTop_iff_nat 2).mp
    have hstar : Θ xstar ≠ ⊤ ∧ Θ xstar ≠ ⊥ := inexact_minimum_finite xstar hxstar
    have h := (hgapZero xstar hxstar).add_const (Θ xstar).toReal
    simp only [zero_add, sub_add_cancel] at h
    rw [← EReal.coe_toReal hstar.1 hstar.2]
    refine ((continuous_coe_real_ereal.tendsto _).comp h).congr (fun n => ?_)
    have hn := inexact_iterate_finite alg (n + 2) (by omega)
    exact EReal.coe_toReal hn.1 hn.2
  apply opialLemma alg.x (argminSet Θ) ⟨xstar, hxstar⟩
  · intro w hw
    obtain ⟨L, hL⟩ := (inexact_energy_limit_and_gap_sum alg halpha w hw herror).1
    let gap : ℕ → ℝ := fun n => (Θ (alg.x (n + 2))).toReal - (Θ w).toReal
    let Q : ℕ → ℝ := fun n => (2 * hyp.s / A) * ((↑(n + 2) : ℝ) + A - 1)^2 * gap n
    have hcoef : 0 ≤ 2 * hyp.s / A :=
      div_nonneg (mul_nonneg (by norm_num) hyp.s_pos.le) hA.le
    have hQ : Filter.Tendsto Q Filter.atTop (nhds 0) := by
      have ht := ((inexact_scaled_gap_and_velocity alg halpha w hw herror).1).const_mul
        ((2 * hyp.s / A) * A^2)
      rw [mul_zero] at ht
      apply squeeze_zero (fun n => mul_nonneg (mul_nonneg hcoef (sq_nonneg _))
        (inexact_gap_nonneg alg w hw _ (by omega))) _ ht
      intro n
      have hn : 1 ≤ (↑(n + 2) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
      have hA1 : 1 ≤ A := by dsimp [A]; linarith
      have hpos : 0 ≤ (↑(n + 2) : ℝ) + A - 1 := by linarith
      have hb : (↑(n + 2) : ℝ) + A - 1 ≤ A * (↑(n + 2) : ℝ) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hA1)]
      have hb2 := pow_le_pow_left₀ hpos hb 2
      have hgn : 0 ≤ gap n := inexact_gap_nonneg alg w hw _ (by omega)
      dsimp [Q]
      rw [mul_pow] at hb2
      nlinarith only [mul_le_mul_of_nonneg_left hb2 (mul_nonneg hcoef hgn)]
    have hzSq : Filter.Tendsto (fun n : ℕ => ‖Z (n + 2) - w‖^2) Filter.atTop (nhds (L / A)) := by
      have ht := (hL.sub hQ).div_const A
      rw [sub_zero] at ht
      refine ht.congr (fun n => ?_)
      change (Q n + A * ‖Z (n + 2) - w‖^2 - Q n) / A = _
      field_simp [hA.ne']
      ring
    have hzNorm : Filter.Tendsto (fun n : ℕ => ‖Z (n + 2) - w‖) Filter.atTop (nhds (Real.sqrt (L / A))) :=
      ((Real.continuous_sqrt.tendsto _).comp hzSq).congr (fun n => Real.sqrt_sq (norm_nonneg _))
    have hclose : Filter.Tendsto (fun n : ℕ => ‖alg.x (n + 2) - Z (n + 2)‖) Filter.atTop (nhds 0) := by
      have ht := (inexact_scaled_gap_and_velocity alg halpha w hw herror).2.div_const A
      rw [zero_div] at ht
      apply squeeze_zero (fun n => norm_nonneg _) _ ht
      intro n
      have hn : 2 ≤ n + 2 := by omega
      have hp : 0 ≤ (↑(n + 2) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ↑(n + 2) := by exact_mod_cast hn
        linarith
      change ‖alg.x (n + 2) - zSequence alg.x alg.y alpha (one_lt_of_three_lt halpha) (n + 2)‖ ≤ _
      rw [norm_sub_rev,
        zSequence_eq_iterate alg.x alg.y alpha (one_lt_of_three_lt halpha) (n + 2) (by omega)
          (alg.extrapolation _ (by omega)), add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (div_nonneg hp hA.le),
        show n + 2 - 1 = n + 1 by omega]
      change ((↑(n + 2) : ℝ) - 1) / A * ‖alg.x (n + 2) - alg.x (n + 1)‖ ≤
        ((↑(n + 2) : ℝ) * ‖alg.x (n + 2) - alg.x (n + 1)‖) / A
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (norm_nonneg _)) hA.le
    refine ⟨Real.sqrt (L / A), (Filter.tendsto_add_atTop_iff_nat 2).mp ?_⟩
    have hlower := hzNorm.sub hclose
    have hupper := hzNorm.add hclose
    rw [sub_zero] at hlower
    rw [add_zero] at hupper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · exact Filter.Eventually.of_forall (fun n => by
        have h := norm_add_le (Z (n + 2) - alg.x (n + 2)) (alg.x (n + 2) - w)
        rw [sub_add_sub_cancel, norm_sub_rev (Z (n + 2)) (alg.x (n + 2))] at h
        linarith only [h])
    · exact Filter.Eventually.of_forall (fun n => by
        have h := norm_add_le (alg.x (n + 2) - Z (n + 2)) (Z (n + 2) - w)
        rw [sub_add_sub_cancel] at h
        linarith only [h])
  · intro w hw
    obtain ⟨e, he, hweak⟩ := hw
    have hlim : Filter.Tendsto (fun n : ℕ => Θ ((alg.x ∘ e) n))
        Filter.atTop (nhds (Θ xstar)) := hxlim.comp he.tendsto_atTop
    have hlow := weak_lower_semicontinuous_convex Θ hneBot hconvex hlsc (alg.x ∘ e) w hweak
    rw [hlim.liminf_eq] at hlow
    exact fun u => hlow.trans (hxstar u)

end AttouchRate
