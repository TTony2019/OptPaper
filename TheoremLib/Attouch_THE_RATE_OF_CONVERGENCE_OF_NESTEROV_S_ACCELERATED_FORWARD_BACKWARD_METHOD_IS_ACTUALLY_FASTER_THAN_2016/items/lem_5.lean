import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_4
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_3

namespace AttouchRate

private theorem scaled_velocity_increment_bound (d theta : ℕ → ℝ) (alpha : ℝ)
    (halpha : 3 < alpha) (hd : ∀ k, 0 ≤ d k)
    (hrec : ∀ k, 1 ≤ k → theta (k + 1) + d k ≤ theta k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1)) :
    ∀ n : ℕ, ((n : ℝ) + 1)^2 * d (n + 1) - (n : ℝ)^2 * d n ≤
      ((n : ℝ) + 1)^2 * (theta (n + 1) - theta (n + 2)) := by
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : 0 < (n : ℝ) + alpha := by linarith
  have hbase : (n : ℝ) + 1 ≤ (n : ℝ) + alpha := by linarith
  have hsq : ((n : ℝ) + 1)^2 ≤ ((n : ℝ) + alpha)^2 := by
    nlinarith
  have hratio : ((n : ℝ) + 1)^2 / ((n : ℝ) + alpha)^2 ≤ 1 := by
    apply (div_le_iff₀ (sq_pos_of_pos hden)).2
    nlinarith
  have hcoeff : ((n : ℝ) + 1)^2 *
      (((n : ℝ)^2 / ((n : ℝ) + alpha)^2) * d n) ≤ (n : ℝ)^2 * d n := by
    have hnd : 0 ≤ (n : ℝ)^2 * d n := mul_nonneg (sq_nonneg _) (hd n)
    calc
      ((n : ℝ) + 1)^2 * (((n : ℝ)^2 / ((n : ℝ) + alpha)^2) * d n) =
          (((n : ℝ) + 1)^2 / ((n : ℝ) + alpha)^2) * ((n : ℝ)^2 * d n) := by ring
      _ ≤ 1 * ((n : ℝ)^2 * d n) := mul_le_mul_of_nonneg_right hratio hnd
      _ = (n : ℝ)^2 * d n := by ring
  have hnum : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by
    push_cast
    ring
  have hdeneq : ((n + 1 : ℕ) : ℝ) + alpha - 1 = (n : ℝ) + alpha := by
    push_cast
    ring
  have h18 := hrec (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [hnum, hdeneq] at h18
  norm_num [Nat.add_assoc] at h18
  have hmul := mul_le_mul_of_nonneg_left h18 (sq_nonneg ((n : ℝ) + 1))
  nlinarith

private theorem objective_increment_bound (theta : ℕ → ℝ) (htheta : ∀ k, 0 ≤ theta k) :
    ∀ n : ℕ, ((n : ℝ) + 2)^2 * theta (n + 2) - ((n : ℝ) + 1)^2 * theta (n + 1) ≤
      ((n : ℝ) + 1)^2 * (theta (n + 2) - theta (n + 1)) +
        2 * ((n : ℝ) + 2) * theta (n + 2) := by
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlinear : (2 * (n : ℝ) + 3) * theta (n + 2) ≤
      2 * ((n : ℝ) + 2) * theta (n + 2) := by
    apply mul_le_mul_of_nonneg_right _ (htheta (n + 2))
    linarith
  calc
    ((n : ℝ) + 2)^2 * theta (n + 2) - ((n : ℝ) + 1)^2 * theta (n + 1) =
        ((n : ℝ) + 1)^2 * (theta (n + 2) - theta (n + 1)) +
          (2 * (n : ℝ) + 3) * theta (n + 2) := by ring
    _ ≤ ((n : ℝ) + 1)^2 * (theta (n + 2) - theta (n + 1)) +
          2 * ((n : ℝ) + 2) * theta (n + 2) := by linarith

/-- Convergence of the combined quantity with the scaling from equation (18). -/
private theorem scaled_velocity_objective_limit_aux (d theta : ℕ → ℝ) (alpha : ℝ)
    (halpha : 3 < alpha) (hd : ∀ k, 0 ≤ d k) (htheta : ∀ k, 0 ≤ theta k)
    (hrec : ∀ k, 1 ≤ k → theta (k + 1) + d k ≤ theta k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1))
    (hsum : Summable (fun k : ℕ => (k : ℝ) * theta k)) :
    ∃ l : ℝ, Filter.Tendsto (fun k : ℕ =>
      (k : ℝ)^2 * d k + ((k : ℝ) + 1)^2 * theta (k + 1))
      Filter.atTop (nhds l) := by
  let u : ℕ → ℝ := fun n => (n : ℝ)^2 * d n + ((n : ℝ) + 1)^2 * theta (n + 1)
  let b : ℕ → ℝ := fun n => 2 * ((n : ℝ) + 2) * theta (n + 2)
  have hlower : ∃ m : ℝ, ∀ n, m ≤ u n := by
    refine ⟨0, fun n => ?_⟩
    dsimp [u]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hd n))
      (mul_nonneg (sq_nonneg _) (htheta (n + 1)))
  have hb : ∀ n, 0 ≤ b n := by
    intro n
    dsimp [b]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (htheta (n + 2))
  have htail : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * theta (n + 2)) :=
    (summable_nat_add_iff 2).2 hsum
  have hbsum : Summable b := by
    simpa [b, Nat.cast_add, mul_assoc, mul_left_comm, mul_comm] using htail.mul_left 2
  have hinc : ∀ n, u (n + 1) - u n ≤ b n := by
    intro n
    have hv := scaled_velocity_increment_bound d theta alpha halpha hd hrec n
    have ho := objective_increment_bound theta htheta n
    dsimp [u, b]
    norm_num [Nat.cast_add, Nat.cast_one]
    nlinarith
  exact one_sided_summable_increments_converges u b hlower hb hbsum hinc

open private fact3_objective_ne_bot fact3_minimum_lt_top fact3_next_objective_lt_top
  fact3_energy_eq_top_iff fact3_energy_nonneg fact3_descent_finite from
  TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3

open private velocity_recurrence weighted_d_step weighted_d_partial from
  TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_4

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) {alpha : ℝ}
  (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 < alpha)
  (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "gap" => (fun k : ℕ => EReal.toReal (Θ (run.x k)) - EReal.toReal (Θ xstar))
local notation "d" => (fun k : ℕ => ‖run.x (k + 1) - run.x k‖ ^ 2 / (2 * hyp.s))
-- A finite extension at indices 0 and 1 lets us apply the real recurrence
-- starting at 1. All objective gaps from index 2 onward are unchanged.
local notation "θ" => (fun k : ℕ => ite (2 ≤ k) (gap k) (gap 2 + d 1))

include halpha hxstar in
private theorem tail_data :
    (∀ k, 0 ≤ θ k) ∧
    (∀ k, 1 ≤ k → θ (k + 1) + d k ≤ θ k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1)) ∧
    Summable (fun k : ℕ => (k : ℝ) * θ k) ∧
    Summable (fun k : ℕ => (k : ℝ) * d k) := by
  have hs := hyp.s_pos
  have ha : 0 < alpha - 1 := by linarith
  have ha3 : 0 < alpha - 3 := by linarith
  have hd (k : ℕ) : 0 ≤ d k := by positivity
  have hf (k : ℕ) (hk : 2 ≤ k) : Θ (run.x k) < ⊤ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa only [show 2 + n = n + 1 + 1 by omega] using fact3_next_objective_lt_top hyp run (n + 1) (by omega)
  have hg (k : ℕ) (hk : 2 ≤ k) : 0 ≤ gap k :=
    objective_gap_nonneg_along_iterates hyp run xstar hxstar k (hf k hk)
  have hθ (k : ℕ) : 0 ≤ θ k := by
    dsimp only
    split_ifs with hk
    · exact hg k hk
    · exact add_nonneg (hg 2 le_rfl) (hd 1)
  have hrec (k : ℕ) (hk : 1 ≤ k) : θ (k + 1) + d k ≤ θ k +
      (((k : ℝ) - 1)^2 / ((k : ℝ) + alpha - 1)^2) * d (k - 1) := by
    by_cases h : 2 ≤ k
    · simpa only [if_pos h, if_pos (show 2 ≤ k + 1 by omega)] using
        velocity_recurrence hyp run xstar k hk (hf k h) (hf (k + 1) (by omega))
    · have : k = 1 := by omega
      subst k
      norm_num
  let c : ℝ := 2 * hyp.s * ((alpha - 3) / (alpha - 1))
  have hc : 0 < c := by positivity
  let E (k : ℕ) (hk : 1 ≤ k) := lyapunovEnergy hyp run halpha.le xstar hxstar k hk
  let e (n : ℕ) := (E (n + 2) (by omega)).toReal
  have heco (k : ℕ) (hk : 2 ≤ k) :
      ((E k (by omega)).toReal : EReal) = E k (by omega) :=
    EReal.coe_toReal
      (fun h => (hf k hk).ne ((fact3_energy_eq_top_iff hyp run halpha xstar hxstar k
        (by omega)).mp h))
      ((ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (fact3_energy_nonneg hyp run halpha xstar hxstar k (by omega)))))
  have he0 (n : ℕ) : 0 ≤ e n := by
    apply EReal.coe_nonneg.mp
    change 0 ≤ ((E (n + 2) (by omega)).toReal : EReal)
    rw [heco (n + 2) (by omega)]
    exact fact3_energy_nonneg hyp run halpha xstar hxstar _ _
  have hfco (u : H) (hu : Θ u < ⊤) : ((Θ u).toReal : EReal) = Θ u :=
    EReal.coe_toReal hu.ne (fact3_objective_ne_bot hyp u)
  let f : ℕ → ℝ := fun n => ((n + 2 : ℕ) : ℝ) * θ (n + 2)
  have hstep (n : ℕ) : e (n + 1) + c * f n ≤ e n := by
    have h := fact3_descent_finite hyp run halpha xstar hxstar (n + 2) (by omega)
      (hf (n + 2) (by omega))
    change E (n + 2 + 1) _ + ((c * ((n + 2 : ℕ) : ℝ) : ℝ) : EReal) *
      (Θ (run.x (n + 2)) - Θ xstar) ≤ E (n + 2) _ at h
    rw [← heco (n + 2 + 1) (by omega), ← heco (n + 2) (by omega),
      ← hfco _ (hf (n + 2) (by omega)),
      ← hfco _ (fact3_minimum_lt_top hyp xstar hxstar),
      ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    simpa only [e, f, if_pos (show 2 ≤ n + 2 by omega), mul_assoc,
      show n + 1 + 2 = n + 2 + 1 by omega] using h
  have hpartial (N : ℕ) : c * (∑ n ∈ Finset.range N, f n) + e N ≤ e 0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, hstep N]
  have hsumθ : Summable (fun k : ℕ => (k : ℝ) * θ k) := by
    apply (summable_nat_add_iff 2).mp
    change Summable f
    apply summable_of_sum_range_le (c := e 0 / c)
      (fun n => mul_nonneg (Nat.cast_nonneg _) (hθ _))
    intro N
    apply (le_div_iff₀ hc).2
    linarith only [hpartial N, he0 N]
  refine ⟨hθ, hrec, hsumθ, ?_⟩
  have hpartialD := weighted_d_partial d θ (fun k _ => hθ k)
    (weighted_d_step d θ alpha hd (fun k _ => hθ k) halpha hrec)
  apply summable_of_sum_range_le
    (c := (θ 1 + 3 * ∑' k : ℕ, (k : ℝ) * θ k) / 2)
    (fun k => mul_nonneg (Nat.cast_nonneg _) (hd k))
  intro N
  have hupper := hsumθ.sum_le_tsum (Finset.range (N + 2))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hθ k))
  have hsub : (∑ k ∈ Finset.range N, (k : ℝ) * d k) ≤
      ∑ k ∈ Finset.range (N + 2), (k : ℝ) * d k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hd k))
  have hlast : 0 ≤ ((N + 1 : ℕ) : ℝ)^2 * d (N + 1) :=
    mul_nonneg (sq_nonneg _) (hd _)
  linarith only [hpartialD (N + 1) (by omega), hupper, hsub, hlast]


include halpha hxstar in
/-- Lemma 2, with the kinetic and objective terms weighted as in the paper. -/
theorem scaled_velocity_objective_limit_exists :
    ∃ l : ℝ, Filter.Tendsto (fun k : ℕ =>
      (k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖ ^ 2 +
        ((k : ℝ) + 1)^2 * gap (k + 1)) Filter.atTop (nhds l) := by
  obtain ⟨hθ, hrec, hsumθ, hsumd⟩ := tail_data hyp run halpha xstar hxstar
  have hs := hyp.s_pos
  have hd (k : ℕ) : 0 ≤ d k := by positivity
  let a : ℕ → ℝ := fun k => (k : ℝ)^2 * d k
  let b : ℕ → ℝ := fun k => ((k : ℝ) + 1)^2 * θ (k + 1)
  let u : ℕ → ℝ := fun k => a k + b k
  have ha (k : ℕ) : 0 ≤ a k := mul_nonneg (sq_nonneg _) (hd k)
  have hb (k : ℕ) : 0 ≤ b k := mul_nonneg (sq_nonneg _) (hθ _)
  obtain ⟨L, hL⟩ := scaled_velocity_objective_limit_aux d θ alpha halpha hd hθ hrec hsumθ
  change Filter.Tendsto u Filter.atTop (nhds L) at hL
  have hu (k : ℕ) : 0 ≤ u k := add_nonneg (ha k) (hb k)
  have hL₀ : 0 ≤ L := ge_of_tendsto hL (Filter.Eventually.of_forall hu)
  have ht : Summable (fun k : ℕ => ((k : ℝ) + 1) * θ (k + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsumθ
  have hsum : Summable (fun k : ℕ => u k / ((k : ℝ) + 1)) := by
    apply Summable.of_nonneg_of_le _ _ (hsumd.add ht)
    · exact fun k => div_nonneg (hu k) (by positivity)
    · intro k
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
      change (k : ℝ)^2 * d k + ((k : ℝ) + 1)^2 * θ (k + 1) ≤
        ((k : ℝ) * d k + ((k : ℝ) + 1) * θ (k + 1)) * ((k : ℝ) + 1)
      nlinarith only [mul_nonneg hk (hd k)]
  have hLzero : L = 0 := by
    by_contra h
    have hLpos : 0 < L := lt_of_le_of_ne hL₀ (Ne.symm h)
    have hlarge : ∀ᶠ k in Filter.atTop, L / 2 < u k :=
      hL.eventually (lt_mem_nhds (by linarith only [hLpos] : L / 2 < L))
    have hh : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
      apply Summable.of_norm_bounded_eventually_nat (hsum.mul_left (2 / L))
      filter_upwards [hlarge] with k hk
      have hden : 0 < (k : ℝ) + 1 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hden]
      calc
        1 = (2 / L) * (L / 2) := by field_simp [hLpos.ne']
        _ ≤ (2 / L) * u k := mul_le_mul_of_nonneg_left hk.le (by positivity)
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hh))
  rw [hLzero] at hL
  have ha₀ : Filter.Tendsto a Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL ha
      (fun k => le_add_of_nonneg_right (hb k))
  have hb₀ : Filter.Tendsto b Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL hb
      (fun k => le_add_of_nonneg_left (ha k))
  have hab := ((tendsto_const_nhds (x := 2 * hyp.s)).mul ha₀).add hb₀
  simp only [mul_zero, add_zero] at hab
  refine ⟨0, hab.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  dsimp only [a, b]
  rw [if_pos (show 2 ≤ k + 1 by omega)]
  field_simp [hs.ne']


end

end AttouchRate
