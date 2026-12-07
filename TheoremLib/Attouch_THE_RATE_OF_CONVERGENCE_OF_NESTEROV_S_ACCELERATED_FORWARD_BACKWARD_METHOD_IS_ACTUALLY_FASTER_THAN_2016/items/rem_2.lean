import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_4

namespace AttouchRate

/-- A lower bound for each dyadic block of the logarithmic harmonic series. -/
private theorem dyadic_log_harmonic_block_lower (m : ℕ) :
    1 / (2 * (m + 2 : ℝ) * Real.log 2) ≤
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (m + 1)) ((2 : ℕ) ^ (m + 2)),
        1 / ((n : ℝ) * Real.log (n : ℝ)) := by
  let L : ℕ := 2 ^ (m + 1)
  let U : ℕ := 2 ^ (m + 2)
  have hLtwo : 2 ≤ L := by
    dsimp [L]
    rw [show m + 1 = Nat.succ m by omega, pow_succ]
    nlinarith [Nat.one_le_pow m 2 (by omega)]
  have hUL : L ≤ U := by
    dsimp [L, U]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hUpos : 0 < (U : ℝ) := by positivity
  have hlogU : 0 < Real.log (U : ℝ) := Real.log_pos (by
    exact_mod_cast lt_of_lt_of_le (by omega : 1 < 2) (le_trans hLtwo hUL))
  have hpoint : ∀ n ∈ Finset.Ico L U,
      1 / ((U : ℝ) * Real.log (U : ℝ)) ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
    intro n hn
    obtain ⟨hnL, hnU⟩ := Finset.mem_Ico.mp hn
    have hn2 : 2 ≤ n := le_trans hLtwo hnL
    have hn0 : 0 < (n : ℝ) := by positivity
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by
      exact_mod_cast lt_of_lt_of_le (by omega : 1 < 2) hn2)
    have hnU' : (n : ℝ) ≤ U := by exact_mod_cast Nat.le_of_lt hnU
    have hlogle : Real.log (n : ℝ) ≤ Real.log (U : ℝ) :=
      Real.strictMonoOn_log.monotoneOn hn0 hUpos hnU'
    apply one_div_le_one_div_of_le (mul_pos hn0 hlogn)
    calc
      (n : ℝ) * Real.log (n : ℝ) ≤ (U : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hnU' hlogn.le
      _ ≤ (U : ℝ) * Real.log (U : ℝ) :=
        mul_le_mul_of_nonneg_left hlogle hUpos.le
  have hsum := Finset.sum_le_sum (fun n hn => hpoint n hn)
  have hcard : (Finset.Ico L U).card = L := by
    rw [Nat.card_Ico]
    dsimp [L, U]
    rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
    omega
  have hcalc : 1 / (2 * (m + 2 : ℝ) * Real.log 2) =
      ∑ n ∈ Finset.Ico L U, 1 / ((U : ℝ) * Real.log (U : ℝ)) := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp [L, U]
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow]
    push_cast
    field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    ring
  simpa only [L, U] using hcalc.le.trans hsum

private theorem dyadic_log_harmonic_cumulative (M : ℕ) :
    ∑ m ∈ Finset.range M, 1 / (2 * (m + 2 : ℝ) * Real.log 2) ≤
      ∑ n ∈ Finset.Ico (2 : ℕ) ((2 : ℕ) ^ (M + 1)), 1 / ((n : ℝ) * Real.log (n : ℝ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ m ∈ Finset.range M, 1 / (2 * (m + 2 : ℝ) * Real.log 2)) +
          1 / (2 * (M + 2 : ℝ) * Real.log 2) ≤
          (∑ n ∈ Finset.Ico (2 : ℕ) ((2 : ℕ) ^ (M + 1)), 1 / ((n : ℝ) * Real.log (n : ℝ))) +
          ∑ n ∈ Finset.Ico ((2 : ℕ) ^ (M + 1)) ((2 : ℕ) ^ (M + 2)),
            1 / ((n : ℝ) * Real.log (n : ℝ)) :=
        add_le_add ih (dyadic_log_harmonic_block_lower M)
      _ = ∑ n ∈ Finset.Ico (2 : ℕ) ((2 : ℕ) ^ (M + 2)),
          1 / ((n : ℝ) * Real.log (n : ℝ)) := by
        have h1 : 2 ≤ (2 : ℕ) ^ (M + 1) := by
          rw [show M + 1 = Nat.succ M by omega, pow_succ]
          nlinarith [Nat.one_le_pow M 2 (by omega)]
        have h2 : (2 : ℕ) ^ (M + 1) ≤ (2 : ℕ) ^ (M + 2) := by
          rw [show M + 2 = (M + 1) + 1 by omega, pow_succ]
          omega
        exact Finset.sum_Ico_consecutive (fun n : ℕ =>
          1 / ((n : ℝ) * Real.log (n : ℝ))) h1 h2

private theorem not_summable_inv_nat_mul_log_nat_add_two :
    ¬ Summable (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) * Real.log (((n + 2 : ℕ) : ℝ)))) := by
  intro hq
  let q : ℕ → ℝ := fun n => 1 / (((n + 2 : ℕ) : ℝ) * Real.log (((n + 2 : ℕ) : ℝ)))
  have hq0 : ∀ n, 0 ≤ q n := fun n => by dsimp [q]; positivity
  have hqsum : Summable q := hq
  have hbound : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / ((m + 2 : ℕ) : ℝ) ≤
      2 * Real.log 2 * (∑' n, q n) := by
    intro M
    have hp : 0 ≤ 2 * Real.log 2 := (mul_pos (by norm_num) (Real.log_pos (by norm_num))).le
    have hright : (∑ n ∈ Finset.Ico (2 : ℕ) ((2 : ℕ) ^ (M + 1)),
        1 / ((n : ℝ) * Real.log (n : ℝ))) ≤ ∑' n, q n := by
      calc
        ∑ n ∈ Finset.Ico (2 : ℕ) ((2 : ℕ) ^ (M + 1)), 1 / ((n : ℝ) * Real.log (n : ℝ)) =
            ∑ n ∈ Finset.Ico (2 : ℕ) ((2 : ℕ) ^ (M + 1)), q (n - 2) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hn2 := (Finset.mem_Ico.mp hn).1
          dsimp [q]
          rw [Nat.sub_add_cancel hn2]
        _ ≤ ∑' n, q n := by
          let s : Finset ℕ := Finset.Ico 2 ((2 : ℕ) ^ (M + 1))
          have hinj : Set.InjOn (fun n : ℕ => n - 2) (↑s : Set ℕ) := by
            intro i hi j hj hij
            have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
            have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
            change i - 2 = j - 2 at hij
            omega
          rw [← Finset.sum_image hinj]
          exact hqsum.sum_le_tsum (s.image fun n => n - 2) (fun n _ => hq0 n)
    calc
      ∑ m ∈ Finset.range M, 1 / ((m + 2 : ℕ) : ℝ) =
          (2 * Real.log 2) * ∑ m ∈ Finset.range M,
            1 / (2 * (m + 2 : ℝ) * Real.log 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          push_cast
          field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      _ ≤ (2 * Real.log 2) * (∑' n, q n) :=
        mul_le_mul_of_nonneg_left ((dyadic_log_harmonic_cumulative M).trans hright) hp
  have hharm : Summable (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) :=
    summable_of_sum_range_le (fun m => by positivity) hbound
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 2).mp (by simpa using hharm)

/-- Comparison with the logarithmic harmonic series gives the vanishing liminf. -/
private theorem liminf_sq_log_mul_eq_zero_of_summable_weight
    (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hs : Summable (fun k : ℕ => (k : ℝ) * a k)) :
    Filter.liminf (fun k : ℕ => (((k : ℝ)^2 * Real.log (k : ℝ) * a k : ℝ) : EReal))
      Filter.atTop = 0 := by
  let r : ℕ → ℝ := fun k => (k : ℝ)^2 * Real.log (k : ℝ) * a k
  change Filter.liminf (fun k => (r k : EReal)) Filter.atTop = 0
  have h_nonneg_on_tail : ∀ k : ℕ, 2 ≤ k →
      0 ≤ (k : ℝ)^2 * Real.log (k : ℝ) * a k := by
    intro k hk
    have hk1 : 1 ≤ (k : ℝ) := by
      exact_mod_cast (show 1 ≤ k by omega)
    exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (Real.log_nonneg hk1)) (ha k)
  have hno (ε : ℝ) (hε : 0 < ε) : ¬ ∀ᶠ k in Filter.atTop, ε < r k := by
    intro htail
    have hcomparison : ∀ᶠ k : ℕ in Filter.atTop,
        1 / ((k : ℝ) * Real.log (k : ℝ)) ≤
          (1 / ε) * ((k : ℝ) * a k) := by
      filter_upwards [htail, Filter.eventually_ge_atTop 2] with k hk hk2
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1 : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      have hlog : 0 < Real.log (k : ℝ) := Real.log_pos hk1
      have hden : 0 < (k : ℝ)^2 * Real.log (k : ℝ) :=
        mul_pos (sq_pos_of_pos hk0) hlog
      have hdiv : ε / ((k : ℝ)^2 * Real.log (k : ℝ)) ≤ a k := by
        apply (div_le_iff₀ hden).2
        rw [mul_comm]
        exact le_of_lt hk
      calc
        1 / ((k : ℝ) * Real.log (k : ℝ)) =
            (1 / ε) * ((k : ℝ) *
              (ε / ((k : ℝ)^2 * Real.log (k : ℝ)))) := by
                field_simp [ne_of_gt hε, ne_of_gt hk0, ne_of_gt hlog]
        _ ≤ (1 / ε) * ((k : ℝ) * a k) := by gcongr
    have hscaled : Summable (fun k : ℕ => (1 / ε) * ((k : ℝ) * a k)) :=
      hs.mul_left (1 / ε)
    have hlogsum : Summable (fun k : ℕ =>
        1 / ((k : ℝ) * Real.log (k : ℝ))) :=
      Summable.of_norm_bounded_eventually_nat hscaled (by
        filter_upwards [hcomparison] with k hk
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hk)
    have hshift : Summable (fun n : ℕ =>
        1 / (((n + 2 : ℕ) : ℝ) * Real.log (((n + 2 : ℕ) : ℝ)))) :=
      (summable_nat_add_iff 2).mpr hlogsum
    exact not_summable_inv_nat_mul_log_nat_add_two hshift
  rw [Filter.liminf_eq]
  apply le_antisymm
  · apply sSup_le
    intro b hb
    change ∀ᶠ k in Filter.atTop, b ≤ (r k : EReal) at hb
    by_contra! hbpos
    have hex : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) ≤ b := by
      by_cases ht : b = ⊤
      · exact ⟨1, by norm_num, ht ▸ le_top⟩
      · have hb₀ : b ≠ ⊥ := ne_of_gt (EReal.bot_lt_zero.trans hbpos)
        have hcoe := EReal.coe_toReal ht hb₀
        refine ⟨b.toReal, ?_, hcoe.le⟩
        exact EReal.coe_pos.mp (hcoe ▸ hbpos)
    obtain ⟨ε, hε, hεb⟩ := hex
    apply hno (ε / 2) (by positivity)
    filter_upwards [hb] with k hk
    have hkr : ε ≤ r k := EReal.coe_le_coe_iff.mp (hεb.trans hk)
    linarith only [hε, hkr]
  · apply le_sSup
    change ∀ᶠ k in Filter.atTop, 0 ≤ (r k : EReal)
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    exact EReal.coe_nonneg.mpr (h_nonneg_on_tail k hk)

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
/-- Remark 2, with the logarithmic velocity estimate in squared form. -/
theorem logarithmic_liminf_vanishes_of_harmonic_summable :
    Filter.liminf (fun k : ℕ => (((k : ℝ)^2 * Real.log (k : ℝ) : ℝ) : EReal) *
      (Θ (run.x k) - Θ xstar)) Filter.atTop = 0 ∧
    Filter.liminf (fun k : ℕ => (((k : ℝ)^2 * Real.log (k : ℝ) *
      ‖run.x (k + 1) - run.x k‖ ^ 2 : ℝ) : EReal)) Filter.atTop = 0 := by
  obtain ⟨hθ, _, hsumθ, hsumd⟩ := tail_data hyp run halpha xstar hxstar
  have hs := hyp.s_pos
  constructor
  · have hEq : (fun k : ℕ => (((k : ℝ)^2 * Real.log (k : ℝ) * θ k : ℝ) : EReal)) =ᶠ[Filter.atTop]
        (fun k : ℕ => (((k : ℝ)^2 * Real.log (k : ℝ) : ℝ) : EReal) *
          (Θ (run.x k) - Θ xstar)) := by
      have hmin := EReal.coe_toReal (fact3_minimum_lt_top hyp xstar hxstar).ne
        (fact3_objective_ne_bot hyp xstar)
      filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hf : Θ (run.x k) < ⊤ := by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        simpa only [show 2 + n = n + 1 + 1 by omega] using
          fact3_next_objective_lt_top hyp run (n + 1) (by omega)
      have hcur := EReal.coe_toReal hf.ne (fact3_objective_ne_bot hyp (run.x k))
      rw [if_pos hk, EReal.coe_mul, EReal.coe_sub, hcur, hmin]
    rw [← Filter.liminf_congr hEq]
    exact liminf_sq_log_mul_eq_zero_of_summable_weight θ hθ hsumθ
  · apply liminf_sq_log_mul_eq_zero_of_summable_weight _ (fun k => sq_nonneg _)
    apply (hsumd.mul_left (2 * hyp.s)).congr
    intro k
    dsimp
    field_simp [hs.ne']

end

end AttouchRate
