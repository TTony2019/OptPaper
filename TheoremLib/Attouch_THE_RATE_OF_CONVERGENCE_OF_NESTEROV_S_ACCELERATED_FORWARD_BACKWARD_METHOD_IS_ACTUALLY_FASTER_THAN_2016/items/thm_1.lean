import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_1
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_4
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_5

namespace AttouchRate

/-- A nonnegative convergent sequence whose harmonic weighting is summable
must converge to zero. -/
private theorem harmonic_weighted_limit_eq_zero {u : ℕ → ℝ} {l : ℝ}
    (hu : ∀ k, 0 ≤ u k)
    (hlim : Filter.Tendsto u Filter.atTop (nhds l))
    (hsum : Summable (fun k => u k / ((k : ℝ) + 1))) :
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
      (l / 2) / ((k : ℝ) + 1) ≤ u k / ((k : ℝ) + 1) := by
    filter_upwards [h_eventual] with k hk
    exact (div_le_div_iff_of_pos_right (by positivity)).2 hk
  have hscaled : Summable (fun k : ℕ => (l / 2) / ((k : ℝ) + 1)) :=
    Summable.of_norm_bounded_eventually_nat hsum (by
      filter_upwards [hmajor] with k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact hk)
  have hharmonic : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    have hscale := hscaled.mul_left (l / 2)⁻¹
    convert hscale using 1
    ext k
    field_simp [ne_of_gt (by linarith : l / 2 > 0)]
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharmonic)


open private fact3_objective_ne_bot fact3_minimum_lt_top fact3_next_objective_lt_top from
  TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_3

open private tail_data from
  TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_5

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) {alpha : ℝ}
  (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 < alpha)
  (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "gap" => (fun k : ℕ => EReal.toReal (Θ (run.x k)) - EReal.toReal (Θ xstar))

include halpha hxstar in
/-- Combining Fact 3, Fact 4 and Lemma 2 forces the limit in Lemma 2 to be zero. -/
private theorem scaled_velocity_objective_tendsto_zero :
    Filter.Tendsto (fun k : ℕ =>
      (k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖^2 + ((k : ℝ) + 1)^2 * gap (k + 1))
      Filter.atTop (nhds 0) := by
  obtain ⟨l, hlim⟩ := scaled_velocity_objective_limit_exists hyp run halpha xstar hxstar
  obtain ⟨hθ, _, hsumθ, hsumd⟩ := tail_data hyp run halpha xstar hxstar
  let d : ℕ → ℝ := fun k => ‖run.x (k + 1) - run.x k‖^2 / (2 * hyp.s)
  let θ : ℕ → ℝ := fun k => if 2 ≤ k then gap k else gap 2 + d 1
  let u : ℕ → ℝ := fun k =>
    (k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖^2 + ((k : ℝ) + 1)^2 * θ (k + 1)
  have hu (k : ℕ) : 0 ≤ u k := by
    dsimp only [u]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hθ _))
  have hnorm (k : ℕ) : 2 * hyp.s * d k = ‖run.x (k + 1) - run.x k‖^2 := by
    dsimp [d]
    field_simp [hyp.s_pos.ne']
  have hv := hsumd.mul_left (2 * hyp.s)
  have ho : Summable (fun k : ℕ => ((k : ℝ) + 1) * θ (k + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsumθ
  have hsum : Summable (fun k : ℕ => u k / ((k : ℝ) + 1)) := by
    apply Summable.of_nonneg_of_le _ _ (hv.add ho)
    · exact fun k => div_nonneg (hu k) (by positivity)
    · intro k
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
      change u k ≤ (2 * hyp.s * ((k : ℝ) * d k) + ((k : ℝ) + 1) * θ (k + 1)) *
        ((k : ℝ) + 1)
      rw [show 2 * hyp.s * ((k : ℝ) * d k) = (k : ℝ) * (2 * hyp.s * d k) by ring, hnorm]
      dsimp only [u]
      nlinarith only [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ‖run.x (k + 1) - run.x k‖)]
  have htail : u =ᶠ[Filter.atTop] (fun k : ℕ =>
      (k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖^2 + ((k : ℝ) + 1)^2 * gap (k + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simp only [u, θ, if_pos (show 2 ≤ k + 1 by omega)]
  have hl := harmonic_weighted_limit_eq_zero hu (hlim.congr' htail.symm) hsum
  simpa only [hl] using hlim

private theorem finite_objective_iterate (k : ℕ) (hk : 2 ≤ k) : Θ (run.x k) < ⊤ := by
  have h := fact3_next_objective_lt_top hyp run (k - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h

include halpha hxstar in
/-- The scaled objective gap in Theorem 1 tends to zero. The initial objective
values may be infinite. -/
theorem accelerated_rates_objective :
    Filter.Tendsto (fun k : ℕ =>
      (((k : ℝ)^2 : ℝ) : EReal) * (Θ (run.x k) - minimumValue Θ xstar hxstar))
      Filter.atTop (nhds 0) := by
  have hU0 := scaled_velocity_objective_tendsto_zero hyp run halpha xstar hxstar
  have hObjSucc0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)^2 * gap (k + 1))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact mul_nonneg (sq_nonneg _) (objective_gap_nonneg_along_iterates hyp run xstar hxstar
        (k + 1) (finite_objective_iterate hyp run (k + 1) (by omega)))
    · exact Filter.Eventually.of_forall (fun k => le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg ‖run.x (k + 1) - run.x k‖)))
    · exact hU0
  have hObj0 : Filter.Tendsto (fun k : ℕ => (k : ℝ)^2 * gap k)
      Filter.atTop (nhds 0) := by
    have hshift := hObjSucc0.comp (Filter.tendsto_sub_atTop_nat 1)
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simp only [Function.comp_apply]
    rw [Nat.sub_add_cancel hk, Nat.cast_sub hk]
    norm_num
  have hcoe : Filter.Tendsto (fun k : ℕ => (((k : ℝ)^2 * gap k : ℝ) : EReal))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, EReal.coe_zero] using
      (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp hObj0
  refine hcoe.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  change (((k : ℝ)^2 * ((Θ (run.x k)).toReal - (Θ xstar).toReal) : ℝ) : EReal) =
    (((k : ℝ)^2 : ℝ) : EReal) * (Θ (run.x k) - Θ xstar)
  rw [EReal.coe_mul, EReal.coe_sub,
    EReal.coe_toReal (finite_objective_iterate hyp run k hk).ne
      (fact3_objective_ne_bot hyp (run.x k)),
    EReal.coe_toReal (fact3_minimum_lt_top hyp xstar hxstar).ne
      (fact3_objective_ne_bot hyp xstar)]

include halpha hxstar in
/-- The scaled successive-iterate distance in Theorem 1 tends to zero. -/
theorem accelerated_rates_velocity :
    Filter.Tendsto (fun k : ℕ => (k : ℝ) * ‖run.x (k + 1) - run.x k‖)
      Filter.atTop (nhds 0) := by
  have hU0 := scaled_velocity_objective_tendsto_zero hyp run halpha xstar hxstar
  have hVelSq0 : Filter.Tendsto (fun k : ℕ =>
      (k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖^2) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall (fun k => mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg _))
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg ((k : ℝ) + 1))
        (objective_gap_nonneg_along_iterates hyp run xstar hxstar
          (k + 1) (finite_objective_iterate hyp run (k + 1) (by omega))))
    · exact hU0
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hVelSq0
  have hsqrt' : Filter.Tendsto (fun k : ℕ =>
      Real.sqrt ((k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖^2)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero] using hsqrt
  refine hsqrt'.congr' ?_
  filter_upwards [] with k
  rw [show (k : ℝ)^2 * ‖run.x (k + 1) - run.x k‖^2 =
    ((k : ℝ) * ‖run.x (k + 1) - run.x k‖)^2 by ring]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]
  exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

end

end AttouchRate
