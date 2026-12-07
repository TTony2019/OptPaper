import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5

namespace Guler1991

open Filter

private theorem quadratic_proximal_objective (x r w : ℝ) (hr : 0 < r) :
    w ^ 2 / 2 + (w - x)^2 / (2 * r) =
      x ^ 2 / (2 * (1 + r)) + ((1 + r) / (2 * r)) * (w - x / (1 + r))^2 := by
  have hr' : (1 + r) ≠ 0 := by positivity
  field_simp [hr.ne', hr']
  ring

theorem proximalTime_divergence_implies_sqrt_divergence (ρ : ℕ → ℝ)
    (hpos : ∀ k, 0 < ρ (k + 1))
    (hσ : Tendsto (proximalTime ρ) atTop atTop) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Real.sqrt (ρ (k + 1))) atTop atTop := by
  have hsqrt (n : ℕ) :
      Real.sqrt (proximalTime ρ n) ≤ ∑ k ∈ Finset.range n, Real.sqrt (ρ (k + 1)) := by
    induction n with
    | zero => simp [proximalTime]
    | succ n ih =>
      have htime : proximalTime ρ (n + 1) = proximalTime ρ n + ρ (n + 1) :=
        Finset.sum_range_succ _ _
      rw [htime, Finset.sum_range_succ]
      have hnonneg : 0 ≤ proximalTime ρ n := Finset.sum_nonneg fun k _ => (hpos k).le
      have hcross := mul_nonneg (Real.sqrt_nonneg (proximalTime ρ n)) (Real.sqrt_nonneg (ρ (n + 1)))
      have hsq : Real.sqrt (proximalTime ρ n + ρ (n + 1)) ≤
          Real.sqrt (proximalTime ρ n) + Real.sqrt (ρ (n + 1)) := by
        apply Real.sqrt_le_iff.mpr
        exact ⟨by positivity, by nlinarith [Real.sq_sqrt hnonneg, Real.sq_sqrt (hpos n).le]⟩
      exact hsq.trans (add_le_add_left ih _)
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hσ (max b 0 ^ 2)] with n hn
  exact (le_max_left _ _).trans ((Real.le_sqrt_of_sq_le hn).trans (hsqrt n))

theorem weaker_parameter_condition_remark :
    ∃ (ρ : ℕ → ℝ),
      (∀ k, 0 < ρ (k + 1)) ∧
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Real.sqrt (ρ (k + 1))) atTop atTop ∧
      ¬ Tendsto (proximalTime ρ) atTop atTop ∧
      ∃ (f : ℝ → EReal) (P : ProximalPointTrajectory f ρ),
        ERealFunction.IsProper f ∧ Continuous f ∧ ConvexFunction ℝ f ∧
        (minimizers f).Nonempty ∧
        ¬ ∃ xstar, xstar ∈ minimizers f ∧ Tendsto P.x atTop (nhds xstar) := by
  let ρ : ℕ → ℝ := fun n => 1 / ((n : ℝ) * ((n : ℝ) + 2))
  have hpos (k : ℕ) : 0 < ρ (k + 1) := by dsimp [ρ]; positivity
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      Real.sqrt (ρ (k + 1))) atTop atTop := by
    rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => Real.sqrt_nonneg _)]
    intro hsum
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff 3).mp
    refine hsum.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
    apply Real.le_sqrt_of_sq_le
    simp only [ρ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have ha : 0 < ((k : ℝ) + 3) := by positivity
    have hb : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 + 2) := by positivity
    rw [div_pow, one_pow]
    exact (div_le_div_iff_of_pos_left zero_lt_one (by positivity) hb).2 (by nlinarith)
  have hsum : Summable (fun k : ℕ => ρ (k + 1)) := by
    have hs : Summable (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    refine hs.of_nonneg_of_le (fun k => (hpos k).le) fun k => ?_
    dsimp [ρ]
    exact (div_le_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)).2 (by
      have hk : 0 ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith)
  have hnotime : ¬ Tendsto (proximalTime ρ) atTop atTop := by
    intro htop
    exact not_tendsto_atTop_of_tendsto_nhds hsum.hasSum.tendsto_sum_nat htop
  let f : ℝ → EReal := fun z => ((z ^ 2 / 2 : ℝ) : EReal)
  have hproper : ERealFunction.IsProper f := ERealFunction.isProper_coe_real _
  have hcontinuous : Continuous f :=
    continuous_coe_real_ereal.comp (continuous_id.pow 2 |>.div_const 2)
  have hconvex : ConvexFunction ℝ f := by
    intro u v a b ha hb hab
    change (( (a * u + b * v) ^ 2 / 2 : ℝ) : EReal) ≤
      (a : EReal) * (↑(u ^ 2 / 2 : ℝ)) + (b : EReal) * (↑(v ^ 2 / 2 : ℝ))
    norm_cast
    have he : a * (u ^ 2 / 2) + b * (v ^ 2 / 2) - (a * u + b * v)^2 / 2 =
        a * b * (u - v)^2 / 2 := by
      linear_combination -(a * u ^ 2 + b * v ^ 2) / 2 * hab
    have hnonneg : 0 ≤ a * b * (u - v)^2 / 2 := by positivity
    linarith
  let X (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have hstep_eq (n : ℕ) : X (n + 1) = X n / (1 + ρ (n + 1)) := by
    simp only [X, ρ, Nat.cast_succ]
    have hden : 1 + (1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 + 2))) ≠ 0 := by positivity
    field_simp [hden]
    <;> ring
  have hobjective (x r w : ℝ) (hr : 0 < r) :
      f w + ((‖w - x‖ ^ 2 / (2 * r) : ℝ) : EReal) =
        ((x ^ 2 / (2 * (1 + r)) + ((1 + r) / (2 * r)) *
          (w - x / (1 + r))^2 : ℝ) : EReal) := by
    rw [show f w = ((w ^ 2 / 2 : ℝ) : EReal) from rfl, ← EReal.coe_add]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [quadratic_proximal_objective x r w hr]
  let P : ProximalPointTrajectory f ρ :=
    { x := X
      positive := hpos
      step := by
        intro n
        refine ⟨hpos n, hproper.1, fun w => ?_⟩
        rw [hobjective _ _ _ (hpos n), hobjective _ _ _ (hpos n), ← hstep_eq n]
        apply EReal.coe_le_coe
        have hr := hpos n
        simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
        exact le_add_of_nonneg_right (by positivity)
      step_unique := by
        intro n z hz
        have h := hz.2.2 (X (n + 1))
        rw [hobjective _ _ _ (hpos n), hobjective _ _ _ (hpos n), ← hstep_eq n] at h
        have hreal := EReal.coe_le_coe_iff.mp h
        by_contra hne
        have hr := hpos n
        have hpositive : 0 < ((1 + ρ (n + 1)) / (2 * ρ (n + 1))) * (z - X (n + 1))^2 :=
          mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hreal
        linarith }
  have hmin : (0 : ℝ) ∈ minimizers f := by
    change f 0 = sInf (Set.range f)
    apply le_antisymm _ (sInf_le (Set.mem_range_self 0))
    apply le_sInf
    rintro _ ⟨z, rfl⟩
    apply EReal.coe_le_coe
    simpa [f] using (show 0 ≤ z ^ 2 / 2 by positivity)
  refine ⟨ρ, hpos, hdiv, hnotime, f, P, hproper, hcontinuous, hconvex, ⟨0, hmin⟩, ?_⟩
  rintro ⟨q, hq, ht⟩
  have heq : f q = f 0 := hq.trans hmin.symm
  have hq0 : q = 0 := by
    have hreal := EReal.coe_eq_coe_iff.mp heq
    simpa using hreal
  have hq1 : 1 ≤ q := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (1 : ℝ))) ht
    exact Eventually.of_forall fun n => by
      change 1 ≤ 1 + 1 / ((n : ℝ) + 1)
      exact le_add_of_nonneg_right (by positivity)
  linarith

end Guler1991
