import Mathlib

set_option maxHeartbeats 2000000
namespace AttouchContinuousNewton

/-- Corrected Theorem 4.9, expressed in terms of the two modal phases supplied
by the representation theorem. `g` is the slow phase, `H` the gap to the fast
phase, and `l`, `n` the LM and CN phases. The missing nonzero slow-mode condition
is `a → a₀ ≠ 0`. Rate ordering is determined by cumulative phase differences.

For the paper's formulas, `l = ∫ -λ/(α+βλ)`, `n(t) = -t/β`, and
`g = ∫ (-λ/(α+βλ) - λ²ε/(α+βλ)³ + q)`. A nonzero normalization constant may
have either sign; positivity would additionally require `a₀/x₀ > 0`. -/
theorem theorem_4_9_comparison_of_rates
    (x xLM xN a b g H l n : ℝ → ℝ) (x₀ a₀ : ℝ)
    (hx₀ : x₀ ≠ 0) (ha₀ : a₀ ≠ 0)
    (ha : Filter.Tendsto a Filter.atTop (nhds a₀))
    (hb : ∃ M : ℝ, ∀ t, 0 ≤ t → |b t| ≤ M)
    (hH : Filter.Tendsto H Filter.atTop Filter.atTop)
    (hx : ∀ t, 0 ≤ t →
      x t = a t * Real.exp (g t) + b t * Real.exp (g t - H t))
    (hLM : ∀ t, 0 ≤ t → xLM t = x₀ * Real.exp (l t))
    (hN : ∀ t, 0 ≤ t → xN t = x₀ * Real.exp (n t)) :
    ∃ C : ℝ, C ≠ 0 ∧
      Filter.Tendsto (fun t => x t / (xLM t * C * Real.exp (g t - l t)))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun t => x t / (xN t * C * Real.exp (g t - n t)))
        Filter.atTop (nhds 1) ∧
      (Filter.Tendsto (fun t => g t - l t) Filter.atTop Filter.atBot →
        Filter.Tendsto (fun t => x t / xLM t) Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun t => g t - n t) Filter.atTop Filter.atTop →
        Filter.Tendsto (fun t => xN t / x t) Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun t => g t - n t) Filter.atTop Filter.atBot →
        Filter.Tendsto (fun t => x t / xN t) Filter.atTop (nhds 0)) := by
  obtain ⟨M, hMb⟩ := hb
  have heH : Filter.Tendsto (fun t => Real.exp (-H t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hH)
  have hfast : Filter.Tendsto (fun t => b t * Real.exp (-H t)) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm' (a := fun t => M * Real.exp (-H t))
    · filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hMb t ht) (Real.exp_pos _).le
    · simpa only [mul_zero] using heH.const_mul M
  let D := fun t => a t + b t * Real.exp (-H t)
  have hD : Filter.Tendsto D Filter.atTop (nhds a₀) := by
    simpa only [add_zero] using ha.add hfast
  have hDne : ∀ᶠ t in Filter.atTop, D t ≠ 0 := hD.eventually_ne ha₀
  have hxD : ∀ t, 0 ≤ t → x t = D t * Real.exp (g t) := by
    intro t ht
    rw [hx t ht]
    dsimp [D]
    rw [Real.exp_sub, Real.exp_neg]
    ring
  let C := a₀ / x₀
  have hC : C ≠ 0 := div_ne_zero ha₀ hx₀
  have hnorm : ∀ (z p : ℝ → ℝ),
      (∀ t, 0 ≤ t → z t = x₀ * Real.exp (p t)) →
      Filter.Tendsto (fun t => x t / (z t * C * Real.exp (g t - p t)))
        Filter.atTop (nhds 1) := by
    intro z p hz
    have hh : Filter.Tendsto (fun t => D t / a₀) Filter.atTop (nhds 1) := by
      simpa only [div_self ha₀] using hD.div_const a₀
    apply hh.congr'
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    rw [hxD t ht, hz t ht, Real.exp_sub]
    dsimp [C]
    field_simp [hx₀, ha₀, Real.exp_ne_zero]
  refine ⟨C, hC, hnorm xLM l hLM, hnorm xN n hN, ?_, ?_, ?_⟩
  · intro hphase
    have hh := (hD.div_const x₀).mul (Real.tendsto_exp_atBot.comp hphase)
    have hh0 : Filter.Tendsto (fun t => (D t / x₀) * Real.exp (g t - l t))
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using hh
    apply hh0.congr'
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    rw [hxD t ht, hLM t ht, Real.exp_sub]
    field_simp [hx₀, Real.exp_ne_zero]
  · intro hphase
    have hnegative : Filter.Tendsto (fun t => n t - g t) Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, neg_sub] using Filter.tendsto_neg_atTop_atBot.comp hphase
    have hh := ((tendsto_const_nhds (x := x₀)).div hD ha₀).mul
      (Real.tendsto_exp_atBot.comp hnegative)
    have hh0 : Filter.Tendsto (fun t => (x₀ / D t) * Real.exp (n t - g t))
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using hh
    apply hh0.congr'
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ), hDne] with t ht hDt
    rw [hxD t ht, hN t ht, Real.exp_sub]
    field_simp [hDt, Real.exp_ne_zero]
  · intro hphase
    have hh := (hD.div_const x₀).mul (Real.tendsto_exp_atBot.comp hphase)
    have hh0 : Filter.Tendsto (fun t => (D t / x₀) * Real.exp (g t - n t))
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using hh
    apply hh0.congr'
    filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
    rw [hxD t ht, hN t ht, Real.exp_sub]
    field_simp [hx₀, Real.exp_ne_zero]

end AttouchContinuousNewton
