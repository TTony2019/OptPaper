import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.rem_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_4
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_4
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_5
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_8

namespace AttouchContinuousNewton

private lemma lemma_D_1_deriv_p
    (α ε p : ℝ → ℝ) (β lam : ℝ)
    (hα : ContDiff ℝ 1 α) (hε : ContDiff ℝ 1 ε)
    (hp : ∀ u, p u = (α u + β * lam) / ε u)
    (t : ℝ) (hεt : ε t ≠ 0) :
    deriv p t =
      (deriv α t * ε t - (α t + β * lam) * deriv ε t) / (ε t)^2 := by
  rw [show p = fun u : ℝ => (α u + β * lam) / ε u from funext hp]
  exact (((hα.differentiable (by norm_num) t).hasDerivAt.add_const (β * lam)).div
    (hε.differentiable (by norm_num) t).hasDerivAt hεt).deriv

private lemma lemma_D_1_tendsto_zero_of_integrable_of_deriv_integrable
    (g : ℝ → ℝ) (hgC1 : ContDiff ℝ 1 g)
    (hg : MeasureTheory.IntegrableOn g (Set.Ici 0))
    (hgd : MeasureTheory.IntegrableOn (deriv g) (Set.Ici 0)) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  have hgdIoi : MeasureTheory.IntegrableOn (deriv g) (Set.Ioi 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hgd
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (deriv g t) t := by
    intro t _
    exact (hgC1.differentiable (by norm_num) t).hasDerivAt
  have hlim : Filter.Tendsto g Filter.atTop (nhds (Filter.atTop.limUnder g)) :=
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hgdIoi
  have hgAt : MeasureTheory.IntegrableAtFilter g Filter.atTop :=
    ⟨Set.Ici 0, Filter.Ici_mem_atTop 0, hg⟩
  have hzero : Filter.atTop.limUnder g = 0 :=
    hgAt.eq_zero_of_tendsto (by
      intro s hs
      rcases Filter.mem_atTop_sets.1 hs with ⟨b, hb⟩
      rw [← top_le_iff, ← Real.volume_Ici (a := b)]
      exact MeasureTheory.measure_mono hb) hlim
  simpa [hzero] using hlim

/-- Corrected Lemma D.1: the square correction has the stated leading term
under the explicit slow-variation condition `ε'/ε → 0`. Assumption 5 alone
does not imply that condition (exponential decay is a counterexample).
The damping may have any finite nonnegative limit, including a positive one. -/
theorem lemma_D_1_square_correction
    (p α ε : ℝ → ℝ) (β lam : ℝ)
    (h4 : Assumption4 α ε β lam) (h5 : Assumption5 α ε)
    (hα_nonneg : ∀ s, 0 ≤ s → 0 ≤ α s)
    (hε_pos : ∀ s, 0 ≤ s → 0 < ε s)
    (hβ : 0 < β) (hLam : 0 < lam)
    (hε_ratio : Filter.Tendsto (fun s => deriv ε s / ε s) Filter.atTop (nhds 0))
    (hα_antitone : AntitoneOn α (Set.Ici 0))
    (hp : ∀ t, p t = (α t + β * lam) / ε t)
    :
    ∃ q : ℝ → ℝ, Filter.Tendsto (fun s => q s / ε s) Filter.atTop (nhds 0) ∧ ∀ s, 0 ≤ s →
      (1 / 16 : ℝ) * (2 * deriv p s / (p s)^(3 / 2 : ℝ) -
        4 * lam * Real.sqrt (ε s) / (α s + β * lam)^(3 / 2 : ℝ))^2 =
        lam^2 * ε s / (α s + β * lam)^3 + q s := by
  have hα'lim : Filter.Tendsto (deriv α) Filter.atTop (nhds 0) := by
    apply lemma_D_1_tendsto_zero_of_integrable_of_deriv_integrable
      (deriv α)
      ((ContDiff.deriv' (n := 2) h4.alpha_three_times_continuously_differentiable).of_le
        (by norm_num))
      h5.alpha_deriv_integrable h5.alpha_second_deriv_integrable
  obtain ⟨L, hL, hα_tendsto⟩ := coefficient_limit_of_antitone_nonnegative α hα_antitone hα_nonneg
  let A : ℝ → ℝ := fun s => α s + β * lam
  have hApos : ∀ s, 0 ≤ s → 0 < A s := by
    intro s hs
    dsimp [A]
    nlinarith [hα_nonneg s hs, mul_pos hβ hLam]
  have hAlim : Filter.Tendsto A Filter.atTop (nhds (L + β * lam)) := by
    simpa [A] using hα_tendsto.add tendsto_const_nhds
  have hAinv : Filter.Tendsto (fun s => (A s)⁻¹) Filter.atTop (nhds ((L + β * lam)⁻¹)) := by
    simpa using hAlim.inv₀ (ne_of_gt (add_pos_of_nonneg_of_pos hL (mul_pos hβ hLam)))
  let q : ℝ → ℝ := fun s =>
    (1 / 16 : ℝ) * (2 * deriv p s / (p s)^(3 / 2 : ℝ) -
      4 * lam * Real.sqrt (ε s) / (A s)^(3 / 2 : ℝ))^2 -
      lam^2 * ε s / (A s)^3
  refine ⟨q, ?_, ?_⟩
  · have hnormal : ∀ᶠ s in Filter.atTop,
        q s / ε s =
          -lam * deriv α s / (A s)^3
          + lam * (deriv ε s / ε s) / (A s)^2
          + (deriv α s)^2 / (4 * (A s)^3)
          + (deriv ε s / ε s)^2 / (4 * A s)
          - deriv α s * (deriv ε s / ε s) / (2 * (A s)^2) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with s hs
      have he : 0 < ε s := hε_pos s hs
      have ha : 0 < A s := hApos s hs
      have hp' : deriv p s =
          (deriv α s * ε s - A s * deriv ε s) / (ε s)^2 := by
        apply lemma_D_1_deriv_p α ε p β lam
          (h4.alpha_three_times_continuously_differentiable.of_le (by norm_num))
          (h4.epsilon_three_times_continuously_differentiable.of_le (by norm_num))
        exact hp
        exact ne_of_gt he
      have hAhalf : (A s) ^ (1 / 2 : ℝ) = Real.sqrt (A s) := by
        rw [← Real.sqrt_eq_rpow]
      dsimp [q]
      rw [hp', hp s]
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add (div_pos ha he), Real.rpow_add ha,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [Real.sqrt_div ha.le]
      rw [hAhalf]
      rw [Real.rpow_one]
      field_simp [ne_of_gt he, ne_of_gt ha,
        ne_of_gt (Real.sqrt_pos.2 he), ne_of_gt (Real.sqrt_pos.2 ha)]
      rw [Real.sq_sqrt he.le, Real.sq_sqrt ha.le]
      ring
    have hlimnormal : Filter.Tendsto (fun s =>
        -lam * deriv α s / (A s)^3
        + lam * (deriv ε s / ε s) / (A s)^2
        + (deriv α s)^2 / (4 * (A s)^3)
        + (deriv ε s / ε s)^2 / (4 * A s)
        - deriv α s * (deriv ε s / ε s) / (2 * (A s)^2))
        Filter.atTop (nhds 0) := by
      have hAinv2 : Filter.Tendsto (fun s => (A s)⁻¹ ^ 2) Filter.atTop (nhds ((L + β * lam)⁻¹ ^ 2)) :=
        hAinv.pow 2
      have hAinv3 : Filter.Tendsto (fun s => (A s)⁻¹ ^ 3) Filter.atTop (nhds ((L + β * lam)⁻¹ ^ 3)) :=
        hAinv.pow 3
      have h1 : Filter.Tendsto (fun s => -lam * deriv α s * (A s)⁻¹ ^ 3)
          Filter.atTop (nhds 0) := by
        simpa using (((tendsto_const_nhds (x := lam)).mul hα'lim).mul hAinv3).neg
      have h2 : Filter.Tendsto (fun s => lam * (deriv ε s / ε s) * (A s)⁻¹ ^ 2)
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := lam)).mul hε_ratio).mul hAinv2
      have h3 : Filter.Tendsto (fun s => (deriv α s)^2 * (A s)⁻¹ ^ 3 / 4)
          Filter.atTop (nhds 0) := by
        simpa using ((hα'lim.pow 2).mul hAinv3).div_const 4
      have h4' : Filter.Tendsto (fun s => (deriv ε s / ε s)^2 * (A s)⁻¹ / 4)
          Filter.atTop (nhds 0) := by
        simpa using ((hε_ratio.pow 2).mul hAinv).div_const 4
      have h5' : Filter.Tendsto (fun s => deriv α s * (deriv ε s / ε s) * (A s)⁻¹ ^ 2 / 2)
          Filter.atTop (nhds 0) := by
        simpa using ((hα'lim.mul hε_ratio).mul hAinv2).div_const 2
      convert (((h1.add h2).add h3).add h4').sub h5' using 1 <;>
        simp [div_eq_mul_inv, pow_succ, mul_assoc, mul_left_comm, mul_comm]
    apply hlimnormal.congr'
    filter_upwards [hnormal] with s hs
    exact hs.symm
  · intro s hs
    dsimp [q, A]
    ring

end AttouchContinuousNewton
