import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_thm_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.prop_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_2

private lemma inverse_time_smooth_convex_gradient_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (z : H) :
    HasGradientAt P.f (P.gradient z) z := by
  have hdiff : Differentiable ℝ P.f :=
    P.twiceContinuouslyDifferentiable.differentiable (by norm_num)
  have hcanonical := (hdiff z).hasGradientAt
  have heq : gradient P.f z = P.gradient z := by
    apply ext_inner_right ℝ
    intro v
    have hv := (hcanonical.hasFDerivAt.hasLineDerivAt v).unique (P.gradientIsDerivative z v)
    simpa [HasLineDerivAt, real_inner_comm] using hv
  simpa [heq] using hcanonical

private lemma inverse_time_smooth_convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (z y : H) :
    P.f y ≥ P.f z + inner ℝ (P.gradient z) (y - z) := by
  let g : ℝ → ℝ := fun r => P.f (z + r • (y - z))
  have hconv_g : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    dsimp [g]
    have hident : z + ((a * u + b * v) • (y - z)) =
        a • (z + u • (y - z)) + b • (z + v • (y - z)) := by
      calc
        z + ((a * u + b * v) • (y - z)) =
            (a + b) • z + ((a * u + b * v) • (y - z)) := by simp [hab]
        _ = (a • z + b • z) + ((a * u) • (y - z) + (b * v) • (y - z)) := by
          simp [add_smul, mul_smul]
        _ = a • (z + u • (y - z)) + b • (z + v • (y - z)) := by module
    rw [hident]
    exact P.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hderiv : HasDerivAt g (inner ℝ (P.gradient z) (y - z)) 0 := by
    have hline := (inverse_time_smooth_convex_gradient_at P z).hasFDerivAt.hasLineDerivAt (y - z)
    simpa [g, HasLineDerivAt] using hline
  have hslope : inner ℝ (P.gradient z) (y - z) ≤ g 1 - g 0 := by
    have h := ConvexOn.le_slope_of_hasDerivAt hconv_g (Set.mem_univ 0) (Set.mem_univ 1)
      (by norm_num : (0 : ℝ) < 1) hderiv
    simpa [slope, div_one] using h
  have hvals : g 1 = P.f y ∧ g 0 = P.f z := by simp [g]
  rw [hvals.1, hvals.2] at hslope
  linarith

private lemma inverse_time_damping_gradient_integrable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (t0 beta0 a : ℝ)
    (x0 x1 : H) (X : DinAvdTrajectory H P t0 a (fun t => beta0 * (a + 1) / t)
      (fun _ => 1) x0 x1) (ha : 3 ≤ a) (ht0 : 0 < t0) (hbeta0 : 0 < beta0) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t * ‖P.gradient (X.trajectory.x t)‖ ^ 2)
      (Set.Ici t0) := by
  let K : ℝ := beta0 * (a + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hderiv : ∀ t, t0 ≤ t →
      HasDerivAt (fun s : ℝ => beta0 * (a + 1) / s) (deriv (fun s : ℝ => beta0 * (a + 1) / s) t) t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt (ht0.trans_le ht)
    have hd := (hasDerivAt_const t (beta0 * (a + 1))).div (hasDerivAt_id t) htne
    convert hd using 1
    exact hd.deriv
  have hcancel : ∀ t, t0 ≤ t →
      deriv (fun s : ℝ => beta0 * (a + 1) / s) t +
        (beta0 * (a + 1) / t) / t = 0 := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt (ht0.trans_le ht)
    have hd := (hasDerivAt_const t (beta0 * (a + 1))).div (hasDerivAt_id t) htne
    have hdeq : deriv (fun s : ℝ => beta0 * (a + 1) / s) t =
        (0 * t - beta0 * (a + 1) * 1) / t ^ 2 := by
      simpa using hd.deriv
    rw [hdeq]
    field_simp
    ring
  have hlyap := din_avd_lyapunov_estimate P t0 a
    (fun t => beta0 * (a + 1) / t) (fun _ => 1) (fun _ => 1) x0 x1 X
    (by linarith) ht0
    (fun t ht => by
      exact div_nonneg (mul_nonneg hbeta0.le (by linarith [ha])) (ht0.trans_le ht).le)
    (fun t => by
      by_cases ht : t = 0
      · simp [ht, div_eq_mul_inv, deriv_const_mul_field, deriv_inv]
      · simp [div_eq_mul_inv, deriv_const_mul_field, deriv_inv]
        field_simp
        ring)
    (fun t ht => by rw [hcancel t ht]; norm_num)
    (fun t ht => by simp; nlinarith)
    hderiv
    (fun t ht => by simpa using (hasDerivAt_const t (1 : ℝ)))
  have hscaled : MeasureTheory.IntegrableOn (fun t : ℝ => K⁻¹ *
      (t ^ 2 * (beta0 * (a + 1) / t) * 1 * ‖P.gradient (X.trajectory.x t)‖ ^ 2))
      (Set.Ici t0) := hlyap.2.2.1.const_mul K⁻¹
  apply hscaled.congr_fun
  · intro t ht
    dsimp [K]
    field_simp [hK.ne']
  · exact measurableSet_Ici

/-- Theorem 7.2: the `t⁻²` constants and weighted gradient integrals diverge as damping grows. -/
theorem inverse_time_damping_constants_diverge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (t0 beta0 : ℝ) (x0 x1 : H)
    (alpha : ℕ → ℝ)
    (X : ∀ n, DinAvdTrajectory H P t0 (alpha n)
      (fun t => beta0 * (alpha n + 1) / t) (fun _ => 1) x0 x1)
    (C : ℕ → ℝ) (halpha : ∀ n, 3 ≤ alpha n) (ht0 : 0 < t0)
    (hbeta0 : 0 < beta0) (hnotmin : ∀ p, (∀ x, P.f p ≤ P.f x) → x0 ≠ p)
    (hbest : ∀ n, 3 ≤ alpha n → ∀ t, t0 ≤ t →
      P.f ((X n).trajectory.x t) - sInf (Set.range P.f) ≤ C n / t ^ 2)
    (hbestPossible : ∀ n, C n = sInf {c : ℝ | ∀ t, t0 ≤ t →
      P.f ((X n).trajectory.x t) - sInf (Set.range P.f) ≤ c / t ^ 2}) :
    Filter.Tendsto alpha Filter.atTop Filter.atTop →
    Filter.Tendsto C Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n => ∫ t in Set.Ici t0,
      t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2) Filter.atTop Filter.atTop := by
  intro halpha_tendsto
  rcases inverse_time_damping_stays_near_initial_point P t0 beta0 x0 x1 alpha X
    halpha halpha_tendsto ht0 hbeta0 with ⟨hfreeze, hcompact⟩
  let delta : ℝ := P.f x0 - sInf (Set.range P.f)
  have hbdd : BddBelow (Set.range P.f) := by
    rcases P.boundedBelow with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact ha z
  have hinf (z : H) : sInf (Set.range P.f) ≤ P.f z :=
    csInf_le hbdd ⟨z, rfl⟩
  have hdelta : 0 < delta := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (hinf x0)
    intro heq
    have hx0min : ∀ z, P.f x0 ≤ P.f z := by
      intro z
      rw [← heq]
      exact hinf z
    exact hnotmin x0 hx0min rfl
  have hfixed : ∀ T : ℝ, t0 < T →
      ∀ᶠ n : ℕ in Filter.atTop, delta / 2 * T ^ 2 ≤ C n := by
    intro T hT
    have hval : Filter.Tendsto (fun n => P.f ((X n).trajectory.x T)) Filter.atTop
        (nhds (P.f x0)) :=
      P.continuouslyDifferentiable.continuous.continuousAt.tendsto.comp (hfreeze T hT.le)
    have hopen : ∀ᶠ n : ℕ in Filter.atTop,
        P.f ((X n).trajectory.x T) ∈ Set.Ioi (sInf (Set.range P.f) + delta / 2) := by
      apply hval.eventually
      apply Ioi_mem_nhds
      dsimp [delta]
      linarith
    filter_upwards [hopen] with n hn
    rw [hbestPossible n]
    apply le_csInf
    · exact ⟨C n, hbest n (halpha n)⟩
    intro c hc
    have hgap : delta / 2 ≤ P.f ((X n).trajectory.x T) - sInf (Set.range P.f) := by
      change sInf (Set.range P.f) + delta / 2 < P.f ((X n).trajectory.x T) at hn
      linarith
    have hsq : 0 < T ^ 2 := sq_pos_of_pos (ht0.trans hT)
    exact (le_div_iff₀ hsq).mp (hgap.trans (hc T hT.le))
  have hC : Filter.Tendsto C Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨k, hk⟩ : ∃ k : ℕ, max (max t0 1) (2 * b / delta) < k := exists_nat_gt _
    let T : ℝ := k
    have hT : t0 < T := by
      dsimp [T]
      exact lt_of_le_of_lt (le_max_left t0 1) (lt_of_le_of_lt (le_max_left _ _) hk)
    have hTone : 1 < T := by
      dsimp [T]
      exact lt_of_le_of_lt (le_max_right t0 1) (lt_of_le_of_lt (le_max_left _ _) hk)
    have hratio : 2 * b < delta * T := by
      have hraw : 2 * b / delta < T := by
        dsimp [T]
        exact lt_of_le_of_lt (le_max_right _ _) hk
      nlinarith [(div_lt_iff₀ hdelta).mp hraw]
    have htarget : b ≤ delta / 2 * T ^ 2 := by
      have hTnonneg : 0 ≤ T := by linarith
      have hTsq : T ≤ T ^ 2 := by nlinarith
      nlinarith
    rcases Filter.eventually_atTop.1 (hfixed T hT) with ⟨N, hN⟩
    exact ⟨N, fun n hn => htarget.trans (hN n hn)⟩
  have hgrad0 : P.gradient x0 ≠ 0 := by
    intro hzero
    exact hnotmin x0 (fun y => by
      have hs := inverse_time_smooth_convex_support P x0 y
      rw [hzero] at hs
      simpa using hs) rfl
  have hint : ∀ n, MeasureTheory.IntegrableOn
      (fun t : ℝ => t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2) (Set.Ici t0) := by
    intro n
    exact inverse_time_damping_gradient_integrable P t0 beta0 (alpha n) x0 x1 (X n)
      (halpha n) ht0 hbeta0
  refine ⟨hC, ?_⟩
  have hG : 0 < ‖P.gradient x0‖ := norm_pos_iff.mpr hgrad0
  have hgradLower : ∀ T : ℝ, t0 < T →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Icc t0 T,
        ‖P.gradient x0‖ / 2 ≤ ‖P.gradient ((X n).trajectory.x t)‖ := by
    intro T hT
    rcases hcompact T hT with ⟨D, hD, hcompactD⟩
    let K : Set H := Metric.closedBall x0 1
    obtain ⟨L, hL, hLip⟩ := P.gradientLipschitzOnBounded K (by
      simpa [K] using (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall x0 1)))
    have hden : Filter.Tendsto (fun n => alpha n - 1) Filter.atTop Filter.atTop := by
      simpa only [sub_eq_add_neg] using halpha_tendsto.atTop_add
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (-1 : ℝ)) Filter.atTop (nhds (-1)))
    have hsmallD : Filter.Tendsto (fun n => D / (alpha n - 1)) Filter.atTop (nhds 0) :=
      hden.const_div_atTop D
    have hsmallL : Filter.Tendsto (fun n => (L * D) / (alpha n - 1)) Filter.atTop (nhds 0) :=
      hden.const_div_atTop (L * D)
    have htailD : ∀ᶠ n : ℕ in Filter.atTop, D / (alpha n - 1) ≤ 1 := by
      exact hsmallD.eventually (eventually_le_nhds (by norm_num))
    have htailL : ∀ᶠ n : ℕ in Filter.atTop,
        (L * D) / (alpha n - 1) ≤ ‖P.gradient x0‖ / 2 := by
      exact hsmallL.eventually (eventually_le_nhds (by linarith))
    filter_upwards [htailD, htailL] with n hnD hnL t ht
    have hxK : (X n).trajectory.x t ∈ K := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hcompactD n t ht.1 ht.2).trans hnD
    have hx0K : x0 ∈ K := by simp [K]
    have hdiff := hLip hxK hx0K
    have hdenpos : 0 < alpha n - 1 := by linarith [halpha n]
    have hdiff' : ‖P.gradient ((X n).trajectory.x t) - P.gradient x0‖ ≤
        (L * D) / (alpha n - 1) := by
      calc
        ‖P.gradient ((X n).trajectory.x t) - P.gradient x0‖ ≤
            L * ‖(X n).trajectory.x t - x0‖ := hdiff
        _ ≤ L * (D / (alpha n - 1)) := mul_le_mul_of_nonneg_left
            (hcompactD n t ht.1 ht.2) hL
        _ = (L * D) / (alpha n - 1) := by field_simp [hdenpos.ne']
    have htri : ‖P.gradient x0‖ ≤
        ‖P.gradient ((X n).trajectory.x t) - P.gradient x0‖ +
          ‖P.gradient ((X n).trajectory.x t)‖ := by
      calc
        ‖P.gradient x0‖ = ‖(P.gradient x0 - P.gradient ((X n).trajectory.x t)) +
            P.gradient ((X n).trajectory.x t)‖ := by rw [sub_add_cancel]
        _ ≤ ‖P.gradient x0 - P.gradient ((X n).trajectory.x t)‖ +
            ‖P.gradient ((X n).trajectory.x t)‖ := norm_add_le _ _
        _ = ‖P.gradient ((X n).trajectory.x t) - P.gradient x0‖ +
            ‖P.gradient ((X n).trajectory.x t)‖ := by rw [norm_sub_rev]
    linarith
  have hfinite : ∀ T : ℝ, t0 < T →
      ∀ᶠ n : ℕ in Filter.atTop,
        (‖P.gradient x0‖ ^ 2 / 4) * ((T ^ 2 - t0 ^ 2) / 2) ≤
          ∫ t in Set.Ici t0, t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2 := by
    intro T hT
    filter_upwards [hgradLower T hT] with n hn
    let g0 : ℝ := ‖P.gradient x0‖ ^ 2 / 4
    have hg0 : 0 ≤ g0 := by dsimp [g0]; positivity
    have hconst : MeasureTheory.IntegrableOn (fun t : ℝ => t * g0) (Set.Icc t0 T) := by
      exact (continuous_id.mul continuous_const).integrableOn_Icc
    have htraj : MeasureTheory.IntegrableOn
        (fun t : ℝ => t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2) (Set.Icc t0 T) :=
      (hint n).mono_set (fun t ht => ht.1)
    have hpoint : ∀ t ∈ Set.Icc t0 T,
        t * g0 ≤ t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2 := by
      intro t ht
      have htpos : 0 ≤ t := (ht0.trans_le ht.1).le
      have hnorm := hn t ht
      have hsq : ‖P.gradient x0‖ ^ 2 / 4 ≤ ‖P.gradient ((X n).trajectory.x t)‖ ^ 2 := by
        nlinarith [sq_nonneg (‖P.gradient ((X n).trajectory.x t)‖ - ‖P.gradient x0‖ / 2)]
      dsimp [g0]
      exact mul_le_mul_of_nonneg_left hsq htpos
    have hIcc : ∫ t in Set.Icc t0 T, t * g0 ≤
        ∫ t in Set.Icc t0 T, t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2 := by
      apply MeasureTheory.integral_mono_ae hconst htraj
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
      exact hpoint t ht
    have hEval : ∫ t in Set.Icc t0 T, t * g0 =
        g0 * ((T ^ 2 - t0 ^ 2) / 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT.le]
      rw [show (fun t : ℝ => t * g0) = fun t => g0 * t by funext t; ring,
        intervalIntegral.integral_const_mul, integral_id]
    have htail : ∫ t in Set.Icc t0 T, t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2 ≤
        ∫ t in Set.Ici t0, t * ‖P.gradient ((X n).trajectory.x t)‖ ^ 2 := by
      apply MeasureTheory.setIntegral_mono_set (hint n)
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
        exact mul_nonneg (ht0.trans_le ht).le (sq_nonneg _)
      · exact Set.Icc_subset_Ici_self.eventuallyLE
    rw [← hEval]
    exact hIcc.trans htail
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let g0 : ℝ := ‖P.gradient x0‖ ^ 2 / 4
  have hg0 : 0 < g0 := by dsimp [g0]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ,
      max (max t0 1) ((2 * b / g0) + t0 ^ 2) < k := exists_nat_gt _
  let T : ℝ := k
  have hT : t0 < T := by
    dsimp [T]
    exact lt_of_le_of_lt (le_max_left t0 1) (lt_of_le_of_lt (le_max_left _ _) hk)
  have hTone : 1 < T := by
    dsimp [T]
    exact lt_of_le_of_lt (le_max_right t0 1) (lt_of_le_of_lt (le_max_left _ _) hk)
  have hTnonneg : 0 ≤ T := by
    linarith [hTone]
  have hraw : 2 * b / g0 + t0 ^ 2 < T := by
    dsimp [T]
    exact lt_of_le_of_lt (le_max_right _ _) hk
  have hbound : b ≤ g0 * ((T ^ 2 - t0 ^ 2) / 2) := by
    have hTsq : T ≤ T ^ 2 := by nlinarith
    have hquot : 2 * b / g0 < T ^ 2 - t0 ^ 2 := by nlinarith
    have hmul := (div_lt_iff₀ hg0).mp hquot
    nlinarith
  rcases Filter.eventually_atTop.1 (hfinite T hT) with ⟨N, hN⟩
  exact ⟨N, fun n hn => hbound.trans (by simpa [g0] using hN n hn)⟩
