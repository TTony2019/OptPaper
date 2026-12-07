import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_2
open MeasureTheory
/-! Proposition 2.4, a priori continuous-time estimates. -/

private theorem integrableOn_Ici_of_bounded_partial_integrals {f : ℝ → ℝ} {a C : ℝ}
    (hfcont : ContinuousOn f (Set.Ici a)) (hf_nonneg : ∀ t ≥ a, 0 ≤ f t)
    (hpartial : ∀ T ≥ a, (∫ t in a..T, f t) ≤ C) :
    IntegrableOn f (Set.Ici a) := by
  have hlocal : ∀ T : ℝ, IntegrableOn f (Set.Ioc a T) := by
    intro T
    by_cases hT : a ≤ T
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact ContinuousOn.intervalIntegrable (hfcont.mono (by
        intro t ht
        simpa [min_eq_left hT] using ht.1))
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
      exact integrableOn_empty
  have hIoi : IntegrableOn f (Set.Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop a] with T hT
    calc
      ∫ t in a..T, ‖f t‖ = ∫ t in a..T, f t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        have hta : a ≤ t := by
          rw [Set.uIoc_of_le hT] at ht
          exact ht.1.le
        exact Real.norm_of_nonneg (hf_nonneg t hta)
      _ ≤ C := hpartial T hT
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi

/-- A Yosida residual is controlled by its distance to any zero of the
operator.  This is the form of cocoercivity used in the acceleration estimate. -/
private theorem yosida_norm_le_anchor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (rho : ℝ)
    (hrho : 0 < rho) (u z a : H)
    (ha : a ∈ paperYosidaApproximation A rho hrho u) (hz : z ∈ zeroSet A) :
    ‖a‖ ≤ ‖u - z‖ / rho := by
  have hprops := yosida_regularization_properties A hA rho 1 hrho (by norm_num)
  have hzero : (0 : H) ∈ paperYosidaApproximation A rho hrho z := by
    rw [hprops.2.2.2.2.2] at hz
    exact hz
  have hcoco := hprops.2.2.1 u z a 0 ha hzero
  have hinner : inner ℝ a (u - z) ≤ ‖a‖ * ‖u - z‖ := real_inner_le_norm _ _
  have hsq : rho * ‖a‖ ^ 2 ≤ ‖a‖ * ‖u - z‖ := by
    simpa using (hcoco.trans (by simpa using hinner))
  by_cases ha0 : ‖a‖ = 0
  · rw [ha0]
    exact div_nonneg (norm_nonneg _) hrho.le
  · have hapos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    have hlinear : rho * ‖a‖ ≤ ‖u - z‖ := by
      nlinarith
    apply (le_div_iff₀ hrho).mpr
    simpa [mul_comm] using hlinear

private theorem anchor_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : ℝ → H) (z : H) (hx : ContDiff ℝ 2 x) (t : ℝ) :
    deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t =
      inner ℝ (x t - z) (deriv x t) := by
  have hx1 : ContDiffAt ℝ 1 x t := hx.contDiffAt.of_le (by norm_num)
  have hdx : HasDerivAt x (deriv x t) t := hx1.differentiableAt_one.hasDerivAt
  have h := HasDerivAt.const_mul (1 / 2 : ℝ) (hdx.sub_const z).norm_sq
  simpa [real_inner_comm] using h.deriv

/-- The differentiated anchor identity used by the finite weighted-energy
calculation. -/
private theorem anchor_energy_second_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : ℝ → H) (z : H) (hx : ContDiff ℝ 2 x) (t : ℝ) :
    deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t =
      ‖deriv x t‖ ^ 2 + inner ℝ (x t - z) (deriv (deriv x) t) := by
  have hfirst : deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) =
      fun s => inner ℝ (x s - z) (deriv x s) := by
    funext s
    exact anchor_energy_deriv x z hx s
  rw [hfirst]
  have hx1 : HasDerivAt x (deriv x t) t :=
    (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  simpa [real_inner_self_eq_norm_sq, add_comm] using
    (HasDerivAt.inner (𝕜 := ℝ) (hx1.sub_const z) hx2).deriv

/-- Regularity certificates for the anchor energy used by the interval FTC. -/
private theorem anchor_energy_deriv_regular {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : ℝ → H) (z : H) (hx : ContDiff ℝ 2 x) (t : ℝ) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)
      (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) t) t ∧
    HasDerivAt (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2))
      (deriv (deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)) t) t := by
  have hx1 : HasDerivAt x (deriv x t) t :=
    (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hfirst : deriv (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2) =
      fun s => inner ℝ (x s - z) (deriv x s) := by
    funext s
    exact anchor_energy_deriv x z hx s
  constructor
  · rw [anchor_energy_deriv x z hx t]
    simpa [real_inner_comm] using
      (HasDerivAt.const_mul (1 / 2 : ℝ) (hx1.sub_const z).norm_sq)
  · rw [hfirst]
    have hraw := HasDerivAt.inner (𝕜 := ℝ) (hx1.sub_const z) hx2
    convert hraw using 1
    simpa [real_inner_self_eq_norm_sq, add_comm] using hraw.deriv

private theorem velocity_norm_sq_deriv_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : ℝ → H) (hx : ContDiff ℝ 2 x) (t : ℝ) :
    deriv (fun s => ‖deriv x s‖ ^ 2) t =
      2 * inner ℝ (deriv (deriv x) t) (deriv x t) := by
  have hxx : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  simpa [real_inner_comm] using hxx.norm_sq.deriv

/-- Product rule for the first integration by parts in equation (22). -/
private theorem deriv_time_mul_deriv (h : ℝ → ℝ) (hh : ContDiff ℝ 2 h) (s : ℝ) :
    deriv (fun r => r * deriv h r) s = s * deriv (deriv h) s + deriv h s := by
  have hd : HasDerivAt (deriv h) (deriv (deriv h) s) s :=
    (hh.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  simpa [id, add_comm] using ((hasDerivAt_id s).mul hd).deriv

/-- Product rule for the second integration by parts in equation (22). -/
private theorem deriv_beta_time_sq_mul (beta : ℝ) (g : ℝ → ℝ)
    (hg : ContDiff ℝ 1 g) (s : ℝ) :
    deriv (fun r => beta * r ^ 2 * g r) s =
      2 * beta * s * g s + beta * s ^ 2 * deriv g s := by
  have hg' : HasDerivAt g (deriv g s) s :=
    hg.contDiffAt.differentiableAt_one.hasDerivAt
  have hsquare : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa [id] using (hasDerivAt_id s).pow 2
  have hp := ((hsquare.mul hg').const_mul beta)
  calc
    deriv (fun r => beta * r ^ 2 * g r) s =
        beta * (2 * s * g s + s ^ 2 * deriv g s) := by
          simpa [mul_assoc] using hp.deriv
    _ = 2 * beta * s * g s + beta * s ^ 2 * deriv g s := by ring

/-- The finite integration-by-parts calculation behind equation (22). -/
private theorem finite_weighted_energy_estimate
    (t0 T alpha epsilon beta : ℝ) (h g : ℝ → ℝ) (hT : t0 ≤ T)
    (hh' : IntervalIntegrable (deriv h) volume t0 T)
    (hsh'' : IntervalIntegrable (fun s => s * deriv (deriv h) s) volume t0 T)
    (hsg : IntervalIntegrable (fun s => s * g s) volume t0 T)
    (hbsqg' : IntervalIntegrable (fun s => beta * s ^ 2 * deriv g s) volume t0 T)
    (hprodH : IntervalIntegrable (fun s => s * deriv (deriv h) s + deriv h s) volume t0 T)
    (hprodG : IntervalIntegrable
      (fun s => 2 * beta * s * g s + beta * s ^ 2 * deriv g s) volume t0 T)
    (hdh : ∀ s ∈ Set.uIcc t0 T, HasDerivAt h (deriv h s) s)
    (hdH : ∀ s ∈ Set.uIcc t0 T,
      HasDerivAt (fun r => r * deriv h r) (s * deriv (deriv h) s + deriv h s) s)
    (hdG : ∀ s ∈ Set.uIcc t0 T,
      HasDerivAt (fun r => beta * r ^ 2 * g r)
        (2 * beta * s * g s + beta * s ^ 2 * deriv g s) s)
    (hpoint : ∀ s ≥ t0,
      s * deriv (deriv h) s + alpha * deriv h s + epsilon * s * g s +
        beta * s ^ 2 * deriv g s ≤ 0) :
    T * deriv h T + (alpha - 1) * h T + beta * T ^ 2 * g T +
        (epsilon - 2 * beta) * (∫ s in t0..T, s * g s) ≤
      t0 * deriv h t0 + (alpha - 1) * h t0 + beta * t0 ^ 2 * g t0 := by
  let F : ℝ → ℝ := fun s =>
    s * deriv (deriv h) s + alpha * deriv h s + epsilon * s * g s +
      beta * s ^ 2 * deriv g s
  have hFint : IntervalIntegrable F volume t0 T := by
    have hsum := ((hsh''.add (hh'.const_mul alpha)).add (hsg.const_mul epsilon)).add hbsqg'
    apply hsum.congr
    intro s _
    dsimp [F]
    ring
  have hint : (∫ s in t0..T, F s) ≤ ∫ s in t0..T, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_on hT hFint intervalIntegrable_const
    intro s hs
    have hst : t0 ≤ s := (Set.mem_Icc.mp hs).1
    exact hpoint s hst
  have hsplit : (∫ s in t0..T, F s) =
      ((∫ s in t0..T, s * deriv (deriv h) s + deriv h s) +
        (∫ s in t0..T, (alpha - 1) * deriv h s)) +
      (∫ s in t0..T, (epsilon - 2 * beta) * s * g s) +
        (∫ s in t0..T, 2 * beta * s * g s + beta * s ^ 2 * deriv g s) := by
    have h1 : IntervalIntegrable (fun s => s * deriv (deriv h) s + deriv h s) volume t0 T := hprodH
    have h2 : IntervalIntegrable (fun s => (alpha - 1) * deriv h s) volume t0 T :=
      hh'.const_mul _
    have h3 : IntervalIntegrable (fun s => (epsilon - 2 * beta) * s * g s) volume t0 T := by
      apply (hsg.const_mul (epsilon - 2 * beta)).congr
      intro s _
      simp [mul_assoc]
    have h4 : IntervalIntegrable (fun s => 2 * beta * s * g s + beta * s ^ 2 * deriv g s) volume t0 T := hprodG
    calc
      (∫ s in t0..T, F s) = ∫ s in t0..T,
          ((s * deriv (deriv h) s + deriv h s) + (alpha - 1) * deriv h s) +
            (epsilon - 2 * beta) * s * g s +
              (2 * beta * s * g s + beta * s ^ 2 * deriv g s) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with s _
            dsimp [F]
            ring
      _ = (((∫ s in t0..T, s * deriv (deriv h) s + deriv h s) +
          ∫ s in t0..T, (alpha - 1) * deriv h s) +
            ∫ s in t0..T, (epsilon - 2 * beta) * s * g s) +
              ∫ s in t0..T, 2 * beta * s * g s + beta * s ^ 2 * deriv g s := by
            rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
              intervalIntegral.integral_add (h1.add h2) h3,
              intervalIntegral.integral_add h1 h2]
  have hfirst : (∫ s in t0..T, s * deriv (deriv h) s + deriv h s) =
      T * deriv h T - t0 * deriv h t0 := by
    have hderiv : IntervalIntegrable (deriv (fun r => r * deriv h r)) volume t0 T := by
      apply hprodH.congr
      intro s hs
      exact (hdH s (Set.uIoc_subset_uIcc hs)).deriv.symm
    calc
      (∫ s in t0..T, s * deriv (deriv h) s + deriv h s) =
          ∫ s in t0..T, deriv (fun r => r * deriv h r) s := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with s hs
            exact (hdH s (Set.uIoc_subset_uIcc hs)).deriv.symm
      _ = _ := intervalIntegral.integral_deriv_eq_sub
        (fun s hs => (hdH s hs).differentiableAt) hderiv
  have hplain : (∫ s in t0..T, deriv h s) = h T - h t0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun s hs => (hdh s hs).differentiableAt) hh'
  have hsecond : (∫ s in t0..T, 2 * beta * s * g s + beta * s ^ 2 * deriv g s) =
      beta * T ^ 2 * g T - beta * t0 ^ 2 * g t0 := by
    have hderiv : IntervalIntegrable (deriv (fun r => beta * r ^ 2 * g r)) volume t0 T := by
      apply hprodG.congr
      intro s hs
      exact (hdG s (Set.uIoc_subset_uIcc hs)).deriv.symm
    calc
      (∫ s in t0..T, 2 * beta * s * g s + beta * s ^ 2 * deriv g s) =
          ∫ s in t0..T, deriv (fun r => beta * r ^ 2 * g r) s := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with s hs
            exact (hdG s (Set.uIoc_subset_uIcc hs)).deriv.symm
      _ = _ := intervalIntegral.integral_deriv_eq_sub
        (fun s hs => (hdG s hs).differentiableAt) hderiv
  have hscaled : (∫ s in t0..T, (alpha - 1) * deriv h s) =
      (alpha - 1) * (h T - h t0) := by
    rw [intervalIntegral.integral_const_mul, hplain]
  have hweighted : (∫ s in t0..T, (epsilon - 2 * beta) * s * g s) =
      (epsilon - 2 * beta) * (∫ s in t0..T, s * g s) := by
    rw [show (fun s => (epsilon - 2 * beta) * s * g s) =
      fun s => (epsilon - 2 * beta) * (s * g s) by funext s; ring,
      intervalIntegral.integral_const_mul]
  rw [hsplit, hfirst, hscaled, hweighted, hsecond] at hint
  simp only [intervalIntegral.integral_zero] at hint
  linarith

/-- A scalar weighted differential inequality gives a uniform bound.  The
integrating factor is recorded here separately since it is also the only
non-algebraic ingredient in the estimates below. -/
private theorem weighted_deriv_ineq_bounded {u : ℝ → ℝ} {a p C : ℝ}
    (ha : 0 < a) (hp : 1 ≤ p) (hu : ContDiff ℝ 1 u)
    (hu_nonneg : ∀ t, 0 ≤ u t)
    (hineq : ∀ t ≥ a, t * deriv u t + p * u t ≤ C) :
    ∃ K : ℝ, ∀ t ≥ a, u t ≤ K := by
  let F : ℝ → ℝ := fun t => C / p * t ^ p - t ^ p * u t
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hFderiv : ∀ t ≥ a, 0 ≤ deriv F t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht).ne'
    have hpow := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht0)
    have hu' : HasDerivAt u (deriv u t) t :=
      hu.contDiffAt.differentiableAt_one.hasDerivAt
    rw [show deriv F t = C / p * (p * t ^ (p - 1)) -
        (p * t ^ (p - 1) * u t + t ^ p * deriv u t) by
      dsimp [F]
      simpa [sub_eq_add_neg, mul_add] using
        ((hpow.const_mul (C / p)).sub (hpow.mul hu')).deriv]
    have hpow_nonneg : 0 ≤ t ^ (p - 1) := Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le ha ht)) _
    have hmain := hineq t ht
    have hu0 := hu_nonneg t
    have hrewrite : C / p * (p * t ^ (p - 1)) -
        (p * t ^ (p - 1) * u t + t ^ p * deriv u t) =
        t ^ (p - 1) * (C - (t * deriv u t + p * u t)) := by
      have hpowid : t ^ p = t ^ (p - 1) * t := by
        calc
          t ^ p = t ^ ((p - 1) + 1) := by
            congr 1
            all_goals ring
          _ = t ^ (p - 1) * t ^ 1 := Real.rpow_add (lt_of_lt_of_le ha ht) _ _
          _ = t ^ (p - 1) * t := by rw [Real.rpow_one]
      rw [hpowid]
      field_simp [hp0.ne']
      ring
    rw [hrewrite]
    exact mul_nonneg hpow_nonneg (by linarith)
  have hmono : MonotoneOn F (Set.Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    · exact ((continuous_const.mul (Real.continuous_rpow_const hp0.le)).sub
        ((Real.continuous_rpow_const hp0.le).mul hu.continuous)).continuousOn
    · intro t ht
      have ht' : a < t := by simpa only [interior_Ici] using ht
      dsimp [F]
      exact (((Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht').ne')).const_mul (C / p)).sub
        ((Real.hasDerivAt_rpow_const (Or.inl (lt_trans ha ht').ne')).mul
          (hu.contDiffAt.differentiableAt_one.hasDerivAt))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : a < t := by simpa only [interior_Ici] using ht
      exact hFderiv t ht'.le
  refine ⟨max 0 (C / p) + |u a - C / p|, ?_⟩
  intro t ht
  have hFt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  -- Dividing the monotonicity inequality by the positive power of `t` gives
  -- the usual integrating-factor formula.  This final rearrangement is kept
  -- explicit so that no sign information about `C` is silently assumed.
  dsimp [F] at hFt
  have htpow : 0 < t ^ p := Real.rpow_pos_of_pos (lt_of_lt_of_le ha ht) _
  have hapow : 0 ≤ a ^ p := Real.rpow_nonneg ha.le _
  have hpow_le : a ^ p ≤ t ^ p := Real.rpow_le_rpow ha.le ht hp0.le
  have hC : C / p ≤ max 0 (C / p) := le_max_right _ _
  have hD : a ^ p * (u a - C / p) ≤ t ^ p * |u a - C / p| := by
    calc
      a ^ p * (u a - C / p) ≤ a ^ p * |u a - C / p| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hapow
      _ ≤ t ^ p * |u a - C / p| :=
        mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
  nlinarith

theorem continuous_trajectory_apriori_estimates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (Y : ℝ → H → H) (x : ℝ → H) (t0 alpha epsilon : ℝ) (z : H)
    (hz : z ∈ zeroSet A) (ht0 : 0 < t0) (halpha : 2 < alpha) (hepsilon : 2/(alpha-2) < epsilon)
    (yosida_selection : ∀ rho (_hrho : 0 < rho) (u : H),
      Y rho u ∈ paperYosidaApproximation A rho _hrho u)
    (hx : ContDiff ℝ 2 x)
    (equation12 : ∀ t ≥ t0, deriv (deriv x) t + (alpha / t) • deriv x t +
      Y ((1 + epsilon) * t^2 / alpha^2) (x t) = 0) :
    Bornology.IsBounded (x '' Set.Ici t0) ∧ (∃ C, ∀ t ≥ t0, ‖deriv x t‖ ≤ C / t) ∧
      (∃ C, ∀ t ≥ t0, ‖deriv (deriv x) t‖ ≤ C / t^2) ∧
      IntegrableOn (fun t => t * ‖deriv x t‖^2) (Set.Ici t0) := by
  let lambda : ℝ → ℝ := fun t => (1 + epsilon) * t ^ 2 / alpha ^ 2
  let h : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x t - z‖ ^ 2
  let g : ℝ → ℝ := fun t => ‖deriv x t‖ ^ 2
  let beta : ℝ := (1 + epsilon) / alpha
  have halpha_pos : 0 < alpha := by linarith
  have halpha_ne : alpha ≠ 0 := halpha_pos.ne'
  have halpha_sub_pos : 0 < alpha - 2 := by linarith
  have hepsilon_pos : 0 < epsilon := by
    have hquot_pos : 0 < 2 / (alpha - 2) := div_pos (by norm_num) halpha_sub_pos
    linarith
  have hone_epsilon_pos : 0 < 1 + epsilon := by linarith
  have hlambda : ∀ t ≥ t0, 0 < lambda t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    dsimp [lambda]
    exact div_pos (mul_pos hone_epsilon_pos (sq_pos_of_pos ht_pos)) (sq_pos_of_pos halpha_pos)
  have hparameter : ∀ t ≥ t0, 1 + epsilon ≤ lambda t * alpha ^ 2 / t ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    dsimp [lambda]
    field_simp [halpha_ne, ht_ne]
    norm_num
  have hbeta : ∀ t ≥ t0, alpha * lambda t / t = beta * t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0 ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    dsimp [lambda, beta]
    field_simp [halpha_ne, ht_ne]
  have h20 : ∀ t ≥ t0,
      deriv (deriv h) t + (alpha / t) * deriv h t + epsilon * g t +
        beta * t * deriv g t + lambda t * ‖deriv (deriv x) t‖ ^ 2 ≤ 0 := by
    intro t ht
    let D := Set.Ici t0
    have hD := uniqueDiffOn_Ici t0
    have hx' : ContDiff ℝ 1 (deriv x) := by
      simpa using (ContDiff.deriv' (n := 1) hx)
    have hxD : Set.EqOn (derivWithin x D) (deriv x) D := by
      intro r hr
      exact ((hx.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt).derivWithin (hD r hr)
    have hv (r : ℝ) (hr : r ∈ D) :
        HasDerivWithinAt (derivWithin x D) (deriv (deriv x) r) D r :=
      ((hx'.differentiable (by norm_num) r).hasDerivAt.hasDerivWithinAt).congr hxD (hxD hr)
    have hlcont : ContinuousOn lambda D := by
      exact ((continuous_id.pow 2).const_mul (1 + epsilon) |>.div_const (alpha ^ 2)).continuousOn
    have hode : ∀ r (hr : t0 < r),
        HasDerivWithinAt (derivWithin x D)
          (-((alpha / r) • derivWithin x D r +
            A.yosidaRegularization hA (lambda r) (hlambda r hr.le) (x r))) D r := by
      intro r hr
      have hY := yosida_selection (lambda r) (hlambda r hr.le) (x r)
      rw [paperYosidaApproximation_eq_foundation A hA, Function.toSetValuedOperator_apply,
        Set.mem_singleton_iff] at hY
      rw [hxD hr.le, ← hY]
      have he : deriv (deriv x) r + ((alpha / r) • deriv x r + Y (lambda r) (x r)) = 0 := by
        simpa only [← add_assoc, lambda] using equation12 r hr.le
      rw [← eq_neg_of_add_eq_zero_left he]
      exact hv r hr.le
    have henergy := strengthened_anchor_energy_inequality A hA x lambda alpha epsilon t0 z ht0
      hepsilon_pos hz hparameter hlambda hlcont (hx.differentiable (by norm_num)).differentiableOn hode t ht
    change derivWithin (derivWithin h D) D t + (alpha / t) * derivWithin h D t +
      epsilon * ‖derivWithin x D t‖ ^ 2 +
      (alpha * lambda t / t) * derivWithin (fun s => ‖derivWithin x D s‖ ^ 2) D t +
      lambda t * ‖derivWithin (derivWithin x D) D t‖ ^ 2 ≤ 0 at henergy
    have hhD : Set.EqOn (derivWithin h D) (deriv h) D := by
      intro r hr
      exact ((anchor_energy_deriv_regular x z hx r).1.hasDerivWithinAt).derivWithin (hD r hr)
    have hhDD : derivWithin (derivWithin h D) D t = deriv (deriv h) t :=
      (((anchor_energy_deriv_regular x z hx t).2.hasDerivWithinAt).congr hhD
        (hhD ht)).derivWithin (hD t ht)
    have hg' : HasDerivAt g (deriv g t) t :=
      (hx'.differentiable (by norm_num) t).hasDerivAt.norm_sq.differentiableAt.hasDerivAt
    have hvelD : Set.EqOn (fun s => ‖derivWithin x D s‖ ^ 2) g D := by
      intro r hr
      dsimp [g]
      rw [hxD hr]
    have hgD := (hg'.hasDerivWithinAt.congr hvelD (hvelD ht)).derivWithin (hD t ht)
    rw [hhDD, hhD ht, hxD ht, hgD, (hv t ht).derivWithin (hD t ht), hbeta t ht] at henergy
    exact henergy
  have hk : 0 < epsilon - 2 * beta := by
    have hfactor : epsilon - 2 * beta =
        ((alpha - 2) / alpha) * (epsilon - 2 / (alpha - 2)) := by
      dsimp [beta]
      field_simp [halpha_ne, halpha_sub_pos.ne']
      ring
    rw [hfactor]
    exact mul_pos (div_pos halpha_sub_pos halpha_pos) (sub_pos.mpr hepsilon)
  have hweighted : ∀ t ≥ t0,
      t * deriv (deriv h) t + alpha * deriv h t + epsilon * t * g t +
        beta * t ^ 2 * deriv g t ≤ 0 := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have htne : t ≠ 0 := htpos.ne'
    have hmult := mul_le_mul_of_nonneg_left (h20 t ht) htpos.le
    have hacc : 0 ≤ t * (lambda t * ‖deriv (deriv x) t‖ ^ 2) :=
      mul_nonneg htpos.le (mul_nonneg (hlambda t ht).le (sq_nonneg _))
    have hrewrite :
        t * (deriv (deriv h) t + (alpha / t) * deriv h t + epsilon * g t +
          beta * t * deriv g t + lambda t * ‖deriv (deriv x) t‖ ^ 2) =
          (t * deriv (deriv h) t + alpha * deriv h t + epsilon * t * g t +
            beta * t ^ 2 * deriv g t) + t * (lambda t * ‖deriv (deriv x) t‖ ^ 2) := by
      field_simp [htne]
    rw [hrewrite] at hmult
    linarith
  have hx' : ContDiff ℝ 1 (deriv x) := by
    simpa using (ContDiff.deriv' (n := 1) hx)
  have hdxcont : Continuous (deriv x) :=
    ContDiff.continuous_deriv hx (by norm_num)
  have hddxcont : Continuous (deriv (deriv x)) :=
    ContDiff.continuous_deriv hx' (by norm_num)
  have hhcont : Continuous h := by
    dsimp [h]
    exact ((hx.continuous.sub continuous_const).norm.pow 2).const_mul _
  have hgcont : Continuous g := by
    dsimp [g]
    exact hdxcont.norm.pow 2
  have hderiv_h : Continuous (deriv h) := by
    have hc : Continuous (fun s => inner ℝ (x s - z) (deriv x s)) :=
      (hx.continuous.sub continuous_const).inner hdxcont
    convert hc using 1
    funext s
    exact anchor_energy_deriv x z hx s
  have hderiv2_h : Continuous (deriv (deriv h)) := by
    have hc : Continuous (fun s => ‖deriv x s‖ ^ 2 +
        inner ℝ (x s - z) (deriv (deriv x) s)) :=
      (hdxcont.norm.pow 2).add ((hx.continuous.sub continuous_const).inner hddxcont)
    convert hc using 1
    funext s
    exact anchor_energy_second_deriv x z hx s
  have hderiv_g : Continuous (deriv g) := by
    have hc : Continuous (fun s => 2 * inner ℝ (deriv (deriv x) s) (deriv x s)) :=
      (hddxcont.inner hdxcont).const_mul _
    convert hc using 1
    funext s
    exact velocity_norm_sq_deriv_local x hx s
  have h22 : ∀ T ≥ t0,
      T * deriv h T + (alpha - 1) * h T + beta * T ^ 2 * g T +
        (epsilon - 2 * beta) * (∫ s in t0..T, s * g s) ≤
          t0 * deriv h t0 + (alpha - 1) * h t0 + beta * t0 ^ 2 * g t0 := by
    intro T hT
    have hh' : IntervalIntegrable (deriv h) volume t0 T := hderiv_h.intervalIntegrable _ _
    have hsh'' : IntervalIntegrable (fun s => s * deriv (deriv h) s) volume t0 T :=
      (continuous_id.mul hderiv2_h).intervalIntegrable _ _
    have hsg : IntervalIntegrable (fun s => s * g s) volume t0 T :=
      (continuous_id.mul hgcont).intervalIntegrable _ _
    have hbsqg' : IntervalIntegrable (fun s => beta * s ^ 2 * deriv g s) volume t0 T :=
      ((continuous_const.mul (continuous_id.pow 2)).mul hderiv_g).intervalIntegrable _ _
    have hprodH : IntervalIntegrable (fun s => s * deriv (deriv h) s + deriv h s) volume t0 T :=
      ((continuous_id.mul hderiv2_h).add hderiv_h).intervalIntegrable _ _
    have hprodG : IntervalIntegrable
        (fun s => 2 * beta * s * g s + beta * s ^ 2 * deriv g s) volume t0 T :=
      (((continuous_const.mul continuous_id).mul hgcont).add
        ((continuous_const.mul (continuous_id.pow 2)).mul hderiv_g)).intervalIntegrable _ _
    have hdh : ∀ s ∈ Set.uIcc t0 T, HasDerivAt h (deriv h s) s := by
      intro s _
      exact (anchor_energy_deriv_regular x z hx s).1
    have hdH : ∀ s ∈ Set.uIcc t0 T,
        HasDerivAt (fun r => r * deriv h r)
          (s * deriv (deriv h) s + deriv h s) s := by
      intro s _
      dsimp [h]
      have hp := (hasDerivAt_id s).mul (anchor_energy_deriv_regular x z hx s).2
      simpa [one_mul, add_comm] using hp
    have hdG : ∀ s ∈ Set.uIcc t0 T,
        HasDerivAt (fun r => beta * r ^ 2 * g r)
          (2 * beta * s * g s + beta * s ^ 2 * deriv g s) s := by
      intro s _
      have hx2 : HasDerivAt (deriv x) (deriv (deriv x) s) s :=
        (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
      have hg' : HasDerivAt g (deriv g s) s := by
        have hraw := hx2.norm_sq
        rw [velocity_norm_sq_deriv_local x hx s]
        simpa [real_inner_comm] using hraw
      have hsquare : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
        simpa [id] using (hasDerivAt_id s).pow 2
      have hp := ((hsquare.mul hg').const_mul beta)
      convert hp using 1
      · funext r
        simp only [Pi.mul_apply]
        ring
      · ring
    exact finite_weighted_energy_estimate t0 T alpha epsilon beta h g hT hh' hsh'' hsg hbsqg'
      hprodH hprodG hdh hdH hdG (fun s hs => hweighted s hs)
  have hbeta_pos : 0 < beta := by
    dsimp [beta]
    exact div_pos hone_epsilon_pos halpha_pos
  have hg_nonneg : ∀ s, 0 ≤ g s := by
    intro s
    dsimp [g]
    exact sq_nonneg _
  have hh_nonneg : ∀ s, 0 ≤ h s := by
    intro s
    dsimp [h]
    positivity
  have h23 : ∀ T ≥ t0,
      T * deriv h T + (alpha - 1) * h T ≤
        t0 * deriv h t0 + (alpha - 1) * h t0 + beta * t0 ^ 2 * g t0 := by
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le ht0 hT
    have hint_nonneg : 0 ≤ ∫ s in t0..T, s * g s := by
      apply intervalIntegral.integral_nonneg hT
      intro s hs
      exact mul_nonneg (le_trans ht0.le hs.1) (hg_nonneg s)
    have hend_nonneg : 0 ≤ beta * T ^ 2 * g T := by
      exact mul_nonneg (mul_nonneg hbeta_pos.le (sq_nonneg T)) (hg_nonneg T)
    have htail_nonneg : 0 ≤ (epsilon - 2 * beta) * (∫ s in t0..T, s * g s) :=
      mul_nonneg hk.le hint_nonneg
    linarith [h22 T hT]
  have hKh : ∃ K : ℝ, ∀ t ≥ t0, h t ≤ K := by
    apply weighted_deriv_ineq_bounded (a := t0) (p := alpha - 1)
      (C := t0 * deriv h t0 + (alpha - 1) * h t0 + beta * t0 ^ 2 * g t0) ht0 (by linarith) (hu := by
      dsimp [h]
      exact contDiff_const.mul (ContDiff.norm_sq ℝ ((hx.sub contDiff_const).of_le (by norm_num))) ) hh_nonneg
    intro t ht
    exact h23 t ht
  rcases hKh with ⟨Kh, hKh⟩
  have hKh_nonneg : 0 ≤ Kh := le_trans (hh_nonneg t0) (hKh t0 le_rfl)
  let R : ℝ := Real.sqrt (2 * Kh)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hanchor : ∀ t ≥ t0, ‖x t - z‖ ≤ R := by
    intro t ht
    have hsq : ‖x t - z‖ ^ 2 ≤ 2 * Kh := by
      have := hKh t ht
      dsimp [h] at this
      nlinarith
    have hsqrt : R ^ 2 = 2 * Kh := by
      dsimp [R]
      exact Real.sq_sqrt (by positivity)
    nlinarith [norm_nonneg (x t - z)]
  have hbounded_x : Bornology.IsBounded (x '' Set.Ici t0) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨R + ‖z‖, ?_⟩
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    rw [show x t = (x t - z) + z by abel]
    exact (norm_add_le _ _).trans (by
      simpa [add_comm] using (add_le_add_right (hanchor t ht) ‖z‖))
  have hderiv_anchor : ∀ t ≥ t0, |deriv h t| ≤ R * ‖deriv x t‖ := by
    intro t ht
    rw [anchor_energy_deriv x z hx t]
    calc
      |inner ℝ (x t - z) (deriv x t)| ≤ ‖x t - z‖ * ‖deriv x t‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ R * ‖deriv x t‖ :=
        mul_le_mul_of_nonneg_right (hanchor t ht) (norm_nonneg _)
  let C0 : ℝ := t0 * deriv h t0 + (alpha - 1) * h t0 + beta * t0 ^ 2 * g t0
  let Cplus : ℝ := max C0 0
  have hC0 : ∀ t ≥ t0,
      beta * (t * ‖deriv x t‖) ^ 2 ≤ Cplus + R * (t * ‖deriv x t‖) := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have hI : 0 ≤ ∫ s in t0..t, s * g s := by
      apply intervalIntegral.integral_nonneg ht
      intro s hs
      exact mul_nonneg (le_trans ht0.le hs.1) (hg_nonneg s)
    have hdropH : 0 ≤ (alpha - 1) * h t :=
      mul_nonneg (by linarith) (hh_nonneg t)
    have hdropI : 0 ≤ (epsilon - 2 * beta) * (∫ s in t0..t, s * g s) :=
      mul_nonneg hk.le hI
    have hraw : beta * t ^ 2 * g t ≤ C0 - t * deriv h t := by
      dsimp [C0]
      linarith [h22 t ht]
    have habs : |t * deriv h t| ≤ R * (t * ‖deriv x t‖) := by
      rw [abs_mul, abs_of_pos htpos]
      nlinarith [hderiv_anchor t ht]
    have hsq : (t * ‖deriv x t‖) ^ 2 = t ^ 2 * g t := by
      dsimp [g]
      ring
    have hCplus : C0 ≤ Cplus := le_max_left _ _
    rw [hsq]
    have hneg : -(t * deriv h t) ≤ |t * deriv h t| := neg_le_abs _
    nlinarith
  let Kq : ℝ := max 1 ((Cplus + R) / beta)
  have hqbound : ∀ t ≥ t0, t * ‖deriv x t‖ ≤ Kq := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    let q : ℝ := t * ‖deriv x t‖
    have hqnonneg : 0 ≤ q := mul_nonneg htpos.le (norm_nonneg _)
    have hquad : beta * q ^ 2 ≤ Cplus + R * q := by
      simpa [q] using hC0 t ht
    by_cases hqone : q ≤ 1
    · exact hqone.trans (le_max_left _ _)
    · have hqone' : 1 < q := lt_of_not_ge hqone
      have hqpos : 0 < q := by linarith
      have hqsq : q ≤ q ^ 2 := by nlinarith
      have hCp : 0 ≤ Cplus := le_max_right _ _
      have hRq : Cplus + R * q ≤ (Cplus + R) * q := by
        nlinarith [hR_nonneg]
      have hmain : beta * q ^ 2 ≤ (Cplus + R) * q := hquad.trans hRq
      have hlin : beta * q ≤ Cplus + R := by
        nlinarith [hmain]
      have hdiv : q ≤ (Cplus + R) / beta := by
        apply (le_div_iff₀ hbeta_pos).mpr
        simpa [mul_comm] using hlin
      exact hdiv.trans (le_max_right _ _)
  have hvelocity : ∀ t ≥ t0, ‖deriv x t‖ ≤ Kq / t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    apply (le_div_iff₀ htpos).mpr
    simpa [mul_comm] using hqbound t ht
  refine ⟨hbounded_x, ⟨Kq, hvelocity⟩, ?_, ?_⟩
  · let Kacc : ℝ := alpha * Kq + R * alpha ^ 2 / (1 + epsilon)
    refine ⟨Kacc, ?_⟩
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have htne : t ≠ 0 := htpos.ne'
    have hYmem : Y (lambda t) (x t) ∈ paperYosidaApproximation A (lambda t) (hlambda t ht) (x t) :=
      yosida_selection (lambda t) (hlambda t ht) (x t)
    have hY : ‖Y (lambda t) (x t)‖ ≤ R / lambda t :=
      (yosida_norm_le_anchor A hA (lambda t) (hlambda t ht) (x t) z
        (Y (lambda t) (x t)) hYmem hz).trans (div_le_div_of_nonneg_right (hanchor t ht) (hlambda t ht).le)
    have heq : deriv (deriv x) t = - ((alpha / t) • deriv x t + Y (lambda t) (x t)) := by
      have he := equation12 t ht
      rw [add_assoc] at he
      simpa only [lambda] using eq_neg_of_add_eq_zero_left he
    have hnorm : ‖deriv (deriv x) t‖ ≤ alpha / t * ‖deriv x t‖ + R / lambda t := by
      rw [heq, norm_neg]
      calc
        ‖(alpha / t) • deriv x t + Y (lambda t) (x t)‖ ≤
            ‖(alpha / t) • deriv x t‖ + ‖Y (lambda t) (x t)‖ := norm_add_le _ _
        _ = alpha / t * ‖deriv x t‖ + ‖Y (lambda t) (x t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg halpha_pos.le htpos.le)]
        _ ≤ _ := add_le_add_right hY _
    have hfirst : alpha / t * ‖deriv x t‖ ≤ alpha * Kq / t ^ 2 := by
      calc
        alpha / t * ‖deriv x t‖ ≤ alpha / t * (Kq / t) :=
          mul_le_mul_of_nonneg_left (hvelocity t ht) (div_nonneg halpha_pos.le htpos.le)
        _ = alpha * Kq / t ^ 2 := by field_simp [htne]
    have hsecond : R / lambda t = (R * alpha ^ 2 / (1 + epsilon)) / t ^ 2 := by
      dsimp [lambda]
      field_simp [htne, halpha_ne, hone_epsilon_pos.ne']
    rw [hsecond] at hnorm
    calc
      ‖deriv (deriv x) t‖ ≤ alpha * Kq / t ^ 2 + (R * alpha ^ 2 / (1 + epsilon)) / t ^ 2 := by
        nlinarith [hnorm, hfirst]
      _ = Kacc / t ^ 2 := by dsimp [Kacc]; ring
  · refine integrableOn_Ici_of_bounded_partial_integrals
      (C := (Cplus + R * Kq) / (epsilon - 2 * beta))
      ((continuous_id.mul hgcont).continuousOn)
      (fun s hs => mul_nonneg (le_trans ht0.le hs) (hg_nonneg s)) ?_
    intro T hT
    have hTpos : 0 < T := lt_of_lt_of_le ht0 hT
    have hI : 0 ≤ ∫ s in t0..T, s * g s := by
      apply intervalIntegral.integral_nonneg hT
      intro s hs
      exact mul_nonneg (le_trans ht0.le hs.1) (hg_nonneg s)
    have hdropH : 0 ≤ (alpha - 1) * h T :=
      mul_nonneg (by linarith) (hh_nonneg T)
    have hdropG : 0 ≤ beta * T ^ 2 * g T :=
      mul_nonneg (mul_nonneg hbeta_pos.le (sq_nonneg T)) (hg_nonneg T)
    have hraw : (epsilon - 2 * beta) * (∫ s in t0..T, s * g s) ≤
        C0 - T * deriv h T := by
      dsimp [C0]
      linarith [h22 T hT]
    have habs : |T * deriv h T| ≤ R * Kq := by
      rw [abs_mul, abs_of_pos hTpos]
      calc
        T * |deriv h T| ≤ T * (R * ‖deriv x T‖) :=
          mul_le_mul_of_nonneg_left (hderiv_anchor T hT) hTpos.le
        _ = R * (T * ‖deriv x T‖) := by ring
        _ ≤ R * Kq := mul_le_mul_of_nonneg_left (hqbound T hT) hR_nonneg
    have hCplus : C0 ≤ Cplus := le_max_left _ _
    have hneg : -(T * deriv h T) ≤ |T * deriv h T| := neg_le_abs _
    apply (le_div_iff₀ hk).mpr
    nlinarith
