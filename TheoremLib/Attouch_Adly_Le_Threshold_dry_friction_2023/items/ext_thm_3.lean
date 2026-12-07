import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_4
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_5

private theorem ext_thm_3_dist_le_steps
    {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (m n : ℕ) (hmn : m ≤ n) :
    dist (x n) (x m) ≤ ∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖ := by
  rw [dist_comm]
  simpa [dist_eq_norm] using
    (dist_le_Ico_sum_of_dist_le (f := x)
      (d := fun k => ‖x (k + 1) - x k‖) hmn
      (fun _ _ => by
        rw [dist_eq_norm, norm_sub_rev]))

private theorem ext_thm_3_kl_drop {theta theta' : ℝ → ℝ} {eta rNext r : ℝ}
    (hconc : ConcaveOn ℝ (Set.Ico (0 : ℝ) eta) theta)
    (heq : ∀ t : Set.Ico (0 : ℝ) eta, theta' t = theta t)
    (hdiff : ContDiffOn ℝ 1 theta' (Set.Ioo 0 eta))
    (hrNext : rNext ∈ Set.Ico (0 : ℝ) eta) (hr : r ∈ Set.Ioo 0 eta)
    (hlt : rNext < r) :
    deriv theta' r * (r - rNext) ≤ theta r - theta rNext := by
  have hnhds : Set.Ioo (0 : ℝ) eta ∈ nhds r := Ioo_mem_nhds hr.1 hr.2
  have hevent : theta' =ᶠ[nhds r] theta :=
    Filter.mem_of_superset hnhds
      (fun t ht => heq ⟨t, ⟨le_of_lt ht.1, ht.2⟩⟩)
  have hderiv : deriv theta' r = deriv theta r := hevent.deriv_eq
  have htheta_diff : DifferentiableAt ℝ theta r :=
    (hdiff.differentiableOn (by norm_num)).differentiableAt hnhds |>.congr_of_eventuallyEq
      hevent.symm
  have hslope := hconc.deriv_le_slope hrNext ⟨le_of_lt hr.1, hr.2⟩ hlt htheta_diff
  have hslope' : deriv theta r ≤ (theta r - theta rNext) / (r - rNext) := by
    simpa [slope, smul_eq_mul, div_eq_mul_inv, vsub_eq_sub, mul_comm] using hslope
  rw [hderiv]
  have hpos : 0 < r - rNext := sub_pos.mpr hlt
  calc
    deriv theta r * (r - rNext) ≤
        ((theta r - theta rNext) / (r - rNext)) * (r - rNext) :=
      mul_le_mul_of_nonneg_right hslope' (le_of_lt hpos)
    _ = theta r - theta rNext := by field_simp

/-- The scalar one-step estimate used in the KL finite-length argument. -/
private theorem ext_thm_3_kl_step
    {H : Type*} [NormedAddCommGroup H]
    {f : H → ℝ} {grad : H → H} {x : ℕ → H} {xbar : H}
    {a b eta : ℝ} {U : Set H} {theta theta' : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hconc : ConcaveOn ℝ (Set.Ico (0 : ℝ) eta) theta)
    (heq : ∀ t : Set.Ico (0 : ℝ) eta, theta' t = theta t)
    (hdiff : ContDiffOn ℝ 1 theta' (Set.Ioo 0 eta))
    (hdec : ∀ k, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k))
    (herr : ∀ k, ‖grad (x (k + 1))‖ ≤ b * ‖x (k + 1) - x k‖)
    (hKL : ∀ y ∈ U, f xbar < f y → f y < f xbar + eta →
      deriv theta' (f y - f xbar) * ‖grad y‖ ≥ 1)
    {k : ℕ} (hk : 1 ≤ k) (hxU : x k ∈ U)
    (hrk : 0 < f (x k) - f xbar) (hreta : f (x k) - f xbar < eta)
    (hrnext : f xbar ≤ f (x (k + 1)))
    (hnext : f (x (k + 1)) < f (x k)) :
    ‖x (k + 1) - x k‖ ≤
      (b / (2 * a)) *
        (theta (f (x k) - f xbar) - theta (f (x (k + 1)) - f xbar)) +
      ‖x k - x (k - 1)‖ / 2 := by
  let d : ℕ → ℝ := fun n => ‖x (n + 1) - x n‖
  let r : ℕ → ℝ := fun n => f (x n) - f xbar
  have hdec' : a * d k ^ 2 ≤ r k - r (k + 1) := by
    dsimp [d, r]
    linarith [hdec k]
  have hdrop_lt : r (k + 1) < r k := by
    dsimp [r]
    linarith
  have hrnext_mem : r (k + 1) ∈ Set.Ico (0 : ℝ) eta := by
    constructor
    · simpa [r] using hrnext
    · exact lt_trans (by simpa [r] using hnext) hreta
  have hr_mem : r k ∈ Set.Ioo (0 : ℝ) eta := ⟨hrk, hreta⟩
  have hdrop := ext_thm_3_kl_drop hconc heq hdiff hrnext_mem hr_mem hdrop_lt
  have hkl : 1 ≤ deriv theta' (r k) * ‖grad (x k)‖ := by
    apply hKL (x k) hxU
    · simpa [r] using hrk
    · linarith
  have herr' : ‖grad (x k)‖ ≤ b * d (k - 1) := by
    simpa [d, Nat.sub_add_cancel hk] using herr (k - 1)
  have hderiv_pos : 0 < deriv theta' (r k) := by
    nlinarith [norm_nonneg (grad (x k))]
  have hprev_pos : 0 < d (k - 1) := by
    have hbound : 1 ≤ deriv theta' (r k) * (b * d (k - 1)) :=
      le_trans hkl (mul_le_mul_of_nonneg_left herr' (le_of_lt hderiv_pos))
    by_contra hnot
    have hle : d (k - 1) ≤ 0 := le_of_not_gt hnot
    have hnonpos : deriv theta' (r k) * (b * d (k - 1)) ≤ 0 := by
      have : b * d (k - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hb) hle
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hderiv_pos) this
    linarith
  have hmul : a * deriv theta' (r k) * d k ^ 2 ≤
      theta (r k) - theta (r (k + 1)) := by
    calc
      a * deriv theta' (r k) * d k ^ 2 =
          deriv theta' (r k) * (a * d k ^ 2) := by ring
      _ ≤ deriv theta' (r k) * (r k - r (k + 1)) :=
        mul_le_mul_of_nonneg_left hdec' (le_of_lt hderiv_pos)
      _ ≤ theta (r k) - theta (r (k + 1)) := hdrop
  have hsquare : 0 ≤ (d k - d (k - 1)) ^ 2 := sq_nonneg _
  have hprod : a * d k ^ 2 ≤
      b * (theta (r k) - theta (r (k + 1))) * d (k - 1) := by
    have hmul' := mul_le_mul_of_nonneg_right hmul
      (le_of_lt (mul_pos hb hprev_pos))
    have hbound : 1 ≤ deriv theta' (r k) * (b * d (k - 1)) :=
      le_trans hkl (mul_le_mul_of_nonneg_left herr' (le_of_lt hderiv_pos))
    calc
      a * d k ^ 2 ≤ (a * d k ^ 2) *
          (deriv theta' (r k) * (b * d (k - 1))) :=
        le_mul_of_one_le_right
          (mul_nonneg (le_of_lt ha) (sq_nonneg _)) hbound
      _ = (a * deriv theta' (r k) * d k ^ 2) * (b * d (k - 1)) := by ring
      _ ≤ (theta (r k) - theta (r (k + 1))) * (b * d (k - 1)) := hmul'
      _ = b * (theta (r k) - theta (r (k + 1))) * d (k - 1) := by ring
  have hnorm : 0 ≤ d k := by dsimp [d]; positivity
  have hprev_nonneg : 0 ≤ d (k - 1) := by dsimp [d]; positivity
  have hmain : 2 * a * d k ≤
      b * (theta (r k) - theta (r (k + 1))) + a * d (k - 1) := by
    have hmul_prev :
        (2 * a * d k - a * d (k - 1)) * d (k - 1) ≤
          b * (theta (r k) - theta (r (k + 1))) * d (k - 1) := by
      nlinarith
    have hlinear : 2 * a * d k - a * d (k - 1) ≤
        b * (theta (r k) - theta (r (k + 1))) :=
      le_of_mul_le_mul_right hmul_prev hprev_pos
    linarith
  dsimp [d, r] at hmain ⊢
  have htwoa : 0 < (2 : ℝ) * a := by positivity
  rw [Nat.sub_add_cancel hk] at hmain
  rw [show b / (2 * a) *
      (theta (f (x k) - f xbar) - theta (f (x (k + 1)) - f xbar)) +
      ‖x k - x (k - 1)‖ / 2 =
      (b * (theta (f (x k) - f xbar) - theta (f (x (k + 1)) - f xbar)) +
        a * ‖x k - x (k - 1)‖) / (2 * a) by field_simp]
  apply (le_div_iff₀ htwoa).2
  nlinarith [hmain]

/-- Telescoping estimate for the scalar KL recurrence. -/
private theorem ext_thm_3_kl_interval
    (d r : ℕ → ℝ) (theta : ℝ → ℝ) (c : ℝ) {m n : ℕ}
    (_hm : 1 ≤ m) (hmn : m ≤ n) (hc : 0 ≤ c)
    (_hd : ∀ k, 0 ≤ d k)
    (htheta : ∀ k, k ∈ Finset.Icc m n → 0 ≤ theta (r k))
    (hstep : ∀ k, k ∈ Finset.Ico m n →
      d k ≤ c * (theta (r k) - theta (r (k + 1))) + d (k - 1) / 2) :
    (∑ k ∈ Finset.Ico m n, d k) + d (n - 1) ≤
      2 * c * theta (r m) + d (m - 1) := by
  have hstrong : ∀ {q : ℕ}, m ≤ q →
      (∀ k, k ∈ Finset.Icc m q → 0 ≤ theta (r k)) →
      (∀ k, k ∈ Finset.Ico m q →
        d k ≤ c * (theta (r k) - theta (r (k + 1))) + d (k - 1) / 2) →
      (∑ k ∈ Finset.Ico m q, d k) + d (q - 1) + 2 * c * theta (r q) ≤
        2 * c * theta (r m) + d (m - 1) := by
    intro q hmq
    induction q, hmq using Nat.le_induction with
    | base =>
        intro _ _
        simp
        linarith
    | succ q hmq ih =>
        intro htheta hstep
        have htheta' : ∀ k, k ∈ Finset.Icc m q → 0 ≤ theta (r k) := by
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact htheta k (Finset.mem_Icc.mpr ⟨hk'.1, le_trans hk'.2 (Nat.le_succ q)⟩)
        have hstep' : ∀ k, k ∈ Finset.Ico m q →
            d k ≤ c * (theta (r k) - theta (r (k + 1))) + d (k - 1) / 2 := by
          intro k hk
          have hk' := Finset.mem_Ico.mp hk
          exact hstep k (Finset.mem_Ico.mpr ⟨hk'.1, lt_of_lt_of_le hk'.2 (Nat.le_succ q)⟩)
        have hih := ih htheta' hstep'
        have hlast := hstep q (Finset.mem_Ico.mpr ⟨hmq, Nat.lt_succ_self q⟩)
        rw [Finset.sum_Ico_succ_top hmq]
        simp only [Nat.add_sub_cancel]
        nlinarith
  have hmain := hstrong hmn htheta hstep
  have htheta_n : 0 ≤ theta (r n) := htheta n (Finset.mem_Icc.mpr ⟨hmn, le_rfl⟩)
  nlinarith [mul_nonneg hc htheta_n]

private theorem ext_thm_3_choose_local_index
    {H : Type*} [PseudoMetricSpace H]
    (x : ℕ → H) (xbar : H) (kj : ℕ → ℕ) (r d : ℕ → ℝ)
    (theta : ℝ → ℝ) {eta rho c : ℝ}
    (hx : Filter.Tendsto (x ∘ kj) Filter.atTop (nhds xbar))
    (hr : Filter.Tendsto (fun j => r (kj j)) Filter.atTop (nhds 0))
    (hd : Filter.Tendsto (fun j => d (kj j - 1)) Filter.atTop (nhds 0))
    (hcont : ContinuousOn theta (Set.Ico (0 : ℝ) eta))
    (hzero : theta 0 = 0)
    (hrmem : ∀ᶠ j in Filter.atTop, r (kj j) ∈ Set.Ico (0 : ℝ) eta)
    (hrpos : ∀ᶠ j in Filter.atTop, 0 < r (kj j))
    (hlarge : ∀ᶠ j in Filter.atTop, 1 ≤ kj j)
    (_hc : 0 ≤ c) (hrho : 0 < rho) :
    ∃ m, 1 ≤ m ∧ x m ∈ Metric.ball xbar (rho / 2) ∧
      r m ∈ Set.Ioo 0 eta ∧ 2 * c * theta (r m) + d (m - 1) < rho / 2 := by
  have hrwithin : Filter.Tendsto (fun j => r (kj j)) Filter.atTop
      (nhdsWithin 0 (Set.Ico (0 : ℝ) eta)) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, by simpa using hrmem⟩
  obtain ⟨j, hj⟩ := hrmem.exists
  have heta : 0 < eta := lt_of_le_of_lt hj.1 hj.2
  have hthetaWithin := (hcont 0 (Set.left_mem_Ico.2 heta)).tendsto_nhdsWithin
    (Set.mapsTo_univ theta (Set.Ico (0 : ℝ) eta))
  have htheta : Filter.Tendsto (fun j => theta (r (kj j))) Filter.atTop (nhds 0) := by
    have hcomp := hthetaWithin.comp hrwithin
    simpa [hzero] using hcomp
  have hbudget : ∀ᶠ j in Filter.atTop,
      2 * c * theta (r (kj j)) + d (kj j - 1) < rho / 2 := by
    have hlim := (htheta.const_mul (2 * c)).add hd
    exact hlim.eventually (eventually_lt_nhds (by linarith))
  have hxball : ∀ᶠ j in Filter.atTop, x (kj j) ∈ Metric.ball xbar (rho / 2) :=
    hx.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨j, hj⟩ := (hxball.and (hrmem.and (hrpos.and (hlarge.and hbudget)))).exists
  exact ⟨kj j, hj.2.2.2.1, hj.1, ⟨hj.2.2.1, hj.2.1.2⟩, hj.2.2.2.2⟩

/- The smooth KL descent argument with the sufficient-decrease, relative-error,
   and subsequence hypotheses H1–H3 of Attouch–Bolte–Svaiter (2013), §2.3. -/
private theorem kl_descent_finite_length_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (x : ℕ → H)
    (hkl : HasKLProperty f grad) (hgrad_cont : Continuous grad)
    (hdecrease : ∃ a : ℝ, 0 < a ∧ ∀ k, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k))
    (herror : ∃ b : ℝ, 0 < b ∧ ∀ k, ‖grad (x (k + 1))‖ ≤ b * ‖x (k + 1) - x k‖)
    (hbounded : ∃ xbar : H, ∃ (kj : ℕ → ℕ),
      StrictMono kj ∧ Filter.Tendsto (x ∘ kj) Filter.atTop (nhds xbar) ∧
      Filter.Tendsto (f ∘ x ∘ kj) Filter.atTop (nhds (f xbar))) :
    ∃ xLim : H, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ IsCriticalPoint grad xLim ∧
      Summable (fun k => ‖x (k + 1) - x k‖) := by
  rcases hdecrease with ⟨a, ha, hdec⟩
  rcases herror with ⟨b, hb, herr⟩
  rcases hbounded with ⟨xbar, kj, hkj, hxsub, hfsub⟩
  have hstep_nonneg (k : ℕ) : 0 ≤ a * ‖x (k + 1) - x k‖ ^ 2 :=
    mul_nonneg (le_of_lt ha) (sq_nonneg _)
  have hmono (k : ℕ) : f (x (k + 1)) ≤ f (x k) := by
    linarith [hdec k, hstep_nonneg k]
  have hanti : Antitone (fun k => f (x k)) :=
    antitone_nat_of_succ_le hmono
  have hf_lower (m : ℕ) : f xbar ≤ f (x m) := by
    by_contra hnot
    have hlt : f (x m) < f xbar := lt_of_not_ge hnot
    have hevent : ∀ᶠ n in Filter.atTop, f (x m) < f (x (kj n)) :=
      hfsub.eventually (eventually_gt_nhds hlt)
    have hlarge : ∀ᶠ n in Filter.atTop, m ≤ kj n :=
      (StrictMono.tendsto_atTop hkj).eventually (Filter.eventually_ge_atTop m)
    obtain ⟨n, hn⟩ := (hevent.and hlarge).exists
    exact (not_lt_of_ge (hanti hn.2)) hn.1
  have hsum_sq (n : ℕ) :
      a * (∑ k ∈ Finset.range n, ‖x (k + 1) - x k‖ ^ 2) ≤ f (x 0) - f (x n) := by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ]
      have hstep := hdec n
      nlinarith
  have hsq_bound (n : ℕ) :
      (∑ k ∈ Finset.range n, ‖x (k + 1) - x k‖ ^ 2) ≤ (f (x 0) - f xbar) / a := by
    have hsum := hsum_sq n
    have hlower := hf_lower n
    apply (le_div_iff₀ ha).2
    nlinarith
  have hsq : Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) :=
    summable_of_sum_range_le (fun k => sq_nonneg _) hsq_bound
  have hd_zero : Filter.Tendsto (fun k => ‖x (k + 1) - x k‖) Filter.atTop (nhds 0) := by
    have hsq_zero := hsq.tendsto_atTop_zero.sqrt
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsq_zero
  have hshift_norm : Filter.Tendsto (fun n => ‖x (kj n + 1) - x (kj n)‖)
      Filter.atTop (nhds 0) :=
    hd_zero.comp (StrictMono.tendsto_atTop hkj)
  have hshift_zero : Filter.Tendsto (fun n => x (kj n + 1) - x (kj n))
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hshift_norm
  have hxshift : Filter.Tendsto (fun n => x (kj n + 1)) Filter.atTop (nhds xbar) := by
    have hadd := hxsub.add hshift_zero
    simpa [add_sub_cancel_right] using hadd
  have hgrad_norm : Filter.Tendsto (fun n => ‖grad (x (kj n + 1))‖)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => norm_nonneg _)
    · intro n
      exact herr (kj n)
    · simpa using hshift_norm.const_mul b
  have hgrad_zero : Filter.Tendsto (fun n => grad (x (kj n + 1)))
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_norm
  have hcrit : grad xbar = 0 :=
    tendsto_nhds_unique ((hgrad_cont.tendsto xbar).comp hxshift) hgrad_zero
  by_cases hhit : ∃ m, f (x m) = f xbar
  · rcases hhit with ⟨m, hm⟩
    have hvalue (k : ℕ) (hk : m ≤ k) : f (x k) = f xbar := by
      apply le_antisymm
      · simpa [hm] using hanti hk
      · exact hf_lower k
    have htail (k : ℕ) (hk : m ≤ k) : x k = x m := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
          have hsq_zero : ‖x (k + 1) - x k‖ ^ 2 = 0 := by
            have hdec_k := hdec k
            rw [hvalue k hk, hvalue (k + 1) (by omega)] at hdec_k
            nlinarith
          have hnorm_zero : ‖x (k + 1) - x k‖ = 0 := (sq_eq_zero_iff).mp hsq_zero
          have hdiff : x (k + 1) - x k = 0 := norm_eq_zero.mp hnorm_zero
          exact (sub_eq_zero.mp hdiff).trans ih
    have hsub_const : Filter.Tendsto (fun _ : ℕ => x m) Filter.atTop (nhds xbar) := by
      apply hxsub.congr'
      filter_upwards [
        (StrictMono.tendsto_atTop hkj).eventually (Filter.eventually_ge_atTop m)] with n hn
      simpa [Function.comp_apply] using htail (kj n) hn
    have hxm : x m = xbar :=
      (tendsto_nhds_unique hsub_const
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x m) Filter.atTop (nhds (x m)))).symm
    refine ⟨x m, tendsto_atTop_of_eventually_const (i₀ := m) (fun k hk => htail k hk), ?_, ?_⟩
    · rw [hxm]
      exact hcrit
    · apply (summable_nat_add_iff m).mp
      have hzero (j : ℕ) : ‖x ((j + m) + 1) - x (j + m)‖ = 0 := by
        rw [htail ((j + m) + 1) (by omega), htail (j + m) (by omega), sub_self, norm_zero]
      simp only [hzero, summable_zero]
  · -- The strict-gap branch requires the KL first-exit finite-length argument.
    have hrpos (k : ℕ) : 0 < f (x k) - f xbar := by
      have hne : f xbar ≠ f (x k) := by
        intro heq
        exact hhit ⟨k, heq.symm⟩
      exact sub_pos.mpr (lt_of_le_of_ne (hf_lower k) hne)
    rcases hkl.2.2 xbar hcrit with
      ⟨eta, heta, U, hU, theta, htheta_cont, htheta_conc, htheta_mono,
        htheta_nonneg, htheta_zero, theta', htheta_eq, htheta_diff, hKL⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨rho, hrho, hball⟩
    let d : ℕ → ℝ := fun k => ‖x (k + 1) - x k‖
    let r : ℕ → ℝ := fun k => f (x k) - f xbar
    have hc : 0 ≤ b / (2 * a) := by positivity
    have hrpos' (k : ℕ) : 0 < r k := by simpa [r] using hrpos k
    have hrsub : Filter.Tendsto (fun j => r (kj j)) Filter.atTop (nhds 0) := by
      simpa [r, Function.comp_def] using
        hfsub.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => f xbar) Filter.atTop (nhds (f xbar)))
    have hdprevsub : Filter.Tendsto (fun j => d (kj j - 1)) Filter.atTop (nhds 0) := by
      simpa [d, Function.comp_def, Nat.sub_add_cancel] using
        hd_zero.comp ((Filter.tendsto_sub_atTop_nat 1).comp (StrictMono.tendsto_atTop hkj))
    have hrmem : ∀ᶠ j in Filter.atTop, r (kj j) ∈ Set.Ico (0 : ℝ) eta := by
      filter_upwards [hrsub.eventually (eventually_lt_nhds heta)] with j hj
      exact ⟨(hrpos' _).le, hj⟩
    have hrpossub : ∀ᶠ j in Filter.atTop, 0 < r (kj j) :=
      Filter.Eventually.of_forall (fun j => hrpos' (kj j))
    have hlarge : ∀ᶠ j in Filter.atTop, 1 ≤ kj j :=
      (StrictMono.tendsto_atTop hkj).eventually (Filter.eventually_ge_atTop 1)
    obtain ⟨m, hm, hxmball, hrm, hbudget⟩ := ext_thm_3_choose_local_index
      x xbar kj r d theta hxsub hrsub hdprevsub htheta_cont htheta_zero hrmem
      hrpossub hlarge hc hrho
    have hstrict (k : ℕ) (hk : m ≤ k) (hxk : x k ∈ Metric.ball xbar rho) :
        f (x (k + 1)) < f (x k) := by
      have hle := hmono k
      apply lt_of_le_of_ne hle
      intro heq
      have hnorm_sq : ‖x (k + 1) - x k‖ ^ 2 = 0 := by
        have hdec_k := hdec k
        rw [heq] at hdec_k
        nlinarith
      have hnorm : ‖x (k + 1) - x k‖ = 0 := (sq_eq_zero_iff).mp hnorm_sq
      have hgrad : grad (x k) = 0 := by
        have herr_k := herr k
        rw [hnorm] at herr_k
        have hgrad_next : grad (x (k + 1)) = 0 := by
          apply norm_eq_zero.mp
          linarith [norm_nonneg (grad (x (k + 1)))]
        have hxeq : x (k + 1) = x k := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
        simpa [hxeq] using hgrad_next
      have hkl_bad := hKL (x k) (hball hxk) (by simpa using hrpos k) (by
        have hupper : r k ≤ r m := by simpa [r] using hanti hk
        linarith [hrm.2])
      rw [hgrad] at hkl_bad
      norm_num at hkl_bad
    have hnoexit (q : ℕ) (hq : m ≤ q) : x q ∈ Metric.ball xbar rho := by
      by_contra hnot
      have hqexit : rho ≤ dist (x q) xbar := by
        rw [Metric.mem_ball, dist_comm] at hnot
        simpa [dist_comm] using le_of_not_gt hnot
      let A : Set ℕ := {t | m ≤ t ∧ rho ≤ dist (x t) xbar}
      have hA : ∃ t, t ∈ A := ⟨q, hq, hqexit⟩
      let p := Nat.find hA
      have hp : p ∈ A := Nat.find_spec hA
      have hmp : m ≤ p := hp.1
      have hpexit : rho ≤ dist (x p) xbar := hp.2
      have hins (k : ℕ) (hk : k ∈ Finset.Ico m p) : x k ∈ Metric.ball xbar rho := by
        have hkm := (Finset.mem_Ico.mp hk).1
        have hkp := (Finset.mem_Ico.mp hk).2
        rw [Metric.mem_ball, dist_comm]
        by_contra hnotball
        have hkexit : rho ≤ dist (x k) xbar := by simpa [dist_comm] using le_of_not_gt hnotball
        have hkA : k ∈ A := ⟨hkm, hkexit⟩
        have hpk : p ≤ k := Nat.find_min' hA hkA
        omega
      have hthetaIcc (k : ℕ) (hk : k ∈ Finset.Icc m p) : 0 ≤ theta (r k) := by
        apply htheta_nonneg
        constructor
        · exact (hrpos' k).le
        · have hkm : m ≤ k := (Finset.mem_Icc.mp hk).1
          have hupper : r k ≤ r m := by simpa [r] using hanti hkm
          linarith [hrm.2]
      have hstepIco (k : ℕ) (hk : k ∈ Finset.Ico m p) :
          d k ≤ (b / (2 * a)) * (theta (r k) - theta (r (k + 1))) + d (k - 1) / 2 := by
        have hkm := (Finset.mem_Ico.mp hk).1
        have hxk := hins k hk
        have hk1 : 1 ≤ k := le_trans hm hkm
        have hupper : r k < eta := by
          have hle : r k ≤ r m := by simpa [r] using hanti hkm
          exact lt_of_le_of_lt hle hrm.2
        have hnext := hstrict k hkm hxk
        have hnextlower : f xbar ≤ f (x (k + 1)) := hf_lower _
        simpa [d, r, Nat.sub_add_cancel hk1] using ext_thm_3_kl_step ha hb htheta_conc htheta_eq htheta_diff
          hdec herr hKL hk1 (hball hxk) (hrpos' k) hupper hnextlower hnext
      have hsum := ext_thm_3_kl_interval d r theta (b / (2 * a)) hm hmp hc
        (fun k => by dsimp [d]; positivity) hthetaIcc hstepIco
      have hdist := ext_thm_3_dist_le_steps x m p hmp
      have hdist' : dist (x p) xbar < rho := by
        rw [dist_comm] at hdist
        have htri : dist (x p) xbar ≤ dist (x p) (x m) + dist (x m) xbar := dist_triangle _ _ _
        have hxm : dist (x m) xbar < rho / 2 := by simpa [Metric.mem_ball, dist_comm] using hxmball
        have hsum' : dist (x p) (x m) ≤ 2 * (b / (2 * a)) * theta (r m) + d (m - 1) := by
          calc
            dist (x p) (x m) ≤ ∑ k ∈ Finset.Ico m p, d k := by simpa [d, dist_comm] using hdist
            _ ≤ (∑ k ∈ Finset.Ico m p, d k) + d (p - 1) := by
              linarith [show 0 ≤ d (p - 1) by dsimp [d]; positivity]
            _ ≤ 2 * (b / (2 * a)) * theta (r m) + d (m - 1) := hsum
        linarith
      exact (not_lt_of_ge hpexit) hdist'
    have htail_bound (n : ℕ) (hn : m ≤ n) :
        (∑ k ∈ Finset.Ico m n, d k) ≤ 2 * (b / (2 * a)) * theta (r m) + d (m - 1) := by
      have hthetaIcc (k : ℕ) (hk : k ∈ Finset.Icc m n) : 0 ≤ theta (r k) := by
        apply htheta_nonneg
        constructor
        · exact (hrpos' k).le
        · have hkm : m ≤ k := (Finset.mem_Icc.mp hk).1
          have hupper : r k ≤ r m := by simpa [r] using hanti hkm
          linarith [hrm.2]
      have hstepIco (k : ℕ) (hk : k ∈ Finset.Ico m n) :
          d k ≤ (b / (2 * a)) * (theta (r k) - theta (r (k + 1))) + d (k - 1) / 2 := by
        have hkm := (Finset.mem_Ico.mp hk).1
        have hk1 : 1 ≤ k := le_trans hm hkm
        have hxk : x k ∈ Metric.ball xbar rho := hnoexit k hkm
        have hupper : r k < eta := by
          have hle : r k ≤ r m := by simpa [r] using hanti hkm
          exact lt_of_le_of_lt hle hrm.2
        have hnext := hstrict k hkm hxk
        have hnextlower : f xbar ≤ f (x (k + 1)) := hf_lower _
        simpa [d, r, Nat.sub_add_cancel hk1] using ext_thm_3_kl_step ha hb htheta_conc htheta_eq htheta_diff
          hdec herr hKL hk1 (hball hxk) (hrpos' k) hupper hnextlower hnext
      have hsum := ext_thm_3_kl_interval d r theta (b / (2 * a)) hm hn hc
        (fun k => by dsimp [d]; positivity) hthetaIcc hstepIco
      linarith [show 0 ≤ d (n - 1) by dsimp [d]; positivity]
    have htail : Summable (fun j => d (m + j)) := by
      refine summable_of_sum_range_le (c := 2 * (b / (2 * a)) * theta (r m) + d (m - 1))
        (fun j => by dsimp [d]; positivity) ?_
      intro n
      simpa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] using
        htail_bound (m + n) (Nat.le_add_right _ _)
    have hsumd : Summable d :=
      (summable_nat_add_iff m).mp (by simpa [Nat.add_comm] using htail)
    have hdist : Summable (fun k => dist (x k) (x (k + 1))) := by
      simpa [d, dist_eq_norm, norm_sub_rev] using hsumd
    obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
    have hlim_eq : xLim = xbar :=
      tendsto_nhds_unique (hxLim.comp (StrictMono.tendsto_atTop hkj)) hxsub
    refine ⟨xLim, hxLim, ?_, hsumd⟩
    simpa [hlim_eq] using hcrit

/-- The KL convergence conclusion for a fixed-step sequence with a convergent
    subsequence satisfying H3. -/
theorem ext_thm_3_generic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (x : ℕ → H) (s : ℝ)
    (hkl : HasKLProperty f grad) (hgrad_cont : Continuous grad)
    (_hiter : ∀ k, x (k + 1) = x k - s • grad (x k))
    (hdecrease : ∃ a : ℝ, 0 < a ∧ ∀ k, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k))
    (herror : ∃ b : ℝ, 0 < b ∧ ∀ k, ‖grad (x (k + 1))‖ ≤ b * ‖x (k + 1) - x k‖)
    (hbounded : ∃ xbar : H, ∃ (kj : ℕ → ℕ),
      StrictMono kj ∧ Filter.Tendsto (x ∘ kj) Filter.atTop (nhds xbar) ∧
      Filter.Tendsto (f ∘ x ∘ kj) Filter.atTop (nhds (f xbar))) :
    ∃ xLim : H, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ IsCriticalPoint grad xLim := by
  obtain ⟨xLim, hlim, hcrit, _⟩ :=
    kl_descent_finite_length_local f grad x hkl hgrad_cont hdecrease herror hbounded
  exact ⟨xLim, hlim, hcrit⟩

/-- A bounded exact gradient descent sequence satisfying H1 and H2 has finite
    length and converges to a critical point. This is the smooth H1–H3 argument
    used in Attouch–Bolte–Svaiter (2013), Theorems 2.9 and 3.2. -/
theorem ext_thm_3 (N : ℕ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (grad : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (x : ℕ → EuclideanSpace ℝ (Fin N)) (s : ℕ → ℝ)
    (hkl : HasKLProperty f grad) (hgrad_cont : Continuous grad)
    (_hstep : ∀ k, 0 < s k) (_hiter : ∀ k, x (k + 1) = x k - s k • grad (x k))
    (hdecrease : ∃ a : ℝ, 0 < a ∧ ∀ k, f (x (k + 1)) + a * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x k))
    (herror : ∃ b : ℝ, 0 < b ∧ ∀ k, ‖grad (x (k + 1))‖ ≤ b * ‖x (k + 1) - x k‖)
    (hbounded : Bornology.IsBounded (Set.range x)) :
    ∃ xLim, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
      AttouchAdlyLe2023.IsCriticalPoint f xLim ∧ Summable (fun k => ‖x (k + 1) - x k‖) := by
  obtain ⟨xbar, _, kj, hkj, hxsub⟩ :=
    hbounded.isCompact_closure.tendsto_subseq (fun k => subset_closure (Set.mem_range_self k))
  have hfsub : Filter.Tendsto (f ∘ x ∘ kj) Filter.atTop (nhds (f xbar)) :=
    (hkl.1.continuous.tendsto xbar).comp hxsub
  obtain ⟨xLim, hlim, hcrit, hsum⟩ := kl_descent_finite_length_local f grad x hkl hgrad_cont
    hdecrease herror ⟨xbar, kj, hkj, hxsub, hfsub⟩
  refine ⟨xLim, hlim, ?_, hsum⟩
  change grad xLim = 0 at hcrit
  rw [AttouchAdlyLe2023.IsCriticalPoint, hasGradientAt_iff_hasFDerivAt]
  convert (hkl.1 xLim).hasFDerivAt using 1
  ext v
  simpa [hcrit] using (hkl.2.1 xLim v).symm
