import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.algo_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.prop_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.prop_4

/- The two estimates below are the analytic split used in the paper.  Keeping
   them independent of the IFB data makes the high- and low-exponent branches
   use the correct endpoint of the interval. -/
private theorem ifb_rpow_increment_right {r t : ℝ} (ht : 1 ≤ t) (hr : 1 / 2 ≤ r) :
    (t + 1) ^ (2 * r) - t ^ (2 * r) ≤ 2 * r * (t + 1) ^ (2 * r - 1) := by
  let f : ℝ → ℝ := fun u => u ^ (2 * r)
  let D : Set ℝ := Set.Icc t (t + 1)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 ≤ 2 * r := by linarith
  have he0 : 0 ≤ 2 * r - 1 := by linarith
  have hDconv : Convex ℝ D := convex_Icc _ _
  have hfcont : ContinuousOn f D := by
    intro u hu
    exact (Real.continuousAt_rpow_const u (2 * r) (Or.inl (by
      have hu0 : t ≤ u := hu.1
      linarith))).continuousWithinAt
  have hfdiff : DifferentiableOn ℝ f (interior D) := by
    intro u hu
    have hu' : u ∈ Set.Ioo t (t + 1) := by simpa [D, interior_Icc] using hu
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu'.1]))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ u ∈ interior D, deriv f u ≤ 2 * r * (t + 1) ^ (2 * r - 1) := by
    intro u hu
    have huI : u ∈ D := interior_subset hu
    have hu_le : u ≤ t + 1 := huI.2
    have hu_pos : 0 < u := lt_of_lt_of_le ht0 huI.1
    rw [show deriv f u = 2 * r * u ^ (2 * r - 1) by
      simp [f, Real.deriv_rpow_const]]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le hu_le he0) hp0
  have hmain := hDconv.image_sub_le_mul_sub_of_deriv_le hfcont hfdiff hderiv t
    (by simp [D]) (t + 1) (by simp [D]) (by linarith)
  simpa [f] using hmain

private theorem ifb_rpow_increment_left {r t : ℝ} (ht : 1 ≤ t) (hr0 : 0 < r)
    (hr : r ≤ 1 / 2) :
    (t + 1) ^ (2 * r) - t ^ (2 * r) ≤ 2 * r * t ^ (2 * r - 1) := by
  let f : ℝ → ℝ := fun u => u ^ (2 * r)
  let D : Set ℝ := Set.Icc t (t + 1)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : 0 ≤ 2 * r := by linarith
  have he0 : 2 * r - 1 ≤ 0 := by linarith
  have hDconv : Convex ℝ D := convex_Icc _ _
  have hfcont : ContinuousOn f D := by
    intro u hu
    exact (Real.continuousAt_rpow_const u (2 * r) (Or.inl (by
      have hu0 : t ≤ u := hu.1
      linarith))).continuousWithinAt
  have hfdiff : DifferentiableOn ℝ f (interior D) := by
    intro u hu
    have hu' : u ∈ Set.Ioo t (t + 1) := by simpa [D, interior_Icc] using hu
    exact (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hu'.1]))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ u ∈ interior D, deriv f u ≤ 2 * r * t ^ (2 * r - 1) := by
    intro u hu
    have huI : u ∈ D := interior_subset hu
    have hu_ge : t ≤ u := huI.1
    rw [show deriv f u = 2 * r * u ^ (2 * r - 1) by
      simp [f, Real.deriv_rpow_const]]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht0 hu_ge he0) hp0
  have hmain := hDconv.image_sub_le_mul_sub_of_deriv_le hfcont hfdiff hderiv t
    (by simp [D]) (t + 1) (by simp [D]) (by linarith)
  simpa [f] using hmain

/- These filter-to-order bridges are deliberately kept next to the power
   increment estimates.  The weighted Lyapunov coefficients below have strict
   limiting signs, and the recurrence needs actual natural-index inequalities
   rather than an informal asymptotic sign assertion. -/
private theorem ifb_eventually_nonneg_of_tendsto_pos {f : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hlim : Filter.Tendsto f Filter.atTop (nhds c)) :
    ∀ᶠ n in Filter.atTop, 0 ≤ f n := by
  filter_upwards [hlim.eventually (eventually_gt_nhds hc)] with n hn
  exact hn.le

private theorem ifb_eventually_nonpos_of_tendsto_neg {f : ℕ → ℝ} {c : ℝ}
    (hc : c < 0) (hlim : Filter.Tendsto f Filter.atTop (nhds c)) :
    ∀ᶠ n in Filter.atTop, f n ≤ 0 := by
  filter_upwards [hlim.eventually (eventually_lt_nhds hc)] with n hn
  exact hn.le

private theorem ifb_nat_eventually_to_threshold {Q : ℕ → Prop}
    (hQ : ∀ᶠ n in Filter.atTop, Q n) : ∃ N, ∀ n, N ≤ n → Q n :=
  Filter.eventually_atTop.1 hQ

/-- The first-order normalization used for the power coefficients in the
    weighted IFB energy.  This is deliberately stated on natural indices so
    that the eventual-sign arguments below can be converted directly into a
    concrete threshold. -/
private theorem ifb_rpow_normalized_slope_limit (q : ℝ) :
    Filter.Tendsto
      (fun k : ℕ => (k : ℝ) * (((1 + (k : ℝ)⁻¹) ^ q - 1)))
      Filter.atTop (nhds q) := by
  have hd :=
    (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := q)
      (Or.inl one_ne_zero)).tendsto_slope_zero
  have hd' : Filter.Tendsto (fun u : ℝ => u⁻¹ * ((1 + u) ^ q - 1))
      (nhdsWithin 0 {0}ᶜ) (nhds q) := by
    convert hd using 1 <;> simp [smul_eq_mul]
  have hto : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop
      (nhdsWithin 0 {0}ᶜ) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0))
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with k hk
      simp [ne_of_gt (by exact_mod_cast hk : 0 < (k : ℝ))]
  have h := hd'.comp hto
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [Function.comp_apply]
  rw [inv_inv]

/-- The normalized coefficient occurring in the choice of
    `xi` tends to its strictly positive margin. -/
private theorem ifb_high_xi_normalized_limit (r b alpha : ℝ) :
    Filter.Tendsto (fun k : ℕ =>
      -2 * b * (1 + (k : ℝ)⁻¹) ^ (2 * r - 2) -
        (k : ℝ) * ((1 + (k : ℝ)⁻¹) ^ (2 * r - 1) - 1) +
          alpha * (1 + (k : ℝ)⁻¹) ^ (2 * r - 1))
      Filter.atTop (nhds (alpha - 2 * b - 2 * r + 1)) := by
  have hu : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0))
  have hone (q : ℝ) : Filter.Tendsto
      (fun k : ℕ => (1 + (k : ℝ)⁻¹) ^ q) Filter.atTop (nhds 1) := by
    have hc : ContinuousAt (fun u : ℝ => (1 + u) ^ q) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    convert hc.tendsto.comp hu using 1 <;> norm_num
  have hleft := (hone (2 * r - 2)).const_mul (-2 * b)
  have hslope := ifb_rpow_normalized_slope_limit (2 * r - 1)
  have hlast := (hone (2 * r - 1)).const_mul alpha
  convert (hleft.sub hslope).add hlast using 1 <;> ring_nf

/- The following concrete coefficients are kept outside the main theorem so
   that their defining cancellations can be checked independently of the
   Hilbert-space part of the argument.  `ifbHighXi` is deliberately total at
   zero; only its values at successors are used in the weighted recurrence. -/
private noncomputable def ifbHighLam (r b s : ℝ) (k : ℕ) : ℝ :=
  2 * b * s ^ ((r - 1) / 2) * (k : ℝ) ^ (r - 1)

private noncomputable def ifbHighXi (r b alpha s : ℝ) (k : ℕ) : ℝ :=
  -(ifbHighLam r b s k) ^ 2 - s ^ ((r - 1) / 2) *
    ((1 - alpha / ((k : ℝ) - 1)) * ifbHighLam r b s k * (k : ℝ) ^ r -
      ifbHighLam r b s (k - 1) * (k - 1 : ℝ) ^ r)

/-- Exact first-order normalization of the anchor coefficient.
    This is the algebraic bridge between the concrete coefficient and the
    slope limit proved above. -/
private theorem ifb_high_xi_normalized_formula (r b alpha s : ℝ)
    (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    ifbHighXi r b alpha s (k + 1) =
      2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 2) *
        (-2 * b * (1 + (k : ℝ)⁻¹) ^ (2 * r - 2) -
          (k : ℝ) * ((1 + (k : ℝ)⁻¹) ^ (2 * r - 1) - 1) +
          alpha * (1 + (k : ℝ)⁻¹) ^ (2 * r - 1)) := by
  have hk0 : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1 : 0 < (k + 1 : ℝ) := by positivity
  have hsucc : (k + 1 : ℝ) = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
    field_simp [hk0.ne']
  have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
  have hs_pow : s ^ ((r - 1) / 2) * s ^ ((r - 1) / 2) = s ^ (r - 1) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hk1_pow (q : ℝ) : (k + 1 : ℝ) ^ q =
      (k : ℝ) ^ q * (1 + (k : ℝ)⁻¹) ^ q := by
    rw [hsucc, Real.mul_rpow hk0.le (by positivity)]
  have hs_sq : (s ^ ((r - 1) / 2)) ^ (2 : ℕ) = s ^ (r - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    ring
  have hk1_sq : ((k + 1 : ℝ) ^ (r - 1)) ^ (2 : ℕ) =
      (k + 1 : ℝ) ^ (2 * r - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk1.le]
    congr 1
    ring
  have hk_pair : (k : ℝ) ^ (r - 1) * (k : ℝ) ^ r =
      (k : ℝ) ^ (2 * r - 1) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have hk1_pair : (k + 1 : ℝ) ^ (r - 1) * (k + 1 : ℝ) ^ r =
      (k + 1 : ℝ) ^ (2 * r - 1) := by
    rw [← Real.rpow_add hk1]
    congr 1
    ring
  unfold ifbHighXi ifbHighLam
  push_cast
  rw [mul_pow]
  rw [show (2 * b * s ^ ((r - 1) / 2)) ^ (2 : ℕ) =
      (2 * b) ^ (2 : ℕ) * (s ^ ((r - 1) / 2)) ^ (2 : ℕ) by ring,
    hs_sq, hk1_sq]
  rw [mul_sub]
  rw [show s ^ ((r - 1) / 2) *
        ((1 - alpha / ((k : ℝ) + 1 - 1)) *
          (2 * b * s ^ ((r - 1) / 2) * (k + 1 : ℝ) ^ (r - 1)) *
            (k + 1 : ℝ) ^ r) =
      (1 - alpha / ((k : ℝ) + 1 - 1)) * 2 * b *
        (s ^ ((r - 1) / 2) * s ^ ((r - 1) / 2)) *
          ((k + 1 : ℝ) ^ (r - 1) * (k + 1 : ℝ) ^ r) by ring,
    hs_pow, hk1_pair]
  rw [show s ^ ((r - 1) / 2) *
        (2 * b * s ^ ((r - 1) / 2) * (k : ℝ) ^ (r - 1) *
          ((k : ℝ) + 1 - 1) ^ r) =
      2 * b * (s ^ ((r - 1) / 2) * s ^ ((r - 1) / 2)) *
        ((k : ℝ) ^ (r - 1) * ((k : ℝ) + 1 - 1) ^ r) by ring,
    hs_pow, hsub, hk_pair]
  rw [hk1_pow (2 * r - 2), hk1_pow (2 * r - 1)]
  have hk_factor : (k : ℝ) ^ (2 * r - 1) =
      (k : ℝ) * (k : ℝ) ^ (2 * r - 2) := by
    calc
      (k : ℝ) ^ (2 * r - 1) = (k : ℝ) ^ (1 + (2 * r - 2)) := by
        congr 1
        ring
      _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (2 * r - 2) :=
        Real.rpow_add hk0 _ _
      _ = (k : ℝ) * (k : ℝ) ^ (2 * r - 2) := by rw [Real.rpow_one]
  rw [hk_factor]
  field_simp [hk0.ne']
  ring

/-- The exact anchor coefficient, divided by its positive normalization,
    has the scalar limit used to obtain the eventual sign of `xi`. -/
private theorem ifb_high_xi_limit (r b alpha s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    Filter.Tendsto (fun k : ℕ =>
      ifbHighXi r b alpha s (k + 1) /
        (2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 2)))
      Filter.atTop (nhds (alpha - 2 * b - 2 * r + 1)) := by
  apply (ifb_high_xi_normalized_limit r b alpha).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with k hk
  have hk1 : 1 ≤ k := Nat.succ_le_iff.mpr hk
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnorm_ne : 2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hs _).ne')
      (Real.rpow_pos_of_pos hk_pos _).ne'
  rw [ifb_high_xi_normalized_formula r b alpha s hs hk1]
  field_simp [hnorm_ne]

private theorem ifb_high_xi_eventually_nonneg (r b alpha s : ℝ)
    (hb : 0 < b) (hs : 0 < s) (hmargin : 0 < alpha - 2 * b - 2 * r + 1) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 ≤ ifbHighXi r b alpha s (k + 1) := by
  obtain ⟨N, hN⟩ := ifb_nat_eventually_to_threshold
    (ifb_eventually_nonneg_of_tendsto_pos hmargin (ifb_high_xi_limit r b alpha s hb hs))
  refine ⟨max 1 N, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkN : N ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hnorm_pos : 0 < 2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 2) := by
    positivity
  have hnormalized : 0 ≤ ifbHighXi r b alpha s (k + 1) /
      (2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 2)) := hN k hkN
  have hmul := mul_nonneg hnormalized hnorm_pos.le
  rw [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
  exact hmul

/- The two residual coefficients left after the objective and anchor
   cancellations.  Keeping these as named scalar functions is important: the
   eventual-sign argument below must be about the actual coefficients in the
   energy difference, rather than about an informal asymptotic expression. -/
private noncomputable def ifbHighQ (r b alpha s : ℝ) (k : ℕ) : ℝ :=
  s ^ ((r - 1) / 2) * ifbHighLam r b s (k + 1) * (k + 1 : ℝ) ^ r -
    ((1 - (1 - alpha / (k : ℝ)) ^ 2) / (2 * s)) *
      s ^ r * (k : ℝ) ^ (2 * r) +
    b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1)

private noncomputable def ifbHighG (r b alpha s : ℝ) (k : ℕ) : ℝ :=
  ifbHighLam r b s (k + 1) ^ 2 + ifbHighXi r b alpha s (k + 1) -
    (ifbHighLam r b s k ^ 2 + ifbHighXi r b alpha s k)

private theorem ifb_high_anchor_cancellation (r b alpha s : ℝ) (k : ℕ) :
    (ifbHighLam r b s (k + 1)) ^ 2 + ifbHighXi r b alpha s (k + 1) +
      s ^ ((r - 1) / 2) *
        ((1 - alpha / (k : ℝ)) * ifbHighLam r b s (k + 1) *
            (k + 1 : ℝ) ^ r - ifbHighLam r b s k * (k : ℝ) ^ r) = 0 := by
  simp [ifbHighXi]
  ring

private theorem ifb_high_objective_cancellation (r b s : ℝ) (hs : 0 < s)
    (k : ℕ) :
    2 * b * s ^ r * (k + 1 : ℝ) ^ (2 * r - 1) -
      s ^ ((r + 1) / 2) * ifbHighLam r b s (k + 1) * (k + 1 : ℝ) ^ r = 0 := by
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have hs_pow : s ^ ((r + 1) / 2) * s ^ ((r - 1) / 2) = s ^ r := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hk_pow : (k + 1 : ℝ) ^ (r - 1) * (k + 1 : ℝ) ^ r =
      (k + 1 : ℝ) ^ (2 * r - 1) := by
    rw [← Real.rpow_add hk]
    congr 1
    ring
  unfold ifbHighLam
  norm_num only [Nat.cast_add, Nat.cast_one]
  calc
    2 * b * s ^ r * (k + 1 : ℝ) ^ (2 * r - 1) -
        s ^ ((r + 1) / 2) * (2 * b * s ^ ((r - 1) / 2) *
          (k + 1 : ℝ) ^ (r - 1)) * (k + 1 : ℝ) ^ r =
        2 * b * (s ^ r * (k + 1 : ℝ) ^ (2 * r - 1) -
          (s ^ ((r + 1) / 2) * s ^ ((r - 1) / 2)) *
            ((k + 1 : ℝ) ^ (r - 1) * (k + 1 : ℝ) ^ r)) := by ring
    _ = 0 := by rw [hs_pow, hk_pow]; ring

private theorem ifb_high_lam_normalization (r b s : ℝ) (hs : 0 < s)
    {k : ℕ} (hk : 1 ≤ k) :
    s ^ ((r - 1) / 2) * (k : ℝ) ^ r * ifbHighLam r b s k =
      2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) := by
  have hk_pos : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hs_pow : s ^ ((r - 1) / 2) * s ^ ((r - 1) / 2) = s ^ (r - 1) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hk_pow : (k : ℝ) ^ r * (k : ℝ) ^ (r - 1) =
      (k : ℝ) ^ (2 * r - 1) := by
    rw [← Real.rpow_add hk_pos]
    congr 1
    ring
  unfold ifbHighLam
  calc
    s ^ ((r - 1) / 2) * (k : ℝ) ^ r *
        (2 * b * s ^ ((r - 1) / 2) * (k : ℝ) ^ (r - 1)) =
      2 * b * (s ^ ((r - 1) / 2) * s ^ ((r - 1) / 2)) *
        ((k : ℝ) ^ r * (k : ℝ) ^ (r - 1)) := by ring
    _ = 2 * b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) := by
      rw [hs_pow, hk_pow]

private noncomputable def ifbRealAnchor {H : Type*} [NormedAddCommGroup H]
    (x : ℤ → H) (z : H) (k : ℤ) : ℝ := ‖x k - z‖ ^ 2 / 2

private noncomputable def ifbRealW {H : Type*} [NormedAddCommGroup H]
    (Theta : H → ℝ) (thetaMin s : ℝ) (x : ℤ → H) (k : ℤ) : ℝ :=
  Theta (x k) - thetaMin + (1 / (2 * s)) * ‖x k - x (k - 1)‖ ^ 2

private noncomputable def ifbRealLyapunov {H : Type*} [NormedAddCommGroup H]
    (Theta : H → ℝ) (thetaMin s r : ℝ) (x : ℤ → H)
    (z : H) (lam xi : ℤ → ℝ) (k : ℤ) : ℝ :=
  s ^ r * (k : ℝ) ^ (2 * r) * ifbRealW Theta thetaMin s x k +
    s ^ ((r - 1) / 2) * lam k * (k : ℝ) ^ r *
      (ifbRealAnchor x z k - ifbRealAnchor x z (k - 1)) +
    (lam k ^ 2 + xi k) * ((1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)

/-- The Lyapunov lower bound after removing the velocity telescoper used in
    the subcritical argument.  Unlike the uncorrected bound, no sign condition
    on `lam` is needed: the mixed term is absorbed by a square. -/
private theorem ifb_corrected_energy_lower_bound (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Theta : H → ℝ) (thetaMin s r m : ℝ) (x : ℤ → H)
    (z : H) (lam xi : ℤ → ℝ) (k : ℤ) (hs : 0 < s) (hk : 0 < (k : ℝ))
    (hxi : 0 ≤ xi k)
    (hlam_id : s ^ ((r - 1) / 2) * (k : ℝ) ^ r * lam k =
      2 * m * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1)) :
    s ^ r * (k : ℝ) ^ (2 * r) * (Theta (x k) - thetaMin) ≤
      ifbRealLyapunov Theta thetaMin s r x z lam xi k -
        m * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) * ‖x k - x (k - 1)‖ ^ 2 := by
  let a : ℝ := s ^ ((r - 1) / 2) * (k : ℝ) ^ r
  let v : H := x k - x (k - 1)
  let b : H := x (k - 1) - z
  have ha_pos : 0 < a := by
    dsimp [a]
    exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos hk _)
  have ha_nonneg : 0 ≤ a := ha_pos.le
  have hkin : s ^ r * (k : ℝ) ^ (2 * r) * (1 / (2 * s)) =
      (1 / 2 : ℝ) * a ^ 2 := by
    dsimp [a]
    have hs_pow : (s ^ ((r - 1) / 2)) ^ (2 : ℕ) = s ^ (r - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
      congr 1
      ring
    have hk_pow : ((k : ℝ) ^ r) ^ (2 : ℕ) = (k : ℝ) ^ (2 * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
      congr 1
      ring
    rw [mul_pow, hs_pow, hk_pow, Real.rpow_sub hs, Real.rpow_one]
    field_simp [hs.ne']
  have hanchor : ifbRealAnchor x z k - ifbRealAnchor x z (k - 1) =
      inner ℝ v b + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    have hxz : x k - z = b + v := by
      dsimp [b, v]
      abel
    unfold ifbRealAnchor
    rw [hxz, norm_add_sq_real]
    rw [real_inner_comm]
    ring
  have hexcess :
      ifbRealLyapunov Theta thetaMin s r x z lam xi k -
          m * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) * ‖v‖ ^ 2 -
          s ^ r * (k : ℝ) ^ (2 * r) * (Theta (x k) - thetaMin) =
        (1 / 2 : ℝ) * ‖(lam k) • b + a • v‖ ^ 2 +
          (xi k / 2) * ‖b‖ ^ 2 := by
    unfold ifbRealLyapunov ifbRealW
    change
      s ^ r * (k : ℝ) ^ (2 * r) *
          (Theta (x k) - thetaMin + (1 / (2 * s)) * ‖v‖ ^ 2) +
        s ^ ((r - 1) / 2) * lam k * (k : ℝ) ^ r *
          (ifbRealAnchor x z k - ifbRealAnchor x z (k - 1)) +
        (lam k ^ 2 + xi k) * ((1 / 2 : ℝ) * ‖b‖ ^ 2) -
        m * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) * ‖v‖ ^ 2 -
        s ^ r * (k : ℝ) ^ (2 * r) * (Theta (x k) - thetaMin) =
      (1 / 2 : ℝ) * ‖(lam k) • b + a • v‖ ^ 2 +
        (xi k / 2) * ‖b‖ ^ 2
    rw [hanchor, norm_add_sq_real]
    simp only [norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs]
    rw [abs_of_nonneg ha_nonneg]
    rw [show (|lam k| * ‖b‖) ^ 2 = (lam k) ^ 2 * ‖b‖ ^ 2 by
      rw [mul_pow, sq_abs]]
    rw [real_inner_comm]
    dsimp [a] at hkin hlam_id ⊢
    linear_combination ‖v‖ ^ 2 * hkin + (‖v‖ ^ 2 / 2) * hlam_id
  have hsquare : 0 ≤ (1 / 2 : ℝ) * ‖(lam k) • b + a • v‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  have hxi_term : 0 ≤ (xi k / 2) * ‖b‖ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hnonneg : 0 ≤ ifbRealLyapunov Theta thetaMin s r x z lam xi k -
      m * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) * ‖v‖ ^ 2 -
      s ^ r * (k : ℝ) ^ (2 * r) * (Theta (x k) - thetaMin) := by
    rw [hexcess]
    exact add_nonneg hsquare hxi_term
  linarith

private theorem ifb_one_add_rpow_inv_limit (q : ℝ) :
    Filter.Tendsto (fun k : ℕ => (1 + (k : ℝ)⁻¹) ^ q) Filter.atTop (nhds 1) := by
  have hu : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0))
  have hc : ContinuousAt (fun u : ℝ => (1 + u) ^ q) 0 :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
  simpa [Function.comp_def] using hc.tendsto.comp hu

private theorem ifb_rpow_succ_factor {t : ℝ} (ht : 0 < t) (q : ℝ) :
    (t + 1) ^ q = t ^ q * (1 + t⁻¹) ^ q := by
  nth_rw 1 [show t + 1 = t * (1 + t⁻¹) by field_simp [ht.ne']]
  rw [Real.mul_rpow ht.le (by positivity)]

private theorem ifb_rpow_step_factor {t : ℝ} (ht : 0 < t) (q : ℝ) :
    t ^ q = t ^ (q - 1) * t := by
  simpa only [sub_add_cancel, Real.rpow_one] using Real.rpow_add ht (q - 1) 1

/-- Continuous interpolation of the coefficient multiplying the anchor. -/
private noncomputable def ifbAnchorCoefficient (alpha q t : ℝ) : ℝ :=
  t ^ q - (1 - alpha / t) * (t + 1) ^ q

private theorem ifb_anchor_coef_formula {t : ℝ} (ht : 0 < t) (alpha q : ℝ) :
    ifbAnchorCoefficient alpha q t =
      t ^ (q - 1) * (alpha * (1 + t⁻¹) ^ q - t * ((1 + t⁻¹) ^ q - 1)) := by
  rw [ifbAnchorCoefficient, ifb_rpow_succ_factor ht,
    ifb_rpow_step_factor ht q]
  field_simp [ht.ne']
  <;> ring

private theorem ifb_anchor_coefficient_antitone (alpha q : ℝ) (hq : q < 1)
    (haq : q < alpha) :
    ∃ N : ℝ, 1 ≤ N ∧ AntitoneOn (ifbAnchorCoefficient alpha q) (Set.Ici N) := by
  let R : ℝ → ℝ := fun t => 1 + t⁻¹
  let D : ℝ → ℝ := fun t =>
    -q * (t * (R t ^ (q - 1) - 1)) - alpha * R t ^ q + alpha * q * R t ^ (q - 1)
  have hu : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    simp [ht.ne']
  have hR (e : ℝ) : Filter.Tendsto (fun t : ℝ => R t ^ e) Filter.atTop (nhds 1) := by
    have hc : ContinuousAt (fun u : ℝ => (1 + u) ^ e) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa [R, Function.comp_def] using hc.tendsto.comp
      (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0))
  have hS : Filter.Tendsto (fun t : ℝ => t * (R t ^ (q - 1) - 1))
      Filter.atTop (nhds (q - 1)) := by
    have hd := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := q - 1)
      (Or.inl one_ne_zero)).tendsto_slope_zero
    have hd' : Filter.Tendsto (fun u : ℝ => u⁻¹ * ((1 + u) ^ (q - 1) - 1))
        (nhdsWithin 0 {0}ᶜ) (nhds (q - 1)) := by
      convert hd using 1 <;> simp [smul_eq_mul]
    simpa [R, Function.comp_def] using hd'.comp hu
  have hlim : Filter.Tendsto D Filter.atTop (nhds ((q - 1) * (alpha - q))) := by
    convert ((hS.const_mul (-q)).sub ((hR q).const_mul alpha)).add
      ((hR (q - 1)).const_mul (alpha * q)) using 1 <;> simp [D] <;> ring
  have hev := hlim.eventually (eventually_lt_nhds
    (mul_neg_of_neg_of_pos (sub_neg.mpr hq) (sub_pos.mpr haq)))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  have hdiff (t : ℝ) (ht0 : 0 < t) : HasDerivAt (ifbAnchorCoefficient alpha q)
      (q * t ^ (q - 1) - q * (t + 1) ^ (q - 1) -
        alpha / t ^ 2 * (t + 1) ^ q +
        alpha / t * q * (t + 1) ^ (q - 1)) t := by
    have ht1 : 0 < t + 1 := by linarith
    have hp := Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0.ne')
    have hs := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht1.ne')).comp t
      ((hasDerivAt_id t).add_const (1 : ℝ))
    have ha := (hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_const t alpha).div (hasDerivAt_id t) ht0.ne')
    convert hp.sub (ha.mul hs) using 1 <;> simp [ifbAnchorCoefficient, id] <;> ring
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have ht1 : 0 < t + 1 := by linarith
    exact ((Real.continuousAt_rpow_const t q (Or.inl ht0.ne')).sub
      ((continuousAt_const.sub (continuousAt_const.div continuousAt_id ht0.ne')).mul
        ((continuousAt_id.add continuousAt_const).rpow_const
          (Or.inl ht1.ne')))).continuousWithinAt
  · intro t ht
    have htM : max 1 M ≤ t := interior_subset ht
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans htM)
    exact (hdiff t ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    have htM : max 1 M ≤ t := interior_subset ht
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans htM)
    have hder : deriv (ifbAnchorCoefficient alpha q) t = t ^ (q - 2) * D t := by
      rw [(hdiff t ht0).deriv, ifb_rpow_succ_factor ht0 q, ifb_rpow_succ_factor ht0 (q - 1),
        ifb_rpow_step_factor ht0 q, ifb_rpow_step_factor ht0 (q - 1),
        show q - 1 - 1 = q - 2 by ring]
      dsimp [D, R]
      field_simp [ht0.ne']
      <;> ring
    rw [hder]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht0.le _)
      (hM t ((le_max_right _ _).trans htM)).le


private theorem ifb_eventual_increment (r b : ℝ) (hrb : r < b) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (k + 1 : ℝ) ^ (2 * r) - (k : ℝ) ^ (2 * r) ≤
        2 * b * (k + 1 : ℝ) ^ (2 * r - 1) := by
  have h := (ifb_rpow_normalized_slope_limit (2 * r)).sub
    ((ifb_one_add_rpow_inv_limit (2 * r - 1)).const_mul (2 * b))
  have hm : 2 * r - 2 * b * 1 < 0 := by linarith
  filter_upwards [ifb_eventually_nonpos_of_tendsto_neg hm h,
    Filter.eventually_gt_atTop (0 : ℕ)] with k hk hk0
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk0
  rw [ifb_rpow_succ_factor hkpos (2 * r), ifb_rpow_succ_factor hkpos (2 * r - 1)]
  nth_rw 1 2 [ifb_rpow_step_factor hkpos (2 * r)]
  have hmul := mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg hkpos.le (2 * r - 1)) hk
  change (k : ℝ) ^ (2 * r - 1) *
    ((k : ℝ) * ((1 + (k : ℝ)⁻¹) ^ (2 * r) - 1) -
      2 * b * (1 + (k : ℝ)⁻¹) ^ (2 * r - 1)) ≤ 0 at hmul
  linarith only [hmul]

private theorem ifb_eventual_kinetic (r b alpha s : ℝ) (hs : 0 < s)
    (hba : 3 * b < alpha) :
    ∀ᶠ k : ℕ in Filter.atTop, ifbHighQ r b alpha s k ≤ 0 := by
  have hinv : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    simpa [one_div] using (tendsto_one_div_atTop_nhds_zero_nat :
      Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0))
  have hl := (((ifb_one_add_rpow_inv_limit (2 * r - 1)).const_mul (2 * b)).add
    (tendsto_const_nhds (x := b))).sub
    ((tendsto_const_nhds (x := alpha)).sub (hinv.const_mul (alpha ^ 2 / 2)))
  have hm : 2 * b * 1 + b - (alpha - alpha ^ 2 / 2 * 0) < 0 := by linarith
  filter_upwards [ifb_eventually_nonpos_of_tendsto_neg hm hl,
    Filter.eventually_gt_atTop (0 : ℕ)] with k hk hk0
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk0
  have hnorm := ifb_high_lam_normalization r b s hs (k := k + 1) (by omega)
  push_cast at hnorm
  unfold ifbHighQ
  rw [show s ^ ((r - 1) / 2) * ifbHighLam r b s (k + 1) * (k + 1 : ℝ) ^ r =
      2 * b * s ^ (r - 1) * (k + 1 : ℝ) ^ (2 * r - 1) by
    rw [mul_right_comm]; exact hnorm]
  rw [ifb_rpow_succ_factor hkpos, ifb_rpow_step_factor hkpos (2 * r)]
  have hs' : s ^ r = s ^ (r - 1) * s := ifb_rpow_step_factor hs r
  rw [hs']
  change 2 * b * (1 + (k : ℝ)⁻¹) ^ (2 * r - 1) + b -
    (alpha - alpha ^ 2 / 2 * (k : ℝ)⁻¹) ≤ 0 at hk
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.rpow_nonneg hs.le (r - 1)) (Real.rpow_nonneg hkpos.le (2 * r - 1))) hk
  convert hh using 1 <;> field_simp [hs.ne', hkpos.ne'] <;> ring

private theorem ifb_eventual_anchor (r b alpha s : ℝ) (hs : 0 < s) (hb : 0 < b)
    (hr : r < 1) (ha : 2 * r - 1 < alpha) :
    ∀ᶠ k : ℕ in Filter.atTop, ifbHighG r b alpha s k ≤ 0 := by
  obtain ⟨M, hM, hanti⟩ := ifb_anchor_coefficient_antitone alpha (2 * r - 1)
    (by linarith) ha
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hsum (k : ℕ) (hk : 1 ≤ k) :
      ifbHighLam r b s (k + 1) ^ 2 + ifbHighXi r b alpha s (k + 1) =
        2 * b * s ^ (r - 1) * ifbAnchorCoefficient alpha (2 * r - 1) (k : ℝ) := by
    have h := ifb_high_anchor_cancellation r b alpha s k
    have h1 := ifb_high_lam_normalization r b s hs hk
    have h2 := ifb_high_lam_normalization r b s hs (k := k + 1) (by omega)
    push_cast at h2
    rw [show s ^ ((r - 1) / 2) *
        ((1 - alpha / (k : ℝ)) * ifbHighLam r b s (k + 1) * (k + 1 : ℝ) ^ r -
          ifbHighLam r b s k * (k : ℝ) ^ r) =
        (1 - alpha / (k : ℝ)) *
          (s ^ ((r - 1) / 2) * (k + 1 : ℝ) ^ r * ifbHighLam r b s (k + 1)) -
          (s ^ ((r - 1) / 2) * (k : ℝ) ^ r * ifbHighLam r b s k) by ring,
      h1, h2] at h
    unfold ifbAnchorCoefficient
    linarith only [h]
  filter_upwards [Filter.eventually_ge_atTop (N + 2)] with k hk
  have hk1 : 1 ≤ k - 1 := by omega
  have hNk : (N : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ k - 1 by omega)
  have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hcomp := hanti (hN.le.trans hNk) ((hN.le.trans hNk).trans hle) hle
  have hp := hsum (k - 1) hk1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hp
  unfold ifbHighG
  rw [hsum k (by omega), hp]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hcomp (by positivity))

/-- Theorem 4.1: subcritical IFB objective-value rates on the finite tail. -/
theorem subcritical_ifb_value_rate (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) (alpha s : ℝ)
    (hyp : IFBHypothesis H P alpha s) (it : IFB H P alpha s) (p : ℝ)
    (ha3 : alpha ≤ 3) (hp : p < 2 * alpha / 3) :
    let gap : ℕ → ℝ := fun k => (P.objective (it.x k) - hyp.objective_inf).toReal
    (∀ k, 0 ≤ gap k) ∧ (∀ k : ℕ, 0 ≤ (k : ℝ)⁻¹ ^ p) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, gap k ≤ C * (k : ℝ)⁻¹ ^ p := by
  intro gap
  obtain ⟨z, hz⟩ := hyp.minimizers_nonempty
  have hzeq := (hyp.minimizer_spec z).mp hz
  have hbot (u : H) : P.objective u ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, P.Psi_proper.1 u⟩
  have hzfin : P.objective z ≠ ⊤ := by
    obtain ⟨u, hu⟩ := P.Psi_proper.2
    have hu' := ((ERealFunction.mem_dom_iff P.Psi u).mp hu).ne
    have hle := hyp.objective_inf_le u
    rw [← hzeq] at hle
    have huFin : P.objective u ≠ ⊤ := by
      change (P.Phi u : EReal) + P.Psi u ≠ ⊤
      rw [← EReal.coe_toReal hu' (P.Psi_proper.1 u), ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact fun he => huFin (top_unique (he ▸ hle))
  have hgap : ∀ k, 0 ≤ gap k := by
    intro k
    apply EReal.toReal_nonneg
    rw [← hzeq, ← EReal.coe_toReal hzfin (hbot z), sub_eq_add_neg, ← EReal.coe_neg]
    have h := add_le_add_right (hyp.objective_inf_le (it.x k))
      ((-(P.objective z).toReal : ℝ) : EReal)
    rw [← hzeq, ← EReal.coe_toReal hzfin (hbot z), ← EReal.coe_add] at h
    simpa [add_comm] using h
  have hdenom : ∀ k : ℕ, 0 ≤ (k : ℝ)⁻¹ ^ p := fun k =>
    Real.rpow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) _
  have hfinite (k : ℕ) (hk : 2 ≤ k) : P.objective (it.x k) ≠ ⊤ := by
    let j : ℕ+ := ⟨k - 1, by omega⟩
    have hj : (j : ℕ) + 1 = k := Nat.sub_add_cancel (by omega)
    let G := forwardBackwardOperator P s hyp.step_pos
    have hprox := (proximalMap_existsUnique P s hyp.step_pos
      (it.y j - s • P.gradPhi (it.y j))).unique
      (it.update j) (ifbProximalPoint_mem P s hyp.step_pos _)
    have hup : it.x k = it.y j - s • G (it.y j) := by
      rw [← hj, hprox]
      simp [G, forwardBackwardOperator, smul_smul, hyp.step_pos.ne', sub_sub_cancel]
    have hd := (forward_backward_descent_rule H P hyp).1 z (it.y j)
    change P.objective (it.y j - s • G (it.y j)) ≤ _ at hd
    rw [← hup, ← EReal.coe_toReal hzfin (hbot z), ← EReal.coe_add] at hd
    exact fun he => EReal.coe_ne_top _ (top_unique (he ▸ hd))
  let W : ℕ → ℝ := fun k => gap k + (1 / (2 * s)) * ‖it.x k - it.x (k - 1)‖ ^ 2
  have hW (k : ℕ) (hk : 2 ≤ k) :
      W (k + 1) - W k ≤
        -((1 - (1 - alpha / (k : ℝ)) ^ 2) / (2 * s)) *
          ‖it.x k - it.x (k - 1)‖ ^ 2 := by
    let j : ℕ+ := ⟨k, by omega⟩
    have hea := (ifb_discrete_energy_descent H P alpha s hyp it z hz).1 j
    simp only [discreteEnergy, PNat.add_coe, PNat.val_ofNat, ifbCoefficient] at hea
    change P.objective (it.x (k + 1)) - P.objective z + _ ≤
      P.objective (it.x k) - P.objective z + _ + _ at hea
    have hcoe (m : ℕ) (hm : 2 ≤ m) :
        (gap m : EReal) = P.objective (it.x m) - P.objective z := by
      dsimp [gap]
      rw [← hzeq, ← EReal.coe_toReal (hfinite m hm) (hbot _),
        ← EReal.coe_toReal hzfin (hbot z), ← EReal.coe_sub, EReal.toReal_coe]
    rw [← hcoe k hk, ← hcoe (k + 1) (by omega), ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hea
    change gap (k + 1) + 1 / (2 * s) * ‖it.x (k + 1) - it.x (k + 1 - 1)‖ ^ 2 ≤
      gap k + 1 / (2 * s) * ‖it.x k - it.x (k - 1)‖ ^ 2 +
        -((1 - (1 - alpha / (k : ℝ)) ^ 2) / (2 * s)) *
          ‖it.x k - it.x (k - 1)‖ ^ 2 at hea
    rw [Nat.add_sub_cancel] at hea
    dsimp [W]
    apply sub_le_iff_le_add.mpr
    simpa only [add_comm] using hea
  by_cases hp_nonpos : p ≤ 0
  · let N : ℕ := ⌈alpha⌉₊ + 2
    have hN2 : 2 ≤ N := by dsimp [N]; omega
    have haN : alpha ≤ (N : ℝ) := by
      apply (Nat.le_ceil alpha).trans
      exact_mod_cast (show ⌈alpha⌉₊ ≤ N by dsimp [N]; omega)
    have hstep (k : ℕ) (hk : N ≤ k) : W (k + 1) ≤ W k := by
      have hk2 := hN2.trans hk
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hak : alpha ≤ (k : ℝ) := haN.trans (by exact_mod_cast hk)
      have hlow : 0 ≤ 1 - alpha / (k : ℝ) :=
        sub_nonneg.mpr ((div_le_one₀ hkpos).2 hak)
      have hhigh : 1 - alpha / (k : ℝ) ≤ 1 :=
        sub_le_self _ (div_nonneg hyp.alpha_pos.le hkpos.le)
      have hsq : 0 ≤ 1 - (1 - alpha / (k : ℝ)) ^ 2 := by
        nlinarith [mul_nonneg hlow (sub_nonneg.mpr hhigh)]
      have hcoef := mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hsq (mul_nonneg zero_le_two hyp.step_pos.le)))
        (sq_nonneg ‖it.x k - it.x (k - 1)‖)
      exact sub_nonpos.mp ((hW k hk2).trans hcoef)
    have hbound (k : ℕ) (hk : N ≤ k) : W k ≤ W N :=
      Nat.le_induction le_rfl (fun n hn ih => (hstep n hn).trans ih) k hk
    let C := max 1 (W N)
    have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨hgap, hdenom, C, hC, N, ?_⟩
    intro k hk
    have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hkpos : 0 < (k : ℝ) := zero_lt_one.trans_le hk1
    have hdenom' : 1 ≤ (k : ℝ)⁻¹ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hkpos)
        ((inv_le_one₀ hkpos).mpr hk1) hp_nonpos
    calc
      gap k ≤ W k := le_add_of_nonneg_right (by positivity [hyp.step_pos])
      _ ≤ W N := hbound k hk
      _ ≤ C := le_max_right _ _
      _ ≤ C * (k : ℝ)⁻¹ ^ p := by simpa using mul_le_mul_of_nonneg_left hdenom' hC.le
  · have hp_pos : 0 < p := lt_of_not_ge hp_nonpos
    let r : ℝ := p / 2
    have hr0 : 0 < r := by
      dsimp [r]
      linarith
    have htwor : 2 * r = p := by
      dsimp [r]
      ring
    have h3r : 3 * r < alpha := by
      have ha := hyp.alpha_pos
      rw [← htwor] at hp
      nlinarith
    have hr1 : r < 1 := by
      nlinarith [h3r, ha3]
    -- The strict rate allows a larger multiplier without changing the power exponent.
    let b : ℝ := (r + alpha / 3) / 2
    have hrb : r < b := by dsimp [b]; linarith
    have hb : 0 < b := hr0.trans hrb
    have h3b : 3 * b < alpha := by dsimp [b]; linarith
    have hDlim : 0 < alpha - 2 * b - 2 * r + 1 := by linarith
    obtain ⟨Nxi, hxi⟩ :=
      ifb_high_xi_eventually_nonneg r b alpha s hb hyp.step_pos hDlim
    have hxi_tail : ∀ k : ℕ, Nxi ≤ k →
        0 ≤ ifbHighXi r b alpha s (k + 1) := by
      intro k hk
      exact hxi k hk
    have hxi_tail_at : ∀ k : ℕ, Nxi + 1 ≤ k →
        0 ≤ ifbHighXi r b alpha s k := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk
      have hkpred : Nxi ≤ k - 1 := by omega
      simpa [Nat.sub_add_cancel hk1] using hxi_tail (k - 1) hkpred
    have hcorrected_lower : ∀ k : ℕ, Nxi + 1 ≤ k →
        s ^ r * (k : ℝ) ^ (2 * r) *
            (gap k) ≤
          ifbRealLyapunov (fun u => (P.objective u - hyp.objective_inf).toReal)
              0 s r (fun j => it.x j.toNat) z
              (fun j => ifbHighLam r b s j.toNat)
              (fun j => ifbHighXi r b alpha s j.toNat) k -
            b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) *
              ‖it.x k - it.x (k - 1)‖ ^ 2 := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hk
      have hkpos : 0 < ((k : ℤ) : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
      have hxi_k : 0 ≤ ifbHighXi r b alpha s ((k : ℤ).toNat) := by
        simpa using hxi_tail_at k hk
      have hlam_k :
          s ^ ((r - 1) / 2) * ((k : ℤ) : ℝ) ^ r *
              ifbHighLam r b s ((k : ℤ).toNat) =
            2 * b * s ^ (r - 1) * ((k : ℤ) : ℝ) ^ (2 * r - 1) := by
        simpa using ifb_high_lam_normalization r b s hyp.step_pos hk1
      simpa [gap] using
        (ifb_corrected_energy_lower_bound H
          (fun u => (P.objective u - hyp.objective_inf).toReal) 0 s r b
          (fun j => it.x j.toNat) z
          (fun j => ifbHighLam r b s j.toNat)
          (fun j => ifbHighXi r b alpha s j.toNat) (k : ℤ)
          hyp.step_pos hkpos hxi_k hlam_k)
    have hrate_from_weighted : ∀ M : ℝ, ∀ N : ℕ,
        (∀ k : ℕ, N ≤ k →
          s ^ r * (k : ℝ) ^ (2 * r) *
            (gap k) ≤ M) →
          ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ k ≥ N, gap k ≤ C * (k : ℝ)⁻¹ ^ p := by
      intro M N hM
      let C : ℝ := max 1 (M / s ^ r)
      have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨C, hCpos, max 1 N, ?_⟩
      intro k hk
      have hNk : N ≤ k := le_trans (le_max_right _ _) hk
      have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
      have hk_pos : 0 < (k : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
      have hs_r_pos : 0 < s ^ r := Real.rpow_pos_of_pos hyp.step_pos _
      have hk_pow_pos : 0 < (k : ℝ) ^ (2 * r) :=
        Real.rpow_pos_of_pos hk_pos _
      have hden_pos : 0 < s ^ r * (k : ℝ) ^ (2 * r) :=
        mul_pos hs_r_pos hk_pow_pos
      have hgap_bound :
          gap k ≤ M / (s ^ r * (k : ℝ) ^ (2 * r)) := by
        exact (le_div_iff₀ hden_pos).mpr (by simpa only [mul_comm] using hM k hNk)
      have hrewrite : M / (s ^ r * (k : ℝ) ^ (2 * r)) =
          (M / s ^ r) * ((k : ℝ)⁻¹) ^ p := by
        rw [← htwor, Real.inv_rpow hk_pos.le]
        field_simp [hs_r_pos.ne', (Real.rpow_pos_of_pos hk_pos p).ne']
      calc
        gap k ≤ M / (s ^ r * (k : ℝ) ^ (2 * r)) := hgap_bound
        _ = (M / s ^ r) * ((k : ℝ)⁻¹) ^ p := hrewrite
        _ ≤ C * ((k : ℝ)⁻¹) ^ p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg (inv_nonneg.mpr hk_pos.le) _)
    let E : ℕ → ℝ := fun k =>
      ifbRealLyapunov (fun u => (P.objective u - hyp.objective_inf).toReal)
        0 s r (fun j => it.x j.toNat) z
        (fun j => ifbHighLam r b s j.toNat)
        (fun j => ifbHighXi r b alpha s j.toNat) (k : ℤ) -
      b * s ^ (r - 1) * (k : ℝ) ^ (2 * r - 1) *
        ‖it.x k - it.x (k - 1)‖ ^ 2
    -- The descent threshold comes from the weighted recurrence and its residual coefficients.
    obtain ⟨Ndesc, hdesc⟩ : ∃ N : ℕ, ∀ k ≥ N, E (k + 1) ≤ E k := by
      -- The anchor estimate is used only after both objective values are finite.
      let Hk : ℕ → ℝ := fun j => (1 / 2 : ℝ) * ‖it.x j - z‖ ^ 2
      have hanchor (k : ℕ) (hk : 2 ≤ k) :
          Hk (k + 1) - Hk k - (1 - alpha / (k : ℝ)) * (Hk k - Hk (k - 1)) ≤
            (((1 - alpha / (k : ℝ)) ^ 2 + (1 - alpha / (k : ℝ))) / 2) *
              ‖it.x k - it.x (k - 1)‖ ^ 2 - s * gap (k + 1) := by
        let j : ℕ+ := ⟨k, by omega⟩
        have ha := ifb_anchor_inequality H P alpha s hyp it z hz j
        simp only [anchorEnergy, PNat.add_coe, PNat.val_ofNat, ifbCoefficient] at ha
        have hnext : (gap (k + 1) : EReal) = P.objective (it.x (k + 1)) - P.objective z := by
          dsimp [gap]
          rw [← hzeq, ← EReal.coe_toReal (hfinite (k + 1) (by omega)) (hbot _),
            ← EReal.coe_toReal hzfin (hbot z), ← EReal.coe_sub, EReal.toReal_coe]
        change ((_ : ℝ) : EReal) ≤ ((_ : ℝ) : EReal) -
          (s : EReal) * (P.objective (it.x (k + 1)) - P.objective z) at ha
        rw [← hnext, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at ha
        exact ha
      obtain ⟨Ni, hi⟩ := Filter.eventually_atTop.1 (ifb_eventual_increment r b hrb)
      obtain ⟨Nq, hq⟩ := Filter.eventually_atTop.1
        (ifb_eventual_kinetic r b alpha s hyp.step_pos h3b)
      obtain ⟨Ng, hg⟩ := Filter.eventually_atTop.1
        (ifb_eventual_anchor r b alpha s hyp.step_pos hb hr1 (by linarith))
      let N := max (max Ni Nq) (max Ng (⌈alpha⌉₊ + 2))
      refine ⟨N, fun k hk => ?_⟩
      have hNi : Ni ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
      have hNq : Nq ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
      have hNg : Ng ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
      have hNk : ⌈alpha⌉₊ + 2 ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
      have hk2 : 2 ≤ k := by omega
      let a : ℝ := 1 - alpha / (k : ℝ)
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hak : alpha ≤ (k : ℝ) := (Nat.le_ceil alpha).trans
        (by exact_mod_cast (show ⌈alpha⌉₊ ≤ k by omega))
      have ha0 : 0 ≤ a := sub_nonneg.mpr ((div_le_one₀ hk0).2 hak)
      have ha1 : a ≤ 1 := sub_le_self _ (div_nonneg hyp.alpha_pos.le hk0.le)
      have haa : (a ^ 2 + a) / 2 ≤ 1 := by
        nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
      let V (j : ℕ) : ℝ := ‖it.x j - it.x (j - 1)‖ ^ 2
      let A (j : ℕ) : ℝ := s ^ r * (j : ℝ) ^ (2 * r)
      let T (j : ℕ) : ℝ := b * s ^ (r - 1) * (j : ℝ) ^ (2 * r - 1)
      let L (j : ℕ) : ℝ := s ^ ((r - 1) / 2) * ifbHighLam r b s j * (j : ℝ) ^ r
      let X (j : ℕ) : ℝ := ifbHighLam r b s j ^ 2 + ifbHighXi r b alpha s j
      let d : ℝ := (1 - a ^ 2) / (2 * s)
      have hA0 : 0 ≤ A k :=
        mul_nonneg (Real.rpow_nonneg hyp.step_pos.le _) (Real.rpow_nonneg hk0.le _)
      have hL : L (k + 1) = 2 * T (k + 1) := by
        unfold L T
        rw [mul_right_comm]
        convert ifb_high_lam_normalization r b s hyp.step_pos (k := k + 1) (by omega)
          using 1 <;> ring
      have hL0 : 0 ≤ L (k + 1) := by
        rw [hL]
        exact mul_nonneg zero_le_two (mul_nonneg
          (mul_nonneg hb.le (Real.rpow_nonneg hyp.step_pos.le _))
          (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) _))
      have hs' : s ^ r = s ^ (r - 1) * s := ifb_rpow_step_factor hyp.step_pos r
      have hinc : A (k + 1) - A k ≤ s * (2 * T (k + 1)) := by
        have he := mul_le_mul_of_nonneg_left (hi k hNi) (Real.rpow_nonneg hyp.step_pos.le r)
        push_cast
        dsimp [A, T]
        push_cast
        linear_combination (norm := ring_nf) he +
          (2 * b * (k + 1 : ℝ) ^ (2 * r - 1)) * hs'
        exact le_rfl
      have hW0 : 0 ≤ W (k + 1) := add_nonneg (hgap _) (by positivity [hyp.step_pos])
      have hWD : W (k + 1) - W k ≤ -d * V k := hW k hk2
      have hWV : W (k + 1) = gap (k + 1) + (1 / (2 * s)) * V (k + 1) := rfl
      have hscaledW := mul_le_mul_of_nonneg_left hWD hA0
      have hscaledI := mul_le_mul_of_nonneg_right hinc hW0
      have hscaledA : L (k + 1) *
          (Hk (k + 1) - Hk k - a * (Hk k - Hk (k - 1))) ≤
          L (k + 1) * (V k - s * gap (k + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hL0
        exact (hanchor k hk2).trans (sub_le_sub_right
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right haa (sq_nonneg _)) _)
      have hcancel : X (k + 1) + a * L (k + 1) - L k = 0 := by
        have he := ifb_high_anchor_cancellation r b alpha s k
        dsimp [X, a, L]
        push_cast
        linear_combination he
      have hq' : L (k + 1) - d * A k + T k ≤ 0 := by
        simpa only [L, d, a, A, T, Nat.cast_add, Nat.cast_one, ifbHighQ, mul_assoc]
          using hq k hNq
      have hg' : X (k + 1) - X k ≤ 0 := hg k hNg
      have hV : 0 ≤ V k := sq_nonneg _
      have hH : 0 ≤ Hk (k - 1) := by dsimp [Hk]; positivity
      have hE (j : ℕ) :
          E j = A j * W j + L j * (Hk j - Hk (j - 1)) + X j * Hk (j - 1) -
            T j * V j := by
        have pred : ((j : ℤ) - 1).toNat = j - 1 := by omega
        simp only [E, ifbRealLyapunov, ifbRealW, ifbRealAnchor, Int.toNat_natCast,
          Int.cast_natCast, pred, A, W, L, X, Hk, T, V, gap, sub_zero]
        ring
      have hI : s * (2 * T (k + 1)) * W (k + 1) =
          s * L (k + 1) * gap (k + 1) + T (k + 1) * V (k + 1) := by
        rw [hWV, hL]
        field_simp [hyp.step_pos.ne']
        <;> ring
      rw [hI] at hscaledI
      rw [hE, hE, Nat.add_sub_cancel]
      have hscaledQ := mul_nonpos_of_nonpos_of_nonneg hq' hV
      have hscaledG := mul_nonpos_of_nonpos_of_nonneg hg' hH
      linarith only [hscaledW, hscaledI, hscaledA, hscaledQ, hscaledG,
        congrArg (fun c : ℝ => c * (Hk k - Hk (k - 1))) hcancel]
    let N := max (Nxi + 1) Ndesc
    have hEbound (k : ℕ) (hk : N ≤ k) : E k ≤ E N :=
      Nat.le_induction le_rfl
        (fun n hn ih => (hdesc n ((le_max_right _ _).trans hn)).trans ih) k hk
    refine ⟨hgap, hdenom, hrate_from_weighted (E N) N ?_⟩
    intro k hk
    exact (hcorrected_lower k ((le_max_left _ _).trans hk)).trans (hEbound k hk)
