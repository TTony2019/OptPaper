import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_4
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.thm_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_1
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
open scoped Interval Topology

private theorem tendsto_zero_of_relative_windows {w : ℝ → ℝ} {t0 : ℝ}
    (ht0 : 0 < t0)
    (hnonneg : ∀ t ≥ t0, 0 ≤ w t)
    (hint : IntegrableOn (fun t => w t / t) (Ici t0))
    (hwindow : ∀ e > 0, ∃ d > 0, ∀ t ≥ t0, e ≤ w t →
      ∀ s ∈ Icc t ((1+d)*t), e/2 ≤ w s) :
    Tendsto w atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨d, hd, hwindow⟩ := hwindow e he
  let f : ℝ → ℝ := fun t => w t / t
  have hδ : 0 < 1 + d := by positivity
  have hscale : Tendsto (fun t : ℝ => (1+d)*t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/(1+d))] with t ht
    exact (div_le_iff₀ hδ).1 ht |>.trans_eq (mul_comm _ _)
  have htail0 := intervalIntegral_tendsto_integral_Ioi t0
    (hint.mono_set Set.Ioi_subset_Ici_self) tendsto_id
  have htail := (htail0.comp hscale).sub htail0
  let c : ℝ := e*d/(2*(1+d))
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall := (Metric.tendsto_nhds.mp (by simpa only [sub_self, Function.comp_def]
    using htail : Tendsto (fun t : ℝ =>
      (∫ x in t0..((1+d)*t), f x) - (∫ x in t0..t, f x)) atTop (𝓝 0))) c hc
  filter_upwards [hsmall, eventually_ge_atTop t0] with t hst ht
  have htp := ht0.trans_le ht
  have htb : t ≤ (1+d)*t := by nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht)]
  by_contra! hlarge
  have hloc (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hint.mono_set fun _ hy => ha.trans hy.1.le)
  have split := intervalIntegral.integral_add_adjacent_intervals (hloc t0 t le_rfl ht)
    (hloc t ((1+d)*t) ht htb)
  have hlower : c ≤ ∫ x in t..((1+d)*t), f x := by
    have hmono : (∫ x in t..((1+d)*t), e / (2*((1+d)*t))) ≤ ∫ x in t..((1+d)*t), f x := by
      apply intervalIntegral.integral_mono_on htb intervalIntegrable_const
        (hloc t ((1+d)*t) ht htb)
      intro s hs
      have hsp := htp.trans_le hs.1
      change e / (2 * ((1+d)*t)) ≤ w s / s
      calc
        _ = (e/2) / ((1+d)*t) := by
          field_simp [htp.ne', hδ.ne']
        _ ≤ (e/2) / s := div_le_div_of_nonneg_left (by positivity) hsp hs.2
        _ ≤ _ := div_le_div_of_nonneg_right (hwindow t ht hlarge s hs) hsp.le
    rw [intervalIntegral.integral_const, smul_eq_mul, show (1+d)*t-t=d*t by ring] at hmono
    have heq : d*t*(e/(2*((1+d)*t))) = c := by
      dsimp [c]
      field_simp [htp.ne', hδ.ne']
      <;> ring
    exact heq ▸ hmono
  have htail_eq : (∫ x in t0..((1+d)*t), f x) - (∫ x in t0..t, f x) =
      ∫ x in t..((1+d)*t), f x := by rw [← split]; ring
  rw [htail_eq, Real.dist_eq, sub_zero, abs_of_nonneg (hc.le.trans hlower)] at hst
  exact (not_lt_of_ge hlower) hst



open scoped RealInnerProductSpace

private theorem scaled_residual_variation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (xs xt rs rt : H) {ratio : ℝ}
    (hr : 1 ≤ ratio)
    (hmono : 0 ≤ ⟪rs - ratio • rt, xs - rs - (xt - rt)⟫) :
    ‖rs - rt‖ ≤ ‖xs - xt‖ + 2 * (ratio - 1) * ‖rt‖ := by
  let q := rs - ratio • rt
  let v := xs - xt - (ratio-1) • rt
  have hv : xs - rs - (xt - rt) = v - q := by
    dsimp [v, q]
    rw [sub_smul, one_smul]
    abel
  have hqv : ‖q‖ ^ 2 ≤ ⟪q, v⟫ := by
    change 0 ≤ ⟪q, xs - rs - (xt - rt)⟫ at hmono
    rw [hv, inner_sub_right, real_inner_self_eq_norm_sq] at hmono
    exact sub_nonneg.mp hmono
  have hq : ‖q‖ ≤ ‖v‖ := by
    have h := hqv.trans (real_inner_le_norm q v)
    by_contra! hh
    have h1 := mul_lt_mul_of_pos_left hh (lt_of_le_of_lt (norm_nonneg _) hh)
    nlinarith only [h, h1]
  have hdecomp : rs - rt = q + (ratio-1) • rt := by
    dsimp [q]
    rw [sub_smul, one_smul]
    abel
  have hcoef : 0 ≤ ratio - 1 := sub_nonneg.mpr hr
  calc
    _ = ‖q + (ratio-1) • rt‖ := by rw [hdecomp]
    _ ≤ ‖q‖ + ‖(ratio-1) • rt‖ := norm_add_le _ _
    _ ≤ ‖v‖ + ‖(ratio-1) • rt‖ := add_le_add hq le_rfl
    _ ≤ (‖xs-xt‖ + ‖(ratio-1) • rt‖) + ‖(ratio-1) • rt‖ :=
      add_le_add (norm_sub_le (xs - xt) ((ratio-1) • rt)) le_rfl
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg hcoef]; ring


/-! Theorem 5.1: quadratic growth yields convergence in distance to the zero set. -/
private theorem distanceFromSet_singleton_eq_norm {H : Type*} [NormedAddCommGroup H]
    (u z : H) :
    distanceFromSet u ({z} : Set H) (Set.singleton_nonempty z) = ‖u - z‖ := by
  unfold distanceFromSet
  simp

/-- The paper's `distanceFromSet` is an infimum of norms, hence nonnegative. -/
private theorem distanceFromSet_nonneg_local {H : Type*} [NormedAddCommGroup H]
    (u : H) (S : Set H) (hS : S.Nonempty) :
    0 ≤ distanceFromSet u S hS := by
  unfold distanceFromSet
  apply le_csInf (hS.image _)
  rintro r ⟨z, hz, rfl⟩
  exact norm_nonneg _

/-- Every point of the set gives an upper bound for the infimum distance. -/
private theorem distanceFromSet_le_norm_sub_local {H : Type*} [NormedAddCommGroup H]
    (u z : H) (S : Set H) (hz : z ∈ S) (hS : S.Nonempty) :
    distanceFromSet u S hS ≤ ‖u - z‖ := by
  unfold distanceFromSet
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact norm_nonneg _
  · exact ⟨z, hz, rfl⟩

/-- Triangle inequality for the paper's infimum-based distance.  No nearest
point is assumed to exist. -/
private theorem distanceFromSet_triangle_local {H : Type*} [NormedAddCommGroup H]
    (u p : H) (S : Set H) (hS : S.Nonempty) :
    distanceFromSet u S hS ≤ ‖u - p‖ + distanceFromSet p S hS := by
  apply le_of_forall_pos_le_add
  intro e he
  have hlt : distanceFromSet p S hS < distanceFromSet p S hS + e := by linarith
  obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hS.image _) hlt
  exact (calc
    distanceFromSet u S hS ≤ ‖u - z‖ := distanceFromSet_le_norm_sub_local u z S hz hS
    _ ≤ ‖u - p‖ + ‖p - z‖ := by
      calc
        ‖u - z‖ = ‖(u - p) + (p - z)‖ := by congr 1; abel
        _ ≤ ‖u - p‖ + ‖p - z‖ := norm_add_le _ _
    _ < ‖u - p‖ + (distanceFromSet p S hS + e) := by linarith
    _ = (‖u - p‖ + distanceFromSet p S hS) + e := by ring).le

/-- A nonnegative continuous function on a half-line is integrable when its
forward partial integrals have a common upper bound. -/
private theorem integrableOn_Ici_of_bounded_partial_integrals_local {f : ℝ → ℝ} {a C : ℝ}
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

/-- The two differentiability certificates needed for finite interval FTC
calculations with the anchor energy. -/
private theorem anchor_energy_regular_local {H : Type*} [NormedAddCommGroup H]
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
    have hxs : HasDerivAt x (deriv x s) s :=
      (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
    have hs := HasDerivAt.const_mul (1 / 2 : ℝ) (hxs.sub_const z).norm_sq
    simpa [real_inner_comm] using hs.deriv
  constructor
  · rw [hfirst]
    simpa [real_inner_comm] using
      (HasDerivAt.const_mul (1 / 2 : ℝ) (hx1.sub_const z).norm_sq)
  · rw [hfirst]
    have hraw := HasDerivAt.inner (𝕜 := ℝ) (hx1.sub_const z) hx2
    convert hraw using 1
    simpa [real_inner_self_eq_norm_sq, add_comm] using hraw.deriv

/-- The finite integration-by-parts calculation used for the weighted energy
estimate.  This is local because the corresponding development helper is
private to Proposition 2.4. -/
private theorem finite_weighted_energy_estimate_local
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
    exact hpoint s (Set.mem_Icc.mp hs).1
  have hsplit : (∫ s in t0..T, F s) =
      ((∫ s in t0..T, s * deriv (deriv h) s + deriv h s) +
        (∫ s in t0..T, (alpha - 1) * deriv h s)) +
      (∫ s in t0..T, (epsilon - 2 * beta) * s * g s) +
        (∫ s in t0..T, 2 * beta * s * g s + beta * s ^ 2 * deriv g s) := by
    have h1 := hprodH
    have h2 : IntervalIntegrable (fun s => (alpha - 1) * deriv h s) volume t0 T :=
      hh'.const_mul _
    have h3 : IntervalIntegrable (fun s => (epsilon - 2 * beta) * s * g s) volume t0 T := by
      apply (hsg.const_mul (epsilon - 2 * beta)).congr
      intro s _
      simp [mul_assoc]
    have h4 := hprodG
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

/-- Finite anchor-energy estimate retaining the Yosida residual term. -/
private theorem finite_anchor_residual_energy_estimate_local
    (t0 T alpha : ℝ) (h r v : ℝ → ℝ) (hT : t0 ≤ T)
    (hh' : IntervalIntegrable (deriv h) volume t0 T)
    (hth'' : IntervalIntegrable (fun s => s * deriv (deriv h) s) volume t0 T)
    (hr : IntervalIntegrable r volume t0 T)
    (hv : IntervalIntegrable v volume t0 T)
    (hprod : IntervalIntegrable (fun s => s * deriv (deriv h) s + deriv h s) volume t0 T)
    (hdh : ∀ s ∈ Set.uIcc t0 T, HasDerivAt h (deriv h s) s)
    (hdprod : ∀ s ∈ Set.uIcc t0 T,
      HasDerivAt (fun u => u * deriv h u)
        (s * deriv (deriv h) s + deriv h s) s)
    (hpoint : ∀ s ≥ t0,
      s * deriv (deriv h) s + alpha * deriv h s + r s ≤ v s) :
    T * deriv h T + (alpha - 1) * h T + (∫ s in t0..T, r s) ≤
      t0 * deriv h t0 + (alpha - 1) * h t0 + (∫ s in t0..T, v s) := by
  have hleft : IntervalIntegrable
      (fun s => s * deriv (deriv h) s + alpha * deriv h s + r s) volume t0 T := by
    apply ((hth''.add (hh'.const_mul alpha)).add hr).congr
    intro s _
    ring
  have hint : (∫ s in t0..T,
      s * deriv (deriv h) s + alpha * deriv h s + r s) ≤ ∫ s in t0..T, v s := by
    apply intervalIntegral.integral_mono_on hT hleft hv
    intro s hs
    exact hpoint s (Set.mem_Icc.mp hs).1
  have hprod_eq : (∫ s in t0..T, s * deriv (deriv h) s + deriv h s) =
      T * deriv h T - t0 * deriv h t0 := by
    have hdint : IntervalIntegrable (deriv (fun u => u * deriv h u)) volume t0 T := by
      apply hprod.congr
      intro s hs
      exact (hdprod s (Set.uIoc_subset_uIcc hs)).deriv.symm
    calc
      (∫ s in t0..T, s * deriv (deriv h) s + deriv h s) =
          ∫ s in t0..T, deriv (fun u => u * deriv h u) s := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with s hs
            exact (hdprod s (Set.uIoc_subset_uIcc hs)).deriv.symm
      _ = _ := intervalIntegral.integral_deriv_eq_sub
        (fun s hs => (hdprod s hs).differentiableAt) hdint
  have hh_eq : (∫ s in t0..T, deriv h s) = h T - h t0 :=
    intervalIntegral.integral_deriv_eq_sub
      (fun s hs => (hdh s hs).differentiableAt) hh'
  have hsplit : (∫ s in t0..T,
      s * deriv (deriv h) s + alpha * deriv h s + r s) =
      (∫ s in t0..T, s * deriv (deriv h) s + deriv h s) +
        (alpha - 1) * (∫ s in t0..T, deriv h s) + (∫ s in t0..T, r s) := by
    have hscaled : IntervalIntegrable (fun s => (alpha - 1) * deriv h s) volume t0 T :=
      hh'.const_mul _
    calc
      (∫ s in t0..T, s * deriv (deriv h) s + alpha * deriv h s + r s) =
          ∫ s in t0..T, (s * deriv (deriv h) s + deriv h s) +
            (alpha - 1) * deriv h s + r s := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with s _
            ring
      _ = ((∫ s in t0..T, s * deriv (deriv h) s + deriv h s) +
          ∫ s in t0..T, (alpha - 1) * deriv h s) + ∫ s in t0..T, r s := by
            rw [intervalIntegral.integral_add (hprod.add hscaled) hr,
              intervalIntegral.integral_add hprod hscaled]
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  rw [hsplit, hprod_eq, hh_eq] at hint
  linarith

private theorem continuous_quadratic_growth_convergence_of_contDiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (Y : ℝ → H → H)
    (x : ℝ → H) (t0 alpha epsilon : ℝ)
    (hgrowth : HasQuadraticGrowth A) (ht0 : 0 < t0) (halpha : 2 < alpha)
    (hepsilon : 2/(alpha-2) < epsilon)
    (yosida_selection : ∀ (rho : ℝ) (_hrho : 0 < rho) (u : H),
      Y rho u ∈ paperYosidaApproximation A rho _hrho u)
    (hx : ContDiff ℝ 2 x)
    (equation12 : ∀ t ≥ t0, deriv (deriv x) t + (alpha / t) • deriv x t +
      Y ((1 + epsilon) * t^2 / alpha^2) (x t) = 0) :
    Filter.Tendsto (fun t => distanceFromSet (x t) (zeroSet A)
      (by rcases hgrowth with ⟨_, hS, _, _, _⟩; exact hS)) Filter.atTop (nhds 0) ∧
      ∀ zbar, zeroSet A = {zbar} → Filter.Tendsto x Filter.atTop (nhds zbar) := by
  rcases hgrowth with ⟨hA', hS, nu, hnu, hgrowth⟩
  have hapriori := continuous_trajectory_apriori_estimates A hA Y x t0 alpha epsilon
    (Classical.choose hS) (Classical.choose_spec hS) ht0 halpha hepsilon yosida_selection hx equation12
  have hdist : Filter.Tendsto (fun t => distanceFromSet (x t) (zeroSet A) hS)
      Filter.atTop (nhds 0) := by
    rcases hapriori with ⟨hbounded, hvelocity, hacceleration, hvelocity_integrable⟩
    have halpha_pos : 0 < alpha := by linarith
    have htinv : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    obtain ⟨Cv, hCv⟩ := hvelocity
    obtain ⟨Ca, hCa⟩ := hacceleration
    have hvel_zero : Filter.Tendsto (fun t => ‖deriv x t‖) Filter.atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards with t
        exact norm_nonneg _
      · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        exact hCv t ht
      · simpa only [div_eq_mul_inv, mul_zero] using
          ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => Cv) Filter.atTop
            (nhds Cv)).mul htinv)
    have hacc_zero : Filter.Tendsto (fun t => ‖deriv (deriv x) t‖)
        Filter.atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards with t
        exact norm_nonneg _
      · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        exact hCa t ht
      · simpa [div_eq_mul_inv, inv_pow] using
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => Ca) Filter.atTop
            (nhds Ca)).mul (htinv.pow 2)
    have hdamping_zero : Filter.Tendsto
        (fun t => ‖(alpha / t) • deriv x t‖) Filter.atTop (nhds 0) := by
      rw [show (fun t => ‖(alpha / t) • deriv x t‖) =
          fun t => ‖alpha / t‖ * ‖deriv x t‖ by
        funext t; rw [norm_smul] ]
      have hcoeff : Filter.Tendsto (fun t : ℝ => ‖alpha / t‖)
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => alpha) Filter.atTop
            (nhds alpha)).mul htinv).norm
      simpa using hcoeff.mul hvel_zero
    have hyosida_zero : Filter.Tendsto
        (fun t => ‖Y ((1 + epsilon) * t^2 / alpha^2) (x t)‖)
        Filter.atTop (nhds 0) := by
      have heq : (fun t => ‖Y ((1 + epsilon) * t^2 / alpha^2) (x t)‖) =ᶠ[
          Filter.atTop] fun t => ‖deriv (deriv x) t + (alpha / t) • deriv x t‖ := by
        filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        have h := equation12 t ht
        rw [← neg_eq_iff_add_eq_zero.mpr h, norm_neg]
      have hsum_zero : Filter.Tendsto
          (fun t => ‖deriv (deriv x) t + (alpha / t) • deriv x t‖)
          Filter.atTop (nhds 0) := by
        apply squeeze_zero'
        · filter_upwards with t
          exact norm_nonneg _
        · filter_upwards with t
          exact norm_add_le _ _
        · simpa using hacc_zero.add hdamping_zero
      exact hsum_zero.congr' heq.symm
    let z0 : H := Classical.choose hS
    have hz0 : z0 ∈ zeroSet A := Classical.choose_spec hS
    obtain ⟨Cbound, hCbound⟩ := (Metric.isBounded_iff.mp hbounded)
    have hx_t0 : x t0 ∈ x '' Set.Ici t0 := ⟨t0, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hCbound_nonneg : 0 ≤ Cbound := by
      have := hCbound hx_t0 hx_t0
      simpa using this
    let R : ℝ := Cbound + ‖x t0 - z0‖
    have hR_nonneg : 0 ≤ R := by
      dsimp [R]
      positivity
    have hanchor : ∀ t ≥ t0, ‖x t - z0‖ ≤ R := by
      intro t ht
      have hx_t : x t ∈ x '' Set.Ici t0 := ⟨t, Set.mem_Ici.mpr ht, rfl⟩
      have hpair := hCbound hx_t hx_t0
      rw [dist_eq_norm_sub] at hpair
      calc
        ‖x t - z0‖ = ‖(x t - x t0) + (x t0 - z0)‖ := by abel
        _ ≤ ‖x t - x t0‖ + ‖x t0 - z0‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
    have hrho : ∀ t ≥ t0, 0 < (1 + epsilon) * t^2 / alpha^2 := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ht0 ht
      have hepspos : 0 < epsilon := by
        have : 0 < 2 / (alpha - 2) := div_pos (by norm_num) (by linarith)
        linarith
      exact div_pos (mul_pos (by linarith) (sq_pos_of_pos htpos))
        (sq_pos_of_pos halpha_pos)
    have hscaled_bounded : ∀ t ≥ t0,
        ‖((1 + epsilon) * t^2 / alpha^2) •
          Y ((1 + epsilon) * t^2 / alpha^2) (x t)‖ ≤ R := by
      intro t ht
      let rho : ℝ := (1 + epsilon) * t^2 / alpha^2
      let y : H := Y rho (x t)
      have hrhopos : 0 < rho := hrho t ht
      rcases yosida_regularization_properties A hA rho 1 hrhopos (by norm_num) with
        ⟨_, _, hcoco, _, _, hzero⟩
      have hy : y ∈ paperYosidaApproximation A rho hrhopos (x t) :=
        yosida_selection rho hrhopos (x t)
      have hy0 : (0 : H) ∈ paperYosidaApproximation A rho hrhopos z0 := by
        change z0 ∈ {u | 0 ∈ paperYosidaApproximation A rho hrhopos u}
        rwa [← hzero]
      have hcoco' : rho * ‖y‖ ^ 2 ≤ inner ℝ y (x t - z0) := by
        simpa [y] using hcoco (x t) z0 y 0 hy hy0
      have hinter : inner ℝ y (x t - z0) ≤ ‖y‖ * R :=
        (real_inner_le_norm y (x t - z0)).trans
          (mul_le_mul_of_nonneg_left (hanchor t ht) (norm_nonneg _))
      have hscaled : rho * ‖y‖ ≤ R := by
        by_cases hyzero : ‖y‖ = 0
        · rw [hyzero]
          simpa using hR_nonneg
        · have hynonneg : 0 ≤ ‖y‖ := norm_nonneg _
          have hypos : 0 < ‖y‖ := lt_of_le_of_ne hynonneg (Ne.symm hyzero)
          nlinarith [hcoco', hinter]
      rw [show ((1 + epsilon) * t ^ 2 / alpha ^ 2) = rho by rfl]
      change ‖rho • y‖ ≤ R
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrhopos]
      exact hscaled
    -- The finite anchor-energy calculation supplies the weighted integrability
    -- needed for the multiplicative interval argument.
    have hscaled_residual_zero : Filter.Tendsto
        (fun t => ‖((1 + epsilon) * t^2 / alpha^2) •
          Y ((1 + epsilon) * t^2 / alpha^2) (x t)‖) Filter.atTop (nhds 0) := by
      let rho : ℝ → ℝ := fun t => (1 + epsilon) * t ^ 2 / alpha ^ 2
      let h : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖x t - z0‖ ^ 2
      have hhregular : ∀ t, HasDerivAt h (deriv h t) t ∧
          HasDerivAt (deriv h) (deriv (deriv h) t) t := by
        intro t
        simpa [h] using anchor_energy_regular_local x z0 hx t
      have hpoint : ∀ t ≥ t0,
          t * deriv (deriv h) t + alpha * deriv h t +
            t * rho t * ‖Y (rho t) (x t)‖ ^ 2 ≤ t * ‖deriv x t‖ ^ 2 := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le ht0 ht
        have hdx (r : ℝ) : HasDerivAt x (deriv x r) r :=
          (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
        have hddx : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
          (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
        have hh : deriv h = fun r => inner ℝ (x r - z0) (deriv x r) := by
          funext r
          simpa [h, real_inner_comm] using
            ((hdx r).sub_const z0).norm_sq.const_mul (1 / 2 : ℝ) |>.deriv
        rw [hh, (((hdx t).sub_const z0).inner ℝ hddx).deriv, real_inner_self_eq_norm_sq]
        have hrp : 0 < rho t := hrho t ht
        obtain ⟨_, _, hcoco, _, _, hZero⟩ := yosida_regularization_properties A hA (rho t) 1 hrp (by norm_num)
        have hzero : (0 : H) ∈ paperYosidaApproximation A (rho t) hrp z0 := by
          change z0 ∈ {u | 0 ∈ paperYosidaApproximation A (rho t) hrp u}
          rwa [← hZero]
        have hc := hcoco (x t) z0 (Y (rho t) (x t)) 0 (yosida_selection _ hrp _) hzero
        rw [sub_zero, real_inner_comm] at hc
        have he := congrArg (fun z => inner ℝ (x t - z0) z) (equation12 t ht)
        change inner ℝ (x t - z0)
          (deriv (deriv x) t + (alpha / t) • deriv x t + Y (rho t) (x t)) = _ at he
        change _ = inner Real (x t - z0) (0 : H) at he
        rw [inner_add_right, inner_add_right, real_inner_smul_right, inner_zero_right] at he
        have hineq := mul_le_mul_of_nonneg_left hc htpos.le
        have heq := congrArg (fun v : ℝ => t * v) he
        have hcancel : t * (alpha / t) = alpha := by field_simp [htpos.ne']
        simp only [mul_add, mul_zero] at heq
        rw [← mul_assoc t (alpha / t)] at heq
        rw [hcancel] at heq
        dsimp only
        nlinarith only [hineq, heq]
      have hx' : ContDiff ℝ 1 (deriv x) := by
        simpa using (ContDiff.deriv' (n := 1) hx)
      have hdxcont : Continuous (deriv x) :=
        ContDiff.continuous_deriv hx (by norm_num)
      have hddxcont : Continuous (deriv (deriv x)) :=
        ContDiff.continuous_deriv hx' (by norm_num)
      have hderiv_h_eq : ∀ s, deriv h s = inner ℝ (x s - z0) (deriv x s) := by
        intro s
        have hxs : HasDerivAt x (deriv x s) s :=
          (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
        have hs := HasDerivAt.const_mul (1 / 2 : ℝ) (hxs.sub_const z0).norm_sq
        simpa [h, real_inner_comm] using hs.deriv
      have hderiv2_h_eq : ∀ s, deriv (deriv h) s =
          ‖deriv x s‖ ^ 2 + inner ℝ (x s - z0) (deriv (deriv x) s) := by
        intro s
        have hxs : HasDerivAt x (deriv x s) s :=
          (hx.contDiffAt.of_le (by norm_num)).differentiableAt_one.hasDerivAt
        have hxs' : HasDerivAt (deriv x) (deriv (deriv x) s) s :=
          (hx.contDiffAt.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
        have hraw := HasDerivAt.inner (𝕜 := ℝ) (hxs.sub_const z0) hxs'
        have hfun : deriv h = fun u => inner ℝ (x u - z0) (deriv x u) := by
          funext u
          exact hderiv_h_eq u
        rw [hfun]
        simpa [real_inner_self_eq_norm_sq, add_comm] using hraw.deriv
      have hderiv_h_cont : Continuous (deriv h) := by
        have hc : Continuous (fun s => inner ℝ (x s - z0) (deriv x s)) :=
          (hx.continuous.sub continuous_const).inner hdxcont
        apply hc.congr
        intro s
        exact (hderiv_h_eq s).symm
      have hderiv2_h_cont : Continuous (deriv (deriv h)) := by
        have hc : Continuous (fun s => ‖deriv x s‖ ^ 2 +
            inner ℝ (x s - z0) (deriv (deriv x) s)) :=
          (hdxcont.norm.pow 2).add ((hx.continuous.sub continuous_const).inner hddxcont)
        apply hc.congr
        intro s
        exact (hderiv2_h_eq s).symm
      have hYeq : ∀ s ∈ Set.Ici t0, Y (rho s) (x s) =
          -(deriv (deriv x) s + (alpha / s) • deriv x s) := by
        intro s hs
        have he := equation12 s hs
        simpa [rho] using (neg_eq_iff_add_eq_zero.mpr he).symm
      have hYcont : ContinuousOn (fun s => Y (rho s) (x s)) (Set.Ici t0) := by
        have hc : ContinuousOn (fun s =>
            -(deriv (deriv x) s + (alpha / s) • deriv x s)) (Set.Ici t0) := by
          have hdiv : ContinuousOn (fun s : ℝ => alpha / s) (Set.Ici t0) :=
            continuousOn_const.div continuous_id.continuousOn (by
              intro s hs
              exact (lt_of_lt_of_le ht0 hs).ne')
          exact (hddxcont.continuousOn.add (hdiv.smul hdxcont.continuousOn)).neg
        apply hc.congr
        intro s hs
        exact hYeq s hs
      have hrcont : ContinuousOn (fun s => s * rho s * ‖Y (rho s) (x s)‖ ^ 2)
          (Set.Ici t0) := by
        have hrhocont : Continuous rho := by
          dsimp [rho]
          exact (continuous_const.add continuous_const).mul (continuous_id.pow 2) |>.div
            (continuous_const.pow 2) (by intro s; exact pow_ne_zero _ halpha_pos.ne')
        exact (continuous_id.continuousOn.mul hrhocont.continuousOn).mul (hYcont.norm.pow 2)
      have hvcont : Continuous (fun s => s * ‖deriv x s‖ ^ 2) :=
        continuous_id.mul (hdxcont.norm.pow 2)
      have hfinite : ∀ T ≥ t0,
          T * deriv h T + (alpha - 1) * h T +
            (∫ s in t0..T, s * rho s * ‖Y (rho s) (x s)‖ ^ 2) ≤
          t0 * deriv h t0 + (alpha - 1) * h t0 +
            (∫ s in t0..T, s * ‖deriv x s‖ ^ 2) := by
        intro T hT
        apply finite_anchor_residual_energy_estimate_local t0 T alpha h
          (fun s => s * rho s * ‖Y (rho s) (x s)‖ ^ 2)
          (fun s => s * ‖deriv x s‖ ^ 2) hT
        · exact hderiv_h_cont.intervalIntegrable _ _
        · exact (continuous_id.mul hderiv2_h_cont).intervalIntegrable _ _
        · apply ContinuousOn.intervalIntegrable
          exact hrcont.mono (by
            intro s hs
            rw [Set.uIcc_of_le hT] at hs
            exact hs.1)
        · exact hvcont.intervalIntegrable _ _
        · exact ((continuous_id.mul hderiv2_h_cont).add hderiv_h_cont).intervalIntegrable _ _
        · intro s _
          exact (hhregular s).1
        · intro s _
          simpa [one_mul, add_comm] using (hasDerivAt_id s).mul (hhregular s).2
        · exact hpoint
      let Iv : ℝ := ∫ s in Set.Ici t0, s * ‖deriv x s‖ ^ 2
      have hvel_partial : ∀ T ≥ t0, (∫ s in t0..T, s * ‖deriv x s‖ ^ 2) ≤ Iv := by
        intro T hT
        rw [intervalIntegral.integral_of_le hT]
        apply MeasureTheory.setIntegral_mono_set hvelocity_integrable
        · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
          exact mul_nonneg (le_trans ht0.le hs) (sq_nonneg _)
        · filter_upwards with s hs
          exact hs.1.le
      have hpartial : ∀ T ≥ t0,
          (∫ s in t0..T, s * rho s * ‖Y (rho s) (x s)‖ ^ 2) ≤
            t0 * deriv h t0 + (alpha - 1) * h t0 + Iv + R * Cv := by
        intro T hT
        have hTpos : 0 < T := lt_of_lt_of_le ht0 hT
        have hTvel : T * ‖deriv x T‖ ≤ Cv := by
          have hmul := mul_le_mul_of_nonneg_left (hCv T hT) hTpos.le
          convert hmul using 1 <;> field_simp [hTpos.ne']
        have hCv_nonneg : 0 ≤ Cv := le_trans (mul_nonneg hTpos.le (norm_nonneg _)) hTvel
        have hinter : -(‖x T - z0‖ * ‖deriv x T‖) ≤ deriv h T := by
          rw [hderiv_h_eq]
          exact neg_le_of_abs_le (abs_real_inner_le_norm _ _)
        have hmul_inner := mul_le_mul_of_nonneg_left hinter hTpos.le
        have hproduct : T * (‖x T - z0‖ * ‖deriv x T‖) ≤ R * Cv := by
          calc
            T * (‖x T - z0‖ * ‖deriv x T‖) = ‖x T - z0‖ * (T * ‖deriv x T‖) := by ring
            _ ≤ R * Cv := mul_le_mul (hanchor T hT) hTvel
              (mul_nonneg hTpos.le (norm_nonneg _)) hR_nonneg
        have hTderiv_lower : -R * Cv ≤ T * deriv h T := by
          nlinarith
        have hh_nonneg : 0 ≤ h T := by
          dsimp [h]
          positivity
        have halpha_one_nonneg : 0 ≤ alpha - 1 := by linarith
        have hvel := hvel_partial T hT
        have hfin := hfinite T hT
        nlinarith
      have hr_nonneg : ∀ t ≥ t0, 0 ≤ t * rho t * ‖Y (rho t) (x t)‖ ^ 2 := by
        intro t ht
        exact mul_nonneg (mul_nonneg (le_trans ht0.le ht) (hrho t ht).le) (sq_nonneg _)
      have hr_integrable : IntegrableOn (fun s => s * rho s * ‖Y (rho s) (x s)‖ ^ 2)
          (Set.Ici t0) :=
        integrableOn_Ici_of_bounded_partial_integrals_local hrcont hr_nonneg hpartial
      let beta : ℝ := (1 + epsilon) / alpha ^ 2
      have hres_harmonic : IntegrableOn
          (fun t => ‖rho t • Y (rho t) (x t)‖ ^ 2 / t) (Set.Ici t0) := by
        apply MeasureTheory.Integrable.congr (hr_integrable.const_mul beta)
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        have htpos : 0 < t := lt_of_lt_of_le ht0 ht
        have hrhopos : 0 < rho t := hrho t ht
        have halpha_ne : alpha ≠ 0 := halpha_pos.ne'
        have hrho_formula : rho t = beta * t ^ 2 := by
          dsimp [rho, beta]
          field_simp [halpha_ne]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrhopos]
        rw [hrho_formula]
        field_simp [htpos.ne', halpha_ne]
      let v : ℝ → H := fun t => rho t • Y (rho t) (x t)
      let w : ℝ → ℝ := fun t => ‖v t‖ ^ 2
      have hCv0 : 0 ≤ Cv := by
        have hv0 := (norm_nonneg _).trans (hCv t0 le_rfl)
        simpa only [zero_mul] using (le_div_iff₀ ht0).mp hv0
      let L : ℝ := 2 * R * (Cv + 6*R)
      have hL : 0 ≤ L := by dsimp [L]; positivity
      have hwvar (t s : ℝ) (ht : t0 ≤ t) (hts : t ≤ s) (hst : s ≤ 2*t) :
          |w s - w t| ≤ L * ((s-t)/t) := by
        have htp := ht0.trans_le ht
        have hsp := htp.trans_le hts
        have hdx : ‖x s - x t‖ ≤ Cv / t * (s-t) := by
          have hbound (q : ℝ) (hq : q ∈ Icc t s) : ‖deriv x q‖ ≤ Cv/t :=
            (hCv q (ht.trans hq.1)).trans (div_le_div_of_nonneg_left hCv0 htp hq.1)
          have h := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun q _ => (hx.differentiable (by norm_num)) q) hbound
            (convex_Icc t s) (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts)
          simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts)] using h
        let r := s^2/t^2
        have hr : 1 ≤ r := (le_div_iff₀ (sq_pos_of_pos htp)).2 (by nlinarith)
        have hrho_ratio : r * rho t = rho s := by
          dsimp [r, rho]
          field_simp [htp.ne', halpha_pos.ne']
          <;> ring
        have hratio_dev : r-1 ≤ 3*((s-t)/t) := by
          calc
            _ = (s-t)*(s+t)/t^2 := by
              dsimp [r]
              field_simp [htp.ne']
              <;> ring
            _ ≤ (s-t)*(3*t)/t^2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hts)) (sq_nonneg _)
            _ = _ := by field_simp [htp.ne'] <;> ring
        have hys := paperYosidaApproximation_mem_original A hA (rho s)
          (hrho s (ht.trans hts)) (yosida_selection (rho s) (hrho s (ht.trans hts)) (x s))
        have hyt := paperYosidaApproximation_mem_original A hA (rho t)
          (hrho t ht) (yosida_selection (rho t) (hrho t ht) (x t))
        have hmono : 0 ≤ ⟪v s - r • v t, x s - v s - (x t - v t)⟫ := by
          change 0 ≤ ⟪rho s • Y (rho s) (x s) - r • (rho t • Y (rho t) (x t)),
            x s - rho s • Y (rho s) (x s) - (x t - rho t • Y (rho t) (x t))⟫
          rw [smul_smul, hrho_ratio, ← smul_sub, real_inner_smul_left]
          exact mul_nonneg (hrho s (ht.trans hts)).le
            (hA.1 (Y (rho s) (x s)) hys (Y (rho t) (x t)) hyt)
        have hdt : 0 ≤ (s-t)/t := div_nonneg (sub_nonneg.mpr hts) htp.le
        have hvdiff : ‖v s - v t‖ ≤ (Cv+6*R)*((s-t)/t) := by
          refine (scaled_residual_variation (x s) (x t) (v s) (v t) hr hmono).trans ?_
          have hbt : ‖v t‖ ≤ R := hscaled_bounded t ht
          have hm := mul_le_mul hratio_dev hbt (norm_nonneg (v t))
            (mul_nonneg (by norm_num : 0 ≤ (3 : ℝ)) hdt)
          have hdx' : ‖x s - x t‖ ≤ Cv*((s-t)/t) := hdx.trans_eq (by ring)
          calc
            _ ≤ Cv*((s-t)/t) + 2 * (3 * ((s-t)/t) * R) :=
              add_le_add hdx' (by simpa only [mul_assoc] using
                mul_le_mul_of_nonneg_left hm (by norm_num : 0 ≤ (2 : ℝ)))
            _ = _ := by ring
        have hsum : ‖v s‖ + ‖v t‖ ≤ 2*R := by
          have hs := hscaled_bounded s (ht.trans hts)
          have ht' := hscaled_bounded t ht
          change ‖v s‖ ≤ R at hs
          change ‖v t‖ ≤ R at ht'
          linarith
        have hf : |‖v s‖ - ‖v t‖| * (‖v s‖ + ‖v t‖) = |w s - w t| := by
          rw [← abs_of_nonneg (add_nonneg (norm_nonneg (v s)) (norm_nonneg (v t))), ← abs_mul]
          congr 1
          dsimp [w]
          ring
        rw [← hf]
        have hd := (abs_norm_sub_norm_le (v s) (v t)).trans hvdiff
        have h := mul_le_mul hd hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (by positivity : 0 ≤ Cv+6*R) hdt)
        dsimp [L]
        nlinarith only [h]
      have hlim := tendsto_zero_of_relative_windows ht0 (fun t _ => sq_nonneg ‖v t‖)
        hres_harmonic (by
          intro e he
          let d : ℝ := min 1 (e/(2*(L+1)))
          have hd : 0 < d := lt_min zero_lt_one (div_pos he (by positivity))
          refine ⟨d, hd, ?_⟩
          intro t ht htbig s hs
          have htp := ht0.trans_le ht
          have hd1 : d ≤ 1 := min_le_left _ _
          have hd2 : d ≤ e/(2*(L+1)) := min_le_right _ _
          have hs2 : s ≤ 2*t := hs.2.trans
            (by nlinarith only [mul_le_mul_of_nonneg_right hd1 htp.le])
          have hsdel : (s-t)/t ≤ d := (div_le_iff₀ htp).2 (by linarith [hs.2])
          have hvar := (hwvar t s ht hs.1 hs2).trans (mul_le_mul_of_nonneg_left hsdel hL)
          have hde := (le_div_iff₀ (show 0 < 2*(L+1) by positivity)).1 hd2
          have hdw := neg_le_of_abs_le hvar
          linarith [hd.le])
      have hsqrt := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim
      simpa [Function.comp_def,w,v,rho,Real.sqrt_sq (norm_nonneg _)] using hsqrt
    let rho : ℝ → ℝ := fun t => (1 + epsilon) * t ^ 2 / alpha ^ 2
    let q : ℝ → H := fun t => Y (rho t) (x t)
    let b : ℝ → H := fun t => rho t • q t
    let z : ℝ → H := fun t => x t - b t
    have hdist_bound (t : ℝ) (ht : t ≥ t0) :
        distanceFromSet (z t) (zeroSet A) hS ≤
          Real.sqrt (‖q t‖ * (2 * R) / nu) := by
      have hq := paperYosidaApproximation_mem_original A hA (rho t) (hrho t ht)
        (yosida_selection (rho t) (hrho t ht) (x t))
      have hq' : q t ∈ A (z t) := hq
      have hZ : ‖z t - z0‖ ≤ 2 * R := by
        have hb : ‖b t‖ ≤ R := hscaled_bounded t ht
        have hx := hanchor t ht
        have heq : z t - z0 = (x t - z0) - b t := by dsimp [z]; abel
        rw [heq]
        linarith only [norm_sub_le (x t - z0) (b t), hb, hx]
      have hbounds := (hgrowth hq' hz0).trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)))
      apply (Real.le_sqrt (distanceFromSet_nonneg_local _ _ _) (by positivity)).2
      apply (le_div_iff₀ hnu).2
      simpa only [mul_comm] using hbounds
    have hupper : Filter.Tendsto (fun t => ‖b t‖ + Real.sqrt (‖q t‖ * (2 * R) / nu))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t => ‖b t‖) Filter.atTop (nhds 0) := hscaled_residual_zero
      have h2 : Filter.Tendsto (fun t => ‖q t‖) Filter.atTop (nhds 0) := hyosida_zero
      have h3 := (h2.mul_const (2 * R)).div_const nu
      have h4 := Real.continuous_sqrt.continuousAt.tendsto.comp h3
      simpa [Function.comp_def] using h1.add h4
    refine squeeze_zero' (g := fun t => ‖b t‖ + Real.sqrt (‖q t‖ * (2 * R) / nu)) ?_ ?_ hupper
    · exact Filter.Eventually.of_forall fun t => distanceFromSet_nonneg_local _ _ _
    · filter_upwards [eventually_ge_atTop t0] with t ht
      have htri := distanceFromSet_triangle_local (x t) (z t) (zeroSet A) hS
      have heq : x t - z t = b t := by dsimp [z]; abel
      rw [heq] at htri
      exact htri.trans (add_le_add_right (hdist_bound t ht) _)
  refine ⟨hdist, ?_⟩
  intro zbar hsingleton
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm : Filter.Tendsto (fun t => ‖x t - zbar‖) Filter.atTop (nhds 0) := by
    simpa only [hsingleton, distanceFromSet_singleton_eq_norm] using hdist
  exact hnorm

theorem continuous_quadratic_growth_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (x : ℝ → H) (t0 alpha epsilon : ℝ)
    (hgrowth : HasQuadraticGrowth A) (ht0 : 0 < t0) (halpha : 2 < alpha)
    (hepsilon : 2 / (alpha - 2) < epsilon)
    (hx : DifferentiableOn ℝ x (Ioi t0))
    (hv : DifferentiableOn ℝ (deriv x) (Ioi t0))
    (equation12 : ∀ t > t0, ∀ hlam : 0 < (1 + epsilon) * t ^ 2 / alpha ^ 2,
      deriv (deriv x) t + (alpha / t) • deriv x t +
        A.yosidaRegularization hA _ hlam (x t) = 0) :
    Tendsto (fun t => distanceFromSet (x t) (zeroSet A)
      (by rcases hgrowth with ⟨_, hS, _, _, _⟩; exact hS)) atTop (nhds 0) ∧
      ∀ zbar, zeroSet A = {zbar} → Tendsto x atTop (nhds zbar) := by
  obtain ⟨z, hz⟩ := (show (zeroSet A).Nonempty from by
    rcases hgrowth with ⟨_, hS, _, _, _⟩
    exact hS)
  let lambda (t : ℝ) : ℝ := (1 + epsilon) * t ^ 2 / alpha ^ 2
  have hlambdacont : Continuous lambda := by fun_prop
  have ha : 0 < alpha := by linarith
  have he : 0 < epsilon := (div_pos (by norm_num) (by linarith)).trans hepsilon
  have hlambdapos (t : ℝ) (ht : t ∈ Ioi t0) : 0 < lambda t := by
    have ht' : 0 < t := ht0.trans ht
    dsimp [lambda]
    positivity
  let Y (rho : ℝ) (u : H) : H :=
    if h : 0 < rho then A.yosidaRegularization hA rho h u else 0
  have hYsel (rho : ℝ) (hrho : 0 < rho) (u : H) :
      Y rho u ∈ paperYosidaApproximation A rho hrho u := by
    rw [paperYosidaApproximation_eq_foundation A hA, Function.toSetValuedOperator_apply,
      Set.mem_singleton_iff]
    simp only [Y, dif_pos hrho]
  let q (t : ℝ) := lambda t • Y (lambda t) (x t)
  have hq : ContinuousOn q (Ioi t0) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    change Tendsto q (nhds t) (nhds (q t))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hx' := (hx t ht).continuousWithinAt.continuousAt (Ioi_mem_nhds ht)
    have hmajor : Tendsto (fun s => 2 * ‖x t - x s‖ +
        2 * ‖x t - z‖ * |lambda t - lambda s| / lambda t) (nhds t) (nhds 0) := by
      have hcont : ContinuousAt (fun s => 2 * ‖x t - x s‖ +
          2 * ‖x t - z‖ * |lambda t - lambda s| / lambda t) t :=
        ((continuousAt_const.sub hx').norm.const_mul _).add
          (((continuousAt_const.sub hlambdacont.continuousAt).abs.const_mul _).div_const _)
      simpa using hcont.tendsto
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hmajor
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [norm_sub_rev]
    exact scaled_yosida_residual_comparison A hA Y (lambda t) (lambda s)
      (x t) (x s) z hz (hlambdapos t ht) (hlambdapos s hs) hYsel
  have hy : ContinuousOn (fun t => Y (lambda t) (x t)) (Ioi t0) := by
    have hinv := hlambdacont.continuousOn.inv₀ (fun t ht => (hlambdapos t ht).ne')
    apply (hinv.smul hq).congr
    intro t ht
    simp [q, smul_smul, (hlambdapos t ht).ne']
  have hadd : ContinuousOn (deriv (deriv x)) (Ioi t0) := by
    have hratio : ContinuousOn (fun t : ℝ => alpha / t) (Ioi t0) :=
      continuousOn_const.div continuousOn_id (fun t ht => (ht0.trans ht).ne')
    apply ((hratio.smul hv.continuousOn).add hy).neg.congr
    intro t ht
    change deriv (deriv x) t = -((alpha / t) • deriv x t + Y (lambda t) (x t))
    apply eq_neg_of_add_eq_zero_left
    simpa only [Y, dif_pos (hlambdapos t ht), ← add_assoc] using equation12 t ht (hlambdapos t ht)
  have hx2 : ContDiffOn ℝ 2 x (Ioi t0) := by
    have hv1 : ContDiffOn ℝ (0 + 1) (deriv x) (Ioi t0) :=
      (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
        ⟨hv, by simp, contDiffOn_zero.mpr hadd⟩
    exact (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mpr
      ⟨hx, by simp, hv1⟩
  -- A smooth change of parameter gives a global extension that agrees on a tail.
  let a := t0 + 1
  let rho (t : ℝ) := a + Real.smoothTransition (t - a) * (t - a)
  have hrho : ContDiff ℝ 2 rho := by
    have hsub : ContDiff ℝ 2 (fun t : ℝ => t - a) := contDiff_id.sub contDiff_const
    exact contDiff_const.add ((Real.smoothTransition.contDiff.comp hsub).mul hsub)
  have hrange (t : ℝ) : rho t ∈ Ioi t0 := by
    change t0 < a + Real.smoothTransition (t - a) * (t - a)
    have ha' : t0 < a := by dsimp [a]; linarith
    rcases le_total t a with h | h
    · simpa [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)] using ha'
    · exact ha'.trans_le (le_add_of_nonneg_right
        (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr h)))
  let X := x ∘ rho
  have hX : ContDiff ℝ 2 X := contDiff_iff_contDiffAt.mpr fun t =>
    (hx2.contDiffAt (Ioi_mem_nhds (hrange t))).comp t hrho.contDiffAt
  have htail (t : ℝ) (ht : a + 1 < t) : X t = x t := by
    have h : 1 ≤ t - a := by linarith
    simp only [X, Function.comp_apply, rho, Real.smoothTransition.one_of_one_le h, one_mul]
    congr 1
    ring
  have hdloc (t : ℝ) (ht : a + 1 < t) : deriv X t = deriv x t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact htail r hr
  have hddloc (t : ℝ) (ht : a + 1 < t) : deriv (deriv X) t = deriv (deriv x) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact hdloc r hr
  have hcut : 0 < a + 2 := by dsimp [a]; linarith
  obtain ⟨hdist, hsingle⟩ := continuous_quadratic_growth_convergence_of_contDiff
    A hA Y X (a + 2) alpha epsilon hgrowth hcut halpha hepsilon hYsel hX (by
      intro t ht
      have ht' : a + 1 < t := by linarith
      have ht0' : t0 < t := by dsimp [a] at ht; linarith
      rw [hddloc t ht', hdloc t ht', htail t ht']
      change deriv (deriv x) t + (alpha / t) • deriv x t + Y (lambda t) (x t) = 0
      unfold Y
      rw [dif_pos (hlambdapos t ht0')]
      exact equation12 t ht0' (hlambdapos t ht0'))
  have heq : X =ᶠ[atTop] x := (eventually_gt_atTop (a + 1)).mono htail
  exact ⟨hdist.congr' (heq.mono fun _ ht =>
      congrArg (fun u : H => distanceFromSet u (zeroSet A) ⟨z, hz⟩) ht),
    fun zbar hzbar => (hsingle zbar hzbar).congr' heq⟩
