import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.prop_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_7
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_8
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_9
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_lem_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_2
open Filter MeasureTheory Set

private theorem continuous_inertial_residual_decay (w : ℝ → ℝ) (t0 K : ℝ)
    (ht0 : 0 < t0) (hK : 0 < K) (hw : ∀ t, 0 ≤ w t)
    (hlip : ∀ (a : ℝ) (ha : t0 ≤ a), LipschitzOnWith ⟨K / a, div_nonneg hK.le
      (ht0.le.trans ha)⟩ w (Ici a))
    (hint : IntegrableOn (fun t => w t * (2 * K / t)) (Ici (2 * t0))) :
    Tendsto w atTop (nhds 0) := by
  let T := 2 * t0
  let eta : ℝ → ℝ := fun t => 2 * K / t
  have hT : 0 < T := by dsimp [T]; positivity
  have hTa : t0 ≤ T := by dsimp [T]; linarith
  have hnot : ¬ IntegrableOn eta (Ici T) := by
    intro h
    have hi := (((integrableOn_Ici_iff_integrableOn_Ioi).mp h).const_mul (2 * K)⁻¹).congr
      (g := fun t : ℝ => t ^ (-1 : ℝ)) (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have ht' : 0 < t := hT.trans ht
        rw [Real.rpow_neg_one]
        dsimp [eta]
        field_simp [ht'.ne', hK.ne'])
    have := (integrableOn_Ioi_rpow_iff hT).mp hi
    linarith
  refine vanishing_of_weighted_integrable w eta T (fun t _ => hw t)
    (fun t ht => div_nonneg (by positivity) (hT.le.trans ht)) hnot hint ?_ ?_ ?_
  · intro a b ha hab
    have hl := (hlip a (hTa.trans ha)).mono (uIcc_of_le hab.le ▸ Icc_subset_Ici_self)
    exact hl.absolutelyContinuousOnInterval
  · intro a b ha hab
    apply ContDiffOn.absolutelyContinuousOnInterval
    refine contDiffOn_const.div contDiffOn_id (fun t ht => ?_)
    rw [uIcc_of_le hab.le] at ht
    exact (hT.trans_le (ha.trans ht.1)).ne'
  · have hae := ((hlip T hTa).mono (Ioi_subset_Ici_self)).ae_differentiableWithinAt_real
      measurableSet_Ioi
    filter_upwards [hae, ae_restrict_mem (μ := volume) measurableSet_Ioi] with t hd ht
    have htpos : 0 < t := hT.trans ht
    have hhalf : t0 ≤ t / 2 := by change 2 * t0 < t at ht; linarith
    refine ⟨(hd.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt, ?_⟩
    have hb := norm_deriv_le_of_lipschitzOn
      (Ici_mem_nhds (show t / 2 < t by linarith)) (hlip (t / 2) hhalf)
    change |deriv w t| ≤ 2 * K / t
    rw [← Real.norm_eq_abs]
    convert hb using 1
    change 2 * K / t = K / (t / 2)
    field_simp

/-! Theorem 2.1: weak convergence of the continuous inertial dynamics. -/
private theorem continuous_inertial_weak_convergence_of_contDiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x : ℝ → H) (initialTime alpha epsilon : ℝ)
    (hS : (zeroSet A).Nonempty) (htInitial : 0 < initialTime)
    (halpha : 2 < alpha) (hepsilon : 2 / (alpha - 2) < epsilon)
    (hx : ContDiff ℝ 2 x)
    (equation12 : ∀ t > initialTime, ∀ hlam : 0 < (1 + epsilon) * t ^ 2 / alpha ^ 2,
      deriv (deriv x) t + (alpha / t) • deriv x t +
        A.yosidaRegularization hA _ hlam (x t) = 0) :
    (∃ z ∈ zeroSet A, Filter.Tendsto (fun t => toWeakSpace ℝ H (x t)) Filter.atTop (nhds (toWeakSpace ℝ H z))) ∧
      Filter.Tendsto (fun t => ‖deriv x t‖) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => ‖deriv (deriv x) t‖) Filter.atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hS
  let t0 := initialTime + 1
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  have ha : 0 < alpha := by linarith
  have he : 0 < epsilon := (div_pos (by norm_num) (by linarith)).trans hepsilon
  let lambda (t : ℝ) : ℝ := (1 + epsilon) * t ^ 2 / alpha ^ 2
  have hlambda (t : ℝ) (ht : t0 ≤ t) : 0 < lambda t := by
    have ht' := ht0.trans_le ht
    dsimp [lambda]
    positivity
  let Y (rho : ℝ) (u : H) : H :=
    if h : 0 < rho then A.yosidaRegularization hA rho h u else 0
  have yosida_selection (rho : ℝ) (hrho : 0 < rho) (u : H) :
      Y rho u ∈ paperYosidaApproximation A rho hrho u := by
    rw [paperYosidaApproximation_eq_foundation A hA, Function.toSetValuedOperator_apply,
      Set.mem_singleton_iff]
    simp only [Y, dif_pos hrho]
  have heq (t : ℝ) (ht : t0 ≤ t) :
      deriv (deriv x) t + (alpha / t) • deriv x t + Y (lambda t) (x t) = 0 := by
    have htt : initialTime < t := by dsimp [t0] at ht; linarith
    simpa only [Y, dif_pos (hlambda t ht)] using equation12 t htt (hlambda t ht)
  rcases continuous_trajectory_apriori_estimates A hA Y x t0 alpha epsilon z hz ht0 halpha
    hepsilon yosida_selection hx heq with ⟨hbounded, ⟨Cv, hvel⟩, ⟨Ca, hacc⟩, hvelInt⟩
  have htinverse : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hvelocity : Filter.Tendsto (fun t => ‖deriv x t‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards with t
      exact norm_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
      exact hvel t ht
    · simpa only [div_eq_mul_inv, mul_zero] using
        ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => Cv) Filter.atTop (nhds Cv)).mul htinverse)
  have hacceleration : Filter.Tendsto (fun t => ‖deriv (deriv x) t‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · filter_upwards with t
      exact norm_nonneg _
    · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
      exact hacc t ht
    · simpa [div_eq_mul_inv, inv_pow] using
        (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => Ca) Filter.atTop (nhds Ca)).mul
          (htinverse.pow 2)
  refine ⟨?_, hvelocity, hacceleration⟩
  let D := Ici t0
  let q (t : ℝ) := lambda t • Y (lambda t) (x t)
  let theta (t : ℝ) := t * lambda t * ‖Y (lambda t) (x t)‖ ^ 2
  have hlcont : Continuous lambda := by fun_prop
  have hxdiff : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hvreg : ContDiff ℝ 1 (deriv x) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) x from hx)).2.2
  have hdx (t : ℝ) (ht : t0 ≤ t) : derivWithin x D t = deriv x t :=
    (hxdiff t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t0 t ht)
  have hYeq (t : ℝ) (ht : t ∈ D) : Y (lambda t) (x t) =
      -(deriv (deriv x) t + (alpha / t) • deriv x t) := by
    have hh := heq t ht
    apply eq_neg_of_add_eq_zero_right
    exact hh
  have htheta : ContinuousOn theta D := by
    have hxacc : Continuous (deriv (deriv x)) :=
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0 + 1) (deriv x) from hvreg)).2.2).continuous
    have htdiv : ContinuousOn (fun t : ℝ => alpha / t) D :=
      continuousOn_const.div continuousOn_id (fun t ht => (ht0.trans_le ht).ne')
    have hy : ContinuousOn (fun t => Y (lambda t) (x t)) D :=
      (hxacc.continuousOn.add (htdiv.smul hvreg.continuous.continuousOn)).neg.congr hYeq
    exact (continuousOn_id.mul hlcont.continuousOn).mul (hy.norm.pow 2)
  have henergy (u : H) (hu : u ∈ zeroSet A) :
      (∃ l : ℝ, Tendsto (fun t => ‖x t - u‖) atTop (nhds l)) ∧ IntegrableOn theta D := by
    let w (t : ℝ) := (1 / 2 : ℝ) * ‖x t - u‖ ^ 2
    have hwreg : ContDiff ℝ 2 w := by
      exact contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) (hx.sub contDiff_const))
    have hwdreg : ContDiff ℝ 1 (deriv w) :=
      (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) w from hwreg)).2.2
    have hwD : EqOn (derivWithin w D) (deriv w) D := by
      intro t ht
      exact ((hwreg.differentiable (by norm_num)) t).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici t0 t ht)
    have hAC (T : ℝ) (hT : t0 ≤ T) :
        AbsolutelyContinuousOnInterval (derivWithin w D) t0 T := by
      have hTsub : uIcc t0 T ⊆ D := by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self
      exact (hwdreg.contDiffOn.congr (fun t ht => hwD (hTsub ht))).absolutelyContinuousOnInterval
    have hJ (t : ℝ) (ht : t0 < t) :
        HasDerivWithinAt (derivWithin x D)
          (-((alpha / t) • derivWithin x D t +
            A.yosidaRegularization hA (lambda t) (hlambda t ht.le) (x t))) D t := by
      have hdd := (hvreg.differentiable (by norm_num) t).hasDerivAt
      rw [hdx t ht.le]
      have he' : deriv (deriv x) t =
          -((alpha / t) • deriv x t +
            A.yosidaRegularization hA (lambda t) (hlambda t ht.le) (x t)) := by
        have h := heq t ht.le
        rw [show Y (lambda t) (x t) = A.yosidaRegularization hA (lambda t)
          (hlambda t ht.le) (x t) by simp [Y, hlambda t ht.le], add_assoc] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [← he']
      exact hdd.hasDerivWithinAt.congr (fun r hr => hdx r hr) (hdx t ht.le)
    have hineq : ∀ᵐ t ∂volume.restrict (Ioi t0),
        t * deriv (derivWithin w D) t + alpha * derivWithin w D t + theta t ≤
          t * ‖deriv x t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' := ht0.trans ht
      have h := anchor_energy_inequality A hA x lambda alpha t0 u ht0 hu hlambda
        hlcont.continuousOn hxdiff.differentiableOn hJ t ht.le
      change derivWithin (derivWithin w D) D t + (alpha / t) * derivWithin w D t +
        lambda t * ‖A.yosidaRegularization hA (lambda t) (hlambda t ht.le) (x t)‖ ^ 2 ≤
          ‖derivWithin x D t‖ ^ 2 at h
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hdx t ht.le] at h
      have hm := mul_le_mul_of_nonneg_left h ht'.le
      have hcoeff : t * (alpha / t) = alpha := by field_simp
      dsimp [theta]
      simp only [Y, dif_pos (hlambda t ht.le)]
      nlinarith only [hm, congrArg (fun a => a * derivWithin w D t) hcoeff]
    obtain ⟨_, ⟨l, hl⟩, hi⟩ := weighted_differential_inequality w theta
      (fun t => t * ‖deriv x t‖ ^ 2) t0 alpha ht0 (by linarith)
      (fun t ht => by have := ht0.trans_le ht; have := hlambda t ht; dsimp [theta]; positivity)
      (fun t ht => mul_nonneg (ht0.le.trans ht) (sq_nonneg _))
      (hwreg.contDiffOn.of_le (by norm_num)) hAC
      (htheta.aestronglyMeasurable measurableSet_Ici) ⟨0, fun _ _ => by dsimp [w]; positivity⟩
      hineq hvelInt
    refine ⟨⟨Real.sqrt (2 * l), ?_⟩, hi⟩
    have hl' := (hl.const_mul 2).sqrt
    convert hl' using 1
    ext t
    dsimp [w]
    rw [show 2 * ((1 / 2 : ℝ) * ‖x t - u‖ ^ 2) = ‖x t - u‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbounded
  let R := max M 0 + ‖z‖
  have hR0 : 0 ≤ R := add_nonneg (le_max_right _ _) (norm_nonneg _)
  have hR (t : ℝ) (ht : t0 ≤ t) : ‖x t - z‖ ≤ R := by
    exact (norm_sub_le _ _).trans (add_le_add_left
      ((hM (x t) ⟨t, ht, rfl⟩).trans (le_max_left _ _)) _)
  have hqR (t : ℝ) (ht : t0 ≤ t) : ‖q t‖ ≤ R := by
    let g := Y (lambda t) (x t)
    have hlam := hlambda t ht
    rcases yosida_regularization_properties A hA (lambda t) 1 hlam zero_lt_one with
      ⟨_, _, hcoco, _, _, hzero⟩
    have hzero' : (0 : H) ∈ paperYosidaApproximation A (lambda t) hlam z := by
      change z ∈ {u | 0 ∈ paperYosidaApproximation A (lambda t) hlam u}
      rwa [← hzero]
    have hco : lambda t * ‖g‖ ^ 2 ≤ inner ℝ g (x t - z) := by
      simpa using hcoco (x t) z g 0 (yosida_selection (lambda t) hlam (x t)) hzero'
    have hip := hco.trans (real_inner_le_norm _ _)
    change ‖lambda t • g‖ ≤ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    rcases eq_or_lt_of_le (norm_nonneg g) with hg | hg
    · rw [← hg, mul_zero]
      exact hR0
    · apply le_trans _ (hR t ht)
      apply (mul_le_mul_iff_left₀ hg).mp
      nlinarith only [hip]
  let V := max Cv 0
  have hV : 0 ≤ V := le_max_right _ _
  have hspeed (a s t : ℝ) (ha : t0 ≤ a) (hs : a ≤ s) (hst : s ≤ t) :
      ‖x t - x s‖ ≤ (V / a) * (t - s) := by
    have ha' := ht0.trans_le ha
    apply norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r _ => (hxdiff r).hasDerivAt.hasDerivWithinAt) _ t ⟨hst, le_rfl⟩
    intro r hr
    have har := hs.trans hr.1
    exact (hvel r (ha.trans har)).trans
      ((div_le_div_of_nonneg_right (le_max_left _ _) (ha'.le.trans har)).trans
        (div_le_div_of_nonneg_left hV ha' har))
  let K := 2 * R * (2 * V + 4 * R) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let w (t : ℝ) : ℝ := ‖q t‖ ^ 2
  have hslope (a s t : ℝ) (ha : t0 ≤ a) (hs : a ≤ s) (hst : s ≤ t) :
      |w t - w s| ≤ (K / a) * (t - s) := by
    have ha' := ht0.trans_le ha
    have hs0 := ha.trans hs
    have ht0' := hs0.trans hst
    have ht' := ht0.trans_le ht0'
    have hs' := ht0.trans_le hs0
    have hlampos := hlambda t ht0'
    let c := (1 + epsilon) / alpha ^ 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hlam (r : ℝ) : lambda r = c * r ^ 2 := by dsimp [lambda, c]; ring
    have horder : lambda s ≤ lambda t := by
      rw [hlam, hlam]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs'.le hst _) hc.le
    have hparam : |lambda t - lambda s| / lambda t ≤ 2 * (t - s) / t := by
      rw [abs_of_nonneg (sub_nonneg.mpr horder), hlam, hlam]
      apply (div_le_div_iff₀ (by positivity) ht').mpr
      have hd := mul_nonneg (sq_nonneg (t - s)) (mul_nonneg hc.le ht'.le)
      nlinarith only [hd]
    have hb : 2 * (t - s) / t ≤ 2 * (t - s) / a :=
      div_le_div_of_nonneg_left (by linarith) ha' (hs.trans hst)
    have hcmp := scaled_yosida_residual_comparison A hA Y (lambda t) (lambda s)
      (x t) (x s) z hz hlampos (hlambda s hs0) yosida_selection
    change ‖q t - q s‖ ≤ _ at hcmp
    have hparam' : 2 * ‖x t - z‖ * |lambda t - lambda s| / lambda t ≤
        2 * R * (2 * (t - s) / a) := by
      rw [mul_div_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hR t ht0') (by norm_num))
        (hparam.trans hb) (div_nonneg (abs_nonneg _) hlampos.le) (by positivity)
    have hqdiff : ‖q t - q s‖ ≤ ((2 * V + 4 * R) / a) * (t - s) := by
      calc
        ‖q t - q s‖ ≤ 2 * (V / a * (t - s)) + 2 * R * (2 * (t - s) / a) := by
          linarith only [hcmp, hparam', hspeed a s t ha hs hst]
        _ = _ := by ring
    have hsq :
        |w t - w s| = |‖q t‖ - ‖q s‖| * (‖q t‖ + ‖q s‖) := by
      dsimp [w]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_comm _ _
    rw [hsq]
    have hmul := mul_le_mul ((abs_norm_sub_norm_le _ _).trans hqdiff)
      (add_le_add (hqR t ht0') (hqR s hs0)) (by positivity)
      (mul_nonneg (by positivity : 0 ≤ (2 * V + 4 * R) / a) (sub_nonneg.mpr hst))
    refine hmul.trans ?_
    have hle : (2 * R * (2 * V + 4 * R)) / a ≤ K / a :=
      div_le_div_of_nonneg_right (by dsimp [K]; linarith) ha'.le
    calc
      ((2 * V + 4 * R) / a) * (t - s) * (R + R) =
          (2 * R * (2 * V + 4 * R)) / a * (t - s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hst)
  have hlip (a : ℝ) (ha : t0 ≤ a) : LipschitzOnWith
      ⟨K / a, div_nonneg hK.le (ht0.le.trans ha)⟩ w (Ici a) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    change dist (w s) (w t) ≤ K / a * dist s t
    rcases le_total s t with h | h
    · rw [dist_comm (w s), dist_comm s, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hslope a s t ha hs h
    · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hslope a t s ha ht h
  have hInt : IntegrableOn (fun t => w t * (2 * K / t)) (Ici (2 * t0)) := by
    have hsub : Ici (2 * t0) ⊆ D := Ici_subset_Ici.mpr (by linarith)
    let c := (1 + epsilon) / alpha ^ 2
    refine (((henergy z hz).2.mono_set hsub).const_mul (2 * K * c)).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    have ht' := ht0.trans_le (hsub ht)
    have hlam := hlambda t (hsub ht)
    dsimp [theta, w, q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam, mul_pow]
    have hlam : lambda t = c * t ^ 2 := by dsimp [lambda, c]; ring
    rw [hlam]
    field_simp
    <;> ring
  have hw0 := continuous_inertial_residual_decay w t0 K ht0 hK (fun t => sq_nonneg _) hlip hInt
  have hq0 : Tendsto q atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [w, Real.sqrt_sq (norm_nonneg _)] using hw0.sqrt
  have hstrong : Tendsto (fun t => Y (lambda t) (x t)) atTop (nhds 0) := by
    have hv : Tendsto (deriv x) atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hvelocity
    have ha' : Tendsto (deriv (deriv x)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hacceleration
    have ht : Tendsto (fun t : ℝ => alpha / t) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using htinverse.const_mul alpha
    have hh := (ha'.add (ht.smul hv)).neg
    apply (show Tendsto (fun t => -(deriv (deriv x) t + (alpha / t) • deriv x t)) atTop
      (nhds 0) by simpa using hh).congr'
    exact (eventually_ge_atTop t0).mono fun t ht => (hYeq t ht).symm
  apply opialContinuousPaperFormulation (zeroSet A) x ⟨z, hz⟩
    (fun u hu => (henergy u hu).1)
  intro u φ _ hφ hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.eventually (eventually_ge_atTop t0))
  let ψ (n : ℕ) := φ (n + N)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := by
    rw [tendsto_atTop]
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    omega
  have hψ : Tendsto ψ atTop atTop := hφ.comp hshift
  have hqψ := hq0.comp hψ
  have hYψ := hstrong.comp hψ
  have hweakQ := ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hqψ
  have hweakX := hu.comp hshift
  have hweak : Tendsto (fun n => toWeakSpace ℝ H (x (ψ n) - q (ψ n))) atTop
      (nhds (toWeakSpace ℝ H u)) := by
    simpa [ψ, Function.comp_def] using hweakX.sub hweakQ
  exact maximalMonotoneGraphWeakStrongClosed A hA u 0
    (fun n => x (ψ n) - q (ψ n)) (fun n => Y (lambda (ψ n)) (x (ψ n))) hweak hYψ (by
      intro n
      have ht := hN (n + N) (by omega)
      have hlam := hlambda (ψ n) ht
      exact paperYosidaApproximation_mem_original A hA (lambda (ψ n)) hlam
        (yosida_selection _ hlam _))

theorem continuous_inertial_weak_convergence {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x : ℝ → H) (t0 alpha epsilon : ℝ)
    (hS : (zeroSet A).Nonempty) (ht0 : 0 < t0)
    (halpha : 2 < alpha) (hepsilon : 2 / (alpha - 2) < epsilon)
    (hx : DifferentiableOn ℝ x (Ioi t0))
    (hv : DifferentiableOn ℝ (deriv x) (Ioi t0))
    (equation12 : ∀ t > t0, ∀ hlam : 0 < (1 + epsilon) * t ^ 2 / alpha ^ 2,
      deriv (deriv x) t + (alpha / t) • deriv x t +
        A.yosidaRegularization hA _ hlam (x t) = 0) :
    (∃ z ∈ zeroSet A, Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop
      (nhds (toWeakSpace ℝ H z))) ∧
      Tendsto (fun t => ‖deriv x t‖) atTop (nhds 0) ∧
      Tendsto (fun t => ‖deriv (deriv x) t‖) atTop (nhds 0) := by
  obtain ⟨z, hz⟩ := hS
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
  -- Reparameterize only a bounded initial interval to obtain a global C² extension.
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
  have hloc (t : ℝ) (ht : a + 1 < t) : X =ᶠ[nhds t] x := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact htail r hr
  have hdloc (t : ℝ) (ht : a + 1 < t) : deriv X t = deriv x t := (hloc t ht).deriv_eq
  have hddloc (t : ℝ) (ht : a + 1 < t) : deriv (deriv X) t = deriv (deriv x) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact hdloc r hr
  have hcut : 0 < a + 1 := by dsimp [a]; linarith
  obtain ⟨⟨u, hu, hweak⟩, hvlim, halim⟩ :=
    continuous_inertial_weak_convergence_of_contDiff A hA X (a + 1) alpha epsilon
      ⟨z, hz⟩ hcut halpha hepsilon hX (by
        intro t ht hlam
        rw [hddloc t ht, hdloc t ht, htail t ht]
        exact equation12 t (by dsimp [a] at ht; linarith) hlam)
  refine ⟨⟨u, hu, hweak.congr' ?_⟩, hvlim.congr' ?_, halim.congr' ?_⟩
  · exact (eventually_gt_atTop (a + 1)).mono fun t ht => congrArg _ (htail t ht)
  · exact (eventually_gt_atTop (a + 1)).mono fun t ht => congrArg norm (hdloc t ht)
  · exact (eventually_gt_atTop (a + 1)).mono fun t ht => congrArg norm (hddloc t ht)
