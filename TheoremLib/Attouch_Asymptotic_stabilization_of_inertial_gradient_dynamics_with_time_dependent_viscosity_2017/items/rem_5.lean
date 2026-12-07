import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_3
import Foundation.Optimization.Argmin

open Filter
open scoped InnerProductSpace

private theorem rem5_integral_tail
    {a b : ℝ} {q : ℝ → ℝ} (hab : a ≤ b)
    (hq : MeasureTheory.IntegrableOn q (Set.Ioc a b)) :
    (∫ t in a..b, ∫ z in t..b, q z) = ∫ z in a..b, (z - a) * q z := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc a b)
  haveI : MeasureTheory.IsFiniteMeasure μ := by
    dsimp only [μ]
    rw [MeasureTheory.isFiniteMeasure_restrict, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let k := S.indicator (fun p => q p.2)
  have hk : MeasureTheory.Integrable k (μ.prod μ) := by
    have hqμ : MeasureTheory.Integrable q μ := hq
    exact (hqμ.comp_snd μ).indicator hS
  have hinner {t : ℝ} (ht : t ∈ Set.Ioc a b) :
      (∫ z, k (t, z) ∂μ) = ∫ z in t..b, q z := by
    have hset : Set.Ioi t ∩ Set.Ioc a b = Set.Ioc t b := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.1.trans h.1, h.2⟩⟩
    change (∫ z, (Set.Ioi t).indicator q z ∂μ) = _
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le ht.2,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioi,
      hset]
  have houter {z : ℝ} (hz : z ∈ Set.Ioc a b) :
      (∫ t, k (t, z) ∂μ) = (z - a) * q z := by
    change (∫ t, (Set.Iio z).indicator (fun _ => q z) t ∂μ) = _
    rw [MeasureTheory.integral_indicator measurableSet_Iio,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iio]
    have hset : Set.Iio z ∩ Set.Ioc a b = Set.Ioo a z := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hz.2⟩⟩
    rw [hset, MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hz.1.le), smul_eq_mul]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  change (∫ t, (∫ z in t..b, q z) ∂μ) = ∫ z, (z - a) * q z ∂μ
  calc
    _ = ∫ t, (∫ z, k (t, z) ∂μ) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.self_mem_ae_restrict
        (μ := MeasureTheory.volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
      exact (hinner ht).symm
    _ = ∫ z, (∫ t, k (t, z) ∂μ) ∂μ := MeasureTheory.integral_integral_swap hk
    _ = _ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.self_mem_ae_restrict
        (μ := MeasureTheory.volume) (measurableSet_Ioc (a := a) (b := b))] with z hz
      exact houter hz

set_option maxHeartbeats 800000 in
/-- The strong convergence result attributed to Balti and May in Remark 6.4. -/
theorem rem_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r α : ℝ) (g x : ℝ → H) (Phi : H → ℝ)
    (hr : 0 < r) (hα : 0 < α ∧ α < 1) (heven : ∀ z : H, Phi (-z) = Phi z)
    (_ht₀ : 0 < t₀) (_hPhi : ContDiff ℝ 1 Phi)
    (htraj : IsPerturbedInertialGradientTrajectory t₀
      (fun t => r / t ^ α) Phi x g)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hmin : (Optimization.argminSet Phi).Nonempty)
    (hg : MeasureTheory.IntegrableOn (fun t => t ^ ((α + 1) / 2) * ‖g t‖) (Set.Ici t₀)) :
    ∃ xstar : H, Filter.Tendsto x atTop (nhds xstar) := by
  have hzero : ∀ z : H, Phi 0 ≤ Phi z := by
    intro z
    obtain ⟨_, hconvexity⟩ := hconvex
    have hmid := hconvexity (Set.mem_univ z) (Set.mem_univ (-z))
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    have hpoint : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • (-z) = 0 := by simp
    rw [hpoint, heven z] at hmid
    simpa only [smul_eq_mul, ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      one_mul] using hmid
  let I := Set.Ici t₀
  let v := derivWithin x I
  let energy := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + (Phi (x t) - Phi 0)
  have henergy_nonneg (t : ℝ) : 0 ≤ energy t :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr (hzero (x t)))
  obtain ⟨hx, heq⟩ := htraj
  have hv : ContDiffOn ℝ 1 v I :=
    hx.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have henergy (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt energy
        (⟪v t, g t⟫_ℝ - (r / t ^ α) * ‖v t‖ ^ 2) I t := by
    obtain ⟨hPhi, hode⟩ := heq t ht
    change derivWithin v I t + (r / t ^ α) • v t + gradient Phi (x t) = g t at hode
    have hdx : HasDerivWithinAt x (v t) I t :=
      (hx.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hdv := (hv.differentiableOn_one t ht).hasDerivWithinAt
    have hpotential :=
      (hasGradientAt_iff_hasFDerivAt.mp hPhi.hasGradientAt).comp_hasDerivWithinAt t hdx
    rw [InnerProductSpace.toDual_apply_apply] at hpotential
    have hderiv :=
      ((hdv.norm_sq.const_mul (1 / 2 : ℝ)).add (hpotential.sub_const (Phi 0)))
    change HasDerivWithinAt energy
      ((1 / 2 : ℝ) * (2 * ⟪v t, derivWithin v I t⟫_ℝ) +
        ⟪gradient Phi (x t), v t⟫_ℝ) I t at hderiv
    have hbalance := congrArg (fun y : H => ⟪v t, y⟫_ℝ) hode
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hbalance
    rw [real_inner_comm (gradient Phi (x t)) (v t)] at hbalance
    convert hderiv using 1 <;> linarith only [hbalance]
  have hsupport (t : ℝ) (ht : t ∈ I) (y : H) :
      ⟪gradient Phi (x t), y - x t⟫_ℝ ≤ Phi y - Phi (x t) := by
    let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap (x t) y
    have hc : ConvexOn ℝ Set.univ (Phi ∘ line) := by
      simpa only [Set.preimage_univ] using hconvex.comp_affineMap line
    have hline : HasDerivAt (fun u : ℝ => line u) (y - x t) 0 := by
      simpa only [line, AffineMap.lineMap_apply_module', one_smul] using
        (((hasDerivAt_id' (x := (0 : ℝ))).smul_const (y - x t)).add_const (x t))
    have hd := (hasGradientAt_iff_hasFDerivAt.mp (heq t ht).1.hasGradientAt)
    have hdline := hd.comp_hasDerivAt_of_eq 0 hline (by simp [line])
    rw [InnerProductSpace.toDual_apply_apply] at hdline
    have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hdline
    simpa [slope, line] using hs
  let distanceVelocity := fun (y : H) (t : ℝ) => ⟪x t - y, v t⟫_ℝ
  have hcompare (y : H) (t : ℝ) (ht : t ∈ I) :
      let acceleration := ⟪x t - y, derivWithin v I t⟫_ℝ + ‖v t‖ ^ 2
      HasDerivWithinAt (fun u => (1 / 2 : ℝ) * ‖x u - y‖ ^ 2)
          (distanceVelocity y t) I t ∧
        HasDerivWithinAt (distanceVelocity y) acceleration I t ∧
        acceleration + (r / t ^ α) * distanceVelocity y t ≤
          ‖v t‖ ^ 2 + (Phi y - Phi (x t)) + ⟪x t - y, g t⟫_ℝ := by
    have hdx : HasDerivWithinAt x (v t) I t :=
      (hx.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hdv := (hv.differentiableOn_one t ht).hasDerivWithinAt
    have hdist := (hdx.sub_const y).norm_sq.const_mul (1 / 2 : ℝ)
    have hdist' := (hdx.sub_const y).inner ℝ hdv
    have hode := (heq t ht).2
    change derivWithin v I t + (r / t ^ α) • v t + gradient Phi (x t) = g t at hode
    have hbalance := congrArg (fun z : H => ⟪x t - y, z⟫_ℝ) hode
    simp only [inner_add_right, real_inner_smul_right] at hbalance
    have hs := hsupport t ht y
    rw [real_inner_comm (y - x t) (gradient Phi (x t)),
      ← neg_sub (x t) y, inner_neg_left] at hs
    dsimp [distanceVelocity]
    refine ⟨?_, ?_, ?_⟩
    · convert hdist using 1
      ring
    · simpa only [real_inner_self_eq_norm_sq] using hdist'
    · linarith only [hbalance, hs]
  let radial := fun t => (1 / 2 : ℝ) * ‖x t‖ ^ 2
  let weight := fun (t : ℝ) => t ^ (α + 1)
  let weightRate := fun (t : ℝ) => (α + 1) * t ^ α
  let weightedEnergy := fun t =>
    weight t * energy t + weightRate t * distanceVelocity 0 t + ((α + 1) * r) * radial t
  have hweighted (t : ℝ) (ht : t ∈ I) (htpos : 0 < t) :
      ∃ D : ℝ, HasDerivWithinAt weightedEnergy D I t ∧
        D ≤ ((3 / 2 : ℝ) * weightRate t - r * t) * ‖v t‖ ^ 2 +
          weight t * ⟪v t, g t⟫_ℝ + weightRate t * ⟪x t, g t⟫_ℝ +
          ((α + 1) * (α * t ^ (α - 1))) * distanceVelocity 0 t := by
    have hId : HasDerivWithinAt (fun u : ℝ => u) 1 I t :=
      (hasDerivAt_id' (x := t)).hasDerivWithinAt
    have hw : HasDerivWithinAt weight (weightRate t) I t := by
      simpa only [weight, weightRate, one_mul, add_sub_cancel_right] using
        hId.rpow_const (p := α + 1) (Or.inl htpos.ne')
    have hwr : HasDerivWithinAt weightRate ((α + 1) * (α * t ^ (α - 1))) I t := by
      simpa only [weightRate, one_mul] using
        (hId.rpow_const (p := α) (Or.inl htpos.ne')).const_mul (α + 1)
    obtain ⟨hradius, hvel, hradial⟩ := hcompare 0 t ht
    have hradius' : HasDerivWithinAt radial (distanceVelocity 0 t) I t := by
      simpa only [radial, sub_zero] using hradius
    have hD := ((hw.mul (henergy t ht)).add (hwr.mul hvel)).add
      (hradius'.const_mul ((α + 1) * r))
    refine ⟨_, hD, ?_⟩
    have hrate_nonneg : 0 ≤ weightRate t := by
      dsimp [weightRate]
      exact mul_nonneg (by linarith [hα.1]) (Real.rpow_nonneg htpos.le _)
    have hradial' := mul_le_mul_of_nonneg_left hradial hrate_nonneg
    have hcancel : weightRate t * (r / t ^ α) = (α + 1) * r := by
      dsimp [weightRate]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos htpos α)]
    have hdamping : weight t * (r / t ^ α) = r * t := by
      dsimp [weight]
      rw [Real.rpow_add htpos, Real.rpow_one]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos htpos α)]
    simp only [sub_zero] at hradial'
    simp only [energy, sub_zero]
    calc
      _ ≤ weightRate t * (1 / 2 * ‖v t‖ ^ 2 + (Phi (x t) - Phi 0)) +
          weight t * (⟪v t, g t⟫_ℝ - (r / t ^ α) * ‖v t‖ ^ 2) +
          (α + 1) * (α * t ^ (α - 1)) * distanceVelocity 0 t +
          weightRate t * (‖v t‖ ^ 2 + (Phi 0 - Phi (x t)) + ⟪x t, g t⟫_ℝ) := by
            rw [← hcancel]
            linear_combination hradial'
      _ = _ := by
        rw [← hdamping]
        ring
  let β := (α + 1) / 2
  let c := (α + 1) * r
  let m := min (1 : ℝ) c
  have hα' : 0 < α + 1 := by linarith [hα.1]
  have hc : 0 < c := mul_pos hα' hr
  have hm : 0 < m := lt_min (by norm_num) hc
  have hdecay : Tendsto (fun t : ℝ => t ^ (α - β)) atTop (nhds 0) := by
    have hneg : 0 < β - α := by dsimp [β]; linarith [hα.2]
    simpa only [neg_sub] using tendsto_rpow_neg_atTop hneg
  have hsmall : ∀ᶠ t in atTop, t ^ (α - β) < m / (2 * (α + 1)) :=
    hdecay.eventually_lt_const (div_pos hm (mul_pos (by norm_num) hα'))
  have hcoercive : ∀ᶠ t in atTop,
      (1 / 4 : ℝ) * (t ^ β * ‖v t‖) ^ 2 + (c / 4) * ‖x t‖ ^ 2 ≤ weightedEnergy t := by
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with t hsmall' ht
    have hp := Real.rpow_pos_of_pos ht β
    have hwpos : 0 ≤ weight t := Real.rpow_nonneg ht.le _
    have hkpos : 0 ≤ weightRate t := mul_nonneg hα'.le (Real.rpow_nonneg ht.le _)
    have hk : weightRate t ≤ (m / 2) * t ^ β := by
      rw [Real.rpow_sub ht] at hsmall'
      have h := (div_lt_div_iff₀ hp (mul_pos (by norm_num) hα')).mp hsmall'
      dsimp [weightRate]
      linarith only [h]
    have hw : weight t = (t ^ β) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
      have hexponent : β * 2 = α + 1 := by dsimp [β]; ring
      rw [hexponent]
    have hcross : -(m / 4 * ((t ^ β * ‖v t‖) ^ 2 + ‖x t‖ ^ 2)) ≤
        weightRate t * distanceVelocity 0 t := by
      have hinner : -(‖x t‖ * ‖v t‖) ≤ distanceVelocity 0 t := by
        simpa only [distanceVelocity, sub_zero] using
          (abs_le.mp (abs_real_inner_le_norm (x t) (v t))).1
      have h₁ := mul_le_mul_of_nonneg_left hinner hkpos
      have h₂ := mul_le_mul_of_nonneg_right hk
        (mul_nonneg (norm_nonneg (x t)) (norm_nonneg (v t)))
      have h₃ := mul_nonneg (show 0 ≤ m / 4 by positivity) (sq_nonneg (t ^ β * ‖v t‖ - ‖x t‖))
      nlinarith only [h₁, h₂, h₃]
    have hgap := mul_nonneg hwpos (sub_nonneg.mpr (hzero (x t)))
    have hvel := mul_nonneg (sub_nonneg.mpr (min_le_left (1 : ℝ) c))
      (sq_nonneg (t ^ β * ‖v t‖))
    have hxnorm := mul_nonneg (sub_nonneg.mpr (min_le_right (1 : ℝ) c)) (sq_nonneg ‖x t‖)
    dsimp only [weightedEnergy, energy, radial]
    rw [hw] at hgap ⊢
    change (1 / 4 : ℝ) * (t ^ β * ‖v t‖) ^ 2 + c / 4 * ‖x t‖ ^ 2 ≤
      (t ^ β) ^ 2 * (1 / 2 * ‖v t‖ ^ 2 + (Phi (x t) - Phi 0)) +
        weightRate t * distanceVelocity 0 t + c * (1 / 2 * ‖x t‖ ^ 2)
    nlinarith only [hcross, hgap, hvel, hxnorm]
  have hdissipation : ∀ᶠ t in atTop,
      (3 / 2 : ℝ) * weightRate t - r * t ≤ -(r / 2) * t := by
    have hlim : Tendsto (fun t : ℝ => t ^ (α - 1)) atTop (nhds 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hα.2)
    have hden : 0 < 3 * (α + 1) := mul_pos (by norm_num) hα'
    filter_upwards [hlim.eventually_lt_const (div_pos hr hden),
      eventually_gt_atTop (0 : ℝ)] with t h ht
    rw [Real.rpow_sub_one ht.ne'] at h
    have h' := (div_lt_div_iff₀ ht hden).mp h
    dsimp [weightRate]
    linarith only [h']
  let inverseDamping := fun (t : ℝ) => t ^ α / r
  let adjustedDistance := fun (y : H) (t : ℝ) =>
    (1 / 2 : ℝ) * ‖x t - y‖ ^ 2 + inverseDamping t * distanceVelocity y t
  have hadjusted (y : H) (t : ℝ) (ht : t ∈ I) (htpos : 0 < t) :
      ∃ D : ℝ, HasDerivWithinAt (adjustedDistance y) D I t ∧
        D ≤ inverseDamping t * (‖v t‖ ^ 2 + (Phi y - Phi (x t)) + ⟪x t - y, g t⟫_ℝ) +
          (α * t ^ (α - 1) / r) * distanceVelocity y t := by
    have hId : HasDerivWithinAt (fun u : ℝ => u) 1 I t :=
      (hasDerivAt_id' (x := t)).hasDerivWithinAt
    have hd : HasDerivWithinAt inverseDamping (α * t ^ (α - 1) / r) I t := by
      simpa only [inverseDamping, one_mul] using
        (hId.rpow_const (p := α) (Or.inl htpos.ne')).div_const r
    obtain ⟨hDist, hVel, hBound⟩ := hcompare y t ht
    refine ⟨_, hDist.add (hd.mul hVel), ?_⟩
    have hdp : 0 ≤ inverseDamping t := div_nonneg (Real.rpow_nonneg htpos.le _) hr.le
    have hcancel : inverseDamping t * (r / t ^ α) = 1 := by
      dsimp [inverseDamping]
      field_simp [hr.ne', (Real.rpow_pos_of_pos htpos α).ne']
    have hb := mul_le_mul_of_nonneg_left hBound hdp
    rw [mul_add, ← mul_assoc (inverseDamping t), hcancel, one_mul] at hb
    linarith only [hb]
  have htwoTimeGap (s t : ℝ) :
      Phi (-x s) - Phi (x t) ≤ energy s - energy t + (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by
    rw [heven]
    dsimp [energy]
    nlinarith only [sq_nonneg ‖v s‖]
  have hVelocityForceLocal {a b : ℝ} (ha : a ∈ I) (hapos : 0 < a) :
      MeasureTheory.IntegrableOn (fun t => ‖v t‖ * ‖g t‖) (Set.Icc a b) := by
    have hsub : Set.Icc a b ⊆ I := fun t ht => ha.trans ht.1
    have htpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := hapos.trans_le ht.1
    have hcont : ContinuousOn (fun t => ‖v t‖ / t ^ β) (Set.Icc a b) :=
      (hv.continuousOn.norm.mono hsub).div
        (fun t ht => (Real.continuousAt_rpow_const t β
          (Or.inl (htpos t ht).ne')).continuousWithinAt)
        (fun t ht => (Real.rpow_pos_of_pos (htpos t ht) β).ne')
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    have hgi : MeasureTheory.IntegrableOn (fun t => t ^ β * ‖g t‖) (Set.Icc a b) :=
      hg.mono_set hsub
    have hmul := hgi.bdd_mul
      (hcont.aestronglyMeasurable measurableSet_Icc)
      (c := M) (by
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc] with t ht
        rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (htpos t ht).le _))]
        exact hM ⟨t, ht, rfl⟩)
    exact MeasureTheory.IntegrableOn.congr_fun hmul (fun t ht => by
        rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (htpos t ht) β).ne'])
        measurableSet_Icc
  have henergyComparison {a b : ℝ} (ha : a ∈ I) (hapos : 0 < a) (hab : a ≤ b) :
      energy b - energy a ≤ ∫ t in a..b, ‖v t‖ * ‖g t‖ := by
    have hsub : Set.Icc a b ⊆ I := fun t ht => ha.trans ht.1
    have hi := hVelocityForceLocal (b := b) ha hapos
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
      (fun t ht => (henergy t (hsub ht)).continuousWithinAt.mono hsub)
      (fun t ht => (henergy t (ha.trans ht.1.le)).mono
        (fun u hu => ha.trans (ht.1.le.trans hu.le))) hi ?_
    intro t ht
    have hdamp : 0 ≤ (r / t ^ α) * ‖v t‖ ^ 2 :=
      mul_nonneg (div_nonneg hr.le (Real.rpow_nonneg (hapos.trans ht.1).le _)) (sq_nonneg _)
    exact (sub_le_self _ hdamp).trans (real_inner_le_norm _ _)
  let forcingWeight := fun (t : ℝ) => t ^ β * ‖g t‖
  let remainder := fun (t : ℝ) => t ^ (α - 1 - β)
  let K := 4 + 4 / c
  let L := α * (α + 1)
  have hK : 1 ≤ K := by dsimp [K]; linarith [div_nonneg (by norm_num : 0 ≤ (4 : ℝ)) hc.le]
  have hL : 0 ≤ L := mul_nonneg hα.1.le hα'.le
  have hrate : ∀ᶠ t in atTop, weightRate t ≤ t ^ β := by
    filter_upwards [hdecay.eventually_lt_const (inv_pos.mpr hα'),
      eventually_gt_atTop (0 : ℝ)] with t ht htpos
    rw [Real.rpow_sub htpos, inv_eq_one_div] at ht
    have h := (div_lt_div_iff₀ (Real.rpow_pos_of_pos htpos β) hα').mp ht
    dsimp [weightRate]
    linarith
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (hcoercive.and (hdissipation.and (hrate.and
      ((eventually_ge_atTop t₀).and (eventually_ge_atTop (1 : ℝ))))))
  have hEnvelope (t : ℝ) (hat : a ≤ t) :
      ∃ D : ℝ, HasDerivWithinAt weightedEnergy D I t ∧
        D + (r / 2) * t * ‖v t‖ ^ 2 ≤
          (1 + weightedEnergy t) * (K * (forcingWeight t + L * remainder t)) := by
    obtain ⟨hcoer, hdis, hrate', htI, htone⟩ := ha t hat
    have ht : 0 < t := zero_lt_one.trans_le htone
    obtain ⟨D, hD, hbound⟩ := hweighted t htI ht
    refine ⟨D, hD, ?_⟩
    let V := t ^ β * ‖v t‖
    let X := ‖x t‖
    let U := 1 + V ^ 2 + X ^ 2
    have hV : 0 ≤ V := mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
    have hX : 0 ≤ X := norm_nonneg _
    have hE : 0 ≤ weightedEnergy t :=
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg V))
        (mul_nonneg (by positivity) (sq_nonneg X))).trans hcoer
    have hV2 : V ^ 2 ≤ 4 * weightedEnergy t := by
      linarith only [hcoer, mul_nonneg (show 0 ≤ c / 4 by positivity) (sq_nonneg X)]
    have hX2 : X ^ 2 ≤ (4 / c) * weightedEnergy t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [hcoer, sq_nonneg V]
    have hU : U ≤ K * (1 + weightedEnergy t) := by
      dsimp only [U, K] at hK ⊢
      nlinarith only [hV2, hX2, hK]
    have hlinear : V + X ≤ U := by
      dsimp [U]
      nlinarith only [sq_nonneg (V - 1 / 2), sq_nonneg (X - 1 / 2)]
    have hproduct : X * V ≤ U := by
      dsimp [U]
      nlinarith only [sq_nonneg (V - X), sq_nonneg V, sq_nonneg X]
    have hW : weight t = (t ^ β) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
      have hexponent : β * 2 = α + 1 := by dsimp [β]; ring
      rw [hexponent]
    have hforcing : 0 ≤ forcingWeight t :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _)
    have hrem : 0 ≤ remainder t := Real.rpow_nonneg ht.le _
    have hFv : weight t * ⟪v t, g t⟫_ℝ ≤ V * forcingWeight t := by
      rw [hW]
      calc
        _ ≤ (t ^ β) ^ 2 * (‖v t‖ * ‖g t‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg _)
        _ = _ := by dsimp [V, forcingWeight]; ring
    have hFx : weightRate t * ⟪x t, g t⟫_ℝ ≤ X * forcingWeight t := by
      calc
        _ ≤ weightRate t * (‖x t‖ * ‖g t‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
            (mul_nonneg hα'.le (Real.rpow_nonneg ht.le _))
        _ ≤ t ^ β * (‖x t‖ * ‖g t‖) :=
          mul_le_mul_of_nonneg_right hrate' (mul_nonneg hX (norm_nonneg _))
        _ = _ := by dsimp [X, forcingWeight]; ring
    have hR : ((α + 1) * (α * t ^ (α - 1))) * distanceVelocity 0 t ≤
        (X * V) * (L * remainder t) := by
      have hinner : distanceVelocity 0 t ≤ X * ‖v t‖ := by
        simpa only [distanceVelocity, sub_zero, X] using real_inner_le_norm (x t) (v t)
      have hp : t ^ (α - 1) = remainder t * t ^ β := by
        dsimp [remainder]
        rw [← Real.rpow_add ht]
        congr 1
        ring
      calc
        _ ≤ ((α + 1) * (α * t ^ (α - 1))) * (X * ‖v t‖) :=
          mul_le_mul_of_nonneg_left hinner
            (mul_nonneg hα'.le (mul_nonneg hα.1.le (Real.rpow_nonneg ht.le _)))
        _ = _ := by rw [hp]; dsimp only [V, L]; ring
    have hdis' := mul_le_mul_of_nonneg_right hdis (sq_nonneg ‖v t‖)
    have hf := mul_le_mul_of_nonneg_right hlinear hforcing
    have hq := mul_le_mul_of_nonneg_right hproduct (mul_nonneg hL hrem)
    calc
      _ ≤ U * (forcingWeight t + L * remainder t) := by
        nlinarith only [hbound, hdis', hFv, hFx, hR, hf, hq]
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hU (add_nonneg hforcing (mul_nonneg hL hrem)) using 1
        ring
  let envelope := fun t => K * (forcingWeight t + L * remainder t)
  have haI : a ∈ I := (ha a le_rfl).2.2.2.1
  have hapos : 0 < a := zero_lt_one.trans_le (ha a le_rfl).2.2.2.2
  have htail (t : ℝ) (ht : a ≤ t) : t ∈ I := haI.trans ht
  have hnonneg (t : ℝ) (ht : a ≤ t) : 0 ≤ weightedEnergy t := by
    refine le_trans ?_ (ha t ht).1
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (div_nonneg hc.le (by norm_num)) (sq_nonneg _))
  have hEnvNonneg (t : ℝ) (ht : a ≤ t) : 0 ≤ envelope t := by
    have htpos := hapos.le.trans ht
    dsimp [envelope, forcingWeight, remainder]
    exact mul_nonneg (zero_le_one.trans hK)
      (add_nonneg (mul_nonneg (Real.rpow_nonneg htpos _) (norm_nonneg _))
        (mul_nonneg hL (Real.rpow_nonneg htpos _)))
  have hEnvInt : MeasureTheory.IntegrableOn envelope (Set.Ici a) := by
    have hF : MeasureTheory.IntegrableOn forcingWeight (Set.Ici a) :=
      hg.mono_set (fun t ht => htail t ht)
    have hR : MeasureTheory.IntegrableOn remainder (Set.Ici a) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by dsimp [β]; linarith [hα.2]) hapos
    exact (hF.add (hR.const_mul L)).const_mul K
  let logEnergy := fun t => Real.log (1 + weightedEnergy t)
  -- Divide the energy inequality by its positive coercive factor before integrating.
  have hLogDeriv (t : ℝ) (ht : a ≤ t) :
      ∃ d : ℝ, HasDerivWithinAt logEnergy d I t ∧ d ≤ envelope t := by
    obtain ⟨D, hD, hDb⟩ := hEnvelope t ht
    have hpos : 0 < 1 + weightedEnergy t := by linarith [hnonneg t ht]
    refine ⟨_, (hD.const_add 1).log hpos.ne', (div_le_iff₀ hpos).2 ?_⟩
    have hdiss : 0 ≤ (r / 2) * t * ‖v t‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (hapos.le.trans ht)) (sq_nonneg _)
    dsimp only [envelope]
    nlinarith only [hDb, hdiss]
  have hLinearBound {f bnd : ℝ → ℝ} {u b : ℝ} (hau : a ≤ u) (hub : u ≤ b)
      (hint : MeasureTheory.IntegrableOn bnd (Set.Icc u b))
      (hderiv : ∀ t ∈ Set.Icc u b, ∃ d, HasDerivWithinAt f d I t ∧ d ≤ bnd t) :
      f b - f u ≤ ∫ t in u..b, bnd t := by
    classical
    choose d hd using hderiv
    -- Extend the derivative values outside the integration interval.
    let D (t : ℝ) := if ht : t ∈ Set.Icc u b then d t ht else 0
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := D) hub
      (fun t ht => (hd t ht).1.continuousWithinAt.mono (fun z hz => htail z (hau.trans hz.1)))
      ?_ hint ?_
    · intro t ht
      have ht' : t ∈ Set.Icc u b := ⟨ht.1.le, ht.2.le⟩
      simpa only [D, dif_pos ht'] using
        (hd t ht').1.mono (fun z hz => htail z (hau.trans (ht.1.le.trans hz.le)))
    · intro t ht
      have ht' : t ∈ Set.Icc u b := ⟨ht.1.le, ht.2.le⟩
      simpa only [D, dif_pos ht'] using (hd t ht').2
  let budget := ∫ t in Set.Ici a, envelope t
  have hEnvBound {b : ℝ} (hb : a ≤ b) : (∫ t in a..b, envelope t) ≤ budget := by
    rw [intervalIntegral.integral_of_le hb]
    exact MeasureTheory.setIntegral_mono_set hEnvInt
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ici).2
        (Filter.Eventually.of_forall hEnvNonneg))
      (Filter.Eventually.of_forall (fun _ ht => ht.1.le))
  let upper := Real.exp (logEnergy a + budget)
  have hUpperPos : 0 < upper := Real.exp_pos _
  have hUpper (t : ℝ) (ht : a ≤ t) : 1 + weightedEnergy t ≤ upper := by
    have hInt := hEnvInt.mono_set (show Set.Icc a t ⊆ Set.Ici a from fun _ h => h.1)
    have hlog := hLinearBound le_rfl ht hInt (fun u hu => hLogDeriv u hu.1)
    have hle : logEnergy t ≤ logEnergy a + budget := by linarith [hEnvBound ht]
    have hexp := Real.exp_le_exp.mpr hle
    dsimp only [logEnergy, upper] at hexp ⊢
    rwa [Real.exp_log (by linarith [hnonneg t ht])] at hexp
  let dissipation := fun t : ℝ => t * ‖v t‖ ^ 2
  have hDissCont : ContinuousOn dissipation I :=
    continuous_id.continuousOn.mul (hv.continuousOn.norm.pow 2)
  have hDissLocal (b : ℝ) : MeasureTheory.IntegrableOn dissipation (Set.Icc a b) :=
    (hDissCont.mono (fun t ht => htail t ht.1)).integrableOn_compact isCompact_Icc
  have hDiss : MeasureTheory.IntegrableOn dissipation (Set.Ici a) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((weightedEnergy a + upper * budget) / (r / 2)) a
      (fun b : ℝ => (hDissLocal b).mono_set Set.Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop a] with b hab
    have hsub : Set.Icc a b ⊆ Set.Ici a := fun _ ht => ht.1
    have hEInt := (hEnvInt.mono_set hsub).const_mul upper
    have hDInt := (hDissLocal b).const_mul (r / 2)
    have hEInterval : IntervalIntegrable (fun t => upper * envelope t) MeasureTheory.volume a b :=
      intervalIntegrable_iff_integrableOn_Icc_of_le hab |>.mpr hEInt
    have hDInterval : IntervalIntegrable (fun t => (r / 2) * dissipation t) MeasureTheory.volume a b :=
      intervalIntegrable_iff_integrableOn_Icc_of_le hab |>.mpr hDInt
    have h := hLinearBound le_rfl hab (hEInt.sub hDInt) (f := weightedEnergy) (fun t ht => by
      obtain ⟨D, hD, hDb⟩ := hEnvelope t ht.1
      have hb := mul_le_mul_of_nonneg_right (hUpper t ht.1) (hEnvNonneg t ht.1)
      refine ⟨D, hD, ?_⟩
      change D ≤ upper * envelope t - (r / 2) * (t * ‖v t‖ ^ 2)
      change D + (r / 2) * t * ‖v t‖ ^ 2 ≤ (1 + weightedEnergy t) * envelope t at hDb
      linarith only [hDb, hb])
    change _ ≤ ∫ t in a..b, upper * envelope t - (r / 2) * dissipation t at h
    rw [intervalIntegral.integral_sub hEInterval hDInterval,
      intervalIntegral.integral_const_mul upper envelope,
      intervalIntegral.integral_const_mul (r / 2) dissipation] at h
    have hBudget := mul_le_mul_of_nonneg_left (hEnvBound hab) hUpperPos.le
    have hpos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 ≤ dissipation t := by
      rw [Set.uIcc_of_le hab] at ht
      exact mul_nonneg (hapos.le.trans ht.1) (sq_nonneg _)
    rw [intervalIntegral.integral_congr (fun t ht => Real.norm_of_nonneg (hpos t ht)),
        le_div_iff₀ (show 0 < r / 2 by positivity)]
    nlinarith only [h, hBudget, hnonneg b hab]
  let M := K * upper
  have hM : 0 ≤ M := mul_nonneg (zero_le_one.trans hK) hUpperPos.le
  have hscales (t : ℝ) (ht : a ≤ t) : t ^ β * ‖v t‖ + ‖x t‖ ≤ M := by
    let V := t ^ β * ‖v t‖
    let X := ‖x t‖
    have hcoer := (ha t ht).1
    have hV : V ^ 2 ≤ 4 * weightedEnergy t := by
      linarith only [hcoer, mul_nonneg (show 0 ≤ c / 4 by positivity) (sq_nonneg X)]
    have hX : X ^ 2 ≤ (4 / c) * weightedEnergy t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith only [hcoer, sq_nonneg V]
    change V + X ≤ K * upper
    calc
      _ ≤ 1 + V ^ 2 + X ^ 2 := by
        nlinarith only [sq_nonneg (V - 1 / 2), sq_nonneg (X - 1 / 2)]
      _ ≤ K * (1 + weightedEnergy t) := by
        dsimp only [K] at hK ⊢
        nlinarith only [hV, hX, hK]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hUpper t ht) (zero_le_one.trans hK)
  have hnorm (t : ℝ) (ht : a ≤ t) : ‖x t‖ ≤ M :=
    le_trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (hapos.le.trans ht) _)
      (norm_nonneg _))) (hscales t ht)
  have hspeed (t : ℝ) (ht : a ≤ t) : t ^ β * ‖v t‖ ≤ M :=
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hscales t ht)
  let distanceCorrection := fun y t => inverseDamping t * distanceVelocity y t
  have hCorrection (y : H) (t : ℝ) (ht : a ≤ t) :
      |distanceCorrection y t| ≤ ((M + ‖y‖) * M / r) * t ^ (α - β) := by
    have hp := hapos.trans_le ht
    have hdist := (norm_sub_le (x t) y).trans (add_le_add_left (hnorm t ht) ‖y‖)
    have hinner := (abs_real_inner_le_norm (x t - y) (v t)).trans
      (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
    have hinv : inverseDamping t = t ^ (α - β) * t ^ β / r := by
      dsimp only [inverseDamping]
      rw [← Real.rpow_add hp, sub_add_cancel]
    have hInvNonneg : 0 ≤ inverseDamping t := div_nonneg (Real.rpow_nonneg hp.le _) hr.le
    rw [show distanceCorrection y t = inverseDamping t * distanceVelocity y t by rfl,
      abs_mul, abs_of_nonneg hInvNonneg, hinv]
    calc
      _ ≤ (t ^ (α - β) * t ^ β / r) * ((M + ‖y‖) * ‖v t‖) :=
        mul_le_mul_of_nonneg_left hinner
          (div_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)) hr.le)
      _ = ((M + ‖y‖) / r * t ^ (α - β)) * (t ^ β * ‖v t‖) := by ring
      _ ≤ ((M + ‖y‖) / r * t ^ (α - β)) * M :=
        mul_le_mul_of_nonneg_left (hspeed t ht)
          (mul_nonneg (div_nonneg (add_nonneg hM (norm_nonneg _)) hr.le)
            (Real.rpow_nonneg hp.le _))
      _ = _ := by ring
  let distanceError := fun t => dissipation t / r +
    (2 * M / r) * forcingWeight t + (α * (2 * M) * M / r) * remainder t
  have hDistErrorInt : MeasureTheory.IntegrableOn distanceError (Set.Ici a) := by
    have hforce : MeasureTheory.IntegrableOn forcingWeight (Set.Ici a) :=
      hg.mono_set (fun t ht => htail t ht)
    have hrem : MeasureTheory.IntegrableOn remainder (Set.Ici a) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by dsimp [β]; linarith [hα.2]) hapos
    exact ((hDiss.div_const r).add (hforce.const_mul (2 * M / r))).add
      (hrem.const_mul (α * (2 * M) * M / r))
  have hDistDerivative (y : H) (hy : ‖y‖ ≤ M) (t : ℝ) (ht : a ≤ t) :
      ∃ D : ℝ, HasDerivWithinAt (adjustedDistance y) D I t ∧
        D ≤ distanceError t + inverseDamping t * (Phi y - Phi (x t)) := by
    have htone := (ha t ht).2.2.2.2
    have hp := hapos.trans_le ht
    have hpow (q : ℝ) : 0 ≤ t ^ q := Real.rpow_nonneg hp.le _
    have hdist : ‖x t - y‖ ≤ 2 * M := by
      have hb := (norm_sub_le (x t) y).trans (add_le_add (hnorm t ht) hy)
      linarith
    obtain ⟨D, hD, hDb⟩ := hadjusted y t (htail t ht) hp
    refine ⟨D, hD, ?_⟩
    have hInv : 0 ≤ inverseDamping t := div_nonneg (hpow α) hr.le
    have hkinetic : inverseDamping t * ‖v t‖ ^ 2 ≤ dissipation t / r := by
      have hp' : t ^ α ≤ t := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le htone hα.2.le
      dsimp only [inverseDamping, dissipation]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp' (sq_nonneg _)) hr.le
    have hforce : inverseDamping t * ⟪x t - y, g t⟫_ℝ ≤
        (2 * M / r) * forcingWeight t := by
      have hinner := (real_inner_le_norm (x t - y) (g t)).trans
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
      have hp' : t ^ α ≤ t ^ β := by
        exact Real.rpow_le_rpow_of_exponent_le htone (by dsimp [β]; linarith [hα.2])
      calc
        _ ≤ inverseDamping t * ((2 * M) * ‖g t‖) := mul_le_mul_of_nonneg_left hinner hInv
        _ ≤ (t ^ β / r) * ((2 * M) * ‖g t‖) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp' hr.le)
            (mul_nonneg (by positivity) (norm_nonneg _))
        _ = _ := by dsimp [forcingWeight]; ring
    have hrem : (α * t ^ (α - 1) / r) * distanceVelocity y t ≤
        (α * (2 * M) * M / r) * remainder t := by
      have hinner := (real_inner_le_norm (x t - y) (v t)).trans
        (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
      have heqpow : t ^ (α - 1) = remainder t * t ^ β := by
        dsimp [remainder]
        rw [← Real.rpow_add hp]
        congr 1
        ring
      calc
        _ ≤ (α * t ^ (α - 1) / r) * ((2 * M) * ‖v t‖) :=
          mul_le_mul_of_nonneg_left hinner (div_nonneg (mul_nonneg hα.1.le (hpow _)) hr.le)
        _ = (α * (2 * M) / r * remainder t) * (t ^ β * ‖v t‖) := by rw [heqpow]; ring
        _ ≤ (α * (2 * M) / r * remainder t) * M :=
          mul_le_mul_of_nonneg_left (hspeed t ht)
            (mul_nonneg (div_nonneg (mul_nonneg hα.1.le (by positivity)) hr.le) (hpow _))
        _ = _ := by ring
    dsimp only [distanceError]
    linarith only [hDb, hkinetic, hforce, hrem]
  have hRadialIncrements {u b : ℝ} (hu : a ≤ u) (hub : u ≤ b) :
      adjustedDistance 0 b - adjustedDistance 0 u ≤ ∫ t in u..b, distanceError t := by
    refine hLinearBound hu hub (hDistErrorInt.mono_set (fun _ ht => hu.trans ht.1)) ?_
    intro t ht
    have hat := hu.trans ht.1
    obtain ⟨D, hD, hDb⟩ := hDistDerivative 0 (by simpa using hM) t hat
    have hgap := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (Real.rpow_nonneg (hapos.le.trans hat) α) hr.le)
      (sub_nonpos.mpr (hzero (x t)))
    exact ⟨D, hD, by linarith only [hDb, hgap]⟩
  have hDistInterval {u b : ℝ} (hu : a ≤ u) (hub : u ≤ b) :
      IntervalIntegrable distanceError MeasureTheory.volume u b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hub).mpr
      (hDistErrorInt.mono_set (fun _ ht => hu.trans ht.1))
  let radialPrimitive := fun t => ∫ z in a..t, distanceError z
  -- Subtract the integral of the error to recover a monotone radial quantity.
  let compensatedRadial := fun (t : ℝ) =>
    adjustedDistance 0 (max a t) - radialPrimitive (max a t)
  have hAnti : Antitone compensatedRadial := by
    intro t s hts
    have hau : a ≤ max a t := le_max_left _ _
    have hub : max a t ≤ max a s := max_le_max le_rfl hts
    have hinc := hRadialIncrements hau hub
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hDistInterval le_rfl hau) (hDistInterval hau hub)
    dsimp only [compensatedRadial, radialPrimitive]
    linarith only [hinc, hadd]
  have hDistTail : MeasureTheory.IntegrableOn distanceError (Set.Ioi a) :=
    hDistErrorInt.mono_set Set.Ioi_subset_Ici_self
  have hPrimitive := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hDistTail
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hCorrectionLimit : Tendsto (distanceCorrection 0) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun t => ((M + ‖(0 : H)‖) * M / r) * t ^ (α - β)) ?_ ?_
    · filter_upwards [eventually_ge_atTop a] with t ht
      simpa only [Real.norm_eq_abs] using hCorrection 0 t ht
    · simpa only [mul_zero] using hdecay.const_mul ((M + ‖(0 : H)‖) * M / r)
  have hPrimitiveBound (t : ℝ) (ht : a ≤ t) :
      radialPrimitive t ≤ ∫ z in Set.Ici a, ‖distanceError z‖ := by
    dsimp only [radialPrimitive]
    rw [intervalIntegral.integral_of_le ht]
    have hsub : Set.Ioc a t ⊆ Set.Ici a := fun _ hz => hz.1.le
    have hint : MeasureTheory.IntegrableOn (fun z => ‖distanceError z‖) (Set.Ici a) :=
      hDistErrorInt.norm
    exact (MeasureTheory.integral_mono ((hDistErrorInt.mono_set hsub))
      (hint.mono_set hsub) (fun _ => Real.le_norm_self _)).trans
      (MeasureTheory.setIntegral_mono_set hint
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (Filter.Eventually.of_forall hsub))
  have hCorrectionBound (t : ℝ) (ht : a ≤ t) : -((M + ‖(0 : H)‖) * M / r) ≤
      distanceCorrection 0 t := by
    have hpow : t ^ (α - β) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (ha t ht).2.2.2.2
        (by dsimp [β]; linarith [hα.2])
    have hAbs := (hCorrection 0 t ht).trans
      (mul_le_of_le_one_right
        (div_nonneg (mul_nonneg (add_nonneg hM (norm_nonneg _)) hM) hr.le) hpow)
    exact (abs_le.mp hAbs).1
  have hCompensatedBound : BddBelow (Set.range compensatedRadial) := by
    refine ⟨-((M + ‖(0 : H)‖) * M / r) - (∫ z in Set.Ici a, ‖distanceError z‖), ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht := le_max_left a t
    have hdist : adjustedDistance 0 (max a t) =
        radial (max a t) + distanceCorrection 0 (max a t) := by
      simp only [adjustedDistance, radial, distanceCorrection, sub_zero]
    change _ ≤ adjustedDistance 0 (max a t) - radialPrimitive (max a t)
    rw [hdist]
    linarith only [hPrimitiveBound _ ht, hCorrectionBound _ ht,
      show 0 ≤ radial (max a t) by dsimp only [radial]; positivity]
  have hradialLimit : ∃ l, Tendsto radial atTop (nhds l) := by
    have hlim := ((tendsto_atTop_ciInf hAnti hCompensatedBound).add hPrimitive).sub
      hCorrectionLimit
    refine ⟨_, hlim.congr' ?_⟩
    filter_upwards [eventually_ge_atTop a] with t ht
    dsimp only [compensatedRadial]
    rw [max_eq_right ht]
    simp only [adjustedDistance, radial, distanceCorrection, radialPrimitive, id, sub_zero]
    ring
  have hForceTail : MeasureTheory.IntegrableOn forcingWeight (Set.Ici a) :=
    hg.mono_set (fun t ht => htail t ht)
  let q := fun z : ℝ => (M / r) * forcingWeight z / z
  -- At a forcing time z, the energy comparison loses a factor of 1 / z.
  -- Reversing the order of integration then costs at most z.
  have hQ : MeasureTheory.IntegrableOn q (Set.Ici a) := by
    have hcont : ContinuousOn (fun z : ℝ => z⁻¹) (Set.Ici a) :=
      continuousOn_id.inv₀ (fun z hz => (hapos.trans_le hz).ne')
    have hi := (hForceTail.const_mul (M / r)).bdd_mul
      (hcont.aestronglyMeasurable measurableSet_Ici) (c := 1) (by
        filter_upwards [MeasureTheory.self_mem_ae_restrict
          (μ := MeasureTheory.volume) (measurableSet_Ici (a := a))] with z hz
        have hz1 := (ha z hz).2.2.2.2
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hz1))]
        exact inv_le_one_of_one_le₀ hz1)
    simpa only [q, div_eq_mul_inv, mul_comm] using hi
  have hEnergyGap {t s : ℝ} (ht : a ≤ t) (hts : t ≤ s) :
      inverseDamping t * (energy s - energy t) ≤ ∫ z in t..s, q z := by
    have htp := hapos.trans_le ht
    have hInv : 0 ≤ inverseDamping t :=
      div_nonneg (Real.rpow_nonneg htp.le _) hr.le
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
      (hVelocityForceLocal (b := s) (htail t ht) htp)
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
      (hQ.mono_set (fun _ hz => ht.trans hz.1))
    calc
      _ ≤ inverseDamping t * (∫ z in t..s, ‖v z‖ * ‖g z‖) :=
        mul_le_mul_of_nonneg_left (henergyComparison (htail t ht) htp hts) hInv
      _ = ∫ z in t..s, inverseDamping t * (‖v z‖ * ‖g z‖) :=
        (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hts (hi₁.const_mul _) hi₂ ?_
        intro z hz
        have haz := ht.trans hz.1
        have hzp := hapos.trans_le haz
        have hzβ := Real.rpow_pos_of_pos hzp β
        have hvel : ‖v z‖ ≤ M / z ^ β := by
          rw [le_div_iff₀ hzβ, mul_comm]
          exact hspeed z haz
        have hp : t ^ α ≤ z ^ α := Real.rpow_le_rpow htp.le hz.1 hα.1.le
        have heq : z ^ α * z = z ^ β * z ^ β := by
          have h : α + 1 = β + β := by dsimp [β]; ring
          calc
            _ = z ^ α * z ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = z ^ (α + 1) := (Real.rpow_add hzp α 1).symm
            _ = z ^ (β + β) := by rw [h]
            _ = _ := Real.rpow_add hzp β β
        calc
          inverseDamping t * (‖v z‖ * ‖g z‖) ≤ (z ^ α / r) * (‖v z‖ * ‖g z‖) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hr.le)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (z ^ α / r) * ((M / z ^ β) * ‖g z‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvel (norm_nonneg _))
              (div_nonneg (Real.rpow_nonneg hzp.le _) hr.le)
          _ = q z := by
            dsimp only [q, forcingWeight]
            field_simp [hr.ne', hzβ.ne', hzp.ne']
            linear_combination (M * ‖g z‖) * heq
  let kineticError := fun t => (1 / (2 * r)) * dissipation t
  let baseError := fun t => distanceError t + kineticError t
  let twoTimeError := fun t => baseError t + (M / r) * forcingWeight t
  have hBaseInt : MeasureTheory.IntegrableOn baseError (Set.Ici a) :=
    hDistErrorInt.add (hDiss.const_mul _)
  have hTwoTimeInt : MeasureTheory.IntegrableOn twoTimeError (Set.Ici a) :=
    hBaseInt.add (hForceTail.const_mul _)
  have hTwoTime {u s : ℝ} (hu : a ≤ u) (hus : u ≤ s) :
      adjustedDistance (-x s) s - adjustedDistance (-x s) u ≤
        ∫ t in u..s, twoTimeError t := by
    have hSub : Set.Icc u s ⊆ Set.Ici a := fun _ ht => hu.trans ht.1
    have hBaseLocal := hBaseInt.mono_set hSub
    have hForceLocal := (hForceTail.mono_set hSub).const_mul (M / r)
    have hQLocal := hQ.mono_set hSub
    have hMovingCont : ContinuousOn (fun t => ∫ z in t..s, q z) (Set.Icc u s) := by
      rw [← Set.uIcc_of_le hus]
      exact intervalIntegral.continuousOn_primitive_interval_left
        (by simpa only [Set.uIcc_of_le hus] using hQLocal)
    have hMovingInt :
        MeasureTheory.IntegrableOn (fun t => ∫ z in t..s, q z) (Set.Icc u s) :=
      hMovingCont.integrableOn_compact isCompact_Icc
    have hDeriv := hLinearBound hu hus (hBaseLocal.add hMovingInt)
      (f := adjustedDistance (-x s)) (fun t ht => by
        have hat := hSub ht
        have hp := hapos.trans_le hat
        obtain ⟨D, hD, hDb⟩ := hDistDerivative (-x s)
          (by simpa only [norm_neg] using hnorm s (hu.trans hus)) t hat
        have hInv : 0 ≤ inverseDamping t :=
          div_nonneg (Real.rpow_nonneg hp.le _) hr.le
        have hgap := mul_le_mul_of_nonneg_left (htwoTimeGap s t) hInv
        have hpow : t ^ α ≤ t := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (ha t hat).2.2.2.2 hα.2.le
        have hkin : inverseDamping t * ((1 / 2 : ℝ) * ‖v t‖ ^ 2) ≤ kineticError t := by
          have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hr.le)
            (mul_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)) (sq_nonneg ‖v t‖))
          dsimp only [inverseDamping, kineticError, dissipation]
          convert h using 1
          field_simp [hr.ne']
        refine ⟨D, hD, ?_⟩
        change D ≤ distanceError t + kineticError t + ∫ z in t..s, q z
        nlinarith only [hDb, hgap, hkin, hEnergyGap hat ht.2])
    have hInt {f : ℝ → ℝ} (hf : MeasureTheory.IntegrableOn f (Set.Icc u s)) :
        IntervalIntegrable f MeasureTheory.volume u s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hus).mpr hf
    have hWeighted : MeasureTheory.IntegrableOn (fun z => (z - u) * q z) (Set.Icc u s) := by
      have hi : MeasureTheory.IntegrableOn (fun z => (M / r) * forcingWeight z - u * q z)
          (Set.Icc u s) := hForceLocal.sub (hQLocal.const_mul u)
      refine MeasureTheory.IntegrableOn.congr_fun hi (fun z hz => ?_) measurableSet_Icc
      dsimp only [q]
      field_simp [(hapos.trans_le (hSub hz)).ne']
    have hBound : (∫ t in u..s, ∫ z in t..s, q z) ≤
        ∫ t in u..s, (M / r) * forcingWeight t := by
      rw [rem5_integral_tail hus (hQLocal.mono_set Set.Ioc_subset_Icc_self)]
      refine intervalIntegral.integral_mono_on hus (hInt hWeighted) (hInt hForceLocal) ?_
      intro z hz
      have hzp := hapos.trans_le (hSub hz)
      have hnon : 0 ≤ q z := div_nonneg
        (mul_nonneg (div_nonneg hM hr.le)
          (mul_nonneg (Real.rpow_nonneg hzp.le _) (norm_nonneg _))) hzp.le
      calc
        (z - u) * q z ≤ z * q z :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (hapos.le.trans hu)) hnon
        _ = _ := by dsimp only [q]; field_simp [hzp.ne']
    change _ ≤ ∫ t in u..s, baseError t + (∫ z in t..s, q z) at hDeriv
    rw [intervalIntegral.integral_add (hInt hBaseLocal) (hInt hMovingInt)] at hDeriv
    change _ ≤ ∫ t in u..s, baseError t + (M / r) * forcingWeight t
    rw [intervalIntegral.integral_add (hInt hBaseLocal) (hInt hForceLocal)]
    linarith only [hDeriv, hBound]
  let correctionError := fun t : ℝ => (2 * M * M / r) * t ^ (α - β)
  have hCorrectionErrorLimit : Tendsto correctionError atTop (nhds 0) := by
    simpa only [mul_zero] using hdecay.const_mul (2 * M * M / r)
  have hUniformCorrection {t s : ℝ} (ht : a ≤ t) (hs : a ≤ s) :
      |distanceCorrection (-x s) t| ≤ correctionError t := by
    refine (hCorrection (-x s) t ht).trans ?_
    dsimp only [correctionError]
    rw [norm_neg]
    have hsum : M + ‖x s‖ ≤ 2 * M := by linarith only [hnorm s hs]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hM) hr.le)
      (Real.rpow_nonneg (hapos.le.trans ht) _)
  let errorPrimitive := fun t => ∫ z in a..t, twoTimeError z
  have hErrorPrimitive := MeasureTheory.intervalIntegral_tendsto_integral_Ioi a
    (hTwoTimeInt.mono_set Set.Ioi_subset_Ici_self)
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  have hErrorIncrement {t s : ℝ} (ht : a ≤ t) (hts : t ≤ s) :
      (∫ z in t..s, twoTimeError z) = errorPrimitive s - errorPrimitive t := by
    have hInt {u b : ℝ} (hu : a ≤ u) (hub : u ≤ b) :
        IntervalIntegrable twoTimeError MeasureTheory.volume u b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hub).mpr
        (hTwoTimeInt.mono_set (fun _ hz => hu.trans hz.1))
    have h := intervalIntegral.integral_add_adjacent_intervals (hInt le_rfl ht) (hInt ht hts)
    dsimp only [errorPrimitive]
    linarith only [h]
  have hDistanceSq {t s : ℝ} (ht : a ≤ t) (hts : t ≤ s) :
      ‖x t - x s‖ ^ 2 ≤ 4 * (radial t - radial s) +
        2 * (errorPrimitive s - errorPrimitive t + correctionError s + correctionError t) := by
    have hs := ht.trans hts
    have h := hTwoTime ht hts
    rw [hErrorIncrement ht hts] at h
    have hneg (u : ℝ) :
        adjustedDistance (-x s) u =
          (1 / 2 : ℝ) * ‖x u + x s‖ ^ 2 + distanceCorrection (-x s) u := by
      simp only [adjustedDistance, distanceCorrection, sub_neg_eq_add]
    rw [hneg s, hneg t, ← two_smul ℝ (x s), norm_smul, Real.norm_of_nonneg (by norm_num)] at h
    have hpar := parallelogram_law_with_norm ℝ (x t) (x s)
    have hcs := (abs_le.mp (hUniformCorrection hs hs)).1
    have hct := (abs_le.mp (hUniformCorrection ht hs)).2
    dsimp only [radial]
    nlinarith only [h, hpar, hcs, hct]
  obtain ⟨l, hl⟩ := hradialLimit
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.2 ⟨inferInstance, ?_⟩
  intro ε hε
  let δ := ε ^ 2 / 32
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (((eventually_ge_atTop a).and (Metric.tendsto_nhds.1 hl δ hδ)).and
      ((Metric.tendsto_nhds.1 hErrorPrimitive δ hδ).and
        (Metric.tendsto_nhds.1 hCorrectionErrorLimit δ hδ)))
  refine ⟨x '' Set.Ici T, ?_, ?_⟩
  · change x ⁻¹' (x '' Set.Ici T) ∈ (atTop : Filter ℝ)
    filter_upwards [eventually_ge_atTop T] with t ht
    exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
    have ordered {u b : ℝ} (hu : T ≤ u) (hb : T ≤ b) (hub : u ≤ b) :
        dist (x u) (x b) < ε := by
      obtain ⟨⟨hau, hlu⟩, heu, hcu⟩ := hT u hu
      obtain ⟨⟨_, hlb⟩, heb, hcb⟩ := hT b hb
      rw [Real.dist_eq] at hlu hlb heu heb hcu hcb
      rw [sub_zero] at hcu hcb
      have h := hDistanceSq hau hub
      rw [dist_eq_norm]
      have hrad : radial u - radial b < 2 * δ := by
        linarith only [(abs_lt.mp hlu).2, (abs_lt.mp hlb).1]
      have herr : errorPrimitive b - errorPrimitive u < 2 * δ := by
        dsimp only [errorPrimitive, id] at heu heb ⊢
        linarith only [(abs_lt.mp heb).2, (abs_lt.mp heu).1]
      have hsmall : ‖x u - x b‖ ^ 2 < ε ^ 2 := by
        dsimp only [δ] at hrad herr hcu hcb
        linarith only [h, hrad, herr, (abs_lt.mp hcu).2, (abs_lt.mp hcb).2,
          sq_pos_of_pos hε]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsmall
    rcases le_total t s with hts | hst
    · exact ordered ht hs hts
    · rw [dist_comm]
      exact ordered hs ht hst
