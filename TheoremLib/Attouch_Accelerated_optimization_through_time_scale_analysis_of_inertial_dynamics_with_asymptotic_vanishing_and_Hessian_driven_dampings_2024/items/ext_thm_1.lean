import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_2

open scoped Gradient

private lemma smoothConvexProblem_gradient_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (z : H) :
    HasFDerivAt P.gradient (P.hessian z) z := by
  have hdiff : Differentiable ℝ P.f :=
    P.twiceContinuouslyDifferentiable.differentiable (by norm_num)
  have hgrad_at : ∀ u : H, HasGradientAt P.f (P.gradient u) u := by
    intro u
    have hcanonical := (hdiff u).hasGradientAt
    have heq : ∇ P.f u = P.gradient u := by
      apply ext_inner_right ℝ
      intro v
      have hline := hcanonical.hasFDerivAt.hasLineDerivAt v
      have hgiven := P.gradientIsDerivative u v
      have hv := hline.unique hgiven
      simpa [HasLineDerivAt, real_inner_comm] using hv
    simpa [heq] using hcanonical
  have hfderiv_C1 : ContDiff ℝ 1 (fderiv ℝ P.f) := by
    have h2 : ContDiff ℝ ((1 : ℕ∞) + 1) P.f := by
      norm_num
      exact P.twiceContinuouslyDifferentiable
    exact (contDiff_succ_iff_fderiv.1 h2).2.2
  have hgrad_C1 : ContDiff ℝ 1 P.gradient := by
    have h := ContDiff.continuousLinearMap_comp
      ((InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      hfderiv_C1
    rw [← gradient_eq hgrad_at]
    simpa [gradient, Function.comp_def] using h
  let A := fderiv ℝ P.gradient z
  have hA : HasFDerivAt P.gradient A z := hgrad_C1.differentiable_one z |>.hasFDerivAt
  have hAeq : A = P.hessian z := by
    apply ContinuousLinearMap.ext
    intro v
    have hline := hA.hasLineDerivAt v
    have hgiven := P.hessianIsDerivative z v
    exact hline.unique hgiven
  simpa [A, hAeq] using hA

private lemma smoothConvexProblem_trajectory_gradient_chain {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H)
    (x v : ℝ → H) (t : ℝ) (hx : HasDerivAt x (v t) t) :
    HasDerivAt (fun s => P.gradient (x s)) (P.hessian (x t) (v t)) t := by
  simpa [Function.comp_def] using
    (smoothConvexProblem_gradient_fderiv P (x t)).comp_hasDerivAt t hx

private theorem din_avd_theorem_1_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (gradient : H → H)
    (grad x vel acc gradDot : ℝ → H) (t0 alpha m : ℝ) (beta b w : ℝ → ℝ) (p : H)
    (_hconvex : ConvexOn ℝ Set.univ f) (_hC1 : Differentiable ℝ f)
    (hgradient : ∀ z y, f y ≥ f z + inner ℝ (gradient z) (y - z))
    (hgrad : ∀ t, grad t = gradient (x t))
    (hderiv : ∀ t, t0 ≤ t → HasDerivAt x (vel t) t ∧ HasDerivAt vel (acc t) t ∧
      HasDerivAt grad (gradDot t) t)
    (ht0 : 0 < t0) (hbeta_nonneg : ∀ t, t0 ≤ t → 0 ≤ beta t)
    (hbeta_cont : ContinuousOn beta (Set.Ici t0))
    (hweight : ∀ t, w t = b t - deriv beta t - beta t / t)
    (htrajectory : ∀ t, t0 ≤ t →
      acc t + (alpha / t) • vel t + beta t • gradDot t + b t • grad t = 0)
    (halpha : 1 ≤ alpha) (hg2 : ∀ t, t0 ≤ t → deriv beta t + beta t / t < b t)
    (hg3 : ∀ t, t0 ≤ t → t * deriv w t ≤ (alpha - 3) * w t)
    (hmin : ∀ z, m ≤ f z) (hp : f p = m)
    (hbeta_deriv : ∀ t, t0 ≤ t → HasDerivAt beta (deriv beta t) t)
    (hw_deriv : ∀ t, t0 ≤ t → HasDerivAt w (deriv w t) t)
    (hchain : ∀ t, t0 ≤ t → HasDerivAt (fun s => f (x s)) (inner ℝ (grad t) (vel t)) t) :
    (∀ t, t0 ≤ t → 0 < w t) ∧
    (∃ C, 0 ≤ C ∧ ∀ t, t0 ≤ t → f (x t) - m ≤ C / (t ^ 2 * w t)) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ 2 * beta t * w t * ‖grad t‖ ^ 2) (Set.Ici t0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ =>
      t * ((alpha - 3) * w t - t * deriv w t) * (f (x t) - m)) (Set.Ici t0) := by
  have hw_pos : ∀ t, t0 ≤ t → 0 < w t := by
    intro t ht
    rw [hweight t]
    linarith [hg2 t ht]
  let F : ℝ → ℝ := fun t => f (x t) - m
  let delta : ℝ → ℝ := fun t => t ^ 2 * w t
  let v : ℝ → H := fun t => (alpha - 1) • (x t - p) +
    t • (vel t + beta t • grad t)
  let q : ℝ → ℝ := fun t => t ^ 2 * beta t * w t * ‖grad t‖ ^ 2
  let r : ℝ → ℝ := fun t =>
    t * ((alpha - 3) * w t - t * deriv w t) * F t
  let E : ℝ → ℝ := fun t => delta t * F t + ‖v t‖ ^ 2 / 2
  have hF_nonneg : ∀ t, 0 ≤ F t := by
    intro t
    dsimp [F]
    rw [← hp]
    linarith [hmin (x t)]
  have hv : ∀ t, t0 ≤ t → HasDerivAt v (-(t * w t) • grad t) t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have htne : t ≠ 0 := ne_of_gt htpos
    rcases hderiv t ht with ⟨hx, hvel, hgrad'⟩
    have hbetaGrad : HasDerivAt (fun s => beta s • grad s)
        (deriv beta t • grad t + beta t • gradDot t) t := by
      simpa [add_comm] using (hbeta_deriv t ht).smul hgrad'
    have hraw : HasDerivAt v
        ((alpha - 1) • vel t + (vel t + beta t • grad t) +
          t • (acc t + deriv beta t • grad t + beta t • gradDot t)) t := by
      convert ((hx.sub_const p).const_smul (alpha - 1)).add
        ((hasDerivAt_id t).smul (hvel.add hbetaGrad)) using 1
      all_goals simp
      module
    have hdivneg : (-t) * (alpha / t) = -alpha := by
      field_simp [htne]
    have hbetadiv : t * beta t * t⁻¹ = beta t := by
      calc
        t * beta t * t⁻¹ = beta t * (t * t⁻¹) := by ring
        _ = beta t := by rw [mul_inv_cancel₀ htne, mul_one]
    have hweight_mul : t * (b t - deriv beta t - beta t / t) =
        t * b t - t * deriv beta t - beta t := by
      rw [div_eq_mul_inv]
      calc
        t * (b t - deriv beta t - beta t * t⁻¹) =
            t * b t - t * deriv beta t - t * beta t * t⁻¹ := by ring
        _ = t * b t - t * deriv beta t - beta t := by rw [hbetadiv]
    have heq := htrajectory t ht
    convert hraw using 1
    rw [hweight t, hweight_mul]
    apply eq_of_sub_eq_zero
    calc
      _ = (-t) • (acc t + (alpha / t) • vel t + beta t • gradDot t + b t • grad t) := by
        simp only [smul_add, smul_smul]
        rw [hdivneg]
        module
      _ = 0 := by rw [heq]; simp
  have hE : ∀ t, t0 ≤ t → HasDerivAt E
      ((2 * t * w t + t ^ 2 * deriv w t) * F t -
        (alpha - 1) * t * w t * inner ℝ (grad t) (x t - p) - q t) t := by
    intro t ht
    have hdelta : HasDerivAt delta (2 * t * w t + t ^ 2 * deriv w t) t := by
      convert (((hasDerivAt_id t).pow 2).mul (hw_deriv t ht)) using 1
      all_goals simp
    have hgap : HasDerivAt F (inner ℝ (grad t) (vel t)) t := by
      simpa [F, hp] using (hchain t ht).sub_const (f p)
    convert (hdelta.mul hgap).add ((hv t ht).norm_sq.div_const 2) using 1
    simp [delta, F, v, q]
    rw [real_inner_comm (x t - p) (grad t)]
    rw [real_inner_comm (vel t) (grad t)]
    simp only [inner_add_left, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, conj_trivial]
    ring
  have hq_nonneg : ∀ t, t0 ≤ t → 0 ≤ q t := by
    intro t ht
    dsimp [q]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (hbeta_nonneg t ht))
      (le_of_lt (hw_pos t ht))) (sq_nonneg _)
  have hr_nonneg : ∀ t, t0 ≤ t → 0 ≤ r t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have hcoef : 0 ≤ (alpha - 3) * w t - t * deriv w t := by
      linarith [hg3 t ht]
    exact mul_nonneg (mul_nonneg (le_of_lt htpos) hcoef) (hF_nonneg t)
  have hE_nonneg : ∀ t, t0 ≤ t → 0 ≤ E t := by
    intro t ht
    dsimp [E]
    exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg t) (le_of_lt (hw_pos t ht)))
      (hF_nonneg t)) (by positivity)
  have hdescent : ∀ t, t0 ≤ t → deriv E t + q t + r t ≤ 0 := by
    intro t ht
    have hsupp : F t ≤ inner ℝ (grad t) (x t - p) := by
      dsimp [F]
      have h := hgradient (x t) p
      rw [← hgrad t, hp, show p - x t = -(x t - p) by abel, inner_neg_right] at h
      linarith
    have hcoef : 0 ≤ (alpha - 1) * t * w t := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr halpha)
        (le_of_lt (lt_of_lt_of_le ht0 ht))) (le_of_lt (hw_pos t ht))
    have hmul := mul_le_mul_of_nonneg_left hsupp hcoef
    have hd := (hE t ht).deriv
    rw [hd]
    dsimp [r]
    nlinarith
  have hE_antitone : AntitoneOn E (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0)
    · intro t ht
      exact (hE t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hE t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      linarith [hdescent t (interior_subset ht), hq_nonneg t (interior_subset ht),
        hr_nonneg t (interior_subset ht)]
  refine ⟨hw_pos, ?_, ?_, ?_⟩
  · refine ⟨E t0, hE_nonneg t0 le_rfl, ?_⟩
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ht0 ht
    have hdelta_pos : 0 < t ^ 2 * w t := mul_pos (sq_pos_of_pos htpos) (hw_pos t ht)
    have hbound : t ^ 2 * w t * F t ≤ E t0 := by
      calc
        t ^ 2 * w t * F t ≤ E t := by
          dsimp [E, delta]
          linarith [sq_nonneg ‖v t‖]
        _ ≤ E t0 := hE_antitone (show t0 ∈ Set.Ici t0 by simp) ht ht
    change f (x t) - m ≤ E t0 / (t ^ 2 * w t)
    apply (le_div_iff₀ hdelta_pos).mpr
    simpa [F, mul_comm] using hbound
  · let A : ℝ → ℝ := fun t => E t0 - E t
    have hA_deriv : ∀ t, t0 ≤ t → HasDerivAt A (-(deriv E t)) t := by
      intro t ht
      convert (hasDerivAt_const t (E t0)).sub (hE t ht) using 1
      rw [(hE t ht).deriv]
      simp
    have hA_deriv_nonneg : ∀ t, t0 ≤ t → 0 ≤ -(deriv E t) := by
      intro t ht
      linarith [hdescent t ht, hq_nonneg t ht, hr_nonneg t ht]
    have hA_nonneg : ∀ t, t0 ≤ t → 0 ≤ A t := by
      intro t ht
      dsimp [A]
      exact sub_nonneg.mpr (hE_antitone (show t0 ∈ Set.Ici t0 by simp) ht ht)
    have hA_le : ∀ t, t0 ≤ t → A t ≤ E t0 := by
      intro t ht
      dsimp [A]
      linarith [hE_nonneg t ht]
    have hA_mono : MonotoneOn A (Set.Ici t0) := by
      intro s hs t ht hst
      dsimp [A]
      linarith [hE_antitone hs ht hst]
    let B : ℝ → ℝ := fun t => if t0 ≤ t then A t else 0
    have hB_mono : Monotone B := by
      intro s t hst
      by_cases hs : t0 ≤ s
      · have ht : t0 ≤ t := le_trans hs hst
        simp only [B, hs, ht, if_true]
        exact hA_mono hs ht hst
      · by_cases ht : t0 ≤ t
        · simp only [B, hs, ht, if_false, if_true]
          exact hA_nonneg t ht
        · simp only [B, hs, ht, if_false]
          exact le_rfl
    have hB_bdd : BddAbove (Set.range B) := by
      refine ⟨E t0, ?_⟩
      rintro _ ⟨t, rfl⟩
      by_cases ht : t0 ≤ t
      · simpa [B, ht] using hA_le t ht
      · simp [B, ht, hE_nonneg t0 le_rfl]
    have hB_lim := tendsto_atTop_ciSup hB_mono hB_bdd
    have hA_lim : Filter.Tendsto A Filter.atTop (nhds (⨆ t, B t)) := by
      apply hB_lim.congr'
      filter_upwards [Filter.eventually_ge_atTop t0] with t ht
      simp [B, ht]
    have hA_int : MeasureTheory.IntegrableOn (fun t => -(deriv E t)) (Set.Ioi t0) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
        (fun t ht => hA_deriv t ht) (fun t ht => hA_deriv_nonneg t ht.le) hA_lim
    have hgrad_cont : ContinuousOn grad (Set.Ioi t0) := by
      intro t ht
      exact (hderiv t ht.le).2.2.continuousAt.continuousWithinAt
    have hbeta_cont' : ContinuousOn beta (Set.Ioi t0) :=
      hbeta_cont.mono Set.Ioi_subset_Ici_self
    have hw_cont : ContinuousOn w (Set.Ioi t0) := by
      intro t ht
      exact (hw_deriv t ht.le).continuousAt.continuousWithinAt
    have hq_cont : ContinuousOn q (Set.Ioi t0) := by
      intro t ht
      dsimp [q]
      exact (((continuousAt_id.continuousWithinAt.pow 2).mul (hbeta_cont' t ht)).mul
        (hw_cont t ht)).mul ((hgrad_cont t ht).norm.pow 2)
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply hA_int.mono'
    · exact hq_cont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hq_nonneg t ht.le)]
      linarith [hdescent t ht.le, hr_nonneg t ht.le]
  · let A : ℝ → ℝ := fun t => E t0 - E t
    have hA_deriv : ∀ t, t0 ≤ t → HasDerivAt A (-(deriv E t)) t := by
      intro t ht
      convert (hasDerivAt_const t (E t0)).sub (hE t ht) using 1
      rw [(hE t ht).deriv]
      simp
    have hA_deriv_nonneg : ∀ t, t0 ≤ t → 0 ≤ -(deriv E t) := by
      intro t ht
      linarith [hdescent t ht, hq_nonneg t ht, hr_nonneg t ht]
    have hA_nonneg : ∀ t, t0 ≤ t → 0 ≤ A t := by
      intro t ht
      dsimp [A]
      exact sub_nonneg.mpr (hE_antitone (show t0 ∈ Set.Ici t0 by simp) ht ht)
    have hA_le : ∀ t, t0 ≤ t → A t ≤ E t0 := by
      intro t ht
      dsimp [A]
      linarith [hE_nonneg t ht]
    have hA_mono : MonotoneOn A (Set.Ici t0) := by
      intro s hs t ht hst
      dsimp [A]
      linarith [hE_antitone hs ht hst]
    let B : ℝ → ℝ := fun t => if t0 ≤ t then A t else 0
    have hB_mono : Monotone B := by
      intro s t hst
      by_cases hs : t0 ≤ s
      · have ht : t0 ≤ t := le_trans hs hst
        simp only [B, hs, ht, if_true]
        exact hA_mono hs ht hst
      · by_cases ht : t0 ≤ t
        · simp only [B, hs, ht, if_false, if_true]
          exact hA_nonneg t ht
        · simp only [B, hs, ht, if_false]
          exact le_rfl
    have hB_bdd : BddAbove (Set.range B) := by
      refine ⟨E t0, ?_⟩
      rintro _ ⟨t, rfl⟩
      by_cases ht : t0 ≤ t
      · simpa [B, ht] using hA_le t ht
      · simp [B, ht, hE_nonneg t0 le_rfl]
    have hB_lim := tendsto_atTop_ciSup hB_mono hB_bdd
    have hA_lim : Filter.Tendsto A Filter.atTop (nhds (⨆ t, B t)) := by
      apply hB_lim.congr'
      filter_upwards [Filter.eventually_ge_atTop t0] with t ht
      simp [B, ht]
    have hA_int : MeasureTheory.IntegrableOn (fun t => -(deriv E t)) (Set.Ioi t0) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
        (fun t ht => hA_deriv t ht) (fun t ht => hA_deriv_nonneg t ht.le) hA_lim
    have hF_cont : ContinuousOn F (Set.Ioi t0) := by
      intro t ht
      simpa [F] using ((hchain t ht.le).sub_const m).continuousAt.continuousWithinAt
    have hw_cont : ContinuousOn w (Set.Ioi t0) := by
      intro t ht
      exact (hw_deriv t ht.le).continuousAt.continuousWithinAt
    have hr_meas : MeasureTheory.AEStronglyMeasurable r (MeasureTheory.volume.restrict (Set.Ioi t0)) := by
      have hid : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => t)
          (MeasureTheory.volume.restrict (Set.Ioi t0)) := continuous_id.aestronglyMeasurable
      have hw' : MeasureTheory.AEStronglyMeasurable (deriv w)
          (MeasureTheory.volume.restrict (Set.Ioi t0)) := aestronglyMeasurable_deriv w _
      have hw0 := hw_cont.aestronglyMeasurable (μ := MeasureTheory.volume) measurableSet_Ioi
      have hF0 := hF_cont.aestronglyMeasurable (μ := MeasureTheory.volume) measurableSet_Ioi
      dsimp [r]
      convert (hid.mul ((hw0.const_mul (alpha - 3)).sub (hid.mul hw'))).mul hF0 using 1
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply hA_int.mono'
    · exact hr_meas
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (hr_nonneg t ht.le)]
      linarith [hdescent t ht.le, hq_nonneg t ht.le]

private lemma smoothConvexProblem_gradient_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : SmoothConvexProblem H) (z : H) :
    HasGradientAt P.f (P.gradient z) z := by
  have hdiff : Differentiable ℝ P.f :=
    P.twiceContinuouslyDifferentiable.differentiable (by norm_num)
  have hcanonical := (hdiff z).hasGradientAt
  have heq : ∇ P.f z = P.gradient z := by
    apply ext_inner_right ℝ
    intro v
    have hline := hcanonical.hasFDerivAt.hasLineDerivAt v
    have hgiven := P.gradientIsDerivative z v
    have hv := hline.unique hgiven
    simpa [HasLineDerivAt, real_inner_comm] using hv
  simpa [heq] using hcanonical

private lemma smoothConvexProblem_convex_support {H : Type*} [NormedAddCommGroup H]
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
    have hline := (smoothConvexProblem_gradient_at P z).hasFDerivAt.hasLineDerivAt (y - z)
    simpa [g, HasLineDerivAt] using hline
  have hslope : inner ℝ (P.gradient z) (y - z) ≤ g 1 - g 0 := by
    have h := ConvexOn.le_slope_of_hasDerivAt hconv_g (Set.mem_univ 0) (Set.mem_univ 1)
      (by norm_num : (0 : ℝ) < 1) hderiv
    simpa [slope, div_one] using h
  have hvals : g 1 = P.f y ∧ g 0 = P.f z := by simp [g]
  rw [hvals.1, hvals.2] at hslope
  linarith

/-- Theorem 2.1: Lyapunov estimates for `(DIN-AVD)`. -/
theorem din_avd_lyapunov_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 alpha : ℝ) (beta b w : ℝ → ℝ) (x0 x1 : H)
    (X : DinAvdTrajectory H P t0 alpha beta b x0 x1)
    (halpha : 1 ≤ alpha) (ht0 : 0 < t0)
    (hbeta_nonneg : ∀ t, t0 ≤ t → 0 ≤ beta t)
    (hweight : ∀ t, w t = b t - (deriv beta t + beta t / t))
    (hg2 : ∀ t, t0 ≤ t → deriv beta t + beta t / t < b t)
    (hg3 : ∀ t, t0 ≤ t → t * deriv w t ≤ (alpha - 3) * w t)
    (hbeta_deriv : ∀ t, t0 ≤ t → HasDerivAt beta (deriv beta t) t)
    (hw_deriv : ∀ t, t0 ≤ t → HasDerivAt w (deriv w t) t) :
    (∀ t, t0 ≤ t → 0 < w t) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, t0 ≤ t →
      P.f (X.trajectory.x t) - sInf (Set.range P.f) ≤ C / (t ^ 2 * w t)) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ 2 * beta t * w t * ‖P.gradient (X.trajectory.x t)‖ ^ 2) (Set.Ici t0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ =>
      t * ((alpha - 3) * w t - t * deriv w t) *
        (P.f (X.trajectory.x t) - sInf (Set.range P.f))) (Set.Ici t0) := by
  rcases P.minimizerExists with ⟨p, hpmin⟩
  have hcont : ContinuousOn beta (Set.Ici t0) := by
    intro t ht
    exact (hbeta_deriv t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t, t0 ≤ t →
      HasDerivAt X.trajectory.x (X.trajectory.velocity t) t ∧
      HasDerivAt X.trajectory.velocity (X.trajectory.acceleration t) t ∧
      HasDerivAt (fun s => P.gradient (X.trajectory.x s))
        (P.hessian (X.trajectory.x t) (X.trajectory.velocity t)) t := by
    intro t ht
    exact ⟨X.trajectory.positionDerivative t ht, X.trajectory.velocityDerivative t ht,
      smoothConvexProblem_trajectory_gradient_chain P X.trajectory.x X.trajectory.velocity t
        (X.trajectory.positionDerivative t ht)⟩
  have htrajectory : ∀ t, t0 ≤ t →
      X.trajectory.acceleration t + (alpha / t) • X.trajectory.velocity t +
        beta t • P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
          b t • P.gradient (X.trajectory.x t) = 0 := by
    intro t ht
    calc
      X.trajectory.acceleration t + (alpha / t) • X.trajectory.velocity t +
          beta t • P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
            b t • P.gradient (X.trajectory.x t) =
          X.trajectory.acceleration t +
            ((alpha / t) • X.trajectory.velocity t +
              beta t • P.hessian (X.trajectory.x t) (X.trajectory.velocity t) +
                b t • P.gradient (X.trajectory.x t)) := by abel
      _ = 0 := by simpa only [DinAvdTrajectory] using X.trajectory.satisfies t ht
  have hchain : ∀ t, t0 ≤ t → HasDerivAt (fun s => P.f (X.trajectory.x s))
      (inner ℝ (P.gradient (X.trajectory.x t)) (X.trajectory.velocity t)) t := by
    intro t ht
    simpa [Function.comp_def] using
      (smoothConvexProblem_gradient_at P (X.trajectory.x t)).hasFDerivAt.comp_hasDerivAt t
        (X.trajectory.positionDerivative t ht)
  have hmin_inf : P.f p = sInf (Set.range P.f) := by
    have hbdd : BddBelow (Set.range P.f) := by
      rcases P.boundedBelow with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact ha z
    apply le_antisymm
    · apply le_csInf ⟨P.f p, Set.mem_range_self p⟩
      rintro _ ⟨z, rfl⟩
      exact hpmin z
    · exact csInf_le hbdd (Set.mem_range_self p)
  have hlocal := din_avd_theorem_1_local P.f P.gradient
    (fun t => P.gradient (X.trajectory.x t)) X.trajectory.x X.trajectory.velocity
    X.trajectory.acceleration
    (fun t => P.hessian (X.trajectory.x t) (X.trajectory.velocity t))
    t0 alpha (P.f p) beta b w p P.convex
    (P.twiceContinuouslyDifferentiable.differentiable (by norm_num))
    (smoothConvexProblem_convex_support P) (fun _ => rfl) hderiv ht0 hbeta_nonneg hcont
    (fun t => by linarith [hweight t]) htrajectory halpha hg2 hg3
    hpmin rfl hbeta_deriv hw_deriv hchain
  simpa [hmin_inf] using hlocal
