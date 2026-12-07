import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_4
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_7
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

private theorem cor_5_velocity_integrable_of_weighted {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ r : ℝ) (γ Γ : ℝ → ℝ) (x : ℝ → H)
    (ht₀ : 0 < t₀) (hr : 3 < r)
    (hγ : ∀ t ≥ t₀, γ t = r / t)
    (hprimitive : ∀ t ≥ t₀,
      (∫ s in t₀..t, Γ s) = (t ^ 2 - t₀ ^ 2) / (2 * (r - 1)))
    (hderivCont : ContinuousOn (derivWithin x (Set.Ici t₀)) (Set.Ici t₀))
    (hweighted : MeasureTheory.IntegrableOn
      (fun t => γ t * (∫ s in t₀..t, Γ s) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀)) :
    MeasureTheory.IntegrableOn (fun t => t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) := by
  have hr0 : 0 < r := by linarith
  have hrm1 : 0 < r - 1 := by linarith
  let T : ℝ := max (2 * t₀) (t₀ + 1)
  let K : ℝ := 8 * (r - 1) / (3 * r)
  have hT₀ : t₀ ≤ T := by
    dsimp [T]
    linarith [le_max_right (2 * t₀) (t₀ + 1)]
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have htimeCont : ContinuousOn (fun t => t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) :=
    continuousOn_id.mul (hderivCont.norm.pow 2)
  have hprefix : MeasureTheory.IntegrableOn (fun t => t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2)
      (Set.Icc t₀ T) := htimeCont.mono Set.Icc_subset_Ici_self |>.integrableOn_Icc
  have htailWeighted : MeasureTheory.IntegrableOn
      (fun t => γ t * (∫ s in t₀..t, Γ s) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici T) :=
    hweighted.mono_set (Set.Ici_subset_Ici.mpr hT₀)
  have htail : MeasureTheory.IntegrableOn (fun t => t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici T) := by
    change MeasureTheory.Integrable (fun t => t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2)
      (MeasureTheory.volume.restrict (Set.Ici T))
    have hmajorant := htailWeighted.const_mul K
    apply MeasureTheory.Integrable.mono' hmajorant
    · exact (htimeCont.mono (Set.Ici_subset_Ici.mpr hT₀)).aestronglyMeasurable measurableSet_Ici
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ici] with t ht
      have h2t₀ : 2 * t₀ ≤ t := le_trans (le_max_left _ _) ht
      have ht₀' : t₀ ≤ t := le_trans hT₀ ht
      have htplus : t₀ + 1 ≤ t := by
        apply le_trans (show t₀ + 1 ≤ T by dsimp [T]; exact le_max_right _ _)
        exact ht
      have htpos : 0 < t := by linarith
      have hsq : t₀ ^ 2 ≤ t ^ 2 / 4 := by nlinarith [sq_nonneg (t - 2 * t₀)]
      have hcoef : (3 * r / (8 * (r - 1))) * t ≤
          γ t * (∫ s in t₀..t, Γ s) := by
        rw [hγ t ht₀', hprimitive t ht₀']
        field_simp [hrm1.ne', ne_of_gt htpos]
        nlinarith
      have hv : 0 ≤ ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := sq_nonneg _
      have hdom : t * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 ≤
          K * (γ t * (∫ s in t₀..t, Γ s) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) := by
        dsimp [K]
        have := mul_le_mul_of_nonneg_right hcoef hv
        field_simp [hr0.ne', hrm1.ne'] at this ⊢
        nlinarith
      rw [Real.norm_of_nonneg]
      · exact hdom
      · exact mul_nonneg htpos.le hv
  have hset : Set.Icc t₀ T ∪ Set.Ici T = Set.Ici t₀ := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (ht | ht) <;> linarith
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_ge h)
  exact (hprefix.union htail).mono_set (fun t ht => hset.symm ▸ ht)

private theorem cor_5_inv_time_formulas {t₀ r : ℝ} {γ p Γ : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hr : 1 < r)
    (hγ : ∀ t ≥ t₀, γ t = r / t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    (∀ t ≥ t₀, derivWithin γ (Set.Ici t₀) t / γ t ^ 2 = -(1 / r)) ∧
    (∀ t ≥ t₀, (∫ s in t₀..t, γ s) = r * Real.log (t / t₀)) ∧
    (∀ t ≥ t₀, Real.exp (-(∫ s in t₀..t, γ s)) = (t₀ / t) ^ r) ∧
    ∀ t ≥ t₀, Γ t = t / (r - 1) := by
  have hI := uniqueDiffOn_Ici (a := t₀)
  have hlog (t : ℝ) (ht : t₀ ≤ t) :
      (∫ s in t₀..t, γ s) = r * Real.log (t / t₀) := by
    rw [intervalIntegral.integral_congr (g := fun s => r * (1 / s)) ?_,
      intervalIntegral.integral_const_mul, integral_one_div_of_pos ht₀ (ht₀.trans_le ht)]
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    rw [hγ s hs.1]
    ring
  have hinv (t : ℝ) (ht : t₀ ≤ t) :
      Real.exp (-(∫ s in t₀..t, γ s)) = (t₀ / t) ^ r := by
    rw [hlog t ht, Real.rpow_def_of_pos (div_pos ht₀ (ht₀.trans_le ht)),
      Real.log_div ht₀.ne' (ht₀.trans_le ht).ne',
      Real.log_div (ht₀.trans_le ht).ne' ht₀.ne']
    congr 1
    ring
  refine ⟨?_, hlog, hinv, ?_⟩
  · intro t ht
    have htpos := ht₀.trans_le ht
    have hrpos : 0 < r := by linarith
    have hd := (hasDerivAt_const t r).div (hasDerivAt_id t) htpos.ne'
    have heq : derivWithin γ (Set.Ici t₀) t = (0 * t - r * 1) / t ^ 2 := by
      exact (hd.hasDerivWithinAt.congr (s := Set.Ici t₀) hγ (hγ t ht)).derivWithin (hI t ht)
    rw [heq, hγ t ht]
    field_simp <;> ring
  · intro t ht
    have htpos := ht₀.trans_le ht
    have hprecision (s : ℝ) (hs : t₀ ≤ s) : (p s)⁻¹ = t₀ ^ r * s ^ (-r) := by
      rw [hp s hs, ← Real.exp_neg, hinv s hs, Real.div_rpow ht₀.le (ht₀.trans_le hs).le,
        Real.rpow_neg (ht₀.trans_le hs).le, div_eq_mul_inv]
    have htail : (∫ s, if t ≤ s then (p s)⁻¹ else 0) =
        t₀ ^ r * (-(t ^ (-r + 1)) / (-r + 1)) := by
      change (∫ s, (Set.Ici t).indicator (fun s => (p s)⁻¹) s) = _
      rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (g := fun s => t₀ ^ r * s ^ (-r))
          (fun s hs => hprecision s (ht.trans hs.le)),
        MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -r < -1) htpos]
    have hcancel : t ^ (-r + 1) = t ^ (-r) * t := by
      rw [Real.rpow_add htpos, Real.rpow_one]
    have hmul : p t * (t₀ ^ r * t ^ (-r)) = 1 := by
      rw [← hprecision t ht, mul_inv_cancel₀]
      rw [hp t ht]
      exact (Real.exp_pos _).ne'
    calc
      Γ t = p t * (t₀ ^ r * (-(t ^ (-r + 1)) / (-r + 1))) := by rw [hΓ t ht, htail]
      _ = (p t * (t₀ ^ r * t ^ (-r))) * (t / (r - 1)) := by
        rw [hcancel]
        have hn : -r + 1 = -(r - 1) := by ring
        rw [hn, neg_div_neg_eq]
        ring
      _ = t / (r - 1) := by rw [hmul, one_mul]

/-- Corollary 4.3 for inverse-time damping. -/
theorem cor_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hx : IsInertialGradientTrajectory t₀ γ Phi x)
    (ht₀ : 0 < t₀) (hr : 3 ≤ r) (hγ : ∀ t ≥ t₀, γ t = r / t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    let gap := fun t => Phi (x t) - Phi xbar
    let v := fun t => ‖derivWithin x (Set.Ici t₀) t‖
    (∃ C, ∀ᶠ t in Filter.atTop, gap t ≤ C / t ^ 2) ∧
    (Bornology.IsBounded (x '' Set.Ici t₀) → ∃ C, ∀ᶠ t in Filter.atTop, v t ≤ C / t) ∧
    (3 < r →
      MeasureTheory.IntegrableOn (fun t => t * gap t) (Set.Ici t₀) ∧
      MeasureTheory.IntegrableOn (fun t => t * v t ^ 2) (Set.Ici t₀) ∧
      Filter.Tendsto (fun t => t ^ 2 * gap t) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => t * v t) Filter.atTop (nhds 0) ∧
      ∃ z ∈ Optimization.argminSet Phi,
        (∀ f : H →L[ℝ] ℝ, Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f z))) ∧
        (((interior (Optimization.argminSet Phi)).Nonempty ∨ (∀ w, Phi (-w) = Phi w)) →
          Filter.Tendsto x Filter.atTop (nhds z))) := by
  dsimp only
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  obtain ⟨hderiv, _, _, hlinear⟩ := cor_5_inv_time_formulas ht₀ (by linarith : 1 < r) hγ hp hΓ
  have hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀) := by
    apply DifferentiableOn.congr _ (fun t ht => hγ t ht)
    exact DifferentiableOn.div (differentiableOn_const r) differentiableOn_id
      (fun t ht => (ht₀.trans_le ht).ne')
  have hc : 0 ≤ 1 / r ∧ 1 / r ≤ 1 / 3 :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hr⟩
  obtain ⟨hGapO, hVelO, hstrict⟩ :=
    thm_7 t₀ (1 / r) γ p Γ x Phi hPhi hconvex xbar hxbar hx hc hγdiff
      (fun t ht => by rw [hγ t ht]; exact div_pos hr0 (ht₀.trans_le ht))
      ⟨t₀, le_rfl, fun t ht => (hderiv t ht).ge⟩ hp hΓ
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, a, ha, hC⟩ := hGapO
    refine ⟨C * (r - 1) ^ 2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop a] with t ht
    have h := hC t ht
    rw [hlinear t (ha.trans ht)] at h
    convert h using 1 <;> field_simp [hr1.ne', (ht₀.trans_le (ha.trans ht)).ne'] <;> ring
  · intro hb
    obtain ⟨B, hB⟩ := Metric.isBounded_iff_subset_closedBall xbar |>.mp hb
    obtain ⟨C, a, ha, hC⟩ := hVelO ⟨B, by
      rintro _ ⟨t, ht, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hB (Set.mem_image_of_mem x ht)⟩
    refine ⟨C * (r - 1), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop a] with t ht
    have h := hC t ht
    rw [hlinear t (ha.trans ht)] at h
    convert h using 1 <;> field_simp [hr1.ne', (ht₀.trans_le (ha.trans ht)).ne'] <;> ring
  · intro hr3
    have hc' : 1 / r < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hr3
    obtain ⟨hGapInt, hVelInt, hlimit⟩ := hstrict hc'
    let F := fun t => ∫ s in t₀..t, Γ s
    have hF (t : ℝ) (ht : t₀ ≤ t) : F t = (t ^ 2 - t₀ ^ 2) / (2 * (r - 1)) := by
      change (∫ s in t₀..t, Γ s) = _
      rw [intervalIntegral.integral_congr (g := fun s => s / (r - 1)) ?_]
      · rw [intervalIntegral.integral_div, integral_id]
        field_simp
      · intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact hlinear s hs.1
    have hFt : Filter.Tendsto F Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.mpr
      intro M
      have hlarge := (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).eventually
        (Filter.eventually_ge_atTop (2 * (r - 1) * M + t₀ ^ 2))
      filter_upwards [Filter.eventually_ge_atTop t₀, hlarge] with t ht h
      rw [hF t ht]
      apply (le_div_iff₀ (by positivity)).2
      have h' : 2 * (r - 1) * M + t₀ ^ 2 ≤ t ^ 2 := h
      linarith
    obtain ⟨hgap0, hvel0, hconv⟩ := hlimit hFt
    have hlower : ∀ᶠ t in Filter.atTop, t₀ ≤ t ∧ 0 < t ∧
        t ^ 2 ≤ (4 * (r - 1)) * F t := by
      filter_upwards [Filter.eventually_ge_atTop (2 * t₀)] with t ht
      have htt : t₀ ≤ t := by linarith
      have htp := ht₀.trans_le htt
      refine ⟨htt, htp, ?_⟩
      rw [hF t htt]
      have heq : 4 * (r - 1) * ((t ^ 2 - t₀ ^ 2) / (2 * (r - 1))) =
          2 * (t ^ 2 - t₀ ^ 2) := by field_simp; ring
      rw [heq]
      nlinarith [mul_nonneg (show 0 ≤ t - 2 * t₀ by linarith) (show 0 ≤ t + 2 * t₀ by positivity)]
    have hnonneg (t : ℝ) : 0 ≤ Phi (x t) - Phi xbar := sub_nonneg.mpr (hxbar (x t))
    refine ⟨?_, ?_, ?_, ?_, hconv⟩
    · apply (hGapInt.const_mul (r - 1)).congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      rw [hlinear t ht]
      field_simp
    · exact cor_5_velocity_integrable_of_weighted t₀ r γ Γ x ht₀ hr3 hγ hF
        (hx.1.continuousOn_derivWithin (uniqueDiffOn_Ici _) (by norm_num)) hVelInt
    · apply squeeze_zero' (g := fun t => (4 * (r - 1)) * ((Phi (x t) - Phi xbar) * F t))
      · filter_upwards with t
        exact mul_nonneg (sq_nonneg t) (hnonneg t)
      · filter_upwards [hlower] with t ht
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_right ht.2.2 (hnonneg t)
      · simpa using hgap0.const_mul (4 * (r - 1))
    · apply squeeze_zero' (g := fun t => Real.sqrt (4 * (r - 1)) *
        (‖derivWithin x (Set.Ici t₀) t‖ * Real.sqrt (F t)))
      · filter_upwards [hlower] with t ht
        exact mul_nonneg ht.2.1.le (norm_nonneg _)
      · filter_upwards [hlower] with t ht
        have hFt0 : 0 ≤ F t := by
          by_contra! hneg
          exact (not_lt_of_ge (ht.2.2.trans' (sq_nonneg t))) (mul_neg_of_pos_of_neg (by positivity) hneg)
        have hs : t ≤ Real.sqrt (4 * (r - 1)) * Real.sqrt (F t) := by
          simpa only [Real.sqrt_sq ht.2.1.le, Real.sqrt_mul (show 0 ≤ 4 * (r - 1) by positivity)]
            using Real.sqrt_le_sqrt ht.2.2
        simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hs
          (norm_nonneg (derivWithin x (Set.Ici t₀) t))
      · simpa using hvel0.const_mul (Real.sqrt (4 * (r - 1)))

