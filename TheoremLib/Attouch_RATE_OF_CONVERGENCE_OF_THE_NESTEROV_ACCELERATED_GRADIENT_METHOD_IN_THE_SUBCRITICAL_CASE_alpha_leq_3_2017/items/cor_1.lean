import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.thm_4

/-- Corollary 2.1: the supercritical objective gap is little-o of `t⁻²`. -/
theorem avd_supercritical_value_little_o (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H) (phiMin alpha t0 : ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi) (x : ClassicalAVDSolution H Phi gradPhi alpha t0)
    (S : Set H) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin) (hSnonempty : S.Nonempty)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y : H, phiMin ≤ Phi y) (h : alpha > 3) :
    IsLittleOAtTop (fun t => Phi (x.x t) - phiMin) (fun t => t⁻¹ ^ 2) (t0 := t0) := by
  rcases hSnonempty with ⟨z, hz⟩
  have hgap : ∀ t, 0 ≤ Phi (x.x t) - phiMin := by
    intro t
    exact sub_nonneg.mpr (hmin (x.x t))
  have htpos : ∀ t, t0 ≤ t → 0 < t := fun t ht => lt_of_lt_of_le x.t0_pos ht
  have hvelInt : MeasureTheory.IntegrableOn (fun t => t * ‖x.velocity t‖ ^ 2) (Set.Ici t0) :=
    (avd_speed_integrable H Phi gradPhi phiMin alpha t0 S z hconvex hS hz hmin hgrad hgrad_cont x).1 h
  let W : ℝ → ℝ := fun t => Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2
  have hWderiv : ∀ t, t0 < t → HasDerivAt W (-(alpha / t) * ‖x.velocity t‖ ^ 2) t := by
    intro t ht
    have hphi : HasDerivAt (fun s => Phi (x.x s) - phiMin)
        (inner ℝ (gradPhi (x.x t)) (x.velocity t)) t := by
      simpa only [innerSL_apply_apply] using
        ((hgrad (x.x t)).comp_hasDerivAt t ((x.velocity_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht))).sub_const phiMin
    have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖x.velocity s‖ ^ 2)
        (inner ℝ (x.velocity t) (x.acceleration t)) t := by
      convert ((x.acceleration_is_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).norm_sq.const_mul (1 / 2 : ℝ) using 1 <;> ring
    have heq := congrArg (fun w => inner ℝ (x.velocity t) w) (x.equation t ht.le)
    simp only [inner_add_right, inner_smul_right, inner_zero_right] at heq
    dsimp [W]
    convert hphi.add hkin using 1
    rw [real_inner_comm (gradPhi (x.x t)) (x.velocity t),
      real_inner_self_eq_norm_sq] at heq
    nlinarith [heq]
  let Gamma : ℝ → ℝ := fun t => t ^ 2 * W t
  have hGammaDeriv : ∀ t, t0 < t → HasDerivAt Gamma
      ((1 - alpha) * t * ‖x.velocity t‖ ^ 2 + 2 * t * (Phi (x.x t) - phiMin)) t := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt (htpos t ht.le)
    have htsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1 <;> ring
    have hprod := htsq.mul (hWderiv t ht)
    dsimp [Gamma, W]
    convert hprod using 1
    field_simp [htne]
    ring
  have hgapInt : MeasureTheory.IntegrableOn
      (fun t => t * (Phi (x.x t) - phiMin)) (Set.Ici t0) :=
    (avd_objective_gap_integrable_regimes H Phi gradPhi phiMin alpha t0 S z
      hconvex hS (by linarith) hgrad hgrad_cont hmin hz x).1 h
  let D : ℝ → ℝ := fun t =>
    (1 - alpha) * t * ‖x.velocity t‖ ^ 2 + 2 * t * (Phi (x.x t) - phiMin)
  have hDInt : MeasureTheory.IntegrableOn D (Set.Ici t0) := by
    simpa [D, mul_assoc] using
      (hvelInt.const_mul (1 - alpha)).add (hgapInt.const_mul 2)
  have hGammaLim : ∃ L, Filter.Tendsto Gamma Filter.atTop (nhds L) := by
    refine ⟨Filter.limUnder Filter.atTop Gamma, ?_⟩
    exact MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht => by simpa [D] using hGammaDeriv t ht)
      ((integrableOn_Ici_iff_integrableOn_Ioi).mp hDInt)
  have hGammaNonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t := by
    intro t ht
    dsimp [Gamma, W]
    exact mul_nonneg (sq_nonneg t) (add_nonneg (hgap t) (by positivity))
  have hGammaDivInt : MeasureTheory.IntegrableOn (fun t => Gamma t / t) (Set.Ici t0) := by
    have hsum := hgapInt.add (hvelInt.const_mul (1 / 2 : ℝ))
    apply hsum.congr_fun
    · intro t ht
      dsimp [Gamma, W]
      field_simp [ne_of_gt (htpos t ht)]
    · exact measurableSet_Ici
  rcases hGammaLim with ⟨L, hGammaLim⟩
  have hLnonneg : 0 ≤ L := by
    apply ge_of_tendsto hGammaLim
    filter_upwards [Filter.eventually_ge_atTop t0] with t ht
    exact hGammaNonneg t ht
  have hLzero : L = 0 := by
    by_contra hL
    have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hL)
    have htail : ∀ᶠ t in Filter.atTop, L / 2 < Gamma t :=
      (tendsto_order.1 hGammaLim).1 (L / 2) (by linarith)
    rcases Filter.eventually_atTop.mp htail with ⟨T, hT⟩
    have hT0 : t0 ≤ max t0 T := le_max_left _ _
    have hT' : ∀ t, max t0 T ≤ t → L / 2 < Gamma t := by
      intro t ht
      exact hT t (le_trans (le_max_right _ _) ht)
    have hdivTail := hGammaDivInt.mono_set (Set.Ici_subset_Ici.mpr hT0)
    have hinv : MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ici (max t0 T)) := by
      apply MeasureTheory.Integrable.mono' (hdivTail.const_mul (2 / L))
        measurable_inv.aestronglyMeasurable
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      have htpos' : 0 < t := lt_of_lt_of_le x.t0_pos (le_trans hT0 ht)
      have hquot : L / 2 < Gamma t := hT' t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt htpos'))]
      have htne : t ≠ 0 := ne_of_gt htpos'
      field_simp [htne]
      nlinarith
    exact not_integrableOn_Ici_inv hinv
  have hGammaZero : Filter.Tendsto Gamma Filter.atTop (nhds 0) := by
    simpa [hLzero] using hGammaLim
  unfold IsLittleOAtTop
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact hgap t
  · intro t ht
    exact sq_nonneg _
  · have hsq : Filter.Tendsto (fun t => t ^ 2 * (Phi (x.x t) - phiMin))
        Filter.atTop (nhds 0) := by
      apply squeeze_zero'
      · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        exact mul_nonneg (sq_nonneg t) (hgap t)
      · filter_upwards [Filter.eventually_ge_atTop t0] with t ht
        change t ^ 2 * (Phi (x.x t) - phiMin) ≤
          t ^ 2 * (Phi (x.x t) - phiMin + (1 / 2 : ℝ) * ‖x.velocity t‖ ^ 2)
        apply mul_le_mul_of_nonneg_left
        · exact le_add_of_nonneg_right (by positivity)
        · exact sq_nonneg t
      · exact hGammaZero
    apply (Asymptotics.isLittleO_iff_tendsto' ?_).2
    · apply hsq.congr'
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      simp [div_eq_mul_inv, inv_pow, mul_comm]
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      exact fun he => False.elim (pow_ne_zero 2 (inv_ne_zero ht.ne') he)
