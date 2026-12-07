import Mathlib

/-- A twice continuously differentiable forward solution of the inertial
gradient equation with time-dependent damping. -/
def IsInertialGradientTrajectoryProp3 {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (t₀ : ℝ) (γ : ℝ → ℝ) (gradPhi : H → H)
    (x : ℝ → H) : Prop :=
  let v := derivWithin x (Set.Ici t₀)
  ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
    ∀ t, t₀ ≤ t → derivWithin v (Set.Ici t₀) t + γ t • v t + gradPhi (x t) = 0

/-- The pointwise forced form of the inertial-gradient equation. -/
theorem bounded_igs_forced_equation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (gradPhi : H → H) (x : ℝ → H)
    (htraj : IsInertialGradientTrajectoryProp3 t₀ γ gradPhi x) :
    ∀ t, t₀ ≤ t → derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
      γ t • derivWithin x (Set.Ici t₀) t = -gradPhi (x t) := by
  intro t ht
  have h := htraj.2 t ht
  exact eq_neg_of_add_eq_zero_left h

/-- The reciprocal of a superlinear power damping profile is integrable on
every positive tail. -/
theorem bounded_igs_reciprocal_power_integrable (r θ T : ℝ) (_hr : 0 < r)
    (hθ : 1 < θ) (hT : 0 < T) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (r * Real.rpow t θ)⁻¹) (Set.Ici T) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  have hpow : MeasureTheory.IntegrableOn (fun t : ℝ => Real.rpow t (-θ)) (Set.Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hT
  refine MeasureTheory.IntegrableOn.congr_fun (hpow.const_mul r⁻¹) ?_ measurableSet_Ioi
  intro t ht
  have ht0 : 0 ≤ t := le_of_lt (lt_trans hT ht)
  dsimp
  rw [Real.rpow_neg ht0 θ, ← mul_inv]

/-- Finite velocity length implies a strong limit. -/
theorem bounded_igs_tendsto_of_integrable_velocity {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (t₀ : ℝ) (x : ℝ → H)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hvelocity : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ici t₀)) :
    ∃ xstar, Filter.Tendsto x Filter.atTop (nhds xstar) := by
  have hderiv_cont : ContinuousOn (deriv x) (Set.Ioi t₀) :=
    (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hderiv_meas : MeasureTheory.AEStronglyMeasurable (deriv x)
      (MeasureTheory.volume.restrict (Set.Ioi t₀)) :=
    hderiv_cont.aestronglyMeasurable measurableSet_Ioi
  have hvelocity' : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ioi t₀) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity
  have hderiv_int : MeasureTheory.IntegrableOn (deriv x) (Set.Ioi t₀) :=
    (MeasureTheory.integrable_norm_iff hderiv_meas).mp hvelocity'
  have hderiv : ∀ t ∈ Set.Ioi t₀, HasDerivAt x (deriv x t) t := by
    intro t ht
    exact (hx.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
  exact ⟨Filter.atTop.limUnder x,
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hderiv_int⟩

/-- A bounded trajectory with superlinear power damping has finite length. -/
theorem bounded_igs_has_finite_length {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r θ : ℝ) (γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (gradPhi : H → H)
    (ht₀ : 0 ≤ t₀) (hr : 0 < r) (hθ : 1 < θ)
    (_hPhi : ContDiff ℝ 1 Phi)
    (_hPhiGrad : ∀ z : H, HasFDerivAt Phi (innerSL ℝ (gradPhi z)) z)
    (hgradPhi_bounded : ∀ R : ℝ, ∃ M : ℝ, ∀ y : H, ‖y‖ ≤ R → ‖gradPhi y‖ ≤ M)
    (htraj : IsInertialGradientTrajectoryProp3 t₀ γ gradPhi x)
    (hγ : ∀ t, t₀ ≤ t → γ t = r * Real.rpow t θ)
    (hbounded : Bornology.IsBounded (x '' Set.Ici t₀)) :
    MeasureTheory.IntegrableOn (fun t => ‖derivWithin x (Set.Ici t₀) t‖) (Set.Ici t₀) ∧
      ∃ xstar : H, Filter.Tendsto x Filter.atTop (nhds xstar) := by
  have hx : ContDiffOn ℝ 2 x (Set.Ici t₀) := htraj.1
  have hforced : ∀ t, t₀ < t → deriv (deriv x) t + γ t • deriv x t = -gradPhi (x t) := by
    intro t ht
    have hv : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
    have ha : derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t =
        deriv (deriv x) t :=
      (derivWithin_of_mem_nhds (Ici_mem_nhds ht)).trans hv.deriv_eq
    simpa only [ha, hv.eq_of_nhds] using bounded_igs_forced_equation t₀ γ gradPhi x htraj t ht.le
  have hforce_bounded : ∃ B : ℝ, ∀ t, t₀ ≤ t → ‖(-gradPhi (x t) : H)‖ ≤ B := by
    rcases isBounded_iff_forall_norm_le.mp hbounded with ⟨R, hR⟩
    rcases hgradPhi_bounded R with ⟨B, hB⟩
    refine ⟨B, ?_⟩
    intro t ht
    simpa only [norm_neg] using hB (x t) (hR (x t) ⟨t, ht, rfl⟩)
  have hpow_cont : ContinuousOn (fun t : ℝ => Real.rpow t θ) (Set.Ici t₀) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t θ
      (Or.inr (by linarith [hθ]))).continuousWithinAt
  have hγ_cont : ContinuousOn γ (Set.Ici t₀) := by
    have hmodel : ContinuousOn (fun t : ℝ => r * Real.rpow t θ) (Set.Ici t₀) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => r) (Set.Ici t₀)).mul hpow_cont
    refine hmodel.congr ?_
    intro t ht
    exact hγ t ht
  have hγ_nonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t := by
    intro t ht
    rw [hγ t ht]
    exact mul_nonneg hr.le (Real.rpow_nonneg (ht₀.trans ht) θ)
  have hvelocity : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ici t₀) := by
    rcases hforce_bounded with ⟨B₀, hB₀⟩
    let B : ℝ := max B₀ 0
    have hBnonneg : 0 ≤ B := by
      dsimp [B]
      exact le_max_right _ _
    have hforce_bound : ∀ t, t₀ ≤ t → ‖(-gradPhi (x t) : H)‖ ≤ B := by
      intro t ht
      exact (hB₀ t ht).trans (by dsimp [B]; exact le_max_left _ _)
    let T : ℝ := max (t₀ + 1) 1
    have hTpos : 0 < T := by
      dsimp [T]
      linarith [le_max_right (t₀ + 1) 1]
    have ht₀T : t₀ ≤ T := by
      dsimp [T]
      linarith [le_max_left (t₀ + 1) 1]
    have ht₀Tlt : t₀ < T := by
      dsimp [T]
      linarith [le_max_left (t₀ + 1) 1]
    have hγpos : ∀ t, T ≤ t → 0 < γ t := by
      intro t ht
      rw [hγ t (ht₀T.trans ht)]
      exact mul_pos hr (Real.rpow_pos_of_pos (hTpos.trans_le ht) θ)
    have hrecip_model : MeasureTheory.IntegrableOn
        (fun t : ℝ => (r * Real.rpow t θ)⁻¹) (Set.Ici T) :=
      bounded_igs_reciprocal_power_integrable r θ T hr hθ hTpos
    have hrecip : MeasureTheory.IntegrableOn (fun t : ℝ => (γ t)⁻¹) (Set.Ici T) := by
      refine MeasureTheory.IntegrableOn.congr_fun hrecip_model ?_ measurableSet_Ici
      intro t ht
      simp only [Set.mem_Ici] at ht
      dsimp
      exact congrArg Inv.inv (hγ t (ht₀T.trans ht)).symm
    have hderiv_cont : ContinuousOn (deriv x) (Set.Ioi t₀) :=
      (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hderiv₂ : ∀ t, t₀ < t → HasDerivAt (deriv x) (deriv (deriv x) t) t := by
      intro t ht
      have hd : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
        exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
          (hx.mono Set.Ioi_subset_Ici_self)).2.2
      exact (hd.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
    have hderiv₂_cont : ContinuousOn (deriv (deriv x)) (Set.Ioi t₀) := by
      have hd : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
        exact ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
          (hx.mono Set.Ioi_subset_Ici_self)).2.2
      exact hd.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
    have henergy : ∀ t, T ≤ t →
        deriv (fun s : ℝ => ‖deriv x s‖ ^ 2) t + γ t * ‖deriv x t‖ ^ 2 ≤
          B ^ 2 * (γ t)⁻¹ := by
      intro t ht
      have ht0 : t₀ < t := lt_of_lt_of_le ht₀Tlt ht
      have hg : 0 < γ t := hγpos t ht
      have hv := (hderiv₂ t ht0).norm_sq
      have hacc : deriv (deriv x) t = -gradPhi (x t) - γ t • deriv x t :=
        eq_sub_iff_add_eq.mpr (hforced t ht0)
      rw [hv.deriv, hacc]
      have hi : inner ℝ (deriv x t) (-gradPhi (x t)) ≤ ‖deriv x t‖ * B := by
        calc
          inner ℝ (deriv x t) (-gradPhi (x t)) ≤ ‖deriv x t‖ * ‖(-gradPhi (x t) : H)‖ :=
            real_inner_le_norm _ _
          _ ≤ ‖deriv x t‖ * B := mul_le_mul_of_nonneg_left
            (hforce_bound t (ht₀T.trans ht)) (norm_nonneg _)
      have hyoung : 2 * B * ‖deriv x t‖ ≤ γ t * ‖deriv x t‖ ^ 2 + B ^ 2 * (γ t)⁻¹ := by
        have hsqrt : 0 < Real.sqrt (γ t) := Real.sqrt_pos.2 hg
        have hsquare : 0 ≤ (Real.sqrt (γ t) * ‖deriv x t‖ - B / Real.sqrt (γ t)) ^ 2 := sq_nonneg _
        have hsq : (Real.sqrt (γ t)) ^ 2 = γ t := Real.sq_sqrt hg.le
        field_simp [hsqrt.ne'] at hsquare
        rw [hsq] at hsquare
        have hmult : (2 * B * ‖deriv x t‖) * γ t ≤
            (γ t * ‖deriv x t‖ ^ 2 + B ^ 2 * (γ t)⁻¹) * γ t := by
          field_simp [hg.ne']
          nlinarith
        exact le_of_mul_le_mul_right hmult hg
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith
    let Q : ℝ → ℝ := fun s => ‖deriv x s‖ ^ 2
    have hQcont : ContinuousOn Q (Set.Ici T) := by
      have hv : ContinuousOn (deriv x) (Set.Ici T) := hderiv_cont.mono (by
        intro s hs
        exact lt_of_lt_of_le ht₀Tlt hs)
      exact hv.norm.pow 2
    have hQderiv : ∀ t, T ≤ t → HasDerivAt Q
        (2 * inner ℝ (deriv x t) (deriv (deriv x) t)) t := by
      intro t ht
      exact (hderiv₂ t (lt_of_lt_of_le ht₀Tlt ht)).norm_sq
    have hQprime_cont : ContinuousOn (deriv Q) (Set.Ici T) := by
      have hv : ContinuousOn (deriv x) (Set.Ici T) := hderiv_cont.mono (by
        intro s hs
        exact lt_of_lt_of_le ht₀Tlt hs)
      have ha : ContinuousOn (deriv (deriv x)) (Set.Ici T) := hderiv₂_cont.mono (by
        intro s hs
        exact lt_of_lt_of_le ht₀Tlt hs)
      have hc : ContinuousOn (fun s => 2 * inner ℝ (deriv x s) (deriv (deriv x) s)) (Set.Ici T) :=
        (hv.inner ha).const_mul 2
      refine hc.congr ?_
      intro s hs
      exact (hQderiv s hs).deriv
    have hinterval : ∀ u, T ≤ u →
        ∫ s in T..u, γ s * Q s ≤ Q T + B ^ 2 * ∫ s in T..u, (γ s)⁻¹ := by
      intro u hu
      have hgcont : ContinuousOn γ (Set.Ici T) := hγ_cont.mono (Set.Ici_subset_Ici.mpr ht₀T)
      have hreccont : ContinuousOn (fun s : ℝ => (γ s)⁻¹) (Set.Ici T) :=
        hgcont.inv₀ (by intro s hs; exact (hγpos s hs).ne')
      have hleft : ContinuousOn (fun s : ℝ => deriv Q s + γ s * Q s) (Set.Ici T) :=
        hQprime_cont.add (hgcont.mul hQcont)
      have hright : ContinuousOn (fun s : ℝ => B ^ 2 * (γ s)⁻¹) (Set.Ici T) :=
        hreccont.const_mul _
      have hmono : ∫ s in T..u, (deriv Q s + γ s * Q s) ≤
          ∫ s in T..u, B ^ 2 * (γ s)⁻¹ :=
        intervalIntegral.integral_mono_on hu
          (hleft.mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hu)
          (hright.mono Set.Icc_subset_Ici_self |>.intervalIntegrable_of_Icc hu)
          (fun s hs => by simpa [Q] using henergy s (Set.mem_Icc.mp hs |>.1))
      have hqprime_int : IntervalIntegrable (deriv Q) MeasureTheory.volume T u :=
        (hQprime_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hu
      have hprod_int : IntervalIntegrable (fun s : ℝ => γ s * Q s) MeasureTheory.volume T u :=
        ((hgcont.mul hQcont).mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hu
      rw [intervalIntegral.integral_add hqprime_int hprod_int,
        intervalIntegral.integral_deriv_eq_sub
          (fun s hs => by
            rw [Set.uIcc_of_le hu] at hs
            exact (hQderiv s hs.1).differentiableAt) hqprime_int,
        intervalIntegral.integral_const_mul] at hmono
      have hQu : 0 ≤ Q u := sq_nonneg _
      nlinarith
    have hweight_cont : ContinuousOn (fun s : ℝ => γ s * Q s) (Set.Ici T) :=
      (hγ_cont.mono (Set.Ici_subset_Ici.mpr ht₀T)).mul hQcont
    have hweighted : MeasureTheory.IntegrableOn (fun s : ℝ => γ s * Q s) (Set.Ici T) := by
      apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      let I : ℝ := Q T + B ^ 2 * ∫ s in Set.Ici T, (γ s)⁻¹
      apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (μ := MeasureTheory.volume) (l := Filter.atTop) (b := fun u : ℝ => u) I T
      · intro u
        by_cases hu : T ≤ u
        · exact ((hweight_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hu)]
          exact MeasureTheory.integrableOn_empty
      · exact Filter.tendsto_id
      · filter_upwards [Filter.eventually_ge_atTop T] with u hu
        have hinv_nonneg : ∀ s ∈ Set.Ici T, 0 ≤ (γ s)⁻¹ := by
          intro s hs
          exact inv_nonneg.mpr (hγpos s hs).le
        have hsubset : Set.Ioc T u ⊆ Set.Ici T := by
          intro s hs
          exact le_of_lt (Set.mem_Ioc.mp hs).1
        have hrec_bound : ∫ s in Set.Ioc T u, (γ s)⁻¹ ≤ ∫ s in Set.Ici T, (γ s)⁻¹ :=
          MeasureTheory.setIntegral_mono_set hrecip
            (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
                exact hinv_nonneg s hs)
            (Filter.Eventually.of_forall (fun _ hs => hsubset hs))
        rw [intervalIntegral.integral_of_le hu]
        have hnorm : ∫ s in Set.Ioc T u, ‖γ s * Q s‖ = ∫ s in Set.Ioc T u, γ s * Q s := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
          intro s hs
          exact Real.norm_of_nonneg (mul_nonneg
            (hγpos s (le_of_lt (Set.mem_Ioc.mp hs).1)).le (sq_nonneg _))
        rw [hnorm, ← intervalIntegral.integral_of_le hu]
        calc
          ∫ s in T..u, γ s * Q s ≤ Q T + B ^ 2 * ∫ s in T..u, (γ s)⁻¹ := hinterval u hu
          _ = Q T + B ^ 2 * ∫ s in Set.Ioc T u, (γ s)⁻¹ := by rw [intervalIntegral.integral_of_le hu]
          _ ≤ I := by dsimp [I]; gcongr
    have hvel_tail : MeasureTheory.IntegrableOn (fun s : ℝ => ‖deriv x s‖) (Set.Ici T) := by
      let μ := MeasureTheory.volume.restrict (Set.Ici T)
      let a : ℝ → ℝ := fun s => Real.sqrt (γ s) * ‖deriv x s‖
      let b : ℝ → ℝ := fun s => Real.sqrt ((γ s)⁻¹)
      have hγtail : ContinuousOn γ (Set.Ici T) := hγ_cont.mono (Set.Ici_subset_Ici.mpr ht₀T)
      have hvtail : ContinuousOn (deriv x) (Set.Ici T) := hderiv_cont.mono (by
        intro s hs
        exact lt_of_lt_of_le ht₀Tlt hs)
      have hameas : MeasureTheory.AEStronglyMeasurable a μ := by
        apply ((hγtail.sqrt).mul hvtail.norm).aestronglyMeasurable measurableSet_Ici
      have hbmeas : MeasureTheory.AEStronglyMeasurable b μ := by
        apply (hγtail.inv₀ (by intro s hs; exact (hγpos s hs).ne')).sqrt.aestronglyMeasurable
          measurableSet_Ici
      have ha_sq : MeasureTheory.Integrable (fun s => a s ^ 2) μ := by
        apply hweighted.integrable.congr
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        dsimp [a, Q]
        rw [mul_pow, Real.sq_sqrt (hγpos s hs).le]
      have hb_sq : MeasureTheory.Integrable (fun s => b s ^ 2) μ := by
        apply hrecip.integrable.congr
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
        dsimp [b]
        exact (Real.sq_sqrt (inv_nonneg.mpr (hγpos s hs).le)).symm
      have ha : MeasureTheory.MemLp a 2 μ :=
        (MeasureTheory.memLp_two_iff_integrable_sq hameas).mpr ha_sq
      have hb : MeasureTheory.MemLp b 2 μ :=
        (MeasureTheory.memLp_two_iff_integrable_sq hbmeas).mpr hb_sq
      have hab : MeasureTheory.Integrable (a * b) μ := ha.integrable_mul hb
      apply hab.congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      dsimp [a, b]
      rw [Real.sqrt_inv]
      have hsq : Real.sqrt (γ s) ≠ 0 := (Real.sqrt_pos.2 (hγpos s hs)).ne'
      field_simp [hsq]
    have hprefix_within : MeasureTheory.IntegrableOn
        (fun s : ℝ => ‖derivWithin x (Set.Ici t₀) s‖) (Set.Icc t₀ T) :=
      (((hx.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)).norm).mono
        Set.Icc_subset_Ici_self).integrableOn_Icc
    have hprefix : MeasureTheory.IntegrableOn (fun s : ℝ => ‖deriv x s‖) (Set.Ioc t₀ T) := by
      refine MeasureTheory.IntegrableOn.congr_fun (hprefix_within.mono_set Set.Ioc_subset_Icc_self) ?_
        measurableSet_Ioc
      intro s hs
      change ‖derivWithin x (Set.Ici t₀) s‖ = ‖deriv x s‖
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds (Set.mem_Ioc.mp hs).1)]
    have htail : MeasureTheory.IntegrableOn (fun s : ℝ => ‖deriv x s‖) (Set.Ioi T) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mp hvel_tail
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    rw [← Set.Ioc_union_Ioi_eq_Ioi ht₀T]
    exact hprefix.union htail
  refine ⟨?_, bounded_igs_tendsto_of_integrable_velocity t₀ x hx hvelocity⟩
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  refine MeasureTheory.IntegrableOn.congr_fun
    ((integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity) ?_ measurableSet_Ioi
  intro t ht
  change ‖deriv x t‖ = ‖derivWithin x (Set.Ici t₀) t‖
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
