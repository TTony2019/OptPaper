import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_8

open ERealFunction MeasureTheory

private lemma damping_subgradients_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} (hφ : IsDampingPotential φ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖u‖ ≤ R →
      ∀ w ∈ subdifferential φ u, ‖w‖ ≤ M := by
  obtain ⟨M, hM⟩ := hφ.2.2.2.2 (R + 1) (by linarith)
  obtain ⟨g, _, _, hg⟩ := hM 0 (by simpa using show 0 ≤ R + 1 by linarith)
  have hM₀ := (norm_nonneg g).trans hg
  refine ⟨M, hM₀, fun u hu w hw ↦ ?_⟩
  by_cases hz : w = 0
  · simpa [hz] using hM₀
  let e : H := ‖w‖⁻¹ • w
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hz
  have he : ‖e‖ = 1 := by simp [e, norm_smul, hn.ne']
  have hue : ‖u + e‖ ≤ R + 1 :=
    (norm_add_le u e).trans (by rw [he]; linarith)
  obtain ⟨g', hg', _, hg'_bound⟩ := hM (u + e) hue
  have hmono := isMonotone_subdifferential (fun y ↦ (φ y : EReal))
    ⟨by simp, ⟨0, by simp⟩⟩ g' hg' w hw
  have hdiff : u + e - u = e := by abel
  rw [hdiff, inner_sub_left] at hmono
  have hwe : inner ℝ w e = ‖w‖ := by
    dsimp [e]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  calc
    ‖w‖ = inner ℝ w e := hwe.symm
    _ ≤ inner ℝ g' e := by linarith
    _ ≤ ‖g'‖ * ‖e‖ := real_inner_le_norm _ _
    _ ≤ M := by simpa [he] using hg'_bound

/-- Energy dissipation, bounded velocity, and integrable damping for ADIGE-V. -/
theorem adige_v_energy_dissipation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (gradf : H → H) (x v a : ℝ → H)
    (hφ : IsDampingPotential φ)
    (hf_bdd : BddBelow (Set.range f))
    (hdf : ∀ y, HasGradientAt f (gradf y) y)
    (hgrad_lipschitz : ∀ C : Set H, Bornology.IsBounded C →
      ∃ K : NNReal, LipschitzOnWith K gradf C)
    (hsol : ContinuousOn v (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (a t) t) ∧
      (∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T)) ∧
      (∀ T : ℝ, 0 < T → MemLp a ⊤ (volume.restrict (Set.Ioo 0 T))) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t),
          a t + w + gradf (x t) = 0) :
    AntitoneOn (fun t ↦ f (x t) - sInf (Set.range f) + (1 / 2 : ℝ) * ‖v t‖ ^ 2) (Set.Ici 0) ∧
    (∃ M : ℝ, ∀ t ∈ Set.Ici 0, ‖v t‖ ≤ M) ∧
    MeasureTheory.IntegrableOn (fun t ↦ φ (v t)) (Set.Ici 0) ∧
    (Bornology.IsBounded (x '' Set.Ici 0) →
      ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖a t‖ ≤ M) ∧
    (Bornology.IsBounded (x '' Set.Ici 0) → (∃ p r : ℝ, 1 ≤ p ∧ 0 < r ∧ ∀ u, r * ‖u‖ ^ p ≤ φ u) →
      Filter.Tendsto (fun t ↦ ‖v t‖) Filter.atTop (nhds 0)) := by
  rcases hsol with ⟨hv, hx, ha, hloc, _, hinc⟩
  have hgradf_bounded (C : Set H) (hC : Bornology.IsBounded C) :
      Bornology.IsBounded (gradf '' C) := by
    obtain ⟨R, hR⟩ := hC.exists_norm_le
    obtain ⟨K, hK⟩ := hgrad_lipschitz (insert 0 C) (hC.insert 0)
    apply (Metric.isBounded_iff_subset_closedBall (0 : H)).mpr
    refine ⟨(K : ℝ) * R + ‖gradf 0‖, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hdist := hK.dist_le_mul y (Set.mem_insert_of_mem 0 hy) 0 (Set.mem_insert _ _)
    simp only [dist_eq_norm, sub_zero] at hdist
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖gradf y‖ ≤ ‖gradf y - gradf 0‖ + ‖gradf 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * R + ‖gradf 0‖ :=
        add_le_add (hdist.trans (mul_le_mul_of_nonneg_left (hR y hy) K.coe_nonneg)) le_rfl
  let E : ℝ → ℝ := fun t ↦ f (x t) - sInf (Set.range f) + (1 / 2 : ℝ) * ‖v t‖ ^ 2
  have hx_cont : ContinuousOn x (Set.Ici 0) := fun t ht ↦ (hx t ht).continuousWithinAt
  have hE₀ (t : ℝ) : 0 ≤ E t := by
    dsimp [E]
    linarith [csInf_le hf_bdd (Set.mem_range_self (x t)), sq_nonneg ‖v t‖]
  have hdiss : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      HasDerivAt E (inner ℝ (gradf (x t)) (v t) + inner ℝ (a t) (v t)) t ∧
      inner ℝ (gradf (x t)) (v t) + inner ℝ (a t) (v t) ≤ -φ (v t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ha, hinc] with t ht hta hti
    have ht' : 0 < t := ht
    have hxt := (hx t ht'.le).hasDerivAt (Ici_mem_nhds ht')
    have hft : HasDerivAt (fun s ↦ f (x s)) (inner ℝ (gradf (x t)) (v t)) t := by
      simpa [Function.comp_def] using (hdf (x t)).hasFDerivAt.comp_hasDerivAt t hxt
    have hEt := (hft.sub_const (sInf (Set.range f))).add (hta.norm_sq.const_mul (1 / 2 : ℝ))
    constructor
    · convert hEt using 1
      rw [real_inner_comm (a t) (v t)]
      ring
    · obtain ⟨w, hw, hsum⟩ := hti
      rw [mem_subdifferential_iff] at hw
      have hs := hw 0
      change (inner ℝ (0 - v t) w : EReal) + (φ (v t) : EReal) ≤ (φ 0 : EReal) at hs
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, hφ.2.2.2.1,
        zero_sub, inner_neg_left, real_inner_comm w (v t)] at hs
      have he := congrArg (fun z : H ↦ inner ℝ z (v t)) hsum
      simp only [inner_add_left, inner_zero_left] at he
      linarith
  have hdamp_cont : ContinuousOn (fun t ↦ φ (v t)) (Set.Ici 0) :=
    hφ.1.comp_continuousOn hv
  have hdamp_loc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      IntervalIntegrable (fun r ↦ φ (v r)) volume s t :=
    (hdamp_cont.mono (fun _ hr ↦ hs.trans hr.1)).intervalIntegrable_of_Icc hst
  have hbudget {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      (∫ r in s..t, φ (v r)) ≤ E s - E t := by
    by_cases ht : 0 < t
    swap
    · have heq : s = t := by linarith
      simp [heq]
    have hsub : Set.Icc s t ⊆ Set.Icc (0 : ℝ) t :=
      fun _ hr ↦ ⟨hs.trans hr.1, hr.2⟩
    have hsub' : Set.Icc s t ⊆ Set.Ici 0 := fun _ hr ↦ hs.trans hr.1
    obtain ⟨K, hK⟩ := hloc t ht
    obtain ⟨V, hV⟩ := (isCompact_Icc.image_of_continuousOn (hv.mono hsub')).isBounded.exists_norm_le
    obtain ⟨G, hG⟩ := (hgradf_bounded _
      (isCompact_Icc.image_of_continuousOn (hx_cont.mono hsub')).isBounded).exists_norm_le
    let F : ℝ → ℝ := fun r ↦ f (x r) - sInf (Set.range f)
    have hF : LipschitzOnWith (⟨max G 0 * max V 0, by positivity⟩ : NNReal) F (Set.Icc s t) := by
      apply (convex_Icc s t).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun r ↦ inner ℝ (gradf (x r)) (v r))
      · intro r hr
        have hd := (hdf (x r)).hasFDerivAt.comp_hasDerivWithinAt r
          ((hx r (hsub' hr)).mono hsub')
        simpa [F, Function.comp_def] using hd.sub_const (sInf (Set.range f))
      · intro r hr
        change ‖inner ℝ (gradf (x r)) (v r)‖ ≤ max G 0 * max V 0
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul ((hG _ ⟨x r, ⟨r, hr, rfl⟩, rfl⟩).trans (le_max_left _ _))
            ((hV _ ⟨r, hr, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
            (le_max_right _ _))
    let Q : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * ‖v r‖ ^ 2
    have hQ : LipschitzOnWith (⟨max V 0 * K, by positivity⟩ : NNReal) Q (Set.Icc s t) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro r hr r' hr'
      rw [Real.dist_eq]
      have hdiff : |‖v r‖ - ‖v r'‖| ≤ (K : ℝ) * dist r r' := by
        calc
          _ ≤ dist (v r) (v r') := by
            simpa only [Real.dist_eq, dist_eq_norm] using dist_norm_norm_le (v r) (v r')
          _ ≤ _ := hK.dist_le_mul r (hsub hr) r' (hsub hr')
      have hsum : 0 ≤ (‖v r‖ + ‖v r'‖) / 2 := by positivity
      have hsum_le : (‖v r‖ + ‖v r'‖) / 2 ≤ max V 0 := by
        linarith [(hV _ ⟨r, hr, rfl⟩).trans (le_max_left V 0),
          (hV _ ⟨r', hr', rfl⟩).trans (le_max_left V 0)]
      dsimp [Q]
      rw [show 1 / 2 * ‖v r‖ ^ 2 - 1 / 2 * ‖v r'‖ ^ 2 =
        (‖v r‖ + ‖v r'‖) / 2 * (‖v r‖ - ‖v r'‖) by ring, abs_mul, abs_of_nonneg hsum]
      change _ ≤ (max V 0 * (K : ℝ)) * dist r r'
      exact (mul_le_mul hsum_le hdiff (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)
    have hAC : AbsolutelyContinuousOnInterval E s t := by
      obtain ⟨J, hLip⟩ : ∃ J, LipschitzOnWith J (fun r ↦ F r + Q r) (Set.uIcc s t) := by
        rw [Set.uIcc_of_le hst]
        exact ⟨_, hF.add hQ⟩
      exact hLip.absolutelyContinuousOnInterval
    have hle : ∀ᵐ r ∂volume.restrict (Set.Ioc s t), φ (v r) ≤ -deriv E r := by
      have hmono : volume.restrict (Set.Ioc s t) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
        Measure.restrict_mono (fun _ hr ↦ hs.trans_lt hr.1) le_rfl
      filter_upwards [hdiss.filter_mono (ae_mono hmono)] with r hr
      rw [hr.1.deriv]
      linarith [hr.2]
    have hi := setIntegral_mono_ae_restrict (hdamp_loc hs hst).1
      hAC.intervalIntegrable_deriv.neg.1 hle
    rw [← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst] at hi
    change (∫ r in s..t, φ (v r)) ≤ ∫ r in s..t, -deriv E r at hi
    rw [intervalIntegral.integral_neg, hAC.integral_deriv_eq_sub] at hi
    linarith
  have henergy : AntitoneOn E (Set.Ici 0) := by
    intro s hs t _ hst
    have hnonneg : 0 ≤ ∫ r in s..t, φ (v r) :=
      intervalIntegral.integral_nonneg hst (fun r _ ↦ hφ.2.2.1 (v r))
    linarith [hbudget hs hst]
  have hv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Ici 0, ‖v t‖ ≤ M := by
    refine ⟨Real.sqrt (2 * E 0), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
    have htE := henergy (Set.mem_Ici.mpr le_rfl) ht ht
    have hsq : ‖v t‖ ^ 2 ≤ 2 * E 0 := by
      dsimp [E] at htE ⊢
      linarith [csInf_le hf_bdd (Set.mem_range_self (x t))]
    nlinarith [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hE₀ 0)),
      Real.sqrt_nonneg (2 * E 0), norm_nonneg (v t)]
  have hdamp_int : IntegrableOn (fun t ↦ φ (v t)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun n : ℕ ↦ (n : ℝ))
      (l := Filter.atTop) (E 0) 0
    · exact fun n ↦ (hdamp_loc le_rfl (Nat.cast_nonneg n)).1
    · exact tendsto_natCast_atTop_atTop
    · apply Filter.Eventually.of_forall
      intro n
      simp only [Real.norm_eq_abs, abs_of_nonneg (hφ.2.2.1 _)]
      exact (hbudget le_rfl (Nat.cast_nonneg n)).trans (sub_le_self _ (hE₀ _))
  have ha_bound (hbounded : Bornology.IsBounded (x '' Set.Ici 0)) :
      ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖a t‖ ≤ M := by
    obtain ⟨R, hR, hvR⟩ := hv_bound
    obtain ⟨M, _, hM⟩ := damping_subgradients_bounded hφ hR
    obtain ⟨B, hB⟩ := (hgradf_bounded _ hbounded).exists_norm_le
    refine ⟨M + B, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hinc] with t ht hi
    have ht' : 0 ≤ t := le_of_lt ht
    obtain ⟨w, hw, heq⟩ := hi
    have hwt := hM (v t) (hvR t ht') w hw
    have hgt := hB (gradf (x t)) ⟨x t, ⟨t, ht', rfl⟩, rfl⟩
    have hacc : a t = -(w + gradf (x t)) := by
      calc
        a t = (a t + w + gradf (x t)) - (w + gradf (x t)) := by abel
        _ = _ := by rw [heq, zero_sub]
    rw [hacc, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add hwt hgt)
  refine ⟨henergy, ?_, hdamp_int, ha_bound, ?_⟩
  · obtain ⟨M, _, hM⟩ := hv_bound
    exact ⟨M, hM⟩
  · intro hbounded hgrowth
    obtain ⟨A, hA⟩ := ha_bound hbounded
    let C : NNReal := ⟨max A 0, le_max_right _ _⟩
    have hv_dist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
        dist (v s) (v t) ≤ (C : ℝ) * dist s t := by
      rcases eq_or_lt_of_le hst with rfl | hlt
      · simp
      have ht : 0 < t := hs.trans_lt hlt
      let d := v t - v s
      let g : ℝ → ℝ := fun r ↦ inner ℝ d (v r)
      obtain ⟨K, hK⟩ := hloc t ht
      have hLip : LipschitzOnWith (⟨‖d‖ * K, by positivity⟩ : NNReal) g (Set.uIcc s t) := by
        rw [Set.uIcc_of_le hst]
        apply LipschitzOnWith.of_dist_le_mul
        intro r hr r' hr'
        dsimp [g]
        rw [Real.dist_eq, ← inner_sub_right]
        have hh := hK.dist_le_mul r ⟨hs.trans hr.1, hr.2⟩ r' ⟨hs.trans hr'.1, hr'.2⟩
        rw [dist_eq_norm] at hh
        change _ ≤ (‖d‖ * (K : ℝ)) * dist r r'
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hh (norm_nonneg d)).trans_eq (by ring))
      have hAC := hLip.absolutelyContinuousOnInterval
      have hderiv : ∀ᵐ r ∂volume.restrict (Set.Ioc s t),
          deriv g r ≤ (C : ℝ) * ‖d‖ := by
        have hmono : volume.restrict (Set.Ioc s t) ≤ volume.restrict (Set.Ioi (0 : ℝ)) :=
          Measure.restrict_mono (fun _ hr ↦ hs.trans_lt hr.1) le_rfl
        filter_upwards [ha.filter_mono (ae_mono hmono), hA.filter_mono (ae_mono hmono)]
          with r hda hb
        have hgd : HasDerivAt g (inner ℝ d (a r)) r := by
          simpa [g, Function.comp_def] using (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt r hda
        rw [hgd.deriv]
        exact (real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) (norm_nonneg d)).trans_eq
            (mul_comm _ _))
      have hi := setIntegral_mono_ae_restrict hAC.intervalIntegrable_deriv.1
        (intervalIntegrable_const (c := (C : ℝ) * ‖d‖)).1 hderiv
      rw [← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le hst,
        hAC.integral_deriv_eq_sub, intervalIntegral.integral_const] at hi
      have hg : g t - g s = ‖d‖ ^ 2 := by
        dsimp [g]
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hg, smul_eq_mul] at hi
      rw [dist_comm (v s), dist_eq_norm, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
      change ‖d‖ ≤ (C : ℝ) * -(s - t)
      by_cases hd : ‖d‖ = 0
      · rw [hd]
        exact mul_nonneg C.coe_nonneg (by linarith)
      · have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
        apply (mul_le_mul_iff_of_pos_right hpos).mp
        nlinarith only [hi]
    have hv_lip : LipschitzOnWith C v (Set.Ici 0) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rcases le_total s t with hst | hts
      · exact hv_dist hs hst
      · rw [dist_comm (v s), dist_comm s]
        exact hv_dist ht hts
    obtain ⟨p, r, hp, hr, hpr⟩ := hgrowth
    have hpow_cont : ContinuousOn (fun t ↦ ‖v t‖ ^ p) (Set.Ici 0) :=
      hv.norm.rpow_const (fun _ _ ↦ Or.inr (by linarith))
    have hpow_int : IntegrableOn (fun t ↦ ‖v t‖ ^ p) (Set.Ioi 0) := by
      have hint := (hdamp_int.mono_set Set.Ioi_subset_Ici_self).const_mul r⁻¹
      have hmeas : AEStronglyMeasurable (fun t ↦ ‖v t‖ ^ p) (volume.restrict (Set.Ioi 0)) :=
        (hpow_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      refine hint.mono' hmeas ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        _ = r⁻¹ * (r * ‖v t‖ ^ p) := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        _ ≤ r⁻¹ * φ (v t) := mul_le_mul_of_nonneg_left (hpr _) (inv_nonneg.mpr hr.le)
    exact Attouch_Bot_Csetnek_Closed_loop_damping_2023.integrable_uniformly_continuous_tendsto_zero
      (fun t ↦ ‖v t‖) p (fun t _ ↦ norm_nonneg (v t)) hp
      (uniformContinuous_norm.comp_uniformContinuousOn hv_lip.uniformContinuousOn) hpow_int
