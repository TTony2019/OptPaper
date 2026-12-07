import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_11

open ERealFunction MeasureTheory Filter

set_option maxHeartbeats 1000000

private theorem eventual_eq_zero_of_norm_sq_decay {H : Type*} [NormedAddCommGroup H]
    (u : ℝ → H) (r T₀ : ℝ) (hr : 0 < r)
    (hAC : ∀ s t, T₀ ≤ s → s ≤ t → AbsolutelyContinuousOnInterval (fun q ↦ ‖u q‖) s t)
    (hdec : ∀ᵐ t ∂volume.restrict (Set.Ioi T₀),
      deriv (fun s ↦ ‖u s‖ ^ 2) t + r * ‖u t‖ ≤ 0) :
    ∃ T ≥ T₀, ∀ t ≥ T, u t = 0 := by
  let N : ℝ → ℝ := fun t ↦ ‖u t‖
  have hbound (t : ℝ) (hd : DifferentiableAt ℝ N t)
      (h : deriv (fun s ↦ N s ^ 2) t + r * N t ≤ 0) (ht : 0 < N t) :
      deriv N t ≤ -(r / 2) := by
    change deriv (N ^ 2) t + r * N t ≤ 0 at h
    rw [(hd.hasDerivAt.pow 2).deriv] at h
    by_contra! hc
    have hm := mul_pos ht (show 0 < 2 * deriv N t + r by linarith)
    norm_num at h
    nlinarith only [h, hm]
  have hdrop (s t c : ℝ) (hs : T₀ ≤ s) (hst : s ≤ t)
      (hc : ∀ q ∈ Set.Ioc s t, N q = 0 → 0 ≤ c)
      (hcr : -(r / 2) ≤ c) : N t - N s ≤ (t - s) * c := by
    have hac : AbsolutelyContinuousOnInterval N s t := hAC s t hs hst
    have hAE := ae_mono (Measure.restrict_mono
      (show Set.Ioc s t ⊆ Set.Ioi T₀ from fun _ hq ↦ hs.trans_lt hq.1) le_rfl) hdec
    have hdiff : ∀ᵐ q ∂volume.restrict (Set.Ioc s t), DifferentiableAt ℝ N q := by
      filter_upwards [ae_restrict_of_ae hac.ae_differentiableAt,
        ae_restrict_mem measurableSet_Ioc] with q hq hmem
      exact hq (Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hmem))
    have hcmp : ∀ᵐ q ∂volume.restrict (Set.Ioc s t), deriv N q ≤ c := by
      filter_upwards [hAE, hdiff, ae_restrict_mem measurableSet_Ioc] with q hq hd hmem
      by_cases hz : N q = 0
      · have hmin : IsLocalMin N q :=
          (show IsMinOn N Set.univ q from fun w _ ↦ hz ▸ norm_nonneg (u w)).isLocalMin
            Filter.univ_mem
        rw [hmin.deriv_eq_zero]
        exact hc q hmem hz
      · exact (hbound q hd hq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).trans hcr
    have hi := integral_mono_ae hac.intervalIntegrable_deriv.1
      (intervalIntegrable_const (c := c) (μ := volume) (a := s) (b := t)).1 hcmp
    rw [← intervalIntegral.integral_of_le hst, hac.integral_deriv_eq_sub,
      ← intervalIntegral.integral_of_le hst, intervalIntegral.integral_const, smul_eq_mul] at hi
    exact hi
  have hmono : AntitoneOn N (Set.Ici T₀) := by
    intro s hs t ht hst
    have h := hdrop s t 0 hs hst (fun _ _ _ ↦ le_rfl) (by linarith)
    linarith
  let B := T₀ + 2 * N T₀ / r + 1
  have hlen : 0 ≤ 2 * N T₀ / r := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hr.le
  have hB : T₀ ≤ B := by dsimp [B]; linarith
  have hzero : N B = 0 := by
    by_contra hn
    have h := hdrop T₀ B (-(r / 2)) le_rfl hB (fun q hq hz ↦ by
      have hle := hmono hq.1.le hB hq.2
      exact False.elim (hn (le_antisymm (hle.trans_eq hz) (norm_nonneg _)))) le_rfl
    have hcalc : (B - T₀) * -(r / 2) = -N T₀ - r / 2 := by
      dsimp [B]
      field_simp [hr.ne']
      <;> ring
    rw [hcalc] at h
    linarith [norm_nonneg (u B)]
  refine ⟨B, hB, fun t ht ↦ norm_eq_zero.mp ?_⟩
  exact le_antisymm ((hmono hB (hB.trans ht) ht).trans_eq hzero) (norm_nonneg _)

/-- Finite-time reduction of forward ADIGE-VGH to steepest descent under linear damping. -/
theorem adige_vgh_eventual_steepest_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (hessf : H → H → H)
    (β r : ℝ) (hβ : 0 < β) (hr : 0 < r)
    (hthm13 : ContDiff ℝ 2 f ∧
      (∀ C : Set H, Bornology.IsBounded C → ∃ L, 0 ≤ L ∧
        ∀ z ∈ C, ∀ w ∈ C, ‖gradf z - gradf w‖ ≤ L * ‖z - w‖) ∧
      ConvexOn ℝ Set.univ f ∧ IsDampingPotential φ ∧
      (∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0) ∧
      (∃ z, ∀ y, f z ≤ f y) ∧ ∀ u, r * ‖u‖ ≤ φ u)
    (hhessf : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (hvcont : ContinuousOn v (Set.Ici 0))
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hvlip : ∀ T > 0, ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T))
    (haLp : ∀ T > 0, MemLp a ⊤ (volume.restrict (Set.Ioo 0 T)))
    (hadige : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (a t) t ∧
      ∃ w ∈ subdifferential (fun z => (φ z : EReal)) (v t + β • gradf (x t)),
        a t + w + β • hessf (x t) (v t) + gradf (x t) = 0) :
    ∃ T ≥ 0, ∀ t ≥ T, v t + β • gradf (x t) = 0 := by
  rcases hthm13 with ⟨hC2, hgrad_lipschitz, hconvex, hφ, hgradf, hmin, hgrowth⟩
  obtain ⟨_, _, _, hconverges⟩ := adige_vgh_weak_convergence f φ x v a gradf hessf β hβ
    hC2 hgrad_lipschitz hconvex hφ hgradf hhessf hmin hvcont hx hvlip haLp hadige
  obtain ⟨_, _, _, _, hgrad_tendsto⟩ := hconverges ⟨r, hr, hgrowth⟩
  obtain ⟨T', hT'⟩ := Metric.tendsto_atTop.mp hgrad_tendsto (r / 2) (by positivity)
  let T := max 0 T'
  have hT : 0 ≤ T := le_max_left _ _
  have hsmall (t : ℝ) (ht : T ≤ t) : ‖gradf (x t)‖ ≤ r / 2 := by
    simpa only [dist_zero_right] using (hT' t ((le_max_right 0 T').trans ht)).le
  have hgrad_eq_fderiv : ∀ z q, fderiv ℝ f z q = inner ℝ (gradf z) q := by
    intro z q
    have hf : HasFDerivAt f (fderiv ℝ f z) z :=
      (hC2.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (fderiv ℝ f z q) 0 := by
      have hpath : HasDerivAt (fun s : ℝ ↦ z + s • q) q 0 := by
        convert AffineMap.hasDerivAt_lineMap (a := z) (b := z + q) (x := (0 : ℝ)) using 1 <;>
          try simp
        funext s
        rw [AffineMap.lineMap_apply_module']
        simp
        abel
      simpa using HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hf hpath (by simp)
    exact hline.unique (hgradf z q)
  have hgrad_eq : gradf = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
    funext z
    apply (InnerProductSpace.toDual ℝ H).injective
    ext q
    simpa [InnerProductSpace.toDual_apply_apply] using (hgrad_eq_fderiv z q).symm
  have hgrad_diff : Differentiable ℝ gradf := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
      ((hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  let u : ℝ → H := fun t ↦ v t + β • gradf (x t)
  have hfirst : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ udot w, HasDerivAt u udot t ∧
        w ∈ subdifferential (fun z => (φ z : EReal)) (u t) ∧
        udot + w + gradf (x t) = 0 := by
    filter_upwards [hadige, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    rcases ht with ⟨hv, w, hw, hODE⟩
    have htpos : 0 < t := ht0
    have hxAt := (hx t (Set.mem_Ici.mpr htpos.le)).hasDerivAt (Ici_mem_nhds htpos)
    have hg : HasDerivAt (fun s ↦ gradf (x s)) (hessf (x t) (v t)) t := by
      simpa [hhessf] using hgrad_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t hxAt
    exact ⟨_, w, hv.add (hg.const_smul β), hw, by simpa [add_right_comm] using hODE⟩
  have hsubgrad_bound : ∀ t w, w ∈ subdifferential (fun z => (φ z : EReal)) (u t) →
      r * ‖u t‖ ≤ inner ℝ w (u t) := by
    intro t w hw
    have hsub := hw 0
    change (inner ℝ (0 - u t) w : EReal) + (φ (u t) : EReal) ≤ (φ 0 : EReal) at hsub
    rw [hφ.2.2.2.1] at hsub
    have hφw : φ (u t) ≤ inner ℝ w (u t) := by
      have hsub' : ((-inner ℝ w (u t) + φ (u t) : ℝ) : EReal) ≤ (0 : EReal) := by
        simpa [real_inner_comm, EReal.coe_neg, EReal.coe_add] using hsub
      have hsub'' : -inner ℝ w (u t) + φ (u t) ≤ 0 := EReal.coe_le_coe_iff.mp hsub'
      linarith
    exact (hgrowth (u t)).trans hφw
  have hdec : ∀ᵐ t ∂volume.restrict (Set.Ioi T), deriv (fun s ↦ ‖u s‖ ^ 2) t +
      r * ‖u t‖ ≤ 0 := by
    filter_upwards [ae_mono (Measure.restrict_mono (Set.Ioi_subset_Ioi hT) le_rfl) hfirst,
      ae_restrict_mem measurableSet_Ioi] with t ht htime
    have hsmall := hsmall t htime.le
    rcases ht with ⟨udot, w, hdu, hw, hODE⟩
    have hudot : udot = -w - gradf (x t) := by
      calc
        udot = udot + w + gradf (x t) - w - gradf (x t) := by abel
        _ = -w - gradf (x t) := by rw [hODE]; simp
    have hwu : r * ‖u t‖ ≤ inner ℝ (u t) w := by
      simpa [real_inner_comm] using hsubgrad_bound t w hw
    have hmul : ‖u t‖ * ‖gradf (x t)‖ ≤ ‖u t‖ * (r / 2) :=
      mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)
    have hgrad_lower : -(‖u t‖ * (r / 2)) ≤ inner ℝ (u t) (gradf (x t)) := by
      calc
        -(‖u t‖ * (r / 2)) ≤ -(‖u t‖ * ‖gradf (x t)‖) := neg_le_neg hmul
        _ ≤ inner ℝ (u t) (gradf (x t)) := (abs_le.mp (abs_real_inner_le_norm _ _)).1
    rw [(hdu.norm_sq).deriv, hudot]
    simp only [inner_sub_right, inner_neg_right]
    nlinarith [hwu, hgrad_lower]
  have hAC (s t : ℝ) (hs : T ≤ s) (hst : s ≤ t) :
      AbsolutelyContinuousOnInterval (fun q ↦ ‖u q‖) s t := by
    have hsub : Set.Icc s t ⊆ Set.Ici (0 : ℝ) := fun q hq ↦ hT.trans (hs.trans hq.1)
    obtain ⟨Kx, hKx⟩ := (isCompact_Icc.image_of_continuousOn (hvcont.mono hsub).nnnorm).bddAbove
    have hxLip : LipschitzOnWith Kx x (Set.Icc s t) :=
      (convex_Icc s t).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun q hq ↦ (hx q (hsub hq)).mono hsub) (fun q hq ↦ hKx ⟨q, hq, rfl⟩)
    obtain ⟨Kv, hKv⟩ := hvlip (max t 1) (zero_lt_one.trans_le (le_max_right _ _))
    have hvLip := hKv.mono (show Set.Icc s t ⊆ Set.Icc 0 (max t 1) from
      fun q hq ↦ ⟨hsub hq, hq.2.trans (le_max_left _ _)⟩)
    let S := x '' Set.Icc s t
    obtain ⟨L, hL, hLip⟩ := hgrad_lipschitz S
      (isCompact_Icc.image_of_continuousOn hxLip.continuousOn).isBounded
    have hgLip : LipschitzOnWith ⟨L, hL⟩ gradf S := by
      apply LipschitzOnWith.of_dist_le_mul
      intro q hq w hw
      simpa only [dist_eq_norm] using hLip q hq w hw
    have huLip := hvLip.add ((β • ContinuousLinearMap.id ℝ H).lipschitz.comp_lipschitzOnWith
      (hgLip.comp hxLip (Set.mapsTo_image x _)))
    have hnormLip := lipschitzWith_one_norm.comp_lipschitzOnWith huLip
    rw [← Set.uIcc_of_le hst] at hnormLip
    exact hnormLip.absolutelyContinuousOnInterval
  obtain ⟨B, hB, hzero⟩ := eventual_eq_zero_of_norm_sq_decay u r T hr hAC hdec
  exact ⟨B, hT.trans hB, hzero⟩
