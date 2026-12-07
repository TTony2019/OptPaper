import Mathlib.Tactic
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_10
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_7
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_8
import Foundation.Hilbert.WeakConvergence

recall opial_lemma

open ERealFunction MeasureTheory Filter

private theorem gradf_eq_fderiv_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (gradf : H → H) (hC2f : ContDiff ℝ 2 f)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q))
      (inner ℝ (gradf z) q) 0) :
    ∀ z q, fderiv ℝ f z q = inner ℝ (gradf z) q := by
  intro z q
  have hf : HasFDerivAt f (fderiv ℝ f z) z :=
    (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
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

private theorem adige_vgh_gradf_chain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x v : ℝ → H)
    (gradf : H → H) (hessf : H → H → H) (hC2 : ContDiff ℝ 2 f)
    (hgrad : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q))
      (inner ℝ (gradf z) q) 0)
    (hhess : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (t : ℝ) (hderiv : HasDerivAt x (v t) t) :
    HasDerivAt (fun s ↦ gradf (x s)) (hessf (x t) (v t)) t := by
  have hgrad_eq : gradf = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
    funext z
    apply (InnerProductSpace.toDual ℝ H).injective
    ext q
    simpa [InnerProductSpace.toDual_apply_apply] using
      (gradf_eq_fderiv_apply f gradf hC2 hgrad z q).symm
  have hgrad_diff : Differentiable ℝ gradf := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
      ((hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  have hcomp : HasDerivAt (fun s ↦ gradf (x s)) (fderiv ℝ gradf (x t) (v t)) t := by
    simpa using hgrad_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t hderiv
  simpa [hhess] using hcomp

/-- The local differential form of the ADIGE-VGH energy estimate. -/
private theorem adige_vgh_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f φ : H → ℝ) (x v : ℝ → H) (ξ : ℝ → H)
    (gradf : H → H) (β : ℝ) (hC2f : ContDiff ℝ 2 f)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q))
      (inner ℝ (gradf z) q) 0)
    (hφ0 : φ 0 = 0)
    (t : ℝ)
    (hfirst : ∃ udot w, HasDerivAt ξ udot t ∧
      w ∈ subdifferential (fun z => (φ z : EReal)) (ξ t) ∧
      udot + w + gradf (x t) = 0)
    (hderiv : HasDerivAt x (v t) t)
    (hξdef : ξ t = v t + β • gradf (x t)) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2 + f (x s)) t +
      φ (ξ t) + β * ‖gradf (x t)‖ ^ 2 ≤ 0 := by
  rcases hfirst with ⟨udot, w, hξ, hw, hsum⟩
  have hφw : φ (ξ t) ≤ inner ℝ w (ξ t) := by
    have hsub := hw 0
    change (inner ℝ (0 - ξ t) w : EReal) + (φ (ξ t) : EReal) ≤ (φ 0 : EReal) at hsub
    rw [hφ0] at hsub
    have hsub' : (φ (ξ t) : EReal) ≤ (inner ℝ w (ξ t) : EReal) := by
      have hsub'' : ((-inner ℝ w (ξ t) + φ (ξ t) : ℝ) : EReal) ≤ (0 : EReal) := by
        simpa [real_inner_comm, EReal.coe_neg, EReal.coe_add] using hsub
      have hsub''' : -inner ℝ w (ξ t) + φ (ξ t) ≤ 0 :=
        EReal.coe_le_coe_iff.mp hsub''
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact EReal.coe_le_coe_iff.mp hsub'
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2)
      (inner ℝ (ξ t) udot) t := by
    convert (hξ.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hf : HasDerivAt (fun s ↦ f (x s)) (inner ℝ (gradf (x t)) (v t)) t := by
    have hF : HasFDerivAt f (fderiv ℝ f (x t)) (x t) :=
      (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hfd := hF.comp_hasDerivAt t hderiv
    simpa [gradf_eq_fderiv_apply f gradf hC2f hgradf] using hfd
  have hE := hkin.add hf
  change deriv ((fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2) + fun s ↦ f (x s)) t +
    φ (ξ t) + β * ‖gradf (x t)‖ ^ 2 ≤ 0
  rw [hE.deriv]
  have hsum' : udot = -w - gradf (x t) := by
    calc
      udot = udot + w + gradf (x t) - w - gradf (x t) := by abel
      _ = -w - gradf (x t) := by rw [hsum]; simp
  rw [hsum']
  calc
    inner ℝ (ξ t) (-w - gradf (x t)) + inner ℝ (gradf (x t)) (v t) +
        φ (ξ t) + β * ‖gradf (x t)‖ ^ 2 ≤
      inner ℝ (ξ t) (-w - gradf (x t)) + inner ℝ (gradf (x t)) (v t) +
        inner ℝ w (ξ t) + β * ‖gradf (x t)‖ ^ 2 := by
      convert
        add_le_add_left (add_le_add_right hφw (β * ‖gradf (x t)‖ ^ 2))
          (inner ℝ (ξ t) (-w - gradf (x t)) + inner ℝ (gradf (x t)) (v t)) using 1 <;>
        ring
    _ = 0 := by
      rw [hξdef]
      simp [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
        inner_smul_right, real_inner_comm]
      ring

/-- Integrate the dissipation inequality on a compact forward time interval. -/
private theorem adige_vgh_energy_interval (E D : ℝ → ℝ)
    (hDcont : ContinuousOn D (Set.Ici 0))
    (hEac : ∀ s t : ℝ, 0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval E s t)
    (hEderiv : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), deriv E u + D u ≤ 0)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    E t + (∫ u in Set.Ioc s t, D u) ≤ E s := by
  have hAC := hEac s t hs hst
  have hDint : IntegrableOn D (Set.Ioc s t) :=
    ((hDcont.mono (fun _ (hu : _ ∈ Set.uIcc s t) => by
      rw [Set.uIcc_of_le hst] at hu
      exact hs.trans hu.1)).integrableOn_compact isCompact_uIcc).mono_set
      (fun u hu => Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hu))
  have hsub : Set.Ioc s t ⊆ Set.Ioi (0 : ℝ) := fun _ hu => hs.trans_lt hu.1
  have hAE : ∀ᵐ u ∂volume.restrict (Set.Ioc s t), deriv E u + D u ≤ 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hEderiv
  have hcmp : (∫ u in Set.Ioc s t, deriv E u) ≤ ∫ u in Set.Ioc s t, -D u :=
    integral_mono_ae hAC.intervalIntegrable_deriv.1 hDint.neg
      (hAE.mono fun u hu => show deriv E u ≤ -D u by linarith)
  rw [integral_neg, ← intervalIntegral.integral_of_le hst, hAC.integral_deriv_eq_sub] at hcmp
  linarith

private lemma vgh_convex_support {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (gradf : H → H) (hf : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (z y : H) : f z + inner ℝ (gradf z) (y - z) ≤ f y := by
  let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
  have hl : (l : ℝ → H) = fun s => z + s • (y - z) := by
    funext s
    rw [AffineMap.lineMap_apply_module']
    abel
  have hdl : HasDerivAt (f ∘ l) (inner ℝ (gradf z) (y - z)) 0 := by
    simpa only [Function.comp_def, hl] using hgrad z (y - z)
  have hc : ConvexOn ℝ Set.univ (f ∘ l) := by simpa using hf.comp_affineMap l
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hdl
  have he : inner ℝ (gradf z) (y - z) ≤ f y - f z := by
    simpa [slope, l] using hs
  linarith

/-- An integrable perturbation bounds the distance to every minimizer and gives its limit. -/
private lemma vgh_distance_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v ξ g : ℝ → H) (β : ℝ) (hβ : 0 < β) (z : H)
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hv : ∀ t, v t = ξ t - β • g t)
    (hg : ∀ t, 0 ≤ inner ℝ (g t) (x t - z))
    (hξ : ContinuousOn ξ (Set.Ici 0)) (hint : IntegrableOn (fun t => ‖ξ t‖) (Set.Ioi 0)) :
    (∃ B : ℝ, ∀ t ≥ 0, ‖x t - z‖ ≤ B) ∧
      ∃ l : ℝ, Tendsto (fun t => ‖x t - z‖) atTop (nhds l) := by
  let k : ℝ → ℝ := fun t => ‖ξ (max t 0)‖
  have hk : Continuous k := hξ.norm.comp_continuous
    (continuous_id.max continuous_const) (fun t => le_max_right t 0)
  have hk_eq (t : ℝ) (ht : 0 ≤ t) : k t = ‖ξ t‖ := by simp [k, max_eq_left ht]
  let A : ℝ → ℝ := fun t => ∫ s in 0..t, k s
  have hA (t : ℝ) (ht : 0 ≤ t) : HasDerivAt A ‖ξ t‖ t := by
    rw [← hk_eq t ht]
    exact (hk.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hAe (t : ℝ) (ht : 0 ≤ t) : A t = ∫ s in 0..t, ‖ξ s‖ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact hk_eq s hs.1
  have hAlim : Tendsto A atTop (nhds (∫ t in Set.Ioi 0, ‖ξ t‖)) :=
    (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hAe t ht).symm)
  have hAupper (t : ℝ) (ht : 0 ≤ t) : A t ≤ ∫ s in Set.Ioi 0, ‖ξ s‖ := by
    rw [hAe t ht, intervalIntegral.integral_of_le ht]
    exact setIntegral_mono_set hint (Eventually.of_forall fun s => norm_nonneg _)
      (Eventually.of_forall fun s hs => hs.1)
  let D : ℝ → ℝ := fun t => Real.sqrt (1 + ‖x t - z‖ ^ 2)
  have hDpos (t : ℝ) : 0 < D t := Real.sqrt_pos.2 (by positivity)
  have hDsq (t : ℝ) : D t ^ 2 = 1 + ‖x t - z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnormD (t : ℝ) : ‖x t - z‖ ≤ D t := by
    apply (sq_le_sq₀ (norm_nonneg _) (hDpos t).le).mp
    rw [hDsq]
    linarith
  have hD (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
      HasDerivWithinAt D (inner ℝ (x t - z) (v t) / D t) (Set.Ici 0) t := by
    have h := (((hx t ht).sub_const z).norm_sq.const_add 1).sqrt
      (show 1 + ‖x t - z‖ ^ 2 ≠ 0 by positivity)
    convert h using 1
    dsimp [D]
    ring
  have hnum (t : ℝ) : inner ℝ (x t - z) (v t) ≤ D t * ‖ξ t‖ := by
    rw [hv, inner_sub_right, real_inner_smul_right, real_inner_comm (g t) (x t - z)]
    calc
      _ ≤ inner ℝ (x t - z) (ξ t) := sub_le_self _ (mul_nonneg hβ.le (hg t))
      _ ≤ ‖x t - z‖ * ‖ξ t‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hnormD t) (norm_nonneg _)
  have hDA (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) : HasDerivWithinAt (fun s => D s - A s)
      (inner ℝ (x t - z) (v t) / D t - ‖ξ t‖) (Set.Ici 0) t :=
    (hD t ht).sub (hA t ht).hasDerivWithinAt
  have hanti : AntitoneOn (fun t => D t - A t) (Set.Ici (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t ht => (hDA t ht).continuousWithinAt)
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hDA t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).hasDerivAt
        (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [((hDA t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht).le)).hasDerivAt (Ici_mem_nhds ht)).deriv,
        sub_nonpos, div_le_iff₀ (hDpos t), mul_comm]
      exact hnum t
  let I := ∫ s in Set.Ioi 0, ‖ξ s‖
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖x t - z‖ ≤ D 0 + I := by
    have he := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have h0 : A 0 = 0 := by simp [A]
    linarith [hAupper t ht, hnormD t]
  let J : ℝ → ℝ := fun t => D (max t 0) - A (max t 0)
  have hJ : Antitone J := fun s t hst =>
    hanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
  have hJb : BddBelow (Set.range J) := by
    refine ⟨-I, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp [J, I]
    linarith [hAupper (max t 0) (le_max_right t 0), (hDpos (max t 0)).le]
  have hJlim : Tendsto J atTop (nhds (sInf (Set.range J))) := by
    simpa only [iInf_subtype'] using tendsto_atTop_ciInf hJ hJb
  have hDlim : Tendsto D atTop (nhds (sInf (Set.range J) + I)) := by
    refine (hJlim.add hAlim).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [J, max_eq_left ht]
  refine ⟨⟨D 0 + I, hbound⟩, Real.sqrt ((sInf (Set.range J) + I) ^ 2 - 1), ?_⟩
  have hlim := (Real.continuous_sqrt.tendsto ((sInf (Set.range J) + I) ^ 2 - 1)).comp
    ((hDlim.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ))))
  apply hlim.congr' (Eventually.of_forall fun t => ?_)
  change Real.sqrt (D t ^ 2 - 1) = ‖x t - z‖
  rw [hDsq, add_sub_cancel_left, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private theorem lipschitzOn_Icc_of_continuous_derivative {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s t : ℝ}
    (y y' : ℝ → Y)
    (hD : ∀ u ∈ Set.Icc s t, HasDerivWithinAt y (y' u) (Set.Icc s t) u)
    (hcont : ContinuousOn y' (Set.Icc s t)) :
    ∃ K : NNReal, LipschitzOnWith K y (Set.Icc s t) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hcont.nnnorm).bddAbove
  exact ⟨K, (convex_Icc s t).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hD
    (fun u hu => hK ⟨u, hu, rfl⟩)⟩

/-- Energy decay and, under linear damping growth, weak convergence for ADIGE-VGH. -/
theorem adige_vgh_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (x v a : ℝ → H) (gradf : H → H) (hessf : H → H → H) (β : ℝ) (hβ : 0 < β)
    (hC2f : ContDiff ℝ 2 f)
    (hgrad_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L, 0 ≤ L ∧
      ∀ z ∈ C, ∀ w ∈ C, ‖gradf z - gradf w‖ ≤ L * ‖z - w‖)
    (hconvex : ConvexOn ℝ Set.univ f) (hφ : IsDampingPotential φ)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hhessf : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (hmin : ∃ z, ∀ y, f z ≤ f y)
    (hvcont : ContinuousOn v (Set.Ici 0))
    (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hvlip : ∀ T > 0, ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T))
    (_haLp : ∀ T > 0, MemLp a ⊤ (volume.restrict (Set.Ioo 0 T)))
    (hODE : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (a t) t ∧
      ∃ w ∈ subdifferential (fun x => (φ x : EReal)) (v t + β • gradf (x t)),
        a t + w + β • hessf (x t) (v t) + gradf (x t) = 0) :
    AntitoneOn (fun t ↦ (1 / 2 : ℝ) * ‖v t + β • gradf (x t)‖ ^ 2 + f (x t)) (Set.Ici 0) ∧
    MeasureTheory.IntegrableOn (fun t ↦ φ (v t + β • gradf (x t))) (Set.Ici 0) ∧
    MeasureTheory.IntegrableOn (fun t ↦ ‖gradf (x t)‖ ^ 2) (Set.Ici 0) ∧
    ((∃ r > 0, ∀ u, r * ‖u‖ ≤ φ u) →
      ∃ xLimit, (∀ y, f xLimit ≤ f y) ∧
        (∀ y, Filter.Tendsto (fun t ↦ inner ℝ (x t) y) Filter.atTop (nhds (inner ℝ xLimit y))) ∧
        Filter.Tendsto v Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t ↦ gradf (x t)) Filter.atTop (nhds 0)) := by
  let ξ : ℝ → H := fun t ↦ v t + β • gradf (x t)
  let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖ξ t‖ ^ 2 + f (x t)
  let D : ℝ → ℝ := fun t => φ (ξ t) + β * ‖gradf (x t)‖ ^ 2
  have hxcont : ContinuousOn x (Set.Ici 0) := fun t ht => (hx t ht).continuousWithinAt
  have hgrad_eq : gradf = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
    funext z
    apply (InnerProductSpace.toDual ℝ H).injective
    ext q
    simpa [InnerProductSpace.toDual_apply_apply] using
      (gradf_eq_fderiv_apply f gradf hC2f hgradf z q).symm
  have hgcont : Continuous gradf := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hC2f.fderiv_right (m := 1) (by norm_num)).continuous
  have hξcont : ContinuousOn ξ (Set.Ici 0) :=
    hvcont.add ((hgcont.comp_continuousOn hxcont).const_smul β)
  have hDcont : ContinuousOn D (Set.Ici 0) :=
    (hφ.1.comp_continuousOn hξcont).add (((hgcont.comp_continuousOn hxcont).norm.pow 2).const_mul β)
  have hEac (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      AbsolutelyContinuousOnInterval E s t := by
    have hsub : Set.Icc s t ⊆ Set.Ici (0 : ℝ) := fun _ hu => hs.trans hu.1
    have hcl : IsCompact (Set.Icc s t) := isCompact_Icc
    obtain ⟨Kx, hKx⟩ := lipschitzOn_Icc_of_continuous_derivative x v
      (fun u hu => (hx u (hsub hu)).mono hsub) (hvcont.mono hsub)
    obtain ⟨Kv, hKv⟩ := hvlip (max t 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hKv' : LipschitzOnWith Kv v (Set.Icc s t) :=
      hKv.mono (fun _ hu => ⟨hs.trans hu.1, hu.2.trans (le_max_left _ _)⟩)
    let X := x '' Set.Icc s t
    obtain ⟨L, hL, hLip⟩ := hgrad_lipschitz X (hcl.image_of_continuousOn (hxcont.mono hsub)).isBounded
    have hgLip : LipschitzOnWith ⟨L, hL⟩ gradf X := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu w hw
      simpa only [dist_eq_norm] using hLip u hu w hw
    let Kξ : NNReal := Kv + ‖β • ContinuousLinearMap.id ℝ H‖₊ * (⟨L, hL⟩ * Kx)
    have hξLip : LipschitzOnWith Kξ ξ (Set.Icc s t) :=
      hKv'.add ((β • ContinuousLinearMap.id ℝ H).lipschitz.comp_lipschitzOnWith
        (hgLip.comp hKx (Set.mapsTo_image x _)))
    have hξNorm : LipschitzOnWith Kξ (fun u => ‖ξ u‖) (Set.Icc s t) := by
      simpa only [one_mul] using lipschitzWith_one_norm.comp_lipschitzOnWith hξLip
    let I := Set.Icc s t
    obtain ⟨M, hM⟩ := (hcl.image_of_continuousOn (hξcont.mono hsub).norm).bddAbove
    have hNN : ∀ u ∈ I, ‖ξ u‖ ≤ max M 0 := fun u hu => (hM ⟨u, hu, rfl⟩).trans (le_max_left _ _)
    have hsqLip : LipschitzOnWith (⟨2 * max M 0, by positivity⟩ * Kξ)
        (fun u => ‖ξ u‖ ^ 2) I := by
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu w hw
      have hmul : |‖ξ u‖ + ‖ξ w‖| ≤ 2 * max M 0 := by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        linarith [hNN u hu, hNN w hw]
      rw [Real.dist_eq, sq_sub_sq, abs_mul, NNReal.coe_mul]
      calc
        _ ≤ (2 * max M 0) * |‖ξ u‖ - ‖ξ w‖| :=
          mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
        _ = (2 * max M 0) * dist ‖ξ u‖ ‖ξ w‖ := by rw [Real.dist_eq]
        _ ≤ (2 * max M 0) * ((Kξ : ℝ) * dist u w) :=
          mul_le_mul_of_nonneg_left (hξNorm.dist_le_mul u hu w hw) (by positivity)
        _ = _ := by change _ = (2 * max M 0) * (Kξ : ℝ) * dist u w; ring
    obtain ⟨Kf, hKf⟩ := lipschitzOn_Icc_of_continuous_derivative (fun u => f (x u))
      (fun u => inner ℝ (gradf (x u)) (v u))
      (fun u hu => by
        have hF := ((hC2f.differentiable (by norm_num)) (x u)).hasFDerivAt
        simpa only [gradf_eq_fderiv_apply f gradf hC2f hgradf] using
          hF.comp_hasDerivWithinAt u ((hx u (hsub hu)).mono hsub))
      ((((hgcont.comp_continuousOn hxcont).inner hvcont)).mono hsub)
    change LipschitzOnWith _ _ (Set.Icc s t) at hsqLip
    rw [← Set.uIcc_of_le hst] at hsqLip hKf
    have hkinLip := (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).lipschitz)
      |>.comp_lipschitzOnWith hsqLip
    exact (hkinLip.add hKf).absolutelyContinuousOnInterval
  have hEderiv : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), deriv E t + D t ≤ 0 := by
    filter_upwards [hODE, ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht ht0
    obtain ⟨hv, w, hw, heq⟩ := ht
    have hx' := (hx t (Set.mem_Ici.mpr (Set.mem_Ioi.mp ht0).le)).hasDerivAt (Ici_mem_nhds ht0)
    have hgD := adige_vgh_gradf_chain f x v gradf hessf hC2f hgradf hhessf t hx'
    have hξ' : HasDerivAt ξ (a t + β • hessf (x t) (v t)) t :=
      hv.add (hgD.const_smul β)
    have h := adige_vgh_energy_deriv f φ x v ξ gradf β hC2f hgradf hφ.2.2.2.1 t
      ⟨_, w, hξ', hw, by simpa only [add_right_comm] using heq⟩ hx' rfl
    simpa only [E, D, add_assoc] using h
  have hinterval {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :=
    adige_vgh_energy_interval E D hDcont hEac hEderiv hs hst
  have hDnonneg : ∀ t, 0 ≤ D t := fun t =>
    add_nonneg (hφ.2.2.1 _) (mul_nonneg hβ.le (sq_nonneg _))
  have hanti : AntitoneOn E (Set.Ici 0) := by
    intro s hs t _ hst
    have h := hinterval hs hst
    have hn : 0 ≤ ∫ u in Set.Ioc s t, D u := integral_nonneg hDnonneg
    linarith
  obtain ⟨z, hz⟩ := hmin
  have hElower (t : ℝ) : f z ≤ E t := by
    dsimp [E]
    linarith [hz (x t), sq_nonneg ‖ξ t‖]
  have hDInt : IntegrableOn D (Set.Ioi 0) := by
    have hDlocal (n : ℕ) : IntegrableOn D (Set.Ioc 0 (n : ℝ)) := by
      have hcont : ContinuousOn D (Set.Icc 0 (n : ℝ)) :=
        hDcont.mono (fun _ ht => ht.1)
      exact (hcont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (f := D) (b := fun n : ℕ ↦ (n : ℝ)) (l := atTop) (E 0 - f z) 0
      hDlocal tendsto_natCast_atTop_atTop (Eventually.of_forall fun n => ?_)
    have h := hinterval le_rfl (Nat.cast_nonneg n)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hDnonneg _)]
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    linarith [hElower n]
  have hφInt : IntegrableOn (fun t => φ (ξ t)) (Set.Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    apply hDInt.mono' (((hφ.1.comp_continuousOn hξcont).mono
      Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards with t
    change ‖φ (ξ t)‖ ≤ D t
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ.2.2.1 _)]
    exact le_add_of_nonneg_right (mul_nonneg hβ.le (sq_nonneg _))
  have hgInt : IntegrableOn (fun t => ‖gradf (x t)‖ ^ 2) (Set.Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    apply (hDInt.const_mul β⁻¹).mono' ((((hgcont.comp_continuousOn hxcont).norm.pow 2).mono
      Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hβ]
    exact (mul_comm _ _).le.trans (le_add_of_nonneg_left (hφ.2.2.1 _))
  refine ⟨hanti, hφInt, hgInt, ?_⟩
  rintro ⟨r, hr, hgrowth⟩
  let S : Set H := {z | ∀ y, f z ≤ f y}
  have hξInt : IntegrableOn (fun t => ‖ξ t‖) (Set.Ioi 0) := by
    have hφI := ((integrableOn_Ici_iff_integrableOn_Ioi).mp hφInt).const_mul (r⁻¹)
    refine hφI.mono' ((hξcont.norm.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [div_eq_inv_mul, mul_comm] using (le_div_iff₀ hr).mpr
      (by simpa only [mul_comm] using hgrowth (ξ t))
  have hv_eq (t : ℝ) : v t = ξ t - β • gradf (x t) := by simp [ξ]
  have hdistance (z : H) (hz : z ∈ S) :=
    vgh_distance_limit x v ξ (fun t => gradf (x t)) β hβ z hx
      hv_eq (fun t => by
        have he := vgh_convex_support f gradf hconvex hgradf (x t) z
        rw [show inner ℝ (gradf (x t)) (z - x t) =
          -inner ℝ (gradf (x t)) (x t - z) by rw [← inner_neg_right, neg_sub]] at he
        linarith [hz (x t)]) hξcont hξInt
  obtain ⟨B, hB⟩ := (hdistance z hz).1
  have hxb (t : ℝ) (ht : 0 ≤ t) : ‖x t‖ ≤ B + ‖z‖ := (norm_le_norm_sub_add (x t) z).trans
    (add_le_add (hB t ht) le_rfl)
  let X : Set H := insert 0 (x '' Set.Ici (0 : ℝ))
  have hXb : Bornology.IsBounded X := by
    apply (Bornology.IsBounded.insert ?_ 0)
    apply (Metric.isBounded_iff_subset_closedBall (0 : H)).2
    refine ⟨B + ‖z‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hxb t ht
  obtain ⟨L, hL, hLip⟩ := hgrad_lipschitz X hXb
  have hxX (t : ℝ) (ht : 0 ≤ t) : x t ∈ X := Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩
  have hgb (t : ℝ) (ht : 0 ≤ t) : ‖gradf (x t)‖ ≤ L * (B + ‖z‖) + ‖gradf 0‖ := by
    have h := hLip (x t) (hxX t ht) 0 (Set.mem_insert _ _)
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add (gradf (x t)) (gradf 0)).trans (add_le_add
      (h.trans (mul_le_mul_of_nonneg_left (hxb t ht) hL)) le_rfl)
  let M := Real.sqrt (2 * (E 0 - f z))
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hξb (t : ℝ) (ht : 0 ≤ t) : ‖ξ t‖ ≤ M := by
    apply (sq_le_sq₀ (norm_nonneg _) hM).mp
    rw [show M ^ 2 = 2 * (E 0 - f z) from Real.sq_sqrt (by linarith [hElower 0])]
    have he : E t ≤ E 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    change (1 / 2 : ℝ) * ‖ξ t‖ ^ 2 + f (x t) ≤ E 0 at he
    linarith [hz (x t)]
  let K : NNReal := ⟨max 0 (M + β * (L * (B + ‖z‖) + ‖gradf 0‖)), le_max_left _ _⟩
  have hxlip : LipschitzOnWith K x (Set.Ici 0) := by
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      hx
    intro t ht
    change ‖v t‖ ≤ (K : ℝ)
    rw [hv_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    exact (add_le_add (hξb t ht) (mul_le_mul_of_nonneg_left (hgb t ht) hβ.le)).trans
      (le_max_right _ _)
  have hgrad_lip' : LipschitzOnWith ⟨L, hL⟩ gradf X := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu w hw
    simpa only [dist_eq_norm] using hLip u hu w hw
  have hg_uc : UniformContinuousOn (fun t => ‖gradf (x t)‖) (Set.Ici 0) :=
    (lipschitzWith_one_norm.uniformContinuous.comp_uniformContinuousOn
      ((hgrad_lip'.comp hxlip (fun t ht => hxX t ht)).uniformContinuousOn))
  have hg0 := Attouch_Bot_Csetnek_Closed_loop_damping_2023.integrable_uniformly_continuous_tendsto_zero
    (fun t => ‖gradf (x t)‖) 2 (fun t _ => norm_nonneg _) (by norm_num) hg_uc
    (by simpa only [Real.rpow_two] using (integrableOn_Ici_iff_integrableOn_Ioi).mp hgInt)
  have hfLim : Tendsto (fun t => f (x t)) atTop (nhds (f z)) := by
    have hDif : Tendsto (fun t => f (x t) - f z) atTop (nhds 0) := by
      apply squeeze_zero' (Eventually.of_forall fun t => sub_nonneg.mpr (hz (x t)))
        ?_ (by simpa only [zero_mul] using hg0.mul_const B)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have he := vgh_convex_support f gradf hconvex hgradf (x t) z
      rw [show inner ℝ (gradf (x t)) (z - x t) =
        -inner ℝ (gradf (x t)) (x t - z) by rw [← inner_neg_right, neg_sub]] at he
      exact (show f (x t) - f z ≤ inner ℝ (gradf (x t)) (x t - z) by linarith).trans
        ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)))
    simpa only [sub_add_cancel, zero_add] using hDif.add_const (f z)
  have hcluster (w : H) (hw : ∃ tn : ℕ → ℝ, Tendsto tn atTop atTop ∧
      ∀ F : H →L[ℝ] ℝ, Tendsto (fun n => F (x (tn n))) atTop (nhds (F w))) : w ∈ S := by
    obtain ⟨tn, htn, hw⟩ := hw
    have hu := (hw (innerSL ℝ (gradf w))).sub (tendsto_const_nhds (x := inner ℝ (gradf w) w))
    have hup : Tendsto (fun n => f w + inner ℝ (gradf w) (x (tn n) - w)) atTop (nhds (f w)) := by
      simpa only [innerSL_apply_apply, inner_sub_right, sub_self, add_zero] using hu.const_add (f w)
    have hwmin : f w ≤ f z := le_of_tendsto_of_tendsto' hup (hfLim.comp htn)
      (fun n => vgh_convex_support f gradf hconvex hgradf w (x (tn n)))
    exact fun y => hwmin.trans (hz y)
  obtain ⟨xLim, hxLim, hweak⟩ := opial_lemma_continuous_weak x S ⟨z, hz⟩
    (fun w hw => (hdistance w hw).2) hcluster
  let Eforward : ℝ → ℝ := fun t => E (max t 0)
  have hEbelow : BddBelow (Set.range Eforward) :=
    ⟨f z, by rintro _ ⟨t, rfl⟩; exact hElower _⟩
  have hEanti : Antitone Eforward := fun s t hst =>
    hanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
  have hElim : Tendsto E atTop (nhds (sInf (Set.range Eforward))) := by
    have hl : Tendsto Eforward atTop (nhds (sInf (Set.range Eforward))) := by
      simpa only [iInf_subtype'] using tendsto_atTop_ciInf hEanti hEbelow
    exact hl.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      by simp [Eforward, max_eq_left ht])
  have hξNormLim : Tendsto (fun t => ‖ξ t‖) atTop
      (nhds (Real.sqrt (2 * (sInf (Set.range Eforward) - f z)))) := by
    have he := (Real.continuous_sqrt.tendsto _).comp ((hElim.sub hfLim).const_mul 2)
    exact he.congr' (Eventually.of_forall fun t => by
      dsimp [Function.comp_def, E]
      rw [show 2 * (1 / 2 * ‖ξ t‖ ^ 2 + f (x t) - f (x t)) = ‖ξ t‖ ^ 2 by ring,
        Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)])
  let ell := Real.sqrt (2 * (sInf (Set.range Eforward) - f z))
  have hell : ell = 0 := by
    by_contra he
    have hp : 0 < ell := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm he)
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hξNormLim.eventually (lt_mem_nhds (show ell / 2 < ell by linarith)))
    have htail : IntegrableOn (fun t => ‖ξ t‖) (Set.Ioi (max T 0)) :=
      hξInt.mono_set (Set.Ioi_subset_Ioi (le_max_right T 0))
    have hc : IntegrableOn (fun _ : ℝ => ell / 2) (Set.Ioi (max T 0)) := by
      refine htail.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ell / 2)]
      exact (hT t ((le_max_left T 0).trans ht.le)).le
    have hh := (integrableOn_const_iff).mp hc
    simp [Real.volume_Ioi, show ell / 2 ≠ 0 by positivity] at hh
  have hξ0 : Tendsto ξ atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [← hell] using hξNormLim)
  have hgrad0 : Tendsto (fun t => gradf (x t)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hg0
  have hv0 : Tendsto v atTop (nhds 0) := by
    simpa only [← hv_eq, smul_zero, sub_zero] using hξ0.sub (hgrad0.const_smul β)
  refine ⟨xLim, hxLim, fun y => ?_, hv0, hgrad0⟩
  simpa only [innerSL_apply_apply, real_inner_comm y] using hweak (innerSL ℝ y)
