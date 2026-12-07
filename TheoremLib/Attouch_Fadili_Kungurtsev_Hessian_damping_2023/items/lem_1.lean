import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_3

namespace AttouchFadiliKungurtsevHessianDamping2023

open Set MeasureTheory

private theorem tail_integral_derivative {q : ℝ → ℝ} {t₀ t : ℝ} (ht : t ∈ Ici t₀)
    (hq : ContinuousOn q (Ici t₀)) (hint : IntegrableOn q (Ioi t₀)) :
    HasDerivWithinAt (fun s ↦ ∫ r in Ioi s, q r) (-q t) (Ici t₀) t := by
  let qExt : ℝ → ℝ := fun s ↦ q (max t₀ s)
  have hqExt : Continuous qExt :=
    hq.comp_continuous (continuous_const.max continuous_id) (fun s ↦ le_max_left t₀ s)
  have hprim : HasDerivAt (fun s ↦ ∫ r in t₀..s, qExt r) (qExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hqExt.intervalIntegrable t₀ t)
      hqExt.aestronglyMeasurable.stronglyMeasurableAtFilter hqExt.continuousAt
  have hderiv : HasDerivWithinAt
      (fun s ↦ (∫ r in Ioi t₀, q r) - ∫ r in t₀..s, qExt r) (-q t) (Ici t₀) t := by
    simpa only [qExt, max_eq_right (show t₀ ≤ t from ht)] using
      (hprim.const_sub (∫ r in Ioi t₀, q r)).hasDerivWithinAt (s := Ici t₀)
  apply hderiv.congr_of_mem _ ht
  intro s hs
  have hdisj : Disjoint (Ioc t₀ s) (Ioi s) :=
    Set.disjoint_left.mpr fun _ hu hv ↦ (not_lt_of_ge hu.2) hv
  have hsum := setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (fun _ hu ↦ hu.1))
    (hint.mono_set (show Ioi s ⊆ Ioi t₀ from Ioi_subset_Ioi (show t₀ ≤ s from hs)))
  rw [Ioc_union_Ioi_eq_Ioi hs, ← intervalIntegral.integral_of_le hs] at hsum
  have heq : (∫ r in t₀..s, qExt r) = ∫ r in t₀..s, q r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact congrArg q (max_eq_right hr.1)
  rw [heq, hsum, add_sub_cancel_left]

private theorem gradient_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {gradf : H → H} (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ u, HasGradientAt f (gradf u) u) (u z : H) :
    f u + inner ℝ (gradf u) (z - u) ≤ f z := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u z
  have hc : ConvexOn ℝ Set.univ (f ∘ line) := by
    simpa using hconv.comp_affineMap line
  have hline : HasDerivAt line (z - u) 0 := by
    rw [show (line : ℝ → H) = fun s ↦ s • (z - u) + u from
      funext (AffineMap.lineMap_apply_module' u z)]
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (z - u)).add_const u
  have hfline : HasDerivAt (f ∘ line) (inner ℝ (gradf u) (z - u)) 0 := by
    have hu : line 0 = u := AffineMap.lineMap_apply_zero _ _
    have h : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradf u)) (line 0) := by
      simpa only [hu] using (hgrad u).hasFDerivAt
    simpa only [InnerProductSpace.toDual_apply_apply] using h.comp_hasDerivAt 0 hline
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hfline
  have h' : inner ℝ (gradf u) (z - u) ≤ f z - f u := by
    simpa [slope_def_field, line, Function.comp_def] using h
  linarith

private def implicitEnergyError
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c β : ℝ → ℝ) (gradf : H → H) (e x dx : ℝ → H) (xstar : H) (t : ℝ) : ℝ :=
  c t * inner ℝ (b t • (x t - xstar) + c t • dx t) (e t) +
    a t * β t * inner ℝ (gradf (implicitFirstOrderVariable x dx β t)) (e t)

private theorem implicit_convex_cross_term_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (gradf : H → H) (x v xstar : H) (b c beta : ℝ)
    (hsupport : ∀ u z, f u + inner ℝ (gradf u) (z - u) ≤ f z)
    (hxstar : f xstar = sInf (Set.range f)) (hbc : 0 ≤ b * c) :
    -b * c * inner ℝ (gradf (x + beta • v)) (x - xstar) ≤
      -b * c * (f (x + beta • v) - sInf (Set.range f)) +
        b * c * beta * inner ℝ (gradf (x + beta • v)) v := by
  let y := x + beta • v
  have hs := hsupport y xstar
  rw [hxstar] at hs
  have hgap : f y - sInf (Set.range f) ≤ inner ℝ (gradf y) (y - xstar) := by
    have hinner : inner ℝ (gradf y) (xstar - y) =
        -inner ℝ (gradf y) (y - xstar) := by
      rw [← inner_neg_right]
      congr 1
      module
    rw [hinner] at hs
    linarith
  have hmul := mul_le_mul_of_nonpos_left hgap (by nlinarith : -(b * c) ≤ 0)
  have hr : x - xstar = (y - xstar) - beta • v := by
    dsimp [y]
    module
  rw [hr, inner_sub_right]
  have hbeta : inner ℝ (gradf (x + beta • v)) (beta • v) =
      beta * inner ℝ (gradf (x + beta • v)) v := real_inner_smul_right _ _ _
  rw [hbeta]
  dsimp [y] at hmul ⊢
  nlinarith

/-- Lemma 3.1: coefficient conditions imply dissipation of the implicit energy. -/
theorem lemma_3_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (t₀ α : ℝ) (_ht₀ : 0 < t₀)
    (a b c d beta da db dc dd dbeta : ℝ → ℝ) (f : H → ℝ) (gradf : H → H)
    (e x dx ddx : ℝ → H) (xstar : H)
    (hf : ContDiff ℝ 1 f) (hconv : ConvexOn ℝ Set.univ f)
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (he_continuous : ContinuousOn e (Ici t₀))
    (hderivs : ∀ t ∈ Ici t₀,
      HasDerivWithinAt a (da t) (Ici t₀) t ∧ HasDerivWithinAt b (db t) (Ici t₀) t ∧
      HasDerivWithinAt c (dc t) (Ici t₀) t ∧ HasDerivWithinAt d (dd t) (Ici t₀) t ∧
      HasDerivWithinAt beta (dbeta t) (Ici t₀) t)
    (htrajectory : IsImplicitPerturbedTrajectory α t₀ beta f e x dx ddx)
    (hcoeff : ∀ t ∈ Ici t₀, da t - b t * c t ≤ 0 ∧ -a t * beta t ≤ 0 ∧
      -a t * (α / t) * beta t + a t * dbeta t + a t - (c t)^2 +
          b t * c t * beta t = 0 ∧
      db t * b t + dd t / 2 ≤ 0 ∧
      db t * c t + b t * (b t + dc t - c t * (α / t)) + d t = 0 ∧
      c t * (b t + dc t - c t * (α / t)) ≤ 0)
    (hxstar_min : ∀ u, f xstar ≤ f u)
    (hbc_nonneg : ∀ t ∈ Ici t₀, 0 ≤ b t * c t)
    (herr : IntegrableOn (implicitEnergyError a b c beta gradf e x dx xstar) (Ioi t₀)) :
    let q := implicitEnergyError a b c beta gradf e x dx xstar
    let E := fun t ↦ a t * (f (x t + beta t • dx t) - sInf (Set.range f)) +
      (1 / 2 : ℝ) * ‖b t • (x t - xstar) + c t • dx t‖ ^ 2 +
      d t / 2 * ‖x t - xstar‖ ^ 2 - ∫ s in Ioi t, q s
    ∀ t ∈ Ici t₀, derivWithin E (Ici t₀) t ≤
      (da t - b t * c t) * (f (x t + beta t • dx t) - sInf (Set.range f)) -
        a t * beta t * ‖gradf (x t + beta t • dx t)‖ ^ 2 +
        (db t * b t + dd t / 2) * ‖x t - xstar‖ ^ 2 +
        c t * (b t + dc t - c t * (α / t)) * ‖dx t‖ ^ 2 ∧
      derivWithin E (Ici t₀) t ≤ 0 := by
  dsimp only
  let q := implicitEnergyError a b c beta gradf e x dx xstar
  let E := fun t ↦ a t * (f (x t + beta t • dx t) - sInf (Set.range f)) +
      (1 / 2 : ℝ) * ‖b t • (x t - xstar) + c t • dx t‖ ^ 2 +
      d t / 2 * ‖x t - xstar‖ ^ 2 - ∫ s in Ioi t, q s
  have hgrad_cont : Continuous gradf := by
    rw [← gradient_eq hgradf]
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hq_cont : ContinuousOn q (Ici t₀) := by
    have ha : ContinuousOn a (Ici t₀) := fun r hr ↦ (hderivs r hr).1.continuousWithinAt
    have hb : ContinuousOn b (Ici t₀) := fun r hr ↦ (hderivs r hr).2.1.continuousWithinAt
    have hc : ContinuousOn c (Ici t₀) := fun r hr ↦ (hderivs r hr).2.2.1.continuousWithinAt
    have hβ : ContinuousOn beta (Ici t₀) := fun r hr ↦
      (hderivs r hr).2.2.2.2.continuousWithinAt
    have hx : ContinuousOn x (Ici t₀) := fun r hr ↦
      (htrajectory.2 r hr).1.continuousWithinAt
    have hv : ContinuousOn dx (Ici t₀) := fun r hr ↦
      (htrajectory.2 r hr).2.1.continuousWithinAt
    exact (hc.mul (((hb.smul (hx.sub continuousOn_const)).add
      (hc.smul hv)).inner he_continuous)).add
      ((ha.mul hβ).mul ((hgrad_cont.comp_continuousOn (hx.add (hβ.smul hv))).inner
        he_continuous))
  intro t ht
  change derivWithin E (Ici t₀) t ≤ _ ∧ derivWithin E (Ici t₀) t ≤ 0
  let alpha : ℝ → ℝ := fun s => α / s
  obtain ⟨hxt, hdxt, _, hode⟩ := htrajectory.2 t ht
  have hode : ddx t + alpha t • dx t + gradf (x t + beta t • dx t) + e t = 0 := by
    simpa only [implicitFirstOrderVariable, (hgradf _).gradient] using hode
  obtain ⟨hat, hbt, hct, hdt, hbetat⟩ := hderivs t ht
  have hvel := hxt.add (hbetat.smul hdxt)
  have hf_t : HasDerivWithinAt (fun s ↦ f (x s + beta s • dx s))
      (inner ℝ (gradf (x t + beta t • dx t)) (dx t + dbeta t • dx t + beta t • ddx t))
      (Ici t₀) t := by
    have h := (hgradf (x t + beta t • dx t)).hasFDerivAt.comp_hasDerivWithinAt t hvel
    rw [InnerProductSpace.toDual_apply_apply] at h
    convert h using 1
    congr 1
    abel
  have hr := hxt.sub_const xstar
  have hp : HasDerivWithinAt (fun s ↦ b s • (x s - xstar) + c s • dx s)
      ((b t + dc t) • dx t + c t • ddx t + db t • (x t - xstar)) (Ici t₀) t := by
    convert (hbt.smul hr).add (hct.smul hdxt) using 1 <;> module
  have hE := ((hat.mul (hf_t.sub_const (sInf (Set.range f)))).add
    (hp.norm_sq.const_mul (1 / 2 : ℝ))).add
    ((hdt.div_const 2).mul hr.norm_sq) |>.sub (tail_integral_derivative ht hq_cont herr)
  let dE := derivWithin E (Ici t₀)
  have hderiv43 : dE t =
      da t * (f (x t + beta t • dx t) - sInf (Set.range f)) +
      a t * inner ℝ (gradf (x t + beta t • dx t))
        (dx t + dbeta t • dx t + beta t • ddx t) +
      inner ℝ ((b t + dc t) • dx t + c t • ddx t + db t • (x t - xstar))
        (b t • (x t - xstar) + c t • dx t) +
      dd t / 2 * ‖x t - xstar‖ ^ 2 + d t * inner ℝ (dx t) (x t - xstar) +
      c t * inner ℝ (b t • (x t - xstar) + c t • dx t) (e t) +
      a t * beta t * inner ℝ (gradf (x t + beta t • dx t)) (e t) := by
    have heq := hE.derivWithin (uniqueDiffOn_Ici t₀ t ht)
    change dE t = _ at heq
    rw [heq]
    simp only [q, implicitEnergyError, implicitFirstOrderVariable, real_inner_comm]
    ring
  change dE t ≤ _ ∧ dE t ≤ 0
  have hbounded_below : BddBelow (Set.range f) :=
    ⟨f xstar, fun _ ⟨u, hu⟩ ↦ hu ▸ hxstar_min u⟩
  have hxstar : f xstar = sInf (Set.range f) := by
    refine le_antisymm (le_csInf ⟨f xstar, xstar, rfl⟩ ?_) (csInf_le hbounded_below ⟨xstar, rfl⟩)
    rintro _ ⟨u, rfl⟩
    exact hxstar_min u
  have hode' : ddx t = -(alpha t • dx t + gradf (x t + beta t • dx t) + e t) := by
    have h := hode
    calc
      ddx t = (ddx t + alpha t • dx t + gradf (x t + beta t • dx t) + e t) -
          (alpha t • dx t + gradf (x t + beta t • dx t) + e t) := by module
      _ = -(alpha t • dx t + gradf (x t + beta t • dx t) + e t) := by rw [h]; module
  have hcross := implicit_convex_cross_term_bound f gradf (x t) (dx t) xstar
    (b t) (c t) (beta t) (gradient_support hconv hgradf) hxstar (hbc_nonneg t ht)
  have h46 : dE t =
      da t * (f (x t + beta t • dx t) - sInf (Set.range f)) -
        a t * beta t * ‖gradf (x t + beta t • dx t)‖ ^ 2 +
        c t * (b t + dc t - c t * alpha t) * ‖dx t‖ ^ 2 +
        (db t * b t + dd t / 2) * ‖x t - xstar‖ ^ 2 +
        (b t ^ 2 + b t * dc t + db t * c t - b t * c t * alpha t + d t) *
          inner ℝ (dx t) (x t - xstar) +
        (-a t * alpha t * beta t + a t * dbeta t + a t - c t ^ 2) *
          inner ℝ (gradf (x t + beta t • dx t)) (dx t) -
        b t * c t * inner ℝ (gradf (x t + beta t • dx t)) (x t - xstar) := by
    rw [hderiv43, hode']
    simp only [smul_neg, smul_add, smul_smul, inner_add_left, inner_add_right,
      inner_neg_left, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm]
    ring
  rcases hcoeff t ht with ⟨h1, h2, h3, h4, h5, h6⟩
  have h3' : -a t * alpha t * beta t + a t * dbeta t + a t - c t ^ 2 =
      -b t * c t * beta t := by
    linarith
  have h5' : b t ^ 2 + b t * dc t + db t * c t - b t * c t * alpha t + d t = 0 := by
    nlinarith [h5]
  have hupper : dE t ≤
      (da t - b t * c t) * (f (x t + beta t • dx t) - sInf (Set.range f)) -
        a t * beta t * ‖gradf (x t + beta t • dx t)‖ ^ 2 +
        (db t * b t + dd t / 2) * ‖x t - xstar‖ ^ 2 +
        c t * (b t + dc t - c t * alpha t) * ‖dx t‖ ^ 2 := by
    rw [h46, h3', h5']
    simp only [zero_mul]
    nlinarith
  refine ⟨hupper, ?_⟩
  have hgap : 0 ≤ f (x t + beta t • dx t) - sInf (Set.range f) := by
    exact sub_nonneg.mpr (csInf_le hbounded_below ⟨x t + beta t • dx t, rfl⟩)
  have hg : 0 ≤ ‖gradf (x t + beta t • dx t)‖ ^ 2 := sq_nonneg _
  have hr : 0 ≤ ‖x t - xstar‖ ^ 2 := sq_nonneg _
  have hv : 0 ≤ ‖dx t‖ ^ 2 := sq_nonneg _
  have ha := mul_nonpos_of_nonpos_of_nonneg h1 hgap
  have hb := mul_nonpos_of_nonpos_of_nonneg h2 hg
  have hc := mul_nonpos_of_nonpos_of_nonneg h4 hr
  have hd := mul_nonpos_of_nonpos_of_nonneg h6 hv
  linarith

end AttouchFadiliKungurtsevHessianDamping2023
