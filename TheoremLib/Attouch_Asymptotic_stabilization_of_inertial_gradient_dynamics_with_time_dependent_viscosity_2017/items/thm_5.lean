import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.lem_1

open Filter MeasureTheory Set

/-- A uniform Cauchy estimate on a real tail converges in a complete space. -/
private theorem tendsto_of_uniform_real_tail
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] (x : ℝ → H)
    (h : ∀ ε > 0, ∃ N, ∀ s t, N ≤ s → N ≤ t → ‖x s - x t‖ < ε) :
    ∃ a, Tendsto x atTop (nhds a) := by
  apply (cauchy_map_iff_exists_tendsto).mp
  rw [Metric.cauchy_iff]
  refine ⟨by infer_instance, ?_⟩
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  refine ⟨x '' Set.Ici N, Filter.image_mem_map (eventually_ge_atTop N), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  simpa [dist_eq_norm] using hN s t hs ht

private theorem thm_5_primitive {a t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici a)) (ht : a ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Ici a) t := by
  have hi : IntervalIntegrable f volume a t :=
    (hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | hlt
  · apply intervalIntegral.integral_hasDerivWithinAt_right hi (s := Ici a) (t := Ioi a)
    · exact ⟨Ioi a, self_mem_nhdsWithin,
        (hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    · exact (hf.continuousWithinAt self_mem_Ici).mono Ioi_subset_Ici_self
  · exact (intervalIntegral.integral_hasDerivAt_right hi
      ⟨Ici a, Ici_mem_nhds hlt, hf.aestronglyMeasurable measurableSet_Ici⟩
      (hf.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

private theorem thm_5_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → ℝ}
    (hc : ConvexOn ℝ univ Φ) {u : H} (hd : DifferentiableAt ℝ Φ u) (z : H) :
    Φ u + inner ℝ (gradient Φ u) (z - u) ≤ Φ z := by
  let ℓ : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u z
  have hconv : ConvexOn ℝ univ (Φ ∘ ℓ) := by
    simpa using hc.comp_affineMap ℓ
  have hline : HasDerivAt ℓ (z - u) 0 := by
    change HasDerivAt (fun r : ℝ => AffineMap.lineMap u z r) (z - u) 0
    simp only [AffineMap.lineMap_apply_module']
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (z - u)).add_const u)
  have hder : HasFDerivAt Φ (fderiv ℝ Φ u) (ℓ 0) := by
    simpa [ℓ] using hd.hasFDerivAt
  have hsupport := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) (hder.comp_hasDerivAt 0 hline)
  have hs : inner ℝ (gradient Φ u) (z - u) ≤ Φ z - Φ u := by
    simpa [ℓ, Function.comp_def, slope_def_field, inner_gradient_left hd] using hsupport
  linarith

/-- A common comparison function for a family of scalar differential inequalities. -/
private theorem thm_5_comparison (a : ℝ) (γ p Γ g : ℝ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hγcont : ContinuousOn γ (Ici a)) (hγ : ∀ t ≥ a, 0 ≤ γ t)
    (hp : ∀ t ≥ a, p t = Real.exp (∫ s in a..t, γ s))
    (h₀ : IntegrableOn (fun t => (p t)⁻¹) (Ici a))
    (hΓ : ∀ t ≥ a, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hg : ContinuousOn g (Ici a)) (hg₀ : ∀ t ≥ a, 0 ≤ g t)
    (hi : IntegrableOn (fun t => Γ t * g t) (Ici a)) :
    ∃ w : ℝ → ℝ, (∃ l, Tendsto w atTop (nhds l)) ∧
      ∀ (b : ℝ) (k d dd : ℝ → ℝ), a ≤ b → d a ≤ C →
        (∀ t ≥ a, HasDerivWithinAt k (d t) (Ici a) t) →
        (∀ t ≥ a, HasDerivWithinAt d (dd t) (Ici a) t) →
        (∀ t ∈ Icc a b, dd t + γ t * d t ≤ g t) →
        ∀ s ∈ Icc a b, k b - k s ≤ w b - w s := by
  have hp₀ (t : ℝ) (ht : a ≤ t) : 0 < p t := hp t ht ▸ Real.exp_pos _
  have hpD (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt p (γ t * p t) (Ici a) t := by
    have h := (thm_5_primitive hγcont ht).exp
    rw [← hp t ht, mul_comm] at h
    exact h.congr (fun u hu => hp u hu) (hp t ht)
  have hpc : ContinuousOn p (Ici a) := fun t ht => (hpD t ht).continuousWithinAt
  let J : ℝ → ℝ := fun t => C + ∫ s in a..t, p s * g s
  have hJD (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt J (p t * g t) (Ici a) t :=
    (thm_5_primitive (hpc.mul hg) ht).const_add C
  let v : ℝ → ℝ := fun t => J t / p t
  have hvD (t : ℝ) (ht : a ≤ t) :
      HasDerivWithinAt v (g t - γ t * v t) (Ici a) t := by
    convert (hJD t ht).div (hpD t ht) (hp₀ t ht).ne' using 1
    dsimp [v]
    field_simp [(hp₀ t ht).ne']
    <;> ring
  have hv₀ (t : ℝ) (ht : a ≤ t) : 0 ≤ v t := by
    apply div_nonneg _ (hp₀ t ht).le
    exact add_nonneg hC (intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (hp₀ s hs.1).le (hg₀ s hs.1))
  let w : ℝ → ℝ := fun t => ∫ s in a..t, v s
  have hwD (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt w (v t) (Ici a) t :=
    thm_5_primitive (fun s hs => (hvD s hs).continuousWithinAt) ht
  have hwEq (t : ℝ) (ht : a ≤ t) : derivWithin w (Ici a) t = v t :=
    (hwD t ht).derivWithin (uniqueDiffOn_Ici a t ht)
  have hw₂ (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt (derivWithin w (Ici a))
      (g t - γ t * v t) (Ici a) t := (hvD t ht).congr hwEq (hwEq t ht)
  have hlim := (lem_1 a w γ g p Γ (fun t ht => (hwD t ht).differentiableWithinAt)
    (fun t ht => (hw₂ t ht).differentiableWithinAt) hγcont hγ hp h₀ hΓ hi hg hg₀
    (fun t ht => intervalIntegral.integral_nonneg ht fun s hs => hv₀ s hs.1)
    (fun t ht => by
      rw [(hw₂ t ht).derivWithin (uniqueDiffOn_Ici a t ht), hwEq t ht]
      linarith)).2
  refine ⟨w, hlim, ?_⟩
  intro b k d dd hb hd hk hdd hineq s hs
  have hPD (t : ℝ) (ht : a ≤ t) :
      HasDerivWithinAt (fun u => p u * d u - J u)
        (p t * (dd t + γ t * d t - g t)) (Ici a) t := by
    convert ((hpD t ht).mul (hdd t ht)).sub (hJD t ht) using 1 <;> ring
  have hanti : AntitoneOn (fun u => p u * d u - J u) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => ((hPD t ht.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun t ht => (hPD t (interior_subset ht).1).mono
        (interior_subset.trans Icc_subset_Ici_self))
      (fun t ht => mul_nonpos_of_nonneg_of_nonpos (hp₀ t (interior_subset ht).1).le
        (sub_nonpos.mpr (hineq t (interior_subset ht))))
  have hdv (t : ℝ) (ht : t ∈ Icc a b) : d t ≤ v t := by
    have h := hanti (left_mem_Icc.mpr hb) ht ht.1
    have hpa : p a = 1 := by simp [hp a le_rfl]
    have hJa : J a = C := by simp [J]
    change p t * d t - J t ≤ p a * d a - J a at h
    rw [hpa, hJa, one_mul] at h
    exact (le_div_iff₀ (hp₀ t ht.1)).mpr (by linarith)
  have hkanti : AntitoneOn (fun u => k u - w u) (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (((hk t ht.1).sub (hwD t ht.1)).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun t ht => ((hk t (interior_subset ht).1).sub (hwD t (interior_subset ht).1)).mono
        (interior_subset.trans Icc_subset_Ici_self))
      (fun t ht => sub_nonpos.mpr (hdv t (interior_subset ht)))
  linarith [hkanti hs (right_mem_Icc.mpr hb) hs.2]

/-- Theorem 3.10, strong convergence for an even convex potential. -/
theorem thm_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Φ : H → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hc : ConvexOn ℝ univ Φ) (heven : ∀ y, Φ (-y) = Φ y)
    (hx : IsInertialGradientTrajectory t₀ γ Φ x)
    (hγcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : IntegrableOn (fun t => (p t)⁻¹) (Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m) :
    ∃ xstar, Tendsto x atTop (nhds xstar) ∧
      (Tendsto (fun t => ∫ s in t₀..t, Γ s) atTop atTop →
        xstar ∈ Optimization.argminSet Φ) := by
  let I := Ici t₀
  let v := derivWithin x I
  let g := fun t => ‖v t‖ ^ 2
  let h := fun t => (1 / 2 : ℝ) * ‖x t‖ ^ 2
  have hmin : (0 : H) ∈ Optimization.argminSet Φ := by
    intro y
    have hy := hc.2 (mem_univ y) (mem_univ (-y))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    rw [smul_neg, add_neg_cancel, heven] at hy
    simp only [smul_eq_mul] at hy
    linarith
  have hv := hx.1.derivWithin (uniqueDiffOn_Ici t₀)
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hxD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt x (v t) I t :=
    (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hvD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt v (derivWithin v I t) I t :=
    (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hg : ContinuousOn g I := hv.continuousOn.norm.pow 2
  have hg₀ (t : ℝ) (_ : t ∈ I) : 0 ≤ g t := sq_nonneg _
  have hi := (prop_8 t₀ γ p Γ x Φ 0 hΦ hc hmin hx hγcont hγ hp h₀ hΓ hstrict).1
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt h (inner ℝ (v t) (x t)) I t := by
    convert ((hxD t ht).norm_sq.const_mul (1 / 2 : ℝ)) using 1
    rw [real_inner_comm (x t) (v t)]
    ring
  have hEq (t : ℝ) (ht : t ∈ I) : derivWithin h I t = inner ℝ (v t) (x t) :=
    (hD t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have h₂D (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (derivWithin h I) (inner ℝ (derivWithin v I t) (x t) + g t) I t := by
    have hd := (HasDerivWithinAt.inner ℝ (hvD t ht) (hxD t ht)).congr hEq (hEq t ht)
    simpa [g, add_comm, real_inner_self_eq_norm_sq] using hd
  have hode (t : ℝ) (ht : t ∈ I) (z : H) :
      inner ℝ (derivWithin v I t) z + γ t * inner ℝ (v t) z =
        -inner ℝ (gradient Φ (x t)) z := by
    have H := congrArg (fun y : H => inner ℝ y z) (hx.2 t ht).2
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at H
    linarith
  have hineq (t : ℝ) (ht : t ∈ I) :
      derivWithin (derivWithin h I) I t + γ t * derivWithin h I t ≤ g t := by
    rw [(h₂D t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht), hEq t ht]
    have hs := thm_5_gradient_support hc (hx.2 t ht).1 (0 : H)
    rw [zero_sub, inner_neg_right] at hs
    linarith [hode t ht (x t), show Φ 0 ≤ Φ (x t) from hmin (x t)]
  obtain ⟨l, hl⟩ := (lem_1 t₀ h γ g p Γ (fun t ht => (hD t ht).differentiableWithinAt)
    (fun t ht => (h₂D t ht).differentiableWithinAt) hγcont hγ hp h₀ hΓ hi hg hg₀
    (fun t _ => by dsimp [h]; positivity) hineq).2
  let W : ℝ → ℝ := fun t => (1 / 2 : ℝ) * g t + Φ (x t)
  have hWD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt W (-γ t * g t) I t := by
    have hd := ((hvD t ht).norm_sq.const_mul (1 / 2 : ℝ)).add
      ((hx.2 t ht).1.hasFDerivAt.comp_hasDerivWithinAt t (hxD t ht))
    convert hd using 1
    rw [← inner_gradient_left (hx.2 t ht).1, real_inner_comm (derivWithin v I t) (v t)]
    dsimp [g]
    have hkin := hode t ht (v t)
    rw [real_inner_self_eq_norm_sq] at hkin
    linear_combination -hkin
  have hW : AntitoneOn W I :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun t ht => (hWD t ht).continuousWithinAt)
      (fun t ht => (hWD t (interior_subset ht)).mono interior_subset)
      (fun t ht => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ t (interior_subset ht)))
        (hg₀ t (interior_subset ht)))
  let B := 2 * (|l| + 1) + 1
  have hB : ∀ᶠ t in atTop, ‖x t‖ ≤ B := by
    filter_upwards [hl.eventually (gt_mem_nhds (show l < l + 1 by linarith))] with t ht
    dsimp [h] at ht
    dsimp [B]
    nlinarith [le_abs_self l, abs_nonneg l, sq_nonneg (‖x t‖ - 1)]
  let C := ‖v t₀‖ * (‖x t₀‖ + B)
  have hC : 0 ≤ C := by dsimp [C, B]; positivity
  obtain ⟨w, ⟨L, hL⟩, hcomp⟩ := thm_5_comparison t₀ γ p Γ (fun t => (3 / 2 : ℝ) * g t)
    C hC hγcont hγ hp h₀ hΓ (hg.const_mul _) (fun t ht => by dsimp [g]; positivity)
    (by simpa only [mul_left_comm] using hi.const_mul (3 / 2 : ℝ))
  have hestimate (s b : ℝ) (hs : t₀ ≤ s) (hsb : s ≤ b) (hb : ‖x b‖ ≤ B) :
      (1 / 2 : ℝ) * ‖x s - x b‖ ^ 2 ≤ 2 * (h s - h b) + (w b - w s) := by
    let k := fun t => h t + inner ℝ (x t) (x b)
    let d := fun t => inner ℝ (v t) (x t + x b)
    let dd := fun t => inner ℝ (derivWithin v I t) (x t + x b) + g t
    have hk (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt k (d t) I t := by
      simpa [k, d, inner_add_right] using
        (hD t ht).add (HasDerivWithinAt.inner ℝ (hxD t ht) (hasDerivWithinAt_const t I (x b)))
    have hd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt d (dd t) I t := by
      simpa [d, dd, g, real_inner_self_eq_norm_sq, add_comm] using
        HasDerivWithinAt.inner ℝ (hvD t ht) ((hxD t ht).add_const (x b))
    have hd₀ : d t₀ ≤ C := by
      calc
        d t₀ ≤ ‖v t₀‖ * ‖x t₀ + x b‖ := real_inner_le_norm _ _
        _ ≤ C := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add_right hb _)) (norm_nonneg _)
    have hkineq (t : ℝ) (ht : t ∈ Icc t₀ b) : dd t + γ t * d t ≤ (3 / 2 : ℝ) * g t := by
      have hsupp := thm_5_gradient_support hc (hx.2 t ht.1).1 (-x b)
      rw [heven, show -x b - x t = -(x t + x b) by abel, inner_neg_right] at hsupp
      have henergy := hW ht.1 (hs.trans hsb) ht.2
      dsimp [W] at henergy
      dsimp [dd, d]
      linarith [hode t ht.1 (x t + x b), hg₀ b (hs.trans hsb)]
    have hkb := hcomp b k d dd (hs.trans hsb) hd₀ hk hd hkineq s ⟨hs, hsb⟩
    dsimp [k] at hkb
    rw [real_inner_self_eq_norm_sq] at hkb
    rw [norm_sub_sq_real]
    dsimp [h] at *
    linarith
  obtain ⟨xstar, hxstar⟩ := tendsto_of_uniform_real_tail x (by
    intro ε hε
    let δ := ε ^ 2 / 16
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hclose : ∀ᶠ t in atTop, ‖x t‖ ≤ B ∧ |h t - l| < δ ∧ |w t - L| < δ := by
      filter_upwards [hB, hl.eventually (Metric.ball_mem_nhds l hδ),
        hL.eventually (Metric.ball_mem_nhds L hδ)] with t hb hh hw
      exact ⟨hb, by simpa [Metric.mem_ball, Real.dist_eq] using hh,
        by simpa [Metric.mem_ball, Real.dist_eq] using hw⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hclose
    refine ⟨max t₀ N, ?_⟩
    have hordered (s b : ℝ) (hs : max t₀ N ≤ s) (hb : max t₀ N ≤ b)
        (hsb : s ≤ b) : ‖x s - x b‖ < ε := by
      obtain ⟨_, hs₁, hs₂⟩ := hN s ((le_max_right t₀ N).trans hs)
      obtain ⟨hbn, hb₁, hb₂⟩ := hN b ((le_max_right t₀ N).trans hb)
      have hest := hestimate s b ((le_max_left t₀ N).trans hs) hsb hbn
      have hs₁' := abs_lt.mp hs₁
      have hs₂' := abs_lt.mp hs₂
      have hb₁' := abs_lt.mp hb₁
      have hb₂' := abs_lt.mp hb₂
      have hsq : ‖x s - x b‖ ^ 2 < ε ^ 2 := by
        dsimp [δ] at hs₁' hs₂' hb₁' hb₂'
        nlinarith [hs₁'.2, hs₂'.1, hb₁'.1, hb₂'.2]
      exact lt_of_not_ge fun hge => (not_lt_of_ge
        (pow_le_pow_left₀ hε.le hge 2)) hsq
    intro s b hs hb
    rcases le_total s b with hsb | hbs
    · exact hordered s b hs hb hsb
    · rw [norm_sub_rev]
      exact hordered b s hb hs hbs)
  refine ⟨xstar, hxstar, fun hdiv => ?_⟩
  have hval := (thm_2 t₀ γ p Γ x Φ 0 hΦ hc hmin hx hγcont hγ hp h₀ hΓ hstrict hdiv).2.2.1
  have heq := tendsto_nhds_unique (hΦ.continuous.continuousAt.tendsto.comp hxstar) hval
  intro y
  exact (show Φ xstar = Φ 0 from heq).le.trans (hmin y)
