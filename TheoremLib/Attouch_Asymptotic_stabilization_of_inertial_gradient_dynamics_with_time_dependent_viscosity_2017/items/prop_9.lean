import Mathlib

import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.lem_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.lem_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

/-- A continuous squared-distance function which converges at `+∞` is bounded,
and consequently so is the trajectory. -/
theorem isBounded_range_of_tendsto_sqdist
    {H : Type*} [NormedAddCommGroup H] {a : ℝ} {x : ℝ → H} {xbar : H}
    (hx : ContinuousOn x (Set.Ici a))
    (hpre : Bornology.IsBounded (x '' Set.Iic a))
    (hlim : ∃ l, Filter.Tendsto (fun t => (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2)
      Filter.atTop (nhds l)) : Bornology.IsBounded (Set.range x) := by
  rcases hlim with ⟨l, hlim⟩
  have hevent : ∀ᶠ t in Filter.atTop,
      (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 < l + 1 := by
    have hmem : Set.Iio (l + 1) ∈ nhds l := Iio_mem_nhds (by linarith)
    exact hlim.eventually hmem
  rcases (Filter.eventually_atTop.1 hevent) with ⟨T, hT⟩
  have hprefix : Bornology.IsBounded (x '' Set.Icc a T) := by
    apply (isCompact_Icc.image_of_continuousOn (hx.mono ?_)).isBounded
    intro t ht
    exact ht.1
  have htail : Bornology.IsBounded (x '' Set.Ici T) := by
    refine (Metric.isBounded_iff_subset_closedBall xbar).2 ⟨Real.sqrt (2 * (l + 1)), ?_⟩
    intro y hy
    rcases hy with ⟨t, ht, rfl⟩
    simp only [Metric.mem_closedBall, dist_eq_norm]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 := by positivity
    have hsq : ‖x t - xbar‖ ^ 2 < 2 * (l + 1) := by
      nlinarith [hT t ht]
    have hright : 0 ≤ 2 * (l + 1) := by nlinarith [sq_nonneg (‖x t - xbar‖)]
    have hsquare : ‖x t - xbar‖ ^ 2 ≤ (Real.sqrt (2 * (l + 1))) ^ 2 := by
      rw [Real.sq_sqrt hright]
      exact le_of_lt hsq
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsquare
  have hbefore : Bornology.IsBounded (x '' Set.Iic T) := by
    by_cases haT : a ≤ T
    · have hsplit : x '' Set.Iic T ⊆ x '' Set.Iic a ∪ x '' Set.Icc a T := by
        rintro y ⟨t, ht, rfl⟩
        by_cases hta : t ≤ a
        · exact Or.inl ⟨t, hta, rfl⟩
        · exact Or.inr ⟨t, ⟨le_of_not_ge hta, ht⟩, rfl⟩
      exact (hpre.union hprefix).subset hsplit
    · have hsub : x '' Set.Iic T ⊆ x '' Set.Iic a := by
        rintro y ⟨t, ht, rfl⟩
        exact ⟨t, le_trans ht (le_of_not_ge haT), rfl⟩
      exact hpre.subset hsub
  have hrange : Set.range x ⊆ x '' Set.Iic T ∪ x '' Set.Ici T := by
    rintro y ⟨t, rfl⟩
    exact (le_total t T).imp (fun ht => ⟨t, ht, rfl⟩) (fun ht => ⟨t, ht, rfl⟩)
  exact (hbefore.union htail).subset hrange

private theorem prop_9_gradient_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → ℝ}
    (hc : ConvexOn ℝ Set.univ Φ) {z y : H} (hz : DifferentiableAt ℝ Φ z) :
    inner ℝ (gradient Φ z) (y - z) ≤ Φ y - Φ z := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
  have hline : ∀ r : ℝ, line r = z + r • (y - z) := by
    intro r
    simp [line, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  have hd : HasDerivAt line (y - z) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (y - z)
    simpa only [one_smul] using
      (h.const_add z).congr_of_eventuallyEq (Filter.Eventually.of_forall hline)
  have hzero : line 0 = z := by simp [line]
  have hone : line 1 = y := by simp [line]
  have hc' : ConvexOn ℝ Set.univ (Φ ∘ line) := by simpa using hc.comp_affineMap line
  have hz' : HasFDerivAt Φ (fderiv ℝ Φ z) (line 0) := hzero.symm ▸ hz.hasFDerivAt
  have hd' := hz'.comp_hasDerivAt 0 hd
  have h := hc'.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) (by simpa [hzero] using hd')
  simpa [slope, Function.comp_def, hzero, hone, inner_gradient_left hz] using h

open Set Filter MeasureTheory
open scoped Topology

/-- Proposition 3.11, for trajectories on the forward half-line. -/
theorem prop_9 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (x : ℝ → H) (γ p Γ : ℝ → ℝ) (Φ : H → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hIGS : IsInertialGradientTrajectory t₀ γ Φ x)
    (hγcont : ContinuousOn γ (Ici t₀)) (hγ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hH0 : IntegrableOn (fun t => (p t)⁻¹) (Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hΓint : IntegrableOn Γ (Ici t₀))
    (hgrad_bounded : ∀ s : Set H, Bornology.IsBounded s →
      ∃ C : ℝ, ∀ z ∈ s, ‖gradient Φ z‖ ≤ C) :
    let I := Ici t₀
    let v := derivWithin x I
    (Bornology.IsBounded (x '' I) → IntegrableOn (fun t => ‖v t‖) I ∧
      ∃ xstar : H, Tendsto x atTop (nhds xstar)) ∧
    (ConvexOn ℝ univ Φ → (Optimization.argminSet Φ).Nonempty →
      Bornology.IsBounded (x '' I)) := by
  intro I v
  rcases hIGS with ⟨hx, heq⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Ici t₀
  have hv := hx.derivWithin hI (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hΓ₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ Γ t := by
    rw [hΓ t ht]
    apply mul_nonneg (hp t ▸ (Real.exp_pos _).le)
    apply integral_nonneg
    intro s
    change 0 ≤ if t ≤ s then (p s)⁻¹ else 0
    split_ifs
    · rw [hp]
      positivity
    · exact le_rfl
  have hweighted (f : ℝ → ℝ) (hf : ContinuousOn f I) {C : ℝ}
      (hbound : ∀ t ∈ I, ‖f t‖ ≤ C) :
      IntegrableOn (fun t => Γ t * f t) I := by
    refine (hΓint.const_mul C).mono'
      (hΓint.aestronglyMeasurable.mul (hf.aestronglyMeasurable measurableSet_Ici)) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    rw [norm_mul, Real.norm_of_nonneg (hΓ₀ t ht), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbound t ht) (hΓ₀ t ht)
  refine ⟨?_, ?_⟩
  · intro hxb
    obtain ⟨C, hC⟩ := hgrad_bounded (x '' I) hxb
    have hgc : Continuous (gradient Φ) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp
        (hΦ.continuous_fderiv (by norm_num))
    refine lem_2 t₀ x γ p Γ (fun t => -gradient Φ (x t)) hx hγcont hγ hp hH0 hΓ
      (hweighted _ (C := C) (hgc.comp_continuousOn hx.continuousOn).neg.norm ?_) ?_
    · intro t ht
      simpa using hC (x t) ⟨t, ht, rfl⟩
    · intro t ht
      exact add_eq_zero_iff_eq_neg.mp (heq t ht).2
  · rintro hc ⟨xbar, hxbar⟩
    let W := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + (Φ (x t) - Φ xbar)
    have hxD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt x (v t) I t :=
      (hx.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt v (derivWithin v I t) I t :=
      (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hWD (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt W (-γ t * ‖v t‖ ^ 2) I t := by
      have hpD := (((heq t ht).1.hasFDerivAt).comp_hasDerivWithinAt t (hxD t ht)).sub_const
        (Φ xbar)
      have h := (((hasDerivWithinAt_const t I (1 / 2 : ℝ)).mul (hvD t ht).norm_sq)).add hpD
      have hi := congrArg (fun z : H => inner ℝ (v t) z) (heq t ht).2
      change inner ℝ (v t) (derivWithin v I t + γ t • v t + gradient Φ (x t)) =
        inner ℝ (v t) 0 at hi
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at hi
      rw [real_inner_comm (gradient Φ (x t)) (v t), inner_gradient_left (heq t ht).1] at hi
      convert h using 1
      linarith
    have hanti : AntitoneOn W I :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
        (fun t ht => (hWD t ht).continuousWithinAt)
        (fun t ht => (hWD t (interior_subset ht)).mono interior_subset)
        (fun t ht => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ t (interior_subset ht)))
          (sq_nonneg _))
    have hspeed := hweighted (fun t => ‖v t‖ ^ 2) (hv.continuousOn.norm.pow 2)
      (C := 2 * W t₀) (by
        intro t ht
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := hanti self_mem_Ici ht ht
        dsimp [W] at hle ⊢
        linarith [hxbar (x t)])
    let w := squaredDistance Φ x xbar hxbar
    let g := fun t => ‖v t‖ ^ 2
    have hwD (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt w (inner ℝ (x t - xbar) (v t)) I t := by
      have h := (hasDerivWithinAt_const t I (1 / 2 : ℝ)).mul
        ((hxD t ht).sub_const xbar).norm_sq
      convert h using 1
      ring
    have hw' (t : ℝ) (ht : t ∈ I) :
        derivWithin w I t = inner ℝ (x t - xbar) (v t) :=
      (hwD t ht).derivWithin (hI t ht)
    have hw₂ (t : ℝ) (ht : t ∈ I) :
        HasDerivWithinAt (derivWithin w I)
          (‖v t‖ ^ 2 + inner ℝ (x t - xbar) (derivWithin v I t)) I t := by
      have h := ((hxD t ht).sub_const xbar).inner ℝ (hvD t ht)
      rw [real_inner_self_eq_norm_sq, add_comm] at h
      exact h.congr hw' (hw' t ht)
    have hdiff (t : ℝ) (ht : t ∈ I) :
        derivWithin (derivWithin w I) I t + γ t * derivWithin w I t ≤ g t := by
      rw [(hw₂ t ht).derivWithin (hI t ht), hw' t ht]
      have hi := congrArg (fun z : H => inner ℝ (x t - xbar) z) (heq t ht).2
      change inner ℝ (x t - xbar)
        (derivWithin v I t + γ t • v t + gradient Φ (x t)) = inner ℝ (x t - xbar) 0 at hi
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hi
      have hs := prop_9_gradient_support hc (y := xbar) (heq t ht).1
      rw [← neg_sub, inner_neg_right, real_inner_comm] at hs
      dsimp [g]
      linarith [hxbar (x t)]
    obtain ⟨l, hl⟩ := (lem_1 t₀ w γ g p Γ
      (fun t ht => (hwD t ht).differentiableWithinAt)
      (fun t ht => (hw₂ t ht).differentiableWithinAt)
      hγcont hγ (fun t _ => hp t) hH0 hΓ hspeed (hv.continuousOn.norm.pow 2)
      (fun t _ => sq_nonneg _) (fun t _ => by dsimp [w, squaredDistance]; positivity) hdiff).2
    have hevent : ∀ᶠ t in atTop, w t < l + 1 :=
      hl.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨T, hT⟩ := eventually_atTop.1 hevent
    have hprefix : Bornology.IsBounded (x '' Icc t₀ T) :=
      (isCompact_Icc.image_of_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)).isBounded
    have htail : Bornology.IsBounded (x '' Ici T) := by
      refine (Metric.isBounded_iff_subset_closedBall xbar).2 ⟨Real.sqrt (2 * (l + 1)), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      simp only [Metric.mem_closedBall, dist_eq_norm]
      have hb := hT t ht
      change (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2 < l + 1 at hb
      have hn : 0 ≤ 2 * (l + 1) := by nlinarith [sq_nonneg ‖x t - xbar‖]
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hn]
      linarith
    refine (hprefix.union htail).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (le_total t T).imp (fun h => ⟨t, ⟨ht, h⟩, rfl⟩) (fun h => ⟨t, h, rfl⟩)

