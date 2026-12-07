import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2

open ERealFunction


open Set MeasureTheory
open ERealFunction Filter
open scoped Topology InnerProductSpace

private theorem subgradient_norm_bound_near_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → ℝ}
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = 0) (hφnonneg : ∀ v, 0 ≤ φ v) :
    ∃ r > 0, ∃ B ≥ 0, ∀ v p, ‖v‖ < r →
      p ∈ subdifferential (fun z => (φ z : EReal)) v → ‖p‖ ≤ B := by
  obtain ⟨r, hr, hrφ⟩ := Metric.continuousAt_iff.mp hφ 1 zero_lt_one
  refine ⟨r / 2, half_pos hr, (r / 2)⁻¹, inv_nonneg.mpr (half_pos hr).le, ?_⟩
  intro v p hv hp
  by_cases hzero : p = 0
  · simpa [hzero] using inv_nonneg.mpr (half_pos hr).le
  have hp0 := norm_pos_iff.mpr hzero
  let u : H := (r / 2 / ‖p‖) • p
  have hu : ‖u‖ = r / 2 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hr).le (norm_nonneg _)),
      div_mul_cancel₀ _ hp0.ne']
  have hnear : dist (v + u) (0 : H) < r := by
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith [hu])
  have hsmall := hrφ hnear
  rw [hφ0, Real.dist_eq, sub_zero] at hsmall
  have hsmall' := (abs_lt.mp hsmall).2
  have hb := hp (v + u)
  change (⟪v + u - v, p⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ (v + u) : EReal) at hb
  rw [show v + u - v = u by abel, ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
  have hin : ⟪u, p⟫_ℝ = (r / 2) * ‖p‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hp0.ne']
  rw [hin] at hb
  rw [← one_div]
  apply (le_div_iff₀ (half_pos hr)).mpr
  nlinarith [hφnonneg v]

/-- Bounded damping allows one to identify the limit as an equilibrium via
the scalar velocity projection. -/
private theorem hbdf_equilibrium_of_bounded_damping {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (grad : H → H) (γ : ℝ → ℝ) (x v a : ℝ → H) (t0 : ℝ) (xInf : H)
    (hDF : HasDryFriction φ) (hgrad : Continuous grad)
    (hx : Tendsto x atTop (nhds xInf)) (hv : Tendsto v atTop (nhds 0))
    (hbound : ∃ C ≥ 0, ∀ t ≥ t0, |γ t| ≤ C)
    (hvd : ∀ t, HasDerivAt v (a t) t)
    (hdyn : ∀ t ≥ t0, ∃ p ∈ subdifferential (fun z => (φ z : EReal)) (v t),
      a t + γ t • v t + p + grad (x t) = 0) :
    -grad xInf ∈ subdifferential (fun z => (φ z : EReal)) 0 := by
  obtain ⟨C, hC, hbound⟩ := hbound
  obtain ⟨r, hr, B, hB, hsub⟩ := subgradient_norm_bound_near_zero
    hDF.continuous.continuousAt hDF.value_at_zero hDF.minimum_at_zero
  have hγv : Tendsto (fun t => γ t • v t) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hv.norm.const_mul C)
    filter_upwards [eventually_ge_atTop t0] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
  have hgn : Tendsto (fun t => grad (x t)) atTop (nhds (grad xInf)) :=
    hgrad.continuousAt.tendsto.comp hx
  intro y
  change (⟪y - 0, -grad xInf⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ y : EReal)
  rw [sub_zero, hDF.value_at_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, add_zero,
    inner_neg_right, real_inner_comm (grad xInf) y]
  by_contra! hbad
  let c := (-⟪grad xInf, y⟫_ℝ - φ y) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hbad)
  let w (t : ℝ) := -⟪γ t • v t + grad (x t), y⟫_ℝ - φ y - B * ‖v t‖
  have hw : Tendsto w atTop (nhds (-⟪grad xInf, y⟫_ℝ - φ y)) := by
    simpa [w] using
      ((((hγv.add hgn).inner (tendsto_const_nhds (x := y))).neg.sub
        (tendsto_const_nhds (x := φ y))).sub (hv.norm.const_mul B))
  have hspeed : ∀ᶠ t in atTop, ‖v t‖ < r := by
    have ht : Tendsto (fun t => ‖v t‖) atTop (nhds 0) := by simpa using hv.norm
    exact ht.eventually (eventually_lt_nhds hr)
  have hw' := hw.eventually (eventually_gt_nhds (show c < -⟪grad xInf, y⟫_ℝ - φ y by
    dsimp [c]; linarith))
  have hlower : ∀ᶠ t in atTop, c ≤ ⟪a t, y⟫_ℝ := by
    filter_upwards [eventually_ge_atTop t0, hspeed, hw'] with t ht hs hw_t
    obtain ⟨p, hp, heq⟩ := hdyn t ht
    have hpB := hsub (v t) p hs hp
    have hpy := hp y
    change (⟪y - v t, p⟫_ℝ : EReal) + (φ (v t) : EReal) ≤ (φ y : EReal) at hpy
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, real_inner_comm p y] at hpy
    have hvp := (real_inner_le_norm (v t) p).trans
      (mul_le_mul_of_nonneg_left hpB (norm_nonneg _))
    have heq' := congrArg (fun z => ⟪z, y⟫_ℝ) heq
    simp only [inner_add_left, inner_zero_left] at heq'
    dsimp [w] at hw_t
    rw [inner_add_left] at hw_t
    linarith [hDF.minimum_at_zero (v t), mul_comm B ‖v t‖]
  obtain ⟨T, hT⟩ := eventually_atTop.mp hlower
  let q (t : ℝ) := ⟪v t, y⟫_ℝ - c * t
  have hd (t : ℝ) : HasDerivAt q (⟪a t, y⟫_ℝ - c) t := by
    simpa [q] using ((hvd t).inner ℝ (hasDerivAt_const t y)).sub ((hasDerivAt_id t).const_mul c)
  have hdiff : Differentiable ℝ q := fun t => (hd t).differentiableAt
  have hq : MonotoneOn q (Set.Ici T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici T) hdiff.continuous.continuousOn hdiff.differentiableOn
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact sub_nonneg.mpr (hT t ht.le)
  have hval : Tendsto (fun t => ⟪v t, y⟫_ℝ) atTop (nhds 0) := by
    simpa using hv.inner (tendsto_const_nhds (x := y))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hval.eventually (eventually_lt_nhds zero_lt_one))
  let t := max (max T R) ((1 - q T) / c + 1)
  have hTt : T ≤ t := (le_max_left T R).trans (le_max_left _ _)
  have hRt : R ≤ t := (le_max_right T R).trans (le_max_left _ _)
  have hm := hq (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hTt) hTt
  have hlarge : (1 - q T) / c < t := by
    exact (lt_add_one _).trans_le (le_max_right _ _)
  have hlarge' := (div_lt_iff₀ hc).mp hlarge
  change q T ≤ ⟪v t, y⟫_ℝ - c * t at hm
  linarith [hR t hRt]

open Set

/-- A nonnegative continuous speed whose derivative is at most `-c` whenever
it is positive vanishes on a tail. -/
private theorem eventual_zero_of_negative_speed_derivative
    (u : ℝ → ℝ) (T c : ℝ) (hc : 0 < c) (hu : Continuous u)
    (hn : ∀ t, 0 ≤ u t)
    (hd : ∀ t ≥ T, 0 < u t → ∃ d ≤ -c, HasDerivAt u d t) :
    ∀ t ≥ T + u T / c + 1, u t = 0 := by
  have decay (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b)
       (hpos : ∀ t ∈ Ioo a b, 0 < u t) : u b ≤ u a - c * (b - a) := by
    let q (t : ℝ) := u t + c * t
    have hcont : Continuous q := hu.add (continuous_const.mul continuous_id)
    have hq : AntitoneOn q (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨d, hdc, hd'⟩ := hd t (ha.trans ht.1.le) (hpos t ht)
        exact (hd'.add ((hasDerivAt_id t).const_mul c)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        obtain ⟨d, hdc, hd'⟩ := hd t (ha.trans ht.1.le) (hpos t ht)
        rw [show deriv q t = d + c by simpa [q] using
          (hd'.add ((hasDerivAt_id t).const_mul c)).deriv]
        linarith
    have hz := hq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    change u b + c * b ≤ u a + c * a at hz
    linarith only [hz]
  intro t ht
  have hquant : 0 ≤ u T / c := div_nonneg (hn T) hc.le
  have hTt : T ≤ t := by linarith
  by_contra! ht0
  have htpos := lt_of_le_of_ne (hn t) (Ne.symm ht0)
  by_cases he : ∃ s ∈ Ioo T t, u s = 0
  · obtain ⟨s, hs, hsz⟩ := he
    let Z := Icc T t ∩ u ⁻¹' {0}
    have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hu)
    obtain ⟨m, hm, hmax⟩ := hZ.exists_isGreatest ⟨s, ⟨hs.1.le, hs.2.le⟩, hsz⟩
    rcases hm with ⟨hmT, hm0⟩
    have hm0' : u m = 0 := hm0
    have hmt := hmT.2
    have hmt' : m < t := lt_of_le_of_ne hmt (by rintro rfl; exact ht0 hm0')
    have hgood (z : ℝ) (hz : z ∈ Ioo m t) : 0 < u z := by
      refine lt_of_le_of_ne (hn z) ?_
      intro h
      have hmem : z ∈ Z := ⟨⟨hmT.1.trans hz.1.le, hz.2.le⟩, h.symm⟩
      exact hz.1.not_ge (hmax hmem)
    have h := decay m t hmT.1 hmt hgood
    rw [hm0'] at h
    linarith [mul_pos hc (sub_pos.mpr hmt')]
  · have hgood (z : ℝ) (hz : z ∈ Ioo T t) : 0 < u z := by
      refine lt_of_le_of_ne (hn z) ?_
      intro h
      exact he ⟨z, hz, h.symm⟩
    have h := decay T t le_rfl hTt hgood
    have hgap : u T / c < t - T := by linarith
    exact (not_lt_of_ge (hn t)) (by linarith [(div_lt_iff₀ hc).mp hgap])

open Filter MeasureTheory
open scoped Topology

/-- If a nonnegative speed has finite integral and its square has a finite limit,
its speed tends to zero. -/
private theorem speed_tendsto_zero_of_integrable_and_sq_tendsto (u : ℝ → ℝ)
    (T L : ℝ) (hu : ∀ t, 0 ≤ u t) (hi : IntegrableOn u (Set.Ici T))
    (hL : Tendsto (fun t => (u t)^2) atTop (nhds L)) :
    Tendsto u atTop (nhds 0) := by
  have hh : Tendsto u atTop (nhds (Real.sqrt L)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hL
    simpa only [Function.comp_def, Real.sqrt_sq (hu _)] using h
  have hs : Real.sqrt L = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (Real.sqrt_nonneg L) (Ne.symm hne)
    let c := Real.sqrt L / 2
    have hc : 0 < c := half_pos hpos
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hh.eventually
      (eventually_gt_nhds (show c < Real.sqrt L by dsimp [c]; linarith)))
    let S := max R T
    have hi' : IntegrableOn u (Set.Ici S) := hi.mono_set (Set.Ici_subset_Ici.mpr (le_max_right _ _))
    have hconst : IntegrableOn (fun _ : ℝ => c) (Set.Ici S) := by
      apply hi'.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact (Real.norm_of_nonneg hc.le).le.trans (hR t ((le_max_left R T).trans ht)).le
    have hf := (integrable_const_iff_isFiniteMeasure hc.ne').mp hconst
    have hz := hf.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ici] at hz
    exact (not_lt_of_ge le_rfl) hz
  simpa [hs] using hh


/-- A ball of dry-friction subgradients at zero gives a strict speed decrease
when the negative forcing is close to the center of that ball. -/
private theorem hbdf_speed_derivative_of_interior_margin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (v : ℝ → H) (t γ r : ℝ) (a p g center : H)
    (hγ : 0 ≤ γ) (hr : 0 < r)
    (hball : Metric.ball center r ⊆ subdifferential (fun z => (φ z : EReal)) 0)
    (hg : ‖g + center‖ ≤ r / 4)
    (hv : v t ≠ 0) (hdv : HasDerivAt v a t)
    (hp : p ∈ subdifferential (fun z => (φ z : EReal)) (v t))
    (heq : a + γ • v t + p + g = 0) :
    ∃ d ≤ -(r / 4), HasDerivAt (fun s => ‖v s‖) d t := by
  have hn : 0 < ‖v t‖ := norm_pos_iff.mpr hv
  let q := center + ((r / 2) / ‖v t‖) • v t
  have hdist : dist q center = r / 2 := by
    rw [dist_eq_norm]
    dsimp [q]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hr) hn), div_mul_cancel₀ _ hn.ne']
  have hq := hball (Metric.mem_ball.mpr (hdist.trans_lt (half_lt_self hr)))
  have hm := isMonotone_subdifferential _ (isProper_coe_real φ) p hp q hq
  have hqInner : ⟪q, v t⟫_ℝ = ⟪center, v t⟫_ℝ + (r / 2) * ‖v t‖ := by
    dsimp [q]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    congr 1
    field_simp [hn.ne']
    <;> ring
  rw [sub_zero, inner_sub_left, hqInner] at hm
  have hgInner : -⟪g + center, v t⟫_ℝ ≤ (r / 4) * ‖v t‖ := by
    have h := real_inner_le_norm (-(g + center)) (v t)
    rw [inner_neg_left, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hg hn.le)
  rw [inner_add_left] at hgInner
  have hdiss := congrArg (fun z => ⟪z, v t⟫_ℝ) heq
  simp only [inner_add_left, inner_zero_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hdiss
  have hd : ⟪a, v t⟫_ℝ / ‖v t‖ ≤ -(r / 4) := by
    apply (div_le_iff₀ hn).mpr
    linarith only [hm, hgInner, hdiss, mul_nonneg hγ (sq_nonneg ‖v t‖)]
  refine ⟨_, hd, ?_⟩
  have hsq : 0 < ‖v t‖ ^ 2 := pow_pos hn 2
  have h := (Real.hasDerivAt_sqrt hsq.ne').comp t hdv.norm_sq
  rw [Real.sqrt_sq hn.le, real_inner_comm] at h
  convert h using 1
  · funext s
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · field_simp [hn.ne']


/- The interior dry-friction condition gives a uniform linear lower bound. -/
private theorem dry_friction_linear_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {phi : H → ℝ} (hDF : HasDryFriction phi) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : H, r * ‖v‖ ≤ phi v := by
  have hinterior := hDF.interior_subdifferential
  rw [mem_interior_iff_mem_nhds] at hinterior
  rcases Metric.mem_nhds_iff.mp hinterior with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv, hDF.value_at_zero]
  let s : ℝ := r / 2
  let g : H := (s / ‖v‖) • v
  have hs : 0 < s := half_pos hr
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hgnorm : ‖g‖ = s := by
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hvnorm_pos)]
    field_simp
  have hgball : g ∈ Metric.ball (0 : H) r := by
    rw [Metric.mem_ball, dist_zero_right, hgnorm]
    dsimp [s]
    linarith
  have hg := hball hgball
  rw [subdifferential] at hg
  have hineq : (phi v : EReal) ≥ (phi 0 : EReal) + (inner ℝ g (v - 0) : EReal) := by
    have hv' := hg v
    change (inner ℝ (v - 0) g : EReal) + (phi 0 : EReal) ≤ (phi v : EReal) at hv'
    rw [real_inner_comm, add_comm] at hv'
    change (phi v : EReal) ≥ (phi 0 : EReal) + (inner ℝ g (v - 0) : EReal) at hv'
    exact hv'
  have hinner : @inner ℝ H _ g v = s * ‖v‖ := by
    dsimp [g]
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    field_simp
  norm_cast at hineq
  simpa [s, hDF.value_at_zero, sub_zero, hinner] using hineq

private theorem hbdf_energy_dissipation_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi f : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ)
    (x velocity : ℝ → H) (t0 : ℝ) (hgrad : ∀ z, HasGradientAt f (grad z) z)
    (hzero : phi 0 = 0)
    (hhbdf : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∃ acceleration : H,
      HasDerivAt x (velocity t) t ∧ HasDerivAt velocity acceleration t ∧
      -(acceleration + gamma t • velocity t + grad (x t)) ∈
        subdifferential (fun x => (phi x : EReal)) (velocity t)) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t +
        gamma t * ‖velocity t‖ ^ 2 + phi (velocity t) ≤ 0 := by
  filter_upwards [hhbdf] with t ht
  rcases ht with ⟨a, hx, hv, hsub⟩
  have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2)
      (@inner ℝ H _ (velocity t) a) t := by
    convert (hv.norm_sq.const_mul (1 / 2 : ℝ)) using 1; ring
  have hpot : HasDerivAt (fun s => f (x s)) (@inner ℝ H _ (grad (x t)) (velocity t)) t := by
    simpa using ((hgrad (x t)).hasFDerivAt.comp t hx.hasFDerivAt).hasDerivAt
  have henergy := hkin.add hpot
  have hineq : (phi 0 : EReal) ≥ (phi (velocity t) : EReal) +
      (inner ℝ (-(a + gamma t • velocity t + grad (x t))) (0 - velocity t) : EReal) := by
    have hs := hsub 0
    change (inner ℝ (0 - velocity t) (-(a + gamma t • velocity t + grad (x t))) : EReal) +
      (phi (velocity t) : EReal) ≤ (phi 0 : EReal) at hs
    rw [real_inner_comm, add_comm] at hs
    change (phi 0 : EReal) ≥ (phi (velocity t) : EReal) +
      (inner ℝ (-(a + gamma t • velocity t + grad (x t))) (0 - velocity t) : EReal) at hs
    exact hs
  simp [hzero, zero_sub, inner_neg_left, inner_neg_right, inner_add_left,
    inner_smul_left] at hineq
  change deriv ((fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2) + fun s => f (x s)) t +
      gamma t * ‖velocity t‖ ^ 2 + phi (velocity t) ≤ 0
  rw [henergy.deriv]
  have hswap : @inner ℝ H _ (velocity t) a = @inner ℝ H _ a (velocity t) :=
    real_inner_comm _ _
  rw [hswap]
  norm_cast at hineq
  linarith

/-- Dry friction turns the mechanical energy inequality into a linear velocity estimate. -/
private theorem hbdf_energy_linear_dissipation_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi f : H → ℝ) (gamma : ℝ → ℝ)
    (x velocity : ℝ → H) (t0 r : ℝ)
    (hgamma_nonneg : ∀ t ≥ t0, 0 ≤ gamma t)
    (hcoercive : ∀ v : H, r * ‖v‖ ≤ phi v)
    (henergy : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t +
        gamma t * ‖velocity t‖ ^ 2 + phi (velocity t) ≤ 0) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t +
        r * ‖velocity t‖ ≤ 0 := by
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici, henergy] with t ht hE
  have hgamma : 0 ≤ gamma t * ‖velocity t‖ ^ 2 :=
    mul_nonneg (hgamma_nonneg t ht) (sq_nonneg _)
  have hphi : r * ‖velocity t‖ ≤ phi (velocity t) := hcoercive _
  linarith

/-- Integrating the linear energy dissipation estimate on a finite interval. -/
private theorem hbdf_energy_integral_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (E : ℝ → ℝ) (v : ℝ → H) (t0 r T : ℝ)
    (hT : t0 ≤ T) (hv : Continuous v)
    (hAC : AbsolutelyContinuousOnInterval E t0 T)
    (hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv E t + r * ‖v t‖ ≤ 0) :
    E T + r * ∫ t in t0..T, ‖v t‖ ≤ E t0 := by
  have hderiv : IntervalIntegrable (deriv E) MeasureTheory.volume t0 T :=
    hAC.intervalIntegrable_deriv
  have hnorm : IntervalIntegrable (fun t => -r * ‖v t‖) MeasureTheory.volume t0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici] at hae
  have hpoint : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc t0 T)),
      deriv E t ≤ -r * ‖v t‖ := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with t ht htIcc
    have ht0 : t0 ≤ t := htIcc.1
    linarith [ht ht0]
  have hint : (∫ t in t0..T, deriv E t) ≤ ∫ t in t0..T, -r * ‖v t‖ :=
    intervalIntegral.integral_mono_ae_restrict hT hderiv hnorm hpoint
  have hftc : (∫ t in t0..T, deriv E t) = E T - E t0 :=
    hAC.integral_deriv_eq_sub
  have hmul : (∫ t in t0..T, -r * ‖v t‖) = -r * ∫ t in t0..T, ‖v t‖ := by
    rw [intervalIntegral.integral_const_mul]
  rw [hftc, hmul] at hint
  linarith

/-- A nonnegative continuous function with uniformly bounded initial interval
integrals is integrable on the corresponding ray. -/
private theorem integrableOn_Ici_of_compact_integral_bound
    {a : ℝ} {g : ℝ → ℝ} (hcont : ∀ T, a ≤ T → ContinuousOn g (Set.Icc a T))
    (hnonneg : ∀ t, a ≤ t → 0 ≤ g t) (C : ℝ)
    (hbound : ∀ T, a ≤ T → (∫ t in a..T, g t) ≤ C) :
    MeasureTheory.IntegrableOn g (Set.Ici a) := by
  let S : ℕ → Set ℝ := fun n => Set.Icc a (a + n)
  have hcover : MeasureTheory.AECover (MeasureTheory.volume.restrict (Set.Ici a))
      Filter.atTop S := by
    refine ⟨?_, fun n => measurableSet_Icc⟩
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
    refine Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩
    constructor
    · exact ht
    · have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have hgi : ∀ n, MeasureTheory.IntegrableOn g (S n)
      (MeasureTheory.volume.restrict (Set.Ici a)) := by
    intro n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hcompact : MeasureTheory.IntegrableOn g (Set.Icc a (a + n)) MeasureTheory.volume :=
      (hcont (a + n) hna).integrableOn_Icc
    apply hcompact.mono_measure
    exact MeasureTheory.Measure.restrict_le_self
  have hnn : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici a)), 0 ≤ g t :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici hnonneg
  have hbounded : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ t in S n, g t ∂(MeasureTheory.volume.restrict (Set.Ici a))) ≤ C := by
    filter_upwards with n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hS : MeasurableSet (S n) := by
      dsimp [S]
      exact measurableSet_Icc
    rw [MeasureTheory.Measure.restrict_restrict hS,
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hna]
    exact hbound (a + n) hna
  exact hcover.integrable_of_integral_bounded_of_nonneg_ae C hgi hnn hbounded

  /- The monotonicity of the real-valued convex subdifferential is supplied canonically by
  Foundation as `isMonotone_subdifferential` (with properness automatic via
  `isProper_coe_real`). -/

/-- The graph of the real-valued convex subdifferential is closed for strong
convergent sequences when the potential is continuous. -/
private theorem convexSubdifferential_closed_of_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {phi : H → ℝ}
    (hphi : Continuous phi) {u p : H} {uSeq pSeq : ℕ → H}
    (hu : Filter.Tendsto uSeq Filter.atTop (nhds u))
    (hp : Filter.Tendsto pSeq Filter.atTop (nhds p))
    (hmem : ∀ n, pSeq n ∈ subdifferential (fun x => (phi x : EReal)) (uSeq n)) :
    p ∈ subdifferential (fun x => (phi x : EReal)) u := by
  rw [subdifferential]
  intro y
  have hright : Filter.Tendsto
      (fun n => phi (uSeq n) + inner ℝ (pSeq n) (y - uSeq n)) Filter.atTop
      (nhds (phi u + inner ℝ p (y - u))) := by
    exact (hphi.tendsto u).comp hu |>.add
      (hp.inner (tendsto_const_nhds.sub hu))
  have hreal : phi u + inner ℝ p (y - u) ≤ phi y :=
    le_of_tendsto' hright fun n => by
      have hmem' : (phi y : EReal) ≥ (phi (uSeq n) : EReal) +
          (inner ℝ (pSeq n) (y - uSeq n) : EReal) := by
        have hn := hmem n y
        change (inner ℝ (y - uSeq n) (pSeq n) : EReal) + (phi (uSeq n) : EReal) ≤
          (phi y : EReal) at hn
        rw [real_inner_comm, add_comm] at hn
        exact hn
      exact_mod_cast hmem'
  change (inner ℝ (y - u) p : EReal) + (phi u : EReal) ≤ (phi y : EReal)
  simpa [real_inner_comm, add_comm, ← EReal.coe_add] using hreal

theorem hbdf_finite_time_stabilization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi f : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (x velocity : ℝ → H)
    (t0 : ℝ) (hDF : HasDryFriction phi) (hgrad : ∀ z, HasGradientAt f (grad z) z)
    (hLip : ∃ L, ∃ hL : 0 ≤ L, LipschitzWith ⟨L, hL⟩ grad)
    (hgamma_nonneg : ∀ t ≥ t0, 0 ≤ gamma t)
    (hgamma_locint : ∀ T > t0, MeasureTheory.IntegrableOn gamma (Set.Icc t0 T))
    (hgamma_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ t0, |gamma t| ≤ M)
    (h_lower : ∃ m : ℝ, ∀ z : H, m ≤ f z)
    (acceleration : ℝ → H)
    (hx_deriv : ∀ t, HasDerivAt x (velocity t) t)
    (hv_deriv : ∀ t, HasDerivAt velocity (acceleration t) t)
    (hdynamics : ∀ t ≥ t0, ∃ p ∈ subdifferential (fun x => (phi x : EReal)) (velocity t),
      acceleration t + gamma t • velocity t + p + grad (x t) = 0)
    (henergy_ac : ∀ T ≥ t0,
      AbsolutelyContinuousOnInterval
        (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t0 T)
    : ∃ xInf, MeasureTheory.IntegrableOn (fun t => ‖velocity t‖) (Set.Ici t0) ∧
      Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 ∧
      (-grad xInf ∉ frontier (subdifferential (fun x => (phi x : EReal)) 0) →
        ∃ t1 ≥ t0, ∀ t ≥ t1, x t = xInf) := by
  obtain ⟨L, hL, hLipschitz⟩ := hLip
  rcases dry_friction_linear_lower_bound hDF with ⟨r, hr, hcoercive⟩
  have hhbdf : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∃ a : H,
      HasDerivAt x (velocity t) t ∧ HasDerivAt velocity a t ∧
      -(a + gamma t • velocity t + grad (x t)) ∈
        subdifferential (fun x => (phi x : EReal)) (velocity t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    rcases hdynamics t ht with ⟨p, hp, hdyn⟩
    refine ⟨acceleration t, hx_deriv t, hv_deriv t, ?_⟩
    have hpEq : p = -(acceleration t + gamma t • velocity t + grad (x t)) :=
      eq_neg_of_add_eq_zero_left (by simpa [add_assoc, add_comm, add_left_comm] using hdyn)
    rw [← hpEq]
    exact hp
  have henergy := hbdf_energy_dissipation_ae phi f grad gamma x velocity t0 hgrad
    hDF.value_at_zero hhbdf
  have hlinear := hbdf_energy_linear_dissipation_ae phi f gamma x velocity t0 r
    hgamma_nonneg hcoercive henergy
  have hv_cont : Continuous velocity :=
    continuous_iff_continuousAt.mpr fun t => (hv_deriv t).continuousAt
  have hfinite : ∀ T ≥ t0,
      ((1 / 2 : ℝ) * ‖velocity T‖ ^ 2 + f (x T)) +
        r * ∫ t in t0..T, ‖velocity t‖ ≤
          (1 / 2 : ℝ) * ‖velocity t0‖ ^ 2 + f (x t0) := by
    intro T hT
    exact hbdf_energy_integral_bound
      (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) velocity t0 r T hT hv_cont
      (henergy_ac T hT) hlinear
  rcases h_lower with ⟨m, hm⟩
  have hvelocity_int : MeasureTheory.IntegrableOn (fun t => ‖velocity t‖) (Set.Ici t0) := by
    apply integrableOn_Ici_of_compact_integral_bound
      (fun T _ => hv_cont.norm.continuousOn) (fun _ _ => norm_nonneg _) ((
        (1 / 2 : ℝ) * ‖velocity t0‖ ^ 2 + f (x t0) - m) / r)
    intro T hT
    apply (le_div_iff₀ hr).mpr
    have hE : m ≤ (1 / 2 : ℝ) * ‖velocity T‖ ^ 2 + f (x T) := by
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖velocity T‖ ^ 2 := by positivity
      linarith [hm (x T)]
    nlinarith [hfinite T hT]
  have hvelocity_int_vec : MeasureTheory.IntegrableOn velocity (Set.Ici t0) := by
    change MeasureTheory.Integrable velocity (MeasureTheory.volume.restrict (Set.Ici t0))
    apply (MeasureTheory.integrable_norm_iff hv_cont.aestronglyMeasurable).mp
    exact hvelocity_int
  have hvelocity_int_Ioi : MeasureTheory.IntegrableOn velocity (Set.Ioi t0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity_int_vec
  have hx_tendsto : Filter.Tendsto x Filter.atTop
      (nhds (Filter.limUnder Filter.atTop x)) :=
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
      (fun t _ => hx_deriv t) hvelocity_int_Ioi
  let E (s : ℝ) := (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)
  have hEbdd (s : ℝ) : m ≤ E s := by
    dsimp [E]
    have hpositive : 0 ≤ (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 := by positivity
    linarith only [hm (x s), hpositive]
  have hAnti : AntitoneOn E (Set.Ici t0) := by
    intro s hs t _ hst
    have hAC : AbsolutelyContinuousOnInterval E s t := by
      refine (henergy_ac t (hs.trans hst)).mono ?_
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc_left hs
    have hlocal := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs) hlinear
    have hbnd := hbdf_energy_integral_bound E velocity s r t hst hv_cont hAC hlocal
    have hint : 0 ≤ ∫ a in s..t, ‖velocity a‖ :=
      intervalIntegral.integral_nonneg hst (fun a _ => norm_nonneg _)
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hr.le hint)) hbnd
  let Eext (s : ℝ) := E (max t0 s)
  have hAnti' : Antitone Eext := by
    intro s t hst
    exact hAnti (show max t0 s ∈ Set.Ici t0 from Set.mem_Ici.mpr (le_max_left t0 s))
      (show max t0 t ∈ Set.Ici t0 from Set.mem_Ici.mpr (le_max_left t0 t)) (max_le_max_left _ hst)
  have hEbdd' : BddBelow (Set.range Eext) := ⟨m, by
    rintro _ ⟨s, rfl⟩
    exact hEbdd _⟩
  let Einf := ⨅ s, Eext s
  have hElim : Tendsto E atTop (nhds Einf) := by
    apply (tendsto_atTop_ciInf hAnti' hEbdd').congr'
    filter_upwards [eventually_ge_atTop t0] with s hs
    exact congrArg E (max_eq_right hs)
  let xInf := limUnder atTop x
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (hgrad z).continuousAt
  have hfLim := hfc.continuousAt.tendsto.comp hx_tendsto
  have hSqLim : Tendsto (fun s => ‖velocity s‖ ^ 2) atTop (nhds (2 * (Einf - f xInf))) := by
    have h := (hElim.sub hfLim).const_mul 2
    refine h.congr' ?_
    filter_upwards with s
    dsimp [E, Function.comp_def]
    ring
  have hspeed : Tendsto (fun s => ‖velocity s‖) atTop (nhds 0) :=
    speed_tendsto_zero_of_integrable_and_sq_tendsto
      (fun s => ‖velocity s‖) t0 _ (fun s => norm_nonneg _) hvelocity_int hSqLim
  have hV := tendsto_zero_iff_norm_tendsto_zero.mpr hspeed
  have hEq := hbdf_equilibrium_of_bounded_damping phi grad gamma x velocity acceleration
    t0 xInf hDF hLipschitz.continuous hx_tendsto hV hgamma_bounded hv_deriv hdynamics
  refine ⟨xInf, hvelocity_int, hx_tendsto, hEq, ?_⟩
  intro hfront
  let S := subdifferential (fun z => (phi z : EReal)) (0 : H)
  have hi : -grad xInf ∈ interior S := by
    by_contra hnot
    exact hfront ⟨subset_closure hEq, hnot⟩
  rw [mem_interior_iff_mem_nhds] at hi
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hi
  have hGradSmall : ∀ᶠ s in atTop, ‖grad (x s) + -grad xInf‖ < ρ / 4 := by
    have hG : Tendsto (fun s => grad (x s)) atTop (nhds (grad xInf)) :=
      hLipschitz.continuous.continuousAt.tendsto.comp hx_tendsto
    have hG' : Tendsto (fun s => grad (x s) + -grad xInf) atTop (nhds 0) := by
      have h := hG.add_const (-grad xInf)
      rw [add_neg_cancel] at h
      exact h
    have hsmall : ‖(0 : H)‖ < ρ / 4 := by simpa using (show (0 : ℝ) < ρ / 4 by positivity)
    exact hG'.norm.eventually (eventually_lt_nhds hsmall)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hGradSmall
  let T' := max t0 T
  have hStop := eventual_zero_of_negative_speed_derivative (fun s => ‖velocity s‖) T'
    (ρ / 4) (by positivity) hv_cont.norm (fun s => norm_nonneg _) (by
      intro s hs hv
      have hst0 := (le_max_left t0 T).trans hs
      obtain ⟨p, hp, hpdyn⟩ := hdynamics s hst0
      exact hbdf_speed_derivative_of_interior_margin phi velocity s (gamma s) ρ
        (acceleration s) p (grad (x s)) (-grad xInf) (hgamma_nonneg s hst0) hρ hball
        (hT s ((le_max_right t0 T).trans hs)).le (norm_pos_iff.mp hv) (hv_deriv s) hp hpdyn)
  let t1 := T' + ‖velocity T'‖ / (ρ / 4) + 1
  have ht1 : t0 ≤ t1 := by
    have hp : 0 ≤ ‖velocity T'‖ / (ρ / 4) := by positivity
    dsimp [t1]
    linarith only [le_max_left t0 T, hp]
  have hzero : ∀ s ≥ t1, velocity s = 0 := fun s hs => norm_eq_zero.mp (hStop s hs)
  have hconstant : ∀ s ≥ t1, x s = x t1 := by
    intro s hs
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := (convex_Ici t1).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (f := x) (fun z _ => (hx_deriv z).differentiableAt)
      (fun z hz => by rw [(hx_deriv z).deriv, hzero z hz, norm_zero])
       (show t1 ∈ Set.Ici t1 from Set.mem_Ici.mpr le_rfl) (show s ∈ Set.Ici t1 from hs)
    simpa using h
  have hConstLim : Tendsto x atTop (nhds (x t1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t1] with s hs
    exact (hconstant s hs).symm
  exact ⟨t1, ht1, fun s hs => (hconstant s hs).trans (tendsto_nhds_unique hConstLim hx_tendsto)⟩
