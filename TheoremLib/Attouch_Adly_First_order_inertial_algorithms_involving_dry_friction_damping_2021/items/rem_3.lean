import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_7

open ERealFunction Filter MeasureTheory Set
open scoped Topology InnerProductSpace

private theorem hbdf_closedBall_infDist_frontier_subset {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {S : Set H} {z : H}
    (hS : IsClosed S) (hz : z ∈ interior S)
    (hd : 0 < Metric.infDist z (frontier S)) :
    Metric.closedBall z (Metric.infDist z (frontier S)) ⊆ S := by
  let d := Metric.infDist z (frontier S)
  have hcover : Metric.ball z d ⊆ interior S ∪ Sᶜ := by
    intro y hy
    by_cases hyS : y ∈ S
    · left
      by_contra hyn
      have hyf : y ∈ frontier S := ⟨subset_closure hyS, hyn⟩
      exact (Metric.mem_ball.mp hy).not_ge
        ((Metric.infDist_le_dist_of_mem hyf).trans_eq (dist_comm z y))
    · exact Or.inr hyS
  have hdisj : Disjoint (interior S) Sᶜ :=
    Set.disjoint_left.mpr fun _ hi hc => hc (interior_subset hi)
  have hconnected : IsPreconnected (Metric.ball z d) := (convex_ball z d).isPreconnected
  have hsubset : Metric.ball z d ⊆ S := by
    rcases hconnected.subset_or_subset isOpen_interior hS.isOpen_compl hdisj hcover with h | h
    · exact h.trans interior_subset
    · exact False.elim (h (Metric.mem_ball_self hd) (interior_subset hz))
  rw [← closure_ball z hd.ne']
  exact closure_minimal hsubset hS

/-- The subgradient inequality in the direction of motion bounds the speed derivative. -/
private theorem hbdf_speed_derivative_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ) (v : ℝ → H)
    (t gamma c : ℝ) (a g : H) (hgamma : 0 ≤ gamma)
    (hball : Metric.closedBall (-g) c ⊆ subdifferential (fun z => (phi z : EReal)) 0)
    (hc : 0 < c) (hv : 0 < ‖v t‖) (hdv : HasDerivAt v a t)
    (hp : -(a + gamma • v t + g) ∈ subdifferential (fun z => (phi z : EReal)) (v t)) :
    ∃ u ≤ -c, HasDerivAt (fun s => ‖v s‖) u t := by
  let q := -g + (c / ‖v t‖) • v t
  have hdist : dist q (-g) = c := by
    rw [dist_eq_norm]
    dsimp [q]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hc hv), div_mul_cancel₀ _ hv.ne']
  have hq := hball (Metric.mem_closedBall.mpr hdist.le)
  have hm := isMonotone_subdifferential _ (isProper_coe_real phi) _ hp q hq
  have hqInner : ⟪q, v t⟫_ℝ = -⟪g, v t⟫_ℝ + c * ‖v t‖ := by
    dsimp [q]
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    congr 1
    field_simp [hv.ne']
  rw [sub_zero, inner_sub_left, hqInner, inner_neg_left, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at hm
  have hderiv : ⟪a, v t⟫_ℝ / ‖v t‖ ≤ -c := by
    apply (div_le_iff₀ hv).mpr
    linarith [mul_nonneg hgamma (sq_nonneg ‖v t‖)]
  refine ⟨_, hderiv, ?_⟩
  have hsq : 0 < ‖v t‖ ^ 2 := pow_pos hv 2
  have h := (Real.hasDerivAt_sqrt hsq.ne').comp t hdv.norm_sq
  rw [Real.sqrt_sq hv.le, real_inner_comm] at h
  convert h using 1
  · funext s
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · field_simp [hv.ne']

private theorem hbdf_norm_ac {H : Type*} [NormedAddCommGroup H]
    {v : ℝ → H} {a b : ℝ} (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hv ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hv ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (hsmall E hE hlen)⟩
  apply Finset.sum_le_sum
  intro i _
  rw [dist_eq_norm (v (E.2 i).1) (v (E.2 i).2)]
  exact dist_norm_norm_le _ _

private theorem hbdf_ac_compare {q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval q a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), deriv q t ≤ 0) : q b ≤ q a := by
  have hd' : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ -deriv q t := by
    filter_upwards [hd] with t ht
    exact neg_nonneg.mpr ht
  have hint := intervalIntegral.integral_nonneg_of_ae_restrict hab hd'
  rw [intervalIntegral.integral_neg, hac.integral_deriv_eq_sub] at hint
  linarith

/-- A nonnegative locally absolutely continuous speed reaches zero by the affine bound. -/
private theorem hbdf_speed_hits_zero_by (q : ℝ → ℝ) (t0 c : ℝ) (hc : 0 < c)
    (hn : ∀ t, 0 ≤ q t)
    (hac : ∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval q a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ici t0), 0 < q t → ∃ u ≤ -c, HasDerivAt q u t) :
    ∀ t ≥ t0 + q t0 / c, q t = 0 := by
  have hanti : AntitoneOn q (Ici t0) := by
    intro a ha b _ hab
    apply hbdf_ac_compare hab (hac a b ha hab)
    have hd' := ae_restrict_of_ae_restrict_of_subset
      (show Icc a b ⊆ Ici t0 from fun _ ht => ha.trans ht.1) hd
    filter_upwards [hd'] with t ht
    by_cases hpos : 0 < q t
    · obtain ⟨u, hu, hdu⟩ := ht hpos
      rw [hdu.deriv]
      exact hu.trans (neg_nonpos.mpr hc.le)
    · have hz : q t = 0 := le_antisymm (le_of_not_gt hpos) (hn t)
      have hmin : IsLocalMin q t := Filter.Eventually.of_forall (fun s => hz ▸ hn s)
      exact hmin.deriv_eq_zero.le
  let T := t0 + q t0 / c
  have ht0T : t0 ≤ T := le_add_of_nonneg_right (div_nonneg (hn t0) hc.le)
  have hzero : q T = 0 := by
    by_contra hne
    have hpos : 0 < q T := lt_of_le_of_ne (hn T) (Ne.symm hne)
    let Q (s : ℝ) := q s + c * s
    have hlin : AbsolutelyContinuousOnInterval (fun s => c * s) t0 T :=
      ((contDiff_const.mul contDiff_id).contDiffOn :
        ContDiffOn ℝ 1 (fun s => c * s) (uIcc t0 T)).absolutelyContinuousOnInterval
    have hAC : AbsolutelyContinuousOnInterval Q t0 T := (hac t0 T le_rfl ht0T).add hlin
    have hderiv := ae_restrict_of_ae_restrict_of_subset
      (show Icc t0 T ⊆ Ici t0 from fun _ ht => ht.1) hd
    have hle := hbdf_ac_compare ht0T hAC (by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hderiv] with t ht hdt
      obtain ⟨u, hu, hdu⟩ := hdt (hpos.trans_le (hanti ht.1 ht0T ht.2))
      have hlinear : HasDerivAt (fun s : ℝ => c * s) c t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
      have hQ : HasDerivAt Q (u + c) t := hdu.add hlinear
      rw [hQ.deriv]
      linarith)
    have hprod : c * (T - t0) = q t0 := by
      dsimp [T]
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    dsimp [Q] at hle
    linarith
  intro t ht
  exact le_antisymm ((hanti ht0T (ht0T.trans ht) ht).trans_eq hzero) (hn t)

/-- Quantitative stabilization for the strong HBDF trajectory. The threshold is the
infimum of strict tail-entry times, and is the initial time when the frontier is empty. -/
theorem hbdf_stabilization_time_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi f : H → ℝ) (grad : H → H)
    (gamma : ℝ → ℝ) (start : ℝ) (x velocity : ℝ → H) (xInf : H)
    (_hDF : HasDryFriction phi) (_hf : ∀ z, HasGradientAt f (grad z) z)
    (hgrad : ∃ L : NNReal, LipschitzWith L grad)
    (hgamma : ∀ t ≥ start, 0 ≤ gamma t)
    (_hgamma_int : ∀ b > start, IntegrableOn gamma (Icc start b))
    (hvcont : ContinuousOn velocity (Ici start))
    (hvac : ∀ a b, start ≤ a → a ≤ b → AbsolutelyContinuousOnInterval velocity a b)
    (hx : ∀ t ≥ start, x t = x start + ∫ s in start..t, velocity s)
    (hdyn : ∀ᵐ t ∂volume.restrict (Ici start), ∃ a : H,
      HasDerivAt x (velocity t) t ∧ HasDerivAt velocity a t ∧
        -(a + gamma t • velocity t + grad (x t)) ∈
          subdifferential (fun z => (phi z : EReal)) (velocity t))
    (hlim : Tendsto x atTop (𝓝 xInf))
    (heq : -grad xInf ∈ subdifferential (fun z => (phi z : EReal)) 0)
    (hfront : -grad xInf ∉ frontier (subdifferential (fun z => (phi z : EReal)) 0)) :
    let S := subdifferential (fun z => (phi z : EReal)) (0 : H)
    let d := Metric.infDist (-grad xInf) (frontier S)
    let t0 := if d = 0 then start else
      sInf {t | start ≤ t ∧ ∀ s ≥ t, ‖grad (x s) - grad xInf‖ < d / 2}
    ∃ t1 ≥ t0, t1 ≤ t0 + 2 * ‖velocity t0‖ / d ∧ ∀ t ≥ t1, x t = xInf := by
  classical
  dsimp only
  let S := subdifferential (fun z => (phi z : EReal)) (0 : H)
  let d := Metric.infDist (-grad xInf) (frontier S)
  change -grad xInf ∈ S at heq
  change -grad xInf ∉ frontier S at hfront
  change ∃ t1 ≥ (if d = 0 then start else
    sInf {t | start ≤ t ∧ ∀ s ≥ t, ‖grad (x s) - grad xInf‖ < d / 2}),
    t1 ≤ (if d = 0 then start else
      sInf {t | start ≤ t ∧ ∀ s ≥ t, ‖grad (x s) - grad xInf‖ < d / 2}) +
      2 * ‖velocity (if d = 0 then start else
        sInf {t | start ≤ t ∧ ∀ s ≥ t, ‖grad (x s) - grad xInf‖ < d / 2})‖ / d ∧
      ∀ t ≥ t1, x t = xInf
  by_cases hd0 : d = 0
  · have hempty : frontier S = ∅ := by
      by_contra hne
      have hpos := (isClosed_frontier.notMem_iff_infDist_pos
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hfront
      exact (ne_of_gt hpos) hd0
    have hS : S = univ := (frontier_eq_empty_iff.mp hempty).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨_, heq⟩)
    have hall (v : H) : v = 0 := by
      by_contra hv
      let u := ((phi v - phi 0 + 1) / ‖v‖ ^ 2) • v
      have hu : u ∈ S := hS ▸ Set.mem_univ u
      have hsupport := hu v
      change (⟪v - 0, u⟫_ℝ : EReal) + (phi 0 : EReal) ≤ (phi v : EReal) at hsupport
      rw [sub_zero, real_inner_comm u v, ← EReal.coe_add] at hsupport
      have hreal : ⟪u, v⟫_ℝ + phi 0 ≤ phi v := by exact_mod_cast hsupport
      have hinner : ⟪u, v⟫_ℝ = phi v - phi 0 + 1 := by
        dsimp [u]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
      linarith
    simp only [if_pos hd0, hd0, div_zero, add_zero]
    exact ⟨start, le_rfl, le_rfl, fun t _ => (hall (x t)).trans (hall xInf).symm⟩
  have hd : 0 < d := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hd0)
  have hc : 0 < d / 2 := half_pos hd
  simp only [if_neg hd0]
  let A := {t | start ≤ t ∧ ∀ s ≥ t, ‖grad (x s) - grad xInf‖ < d / 2}
  let t0 := sInf A
  change ∃ t1 ≥ t0, t1 ≤ t0 + 2 * ‖velocity t0‖ / d ∧ ∀ t ≥ t1, x t = xInf
  have hGc : Continuous grad := by
    obtain ⟨L, hL⟩ := hgrad
    exact hL.continuous
  have hg0 : Tendsto (fun s => grad (x s) - grad xInf) atTop (𝓝 (0 : H)) := by
    simpa only [sub_self] using (hGc.continuousAt.tendsto.comp hlim).sub_const (grad xInf)
  have hsmall : ∀ᶠ s in atTop, ‖grad (x s) - grad xInf‖ < d / 2 :=
    hg0.norm.eventually (eventually_lt_nhds (by simpa using hc))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  have hA : A.Nonempty := ⟨max start T, le_max_left _ _, fun s hs =>
    hT s ((le_max_right _ _).trans hs)⟩
  have ht0 : start ≤ t0 := le_csInf hA fun _ h => h.1
  have htail (s : ℝ) (hs : t0 < s) : ‖grad (x s) - grad xInf‖ < d / 2 := by
    obtain ⟨a, ha, has⟩ := exists_lt_of_csInf_lt hA hs
    exact ha.2 s has.le
  have hS : IsClosed S :=
    isClosed_subdifferential (properIoi (fun z => (phi z : EReal)) (isProper_coe_real phi)) 0
  have hcenter : -grad xInf ∈ interior S := by
    by_contra h
    exact hfront ⟨subset_closure heq, h⟩
  have hball := hbdf_closedBall_infDist_frontier_subset hS hcenter hd
  have hdecay : ∀ᵐ t ∂volume.restrict (Ici t0),
      0 < ‖velocity t‖ → ∃ u ≤ -(d / 2), HasDerivAt (fun s => ‖velocity s‖) u t := by
    have hlocal := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht0) hdyn
    have hne := ae_restrict_of_ae_restrict_of_subset (subset_univ (Ici t0))
      (by simpa using (volume : Measure ℝ).ae_ne t0)
    filter_upwards [ae_restrict_mem measurableSet_Ici, hlocal, hne] with t ht hdt hnt hn
    obtain ⟨a, _, hdv, hp⟩ := hdt
    have ht' : t0 < t := lt_of_le_of_ne ht (Ne.symm hnt)
    have hsmall' : dist (-grad (x t)) (-grad xInf) < d / 2 := by
      rw [dist_neg_neg, dist_eq_norm]
      exact htail t ht'
    have hlocalball : Metric.closedBall (-grad (x t)) (d / 2) ⊆ S := by
      intro p hp
      apply hball
      rw [Metric.mem_closedBall] at hp ⊢
      have htri := dist_triangle p (-grad (x t)) (-grad xInf)
      linarith
    exact hbdf_speed_derivative_le phi velocity t (gamma t) (d / 2) a (grad (x t))
      (hgamma t (ht0.trans ht)) hlocalball hc hn hdv hp
  let t1 := t0 + ‖velocity t0‖ / (d / 2)
  have ht1 : t0 ≤ t1 := le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hc.le)
  have hzero : ∀ s ≥ t1, velocity s = 0 := fun s hs =>
    norm_eq_zero.mp (hbdf_speed_hits_zero_by (fun s => ‖velocity s‖) t0 (d / 2) hc
      (fun s => norm_nonneg _) (fun a b ha hab => hbdf_norm_ac (hvac a b (ht0.trans ha) hab))
      hdecay s hs)
  have hconstant : ∀ s ≥ t1, x s = x t1 := by
    intro s hs
    have hstart1 := ht0.trans ht1
    rw [hx s (hstart1.trans hs), hx t1 hstart1]
    congr 1
    have hInt (a b : ℝ) (ha : start ≤ a) (hab : a ≤ b) :
        IntervalIntegrable velocity volume a b :=
      (hvcont.mono (by rw [uIcc_of_le hab]; exact fun _ ht => ha.trans ht.1)).intervalIntegrable
    have hz : (∫ t in t1..s, velocity t) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      exact hzero t ((uIcc_of_le hs ▸ ht).1)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hInt start t1 le_rfl hstart1) (hInt t1 s hstart1 hs), hz, add_zero]
  have hConstLim : Tendsto x atTop (𝓝 (x t1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t1] with s hs
    exact (hconstant s hs).symm
  have hquot : ‖velocity t0‖ / (d / 2) = 2 * ‖velocity t0‖ / d := by
    field_simp [hd0]
  exact ⟨t1, ht1, le_of_eq (congrArg (fun u => t0 + u) hquot),
    fun s hs => (hconstant s hs).trans (tendsto_nhds_unique hConstLim hlim)⟩
