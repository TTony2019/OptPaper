import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_7
import Mathlib

open scoped InnerProductSpace
open ERealFunction Filter Set

namespace Attouch2019

private theorem antitoneOn_tail_of_hasDerivAt {F : ℝ → ℝ} {a : ℝ}
    (hcont : Continuous F)
    (hderiv : ∀ t ≥ a, ∃ d ≤ 0, HasDerivAt F d t) :
    AntitoneOn F (Ici a) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici a) hcont.continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    obtain ⟨d, _, hd⟩ := hderiv t (le_of_lt ht)
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    obtain ⟨d, hle, hd⟩ := hderiv t (le_of_lt ht)
    simpa only [hd.deriv] using hle

private theorem not_deriv_le_neg_on_tail {F : ℝ → ℝ} {a c m : ℝ}
    (hc : 0 < c) (hcont : Continuous F) (hlower : ∀ t ≥ a, m ≤ F t) :
    ¬ ∀ t ≥ a, ∃ d ≤ -c, HasDerivAt F d t := by
  intro hderiv
  have hant : AntitoneOn (fun t => F t + c * t) (Ici a) := by
    apply antitoneOn_tail_of_hasDerivAt (hcont.add (continuous_const.mul continuous_id))
    intro t ht
    obtain ⟨d, hd, hF⟩ := hderiv t ht
    refine ⟨d + c, by linarith, ?_⟩
    simpa using hF.add ((hasDerivAt_id t).const_mul c)
  obtain ⟨t, ht⟩ := exists_gt (max a ((F a + c * a - m) / c))
  have hat : a ≤ t := (le_max_left _ _).trans ht.le
  have hlarge := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt ht)
  have hmono : F t + c * t ≤ F a + c * a := hant (le_refl a) hat hat
  linarith [hlower t hat]

private theorem real_subgradient_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (v p : H) :
    p ∈ subdifferential φ v ↔ ∀ y, ⟪y - v, p⟫_ℝ + φ v ≤ φ y := by
  constructor
  · intro hp y
    have h := hp y
    change (⟪y - v, p⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ y : EReal) at h
    exact_mod_cast h
  · intro h y
    change (⟪y - v, p⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ y : EReal)
    exact_mod_cast h y

private theorem dry_friction_inner_lower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} {v p q : H} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball q (2 * r) ⊆ subdifferential φ 0)
    (hp : p ∈ subdifferential φ v) :
    r * ‖v‖ ≤ ⟪v, p - q⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := (r / ‖v‖) • v
  have hu : ‖u‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm), div_mul_cancel₀ _ hnorm.ne']
  have hmem : q + u ∈ subdifferential φ 0 := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hu]
    linarith)
  have hp0 := (real_subgradient_iff φ v p).mp hp 0
  have hqv := (real_subgradient_iff φ 0 (q + u)).mp hmem v
  simp only [zero_sub, inner_neg_left] at hp0
  simp only [sub_zero, inner_add_right] at hqv
  have hui : ⟪v, u⟫_ℝ = r * ‖v‖ := by
    change ⟪v, (r / ‖v‖) • v⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
      div_mul_cancel₀ _ hnorm.ne']
  rw [hui] at hqv
  rw [inner_sub_right]
  linarith

/-- A trajectory of the dry-friction inclusion converges when the potential is
bounded below and the nonnegative viscous damping is eventually bounded. It stops in finite time if the limiting force is interior. -/
theorem dry_friction_finite_time_stabilization
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (subd : H → Set H) (grad : H → H) (γ : ℝ → ℝ) (t0 : ℝ)
    (trajectory velocity acceleration : ℝ → H)
    (hgrad : ∀ x, HasGradientAt f (grad x) x) (hL : ∃ L, LipschitzWith L grad)
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    (hDF : ∃ r > 0, Metric.ball 0 r ⊆ subd 0)
    (hγnonneg : ∀ t, 0 ≤ γ t)
    (hγ : ∀ T > t0, MeasureTheory.IntegrableOn γ (Set.Icc t0 T))
    (hbelow : BddBelow (range f)) (hγbound : ∃ T M, ∀ t ≥ T, γ t ≤ M)
    (hsubd : ∀ v, subd v = subdifferential φ v)
    (htrajectory_deriv : ∀ t, HasDerivAt trajectory (velocity t) t)
    (hvelocity_deriv : ∀ t, HasDerivAt velocity (acceleration t) t)
    (hdynamics : ∀ t ≥ t0, ∃ p ∈ subd (velocity t),
      acceleration t + γ t • velocity t + p + grad (trajectory t) = 0) :
    ∃ xlim, Tendsto trajectory atTop (nhds xlim) ∧
      (∃ p ∈ subd 0, p + grad xlim = 0) ∧
        (-grad xlim ∉ frontier (subd 0) →
          ∃ t1 ≥ t0, ∀ t ≥ t1, trajectory t = xlim) := by
  rcases hDF with ⟨r₀, hr₀, hrball⟩
  let r := r₀ / 2
  have hr : 0 < r := div_pos hr₀ (by norm_num)
  have hDF' : Metric.ball 0 (2 * r) ⊆ subdifferential φ 0 := by
    have heq : 2 * r = r₀ := by dsimp [r]; ring
    simpa only [hsubd 0, heq] using hrball
  have hdynamics' : ∀ t ≥ t0, ∃ p ∈ subdifferential φ (velocity t),
      acceleration t + γ t • velocity t + p + grad (trajectory t) = 0 := by
    intro t ht
    rcases hdynamics t ht with ⟨p, hp, hdyn⟩
    refine ⟨p, ?_, hdyn⟩
    simpa only [hsubd (velocity t)] using hp
  have hf : Continuous f :=
    (show Differentiable ℝ f from fun x => (hgrad x).differentiableAt).continuous
  obtain ⟨L, hLip⟩ := hL
  have hg : Continuous grad := hLip.continuous
  have hx : Continuous trajectory :=
    (show Differentiable ℝ trajectory from fun t => (htrajectory_deriv t).differentiableAt).continuous
  have hv : Continuous velocity :=
    (show Differentiable ℝ velocity from fun t => (hvelocity_deriv t).differentiableAt).continuous
  let energy : ℝ → ℝ := fun t => ‖velocity t‖ ^ 2 / 2 + f (trajectory t)
  let power : ℝ → ℝ := fun t => ⟪velocity t, acceleration t + grad (trajectory t)⟫_ℝ
  have henergy_cont : Continuous energy :=
    ((hv.norm.pow 2).div_const 2).add (hf.comp hx)
  have henergy_deriv (t : ℝ) : HasDerivAt energy (power t) t := by
    have hf' := (hgrad (trajectory t)).hasFDerivAt.comp_hasDerivAt t (htrajectory_deriv t)
    have h := ((hvelocity_deriv t).norm_sq.div_const 2).add hf'
    convert h using 1
    dsimp only [power]
    rw [InnerProductSpace.toDual_apply_apply, inner_add_right,
      real_inner_comm (velocity t) (grad (trajectory t))]
    ring
  have hpower (t : ℝ) (ht : t ≥ t0) : power t ≤ -(r * ‖velocity t‖) := by
    obtain ⟨p, hp, hdyn⟩ := hdynamics' t ht
    have hfriction := dry_friction_inner_lower hr hDF' hp
    rw [sub_zero] at hfriction
    have ha : acceleration t + grad (trajectory t) = -(γ t • velocity t) - p := by
      calc
        acceleration t + grad (trajectory t) =
            (acceleration t + γ t • velocity t + p + grad (trajectory t)) -
              (γ t • velocity t) - p := by abel
        _ = _ := by rw [hdyn, zero_sub]
    simp only [power, ha, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [mul_nonneg (hγnonneg t) (sq_nonneg ‖velocity t‖)]
  have henergy_ant : AntitoneOn energy (Ici t0) :=
    antitoneOn_tail_of_hasDerivAt henergy_cont fun t ht =>
      ⟨power t, (hpower t ht).trans (neg_nonpos.mpr (mul_nonneg hr.le (norm_nonneg _))),
        henergy_deriv t⟩
  obtain ⟨m, hm⟩ := hbelow
  have henergy_lower (t : ℝ) : m ≤ energy t := by
    have h := hm (mem_range_self (trajectory t))
    dsimp [energy]
    linarith [sq_nonneg ‖velocity t‖]
  let tailEnergy : ℝ → ℝ := fun t => energy (max t t0)
  have htail_ant : Antitone tailEnergy := fun s t hst =>
    henergy_ant (le_max_right s t0) (le_max_right t t0) (max_le_max_right t0 hst)
  have htail_bdd : BddBelow (range tailEnergy) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact henergy_lower _
  let e := ⨅ t, tailEnergy t
  have henergy_limit : Tendsto energy atTop (nhds e) := by
    apply (tendsto_atTop_ciInf htail_ant htail_bdd).congr'
    filter_upwards [eventually_ge_atTop t0] with t ht
    simp [tailEnergy, max_eq_left ht]
  have hdist (s t : ℝ) (hs : t0 ≤ s) (hst : s ≤ t) :
      r * dist (trajectory t) (trajectory s) ≤ energy s - energy t := by
    let d := trajectory t - trajectory s
    by_cases hd : d = 0
    · rw [dist_eq_norm, show trajectory t - trajectory s = 0 from hd, norm_zero, mul_zero]
      exact sub_nonneg.mpr (henergy_ant hs (hs.trans hst) hst)
    have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let F : ℝ → ℝ := fun u => ‖d‖ * energy u + r * ⟪trajectory u, d⟫_ℝ
    have hFcont : Continuous F :=
      (continuous_const.mul henergy_cont).add (continuous_const.mul (hx.inner continuous_const))
    have hFant : AntitoneOn F (Ici t0) := by
      apply antitoneOn_tail_of_hasDerivAt hFcont
      intro u hu
      have hinner : HasDerivAt (fun z => ⟪trajectory z, d⟫_ℝ)
          ⟪velocity u, d⟫_ℝ u := by
        simpa using (htrajectory_deriv u).inner ℝ (hasDerivAt_const u d)
      refine ⟨‖d‖ * power u + r * ⟪velocity u, d⟫_ℝ, ?_,
        ((henergy_deriv u).const_mul ‖d‖).add (hinner.const_mul r)⟩
      have h1 := mul_le_mul_of_nonneg_left (hpower u hu) hnorm.le
      have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (velocity u) d) hr.le
      nlinarith only [h1, h2]
    have hineq : F t ≤ F s := hFant hs (hs.trans hst) hst
    have hinner : ⟪trajectory t, d⟫_ℝ - ⟪trajectory s, d⟫_ℝ = ‖d‖ * ‖d‖ := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_mul_norm d
    rw [dist_eq_norm]
    change r * ‖d‖ ≤ energy s - energy t
    apply (mul_le_mul_iff_right₀ hnorm).mp
    dsimp only [F] at hineq
    nlinarith only [hineq, congrArg (fun v => r * v) hinner]
  -- The distance estimate makes the position Cauchy at infinity.
  have hcauchy : Cauchy (map trajectory atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp henergy_limit (r * ε / 2) (by positivity)
    let U := max T t0
    refine ⟨trajectory '' Ici U, ?_, ?_⟩
    · change trajectory ⁻¹' (trajectory '' Ici U) ∈ atTop
      exact mem_of_superset (eventually_ge_atTop U) fun t ht => ⟨t, ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hEs : dist (energy s) e < r * ε / 2 := hT s ((le_max_left _ _).trans hs)
    have hEt : dist (energy t) e < r * ε / 2 := hT t ((le_max_left _ _).trans ht)
    rw [Real.dist_eq, abs_lt] at hEs hEt
    apply (mul_lt_mul_iff_right₀ hr).mp
    rcases le_total s t with hst | hts
    · rw [dist_comm (trajectory s) (trajectory t)]
      linarith [hdist s t ((le_max_right _ _).trans hs) hst, hEs.2, hEt.1]
    · linarith [hdist t s ((le_max_right _ _).trans ht) hts, hEt.2, hEs.1]
  obtain ⟨xlim, hxlim⟩ := CompleteSpace.complete hcauchy
  change Tendsto trajectory atTop (nhds xlim) at hxlim
  -- The limiting energy gives a limiting speed, which dissipation forces to zero.
  have hflim : Tendsto (fun t => f (trajectory t)) atTop (nhds (f xlim)) :=
    hf.continuousAt.tendsto.comp hxlim
  have hsq : Tendsto (fun t => ‖velocity t‖ ^ 2) atTop (nhds (2 * (e - f xlim))) := by
    convert (tendsto_const_nhds (x := (2 : ℝ))).mul (henergy_limit.sub hflim) using 1
    ext t
    dsimp [energy]
    ring
  let k := √(2 * (e - f xlim))
  have hspeed : Tendsto (fun t => ‖velocity t‖) atTop (nhds k) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hk : k = 0 := by
    by_contra hk
    have hkpos : 0 < k := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hk)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hspeed.eventually_const_lt (show k / 2 < k by linarith))
    apply not_deriv_le_neg_on_tail (a := max T t0) (c := r * (k / 2))
      (by positivity) henergy_cont (fun t _ => henergy_lower t)
    intro t ht
    have hsmall := hT t ((le_max_left _ _).trans ht)
    exact ⟨power t, (hpower t ((le_max_right _ _).trans ht)).trans
      (neg_le_neg (mul_le_mul_of_nonneg_left hsmall.le hr.le)), henergy_deriv t⟩
  rw [hk] at hspeed
  have hvlim : Tendsto velocity atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hspeed
  have hglim : Tendsto (fun t => grad (trajectory t)) atTop (nhds (grad xlim)) :=
    hg.continuousAt.tendsto.comp hxlim
  obtain ⟨Tγ, M, hM⟩ := hγbound
  have hdamping : Tendsto (fun t => γ t • velocity t) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [eventually_ge_atTop Tγ] with t ht
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγnonneg t)] using
        mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg (velocity t))
    · simpa using (tendsto_const_nhds (x := M)).mul hspeed
  -- Test the subgradient inequality in any direction that would separate
  -- the limiting force from the subdifferential at zero.
  have heq : -grad xlim ∈ subdifferential φ 0 := by
    apply (real_subgradient_iff φ 0 (-grad xlim)).mpr
    intro y
    by_contra! hbad
    have hgap : φ y - φ 0 + ⟪y, grad xlim⟫_ℝ < 0 := by
      simp only [sub_zero, inner_neg_right] at hbad
      linarith
    let c := -(φ y - φ 0 + ⟪y, grad xlim⟫_ℝ) / 2
    have hc : 0 < c := by dsimp [c]; linarith
    let bound : ℝ → ℝ := fun t =>
      φ (velocity t + y) - φ (velocity t) + ⟪y, γ t • velocity t + grad (trajectory t)⟫_ℝ
    have hbound : Tendsto bound atTop (nhds (φ y - φ 0 + ⟪y, grad xlim⟫_ℝ)) := by
      have hy : Tendsto (fun t => velocity t + y) atTop (nhds y) := by
        simpa using hvlim.add (tendsto_const_nhds (x := y))
      have hforce : Tendsto (fun t => γ t • velocity t + grad (trajectory t))
          atTop (nhds (grad xlim)) := by simpa using hdamping.add hglim
      exact ((hcont.continuousAt.tendsto.comp hy).sub (hcont.continuousAt.tendsto.comp hvlim)).add
        ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hforce)
    let F : ℝ → ℝ := fun t => -⟪y, velocity t⟫_ℝ
    have hFcont : Continuous F := (continuous_const.inner hv).neg
    have hFlim : Tendsto F atTop (nhds 0) := by
      have hinner : Tendsto (fun v : H => ⟪y, v⟫_ℝ) (nhds 0) (nhds ⟪y, (0 : H)⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto
      simpa [F] using (hinner.comp hvlim).neg
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      (hbound.eventually_lt_const (show φ y - φ 0 + ⟪y, grad xlim⟫_ℝ < -c by dsimp [c]; linarith))
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hFlim.eventually_const_lt (by norm_num : (-1 : ℝ) < 0))
    let U := max (max T S) t0
    have hUT : T ≤ U := (le_max_left T S).trans (le_max_left _ _)
    have hUS : S ≤ U := (le_max_right T S).trans (le_max_left _ _)
    have hU0 : t0 ≤ U := le_max_right _ _
    apply not_deriv_le_neg_on_tail (a := U) hc hFcont
      (fun t ht => (hS t (hUS.trans ht)).le)
    intro t ht
    obtain ⟨p, hp, hdyn⟩ := hdynamics' t (hU0.trans ht)
    have hp_y := (real_subgradient_iff φ (velocity t) p).mp hp (velocity t + y)
    rw [add_sub_cancel_left] at hp_y
    have hacc : -acceleration t = γ t • velocity t + grad (trajectory t) + p := by
      calc
        -acceleration t = -(acceleration t + γ t • velocity t + p + grad (trajectory t)) +
            (γ t • velocity t + grad (trajectory t) + p) := by abel
        _ = _ := by rw [hdyn, neg_zero, zero_add]
    have hFderiv : HasDerivAt F (-⟪y, acceleration t⟫_ℝ) t := by
      simpa [F] using ((hasDerivAt_const t y).inner ℝ (hvelocity_deriv t)).neg
    refine ⟨_, ?_, hFderiv⟩
    rw [← inner_neg_right, hacc, inner_add_right]
    have hcmp : ⟪y, γ t • velocity t + grad (trajectory t)⟫_ℝ + ⟪y, p⟫_ℝ ≤ bound t := by
      dsimp [bound]
      linarith
    exact hcmp.trans (hT t (hUT.trans ht)).le
  have heq_subd : -grad xlim ∈ subd 0 := by simpa only [hsubd 0] using heq
  refine ⟨xlim, hxlim, ⟨-grad xlim, heq_subd, neg_add_cancel _⟩, ?_⟩
  intro hfront
  have hinterior : -grad xlim ∈ interior (subd 0) := by
    by_contra h
    exact hfront ⟨subset_closure heq_subd, h⟩
  obtain ⟨ρ, hρ, hball⟩ := ((interior_and_minkowski_sum (subd 0) ∅ ∅).1 _).mp hinterior
  let a := ρ / 4
  have ha : 0 < a := by positivity
  have hneglim : Tendsto (fun t => -grad (trajectory t)) atTop (nhds (-grad xlim)) := hglim.neg
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hneglim (ρ / 2) (by positivity)
  let S := max T t0
  have hS0 : t0 ≤ S := le_max_right _ _
  have hlocal (t : ℝ) (ht : S ≤ t) :
      Metric.ball (-grad (trajectory t)) (2 * a) ⊆ subdifferential φ 0 := by
    intro q hq
    rw [← hsubd 0]
    apply hball
    change dist q (-grad xlim) < ρ
    have hq' : dist q (-grad (trajectory t)) < 2 * a := hq
    have ht' := hT t ((le_max_left T t0).trans ht)
    have htriangle := dist_triangle q (-grad (trajectory t)) (-grad xlim)
    dsimp [a] at hq'
    linarith
  have hstop (t : ℝ) (ht : S ≤ t) :
      2 * ⟪velocity t, acceleration t⟫_ℝ ≤ -(2 * a * ‖velocity t‖) := by
    obtain ⟨p, hp, hdyn⟩ := hdynamics' t (hS0.trans ht)
    have hfriction := dry_friction_inner_lower ha (hlocal t ht) hp
    have hacc : acceleration t = -(γ t • velocity t) - (p - -grad (trajectory t)) := by
      calc
        acceleration t = (acceleration t + γ t • velocity t + p + grad (trajectory t)) -
            (γ t • velocity t) - (p - -grad (trajectory t)) := by abel
        _ = _ := by rw [hdyn, zero_sub]
    simp only [inner_sub_right, inner_neg_right] at hfriction
    simp only [hacc, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    linarith [mul_nonneg (hγnonneg t) (sq_nonneg ‖velocity t‖)]
  have hzero : ∃ t ≥ S, velocity t = 0 := by
    by_contra! h
    apply not_deriv_le_neg_on_tail (a := S) ha hv.norm (fun t _ => norm_nonneg _)
    intro t ht
    have hn : 0 < ‖velocity t‖ := norm_pos_iff.mpr (h t ht)
    have hsq' := (hvelocity_deriv t).norm_sq.sqrt (pow_ne_zero 2 hn.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at hsq'
    exact ⟨_, (div_le_iff₀ (by positivity)).mpr (by linarith [hstop t ht]), hsq'⟩
  obtain ⟨t1, ht1, hvt1⟩ := hzero
  have hsquare_ant : AntitoneOn (fun t => ‖velocity t‖ ^ 2) (Ici S) :=
    antitoneOn_tail_of_hasDerivAt (hv.norm.pow 2) fun t ht =>
      ⟨_, (hstop t ht).trans (neg_nonpos.mpr (by positivity)), (hvelocity_deriv t).norm_sq⟩
  have hstationary (t : ℝ) (ht : t1 ≤ t) : velocity t = 0 := by
    have h : ‖velocity t‖ ^ 2 ≤ ‖velocity t1‖ ^ 2 := hsquare_ant ht1 (ht1.trans ht) ht
    rw [hvt1, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact norm_eq_zero.mp (by nlinarith only [h])
  have hconstant (t : ℝ) (ht : t1 ≤ t) : trajectory t = trajectory t1 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := trajectory) (f' := velocity) (C := 0)
      (fun u _ => (htrajectory_deriv u).hasDerivWithinAt)
      (fun u hu => by rw [hstationary u hu, norm_zero])
      (convex_Ici t1) self_mem_Ici (show t ∈ Ici t1 from ht)
    exact sub_eq_zero.mp (by simpa using h)
  have hlimit_eq : trajectory t1 = xlim := by
    have hconst : Tendsto trajectory atTop (nhds (trajectory t1)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop t1] with t ht
        exact (hconstant t ht).symm)
    exact tendsto_nhds_unique hconst hxlim
  exact ⟨t1, hS0.trans ht1, fun t ht => (hconstant t ht).trans hlimit_eq⟩

end Attouch2019
