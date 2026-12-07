import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_2
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_7

/-- The objective gap controls the squared distance to a minimizer. -/
private theorem nag_strong_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : ℝ} {f : H → ℝ} (hstrong : IsStronglyConvex μ f) {xStar : H}
    (hmin : IsMinOn f Set.univ xStar) (z : H) :
    μ / 4 * ‖z - xStar‖ ^ 2 ≤ f z - f xStar := by
  let m : H := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • z
  have hconv := hstrong.2.2 (Set.mem_univ xStar) (Set.mem_univ z)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  change f m - μ / 2 * ‖m‖ ^ 2 ≤
    1 / 2 * (f xStar - μ / 2 * ‖xStar‖ ^ 2) +
      1 / 2 * (f z - μ / 2 * ‖z‖ ^ 2) at hconv
  have hnorm : ‖m‖ ^ 2 = (‖xStar‖ ^ 2 + ‖z‖ ^ 2) / 2 - ‖z - xStar‖ ^ 2 / 4 := by
    rw [show m = (1 / 2 : ℝ) • (xStar + z) by dsimp [m]; rw [smul_add]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      norm_sub_sq_real, mul_pow, norm_add_sq_real, real_inner_comm xStar z]
    ring
  rw [hnorm] at hconv
  have hfm : f xStar ≤ f m := hmin (Set.mem_univ _)
  linarith only [hconv, hfm]

/-- The first-order lower model of the quadratically shifted objective. -/
private theorem nag_strong_lower_model {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {f : H → ℝ} {grad : H → H}
    (hstrong : IsStronglyConvex μ f)
    (hgrad : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z) (u v : H) :
    f u + inner ℝ (grad u) (v - u) + μ / 2 * ‖v - u‖ ^ 2 ≤ f v := by
  let q : ℝ → ℝ := fun t =>
    f (u + t • (v - u)) - μ / 2 * ‖u + t • (v - u)‖ ^ 2
  have hq : ConvexOn ℝ Set.univ q := by
    simpa only [q, AffineMap.coe_lineMap, Set.preimage_univ, Function.comp_apply,
      AffineMap.lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_comm] using
      hstrong.2.comp_affineMap (AffineMap.lineMap u v)
  have hlineF : HasFDerivAt (fun t : ℝ => u + t • (v - u))
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v - u)) 0 := by
    fun_prop
  have hline : HasDerivAt (fun t : ℝ => u + t • (v - u)) (v - u) 0 := by
    simpa using hlineF.hasDerivAt
  have hcompose : HasDerivAt (fun t : ℝ => f (u + t • (v - u)))
      (inner ℝ (grad u) (v - u)) 0 := by
    have hu : HasFDerivAt f (innerSL ℝ (grad u)) (u + (0 : ℝ) • (v - u)) := by
      simpa using hgrad u
    convert (hu.comp 0 hlineF).hasDerivAt using 1
    simp
  have hqderiv : HasDerivAt q
      (inner ℝ (grad u) (v - u) - μ * inner ℝ u (v - u)) 0 := by
    convert hcompose.sub (hline.norm_sq.const_mul (μ / 2)) using 1
    simp
    ring
  have hslope := hq.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hqderiv
  simp [q, slope] at hslope
  have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (v - u) + ‖v - u‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 = ‖u + (v - u)‖ ^ 2 := by rw [add_sub_cancel]
      _ = _ := norm_add_sq_real _ _
  rw [hnorm] at hslope
  linarith only [hslope]

/-- At equal curvature bounds the gradient step reaches the minimizer. -/
private theorem nag_equal_curvature_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {f : H → ℝ} {grad : H → H} {xStar : H}
    (hstrong : IsStronglyConvex L f)
    (hgrad : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hlip : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (u : H) : u - L⁻¹ • grad u = xStar := by
  have hL := hstrong.1
  have hlocal : IsLocalMin f xStar := by
    exact Filter.Eventually.of_forall (fun z => hmin (Set.mem_univ z))
  have hzero := hlocal.hasFDerivAt_eq_zero (hgrad xStar)
  have hgradZero : grad xStar = 0 := by
    have hself := congrArg (fun g : H →L[ℝ] ℝ => g (grad xStar)) hzero
    simpa using hself
  let d := u - xStar
  have hnorm : ‖grad u‖ ≤ L * ‖d‖ := by
    simpa [d, dist_eq_norm_sub, Real.coe_toNNReal L hL.le, hgradZero] using
      hlip.dist_le_mul u xStar
  have hlower := nag_strong_lower_model hstrong hgrad xStar u
  have hupper := nag_strong_lower_model hstrong hgrad u xStar
  rw [hgradZero, inner_zero_left] at hlower
  rw [show xStar - u = -d by dsimp [d]; abel, inner_neg_right, norm_neg] at hupper
  have hinner : L * ‖d‖ ^ 2 ≤ inner ℝ (grad u) d := by
    change f xStar + 0 + L / 2 * ‖d‖ ^ 2 ≤ f u at hlower
    linarith only [hlower, hupper]
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ L * ‖d‖)).mpr hnorm
  have hvanish : ‖grad u - L • d‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hL.le]
    nlinarith only [hsquare, mul_le_mul_of_nonneg_left hinner hL.le]
  have hgradEq : grad u = L • d := by
    have hz : ‖grad u - L • d‖ = 0 := by
      nlinarith [norm_nonneg (grad u - L • d)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  rw [hgradEq, smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  dsimp [d]
  abel

/-- The positive part of the gradient correction on one geometric scale. -/
private noncomputable def nagRamp (n : ℕ) (u : ℝ) : ℝ :=
  max 0 (min ((1 / 60 : ℝ) ^ n) (118 * u - (39 / 20) * (1 / 60 : ℝ) ^ n))

private noncomputable def nagEnvelope (u : ℝ) : ℝ := ⨆ n : ℕ, nagRamp n u

private theorem nagRamp_nonneg (n : ℕ) (u : ℝ) : 0 ≤ nagRamp n u := le_max_left _ _

private theorem nagRamp_le (n : ℕ) (u : ℝ) : nagRamp n u ≤ max 0 (118 * u) := by
  unfold nagRamp
  apply max_le_max le_rfl
  exact min_le_right _ _ |>.trans
    (sub_le_self _ (by positivity))

private theorem nagEnvelope_bdd (u : ℝ) : BddAbove (Set.range (fun n => nagRamp n u)) :=
  ⟨max 0 (118 * u), Set.forall_mem_range.mpr fun n => nagRamp_le n u⟩

private theorem nagEnvelope_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : nagEnvelope u = 0 := by
  apply le_antisymm
  · exact ciSup_le fun n => (nagRamp_le n u).trans (max_eq_left (by linarith)).le
  · exact (nagRamp_nonneg 0 u).trans (le_ciSup (nagEnvelope_bdd u) 0)

private theorem nagEnvelope_monotone : Monotone nagEnvelope := by
  intro u v huv
  apply ciSup_le
  intro n
  apply le_trans _ (le_ciSup (nagEnvelope_bdd v) n)
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

private theorem nagEnvelope_increment {u v : ℝ} (huv : u ≤ v) :
    nagEnvelope v ≤ nagEnvelope u + 118 * (v - u) := by
  apply ciSup_le
  intro n
  have hd : 0 ≤ 118 * (v - u) := by linarith
  have h := le_ciSup (nagEnvelope_bdd u) n
  refine le_trans ?_ (add_le_add_left h _)
  unfold nagRamp
  conv_rhs => rw [add_comm]
  rw [add_max, add_min]
  apply max_le_max (by linarith)
  exact min_le_min (by linarith) (by linarith)

private theorem nagEnvelope_on_plateau (n : ℕ) {u : ℝ}
    (hu : (1 / 40 : ℝ) * (1 / 60 : ℝ) ^ n ≤ u) (hu' : u ≤ (1 / 60 : ℝ) ^ n) :
    nagEnvelope u = (1 / 60 : ℝ) ^ n := by
  have hp : 0 ≤ (1 / 60 : ℝ) ^ n := by positivity
  apply le_antisymm
  · apply ciSup_le
    intro m
    unfold nagRamp
    apply max_le hp
    by_cases hnm : n ≤ m
    · exact (min_le_left _ _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm)
    · apply (min_le_right _ _).trans
      have hs : (1 / 60 : ℝ) ^ n * 60 ≤ (1 / 60 : ℝ) ^ m := by
        have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 60)
          (by norm_num) (show m + 1 ≤ n by omega)
        rw [pow_succ] at h
        linarith
      linarith
  · have hr : (1 / 60 : ℝ) ^ n ≤ nagRamp n u := by
      exact le_max_of_le_right (le_min le_rfl (by linarith))
    exact hr.trans (le_ciSup (nagEnvelope_bdd u) n)

private noncomputable def nagCorrection (u : ℝ) : ℝ := nagEnvelope u - nagEnvelope (-u)

private theorem nagCorrection_increment {u v : ℝ} (huv : u ≤ v) :
    0 ≤ nagCorrection v - nagCorrection u ∧
      nagCorrection v - nagCorrection u ≤ 118 * (v - u) := by
  have h₁ := nagEnvelope_monotone huv
  have h₂ := nagEnvelope_monotone (neg_le_neg huv)
  unfold nagCorrection
  constructor
  · linarith
  rcases le_or_gt 0 u with hu | hu
  · rw [nagEnvelope_zero_of_nonpos (by linarith : -v ≤ 0),
        nagEnvelope_zero_of_nonpos (by linarith : -u ≤ 0)]
    linarith [nagEnvelope_increment huv]
  rcases le_or_gt v 0 with hv | hv
  · rw [nagEnvelope_zero_of_nonpos hv, nagEnvelope_zero_of_nonpos hu.le]
    linarith [nagEnvelope_increment (neg_le_neg huv)]
  rw [nagEnvelope_zero_of_nonpos (by linarith : -v ≤ 0), nagEnvelope_zero_of_nonpos hu.le]
  have hzero := nagEnvelope_zero_of_nonpos (le_refl (0 : ℝ))
  linarith [nagEnvelope_increment hv.le, nagEnvelope_increment (by linarith : 0 ≤ -u)]

private noncomputable def nagCounterGradient (u : ℝ) : ℝ :=
  (81 / 2500) * (u + (11 / 118) * nagCorrection u)

private theorem nagCounterGradient_increment {u v : ℝ} (huv : u ≤ v) :
    (81 / 2500 : ℝ) * (v - u) ≤ nagCounterGradient v - nagCounterGradient u ∧
      nagCounterGradient v - nagCounterGradient u ≤ v - u := by
  obtain ⟨h₁, h₂⟩ := nagCorrection_increment huv
  unfold nagCounterGradient
  constructor <;> linarith

private theorem nagCounterGradient_lipschitz : LipschitzWith 1 nagCounterGradient := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total u v with huv | hvu
  · obtain ⟨h₁, h₂⟩ := nagCounterGradient_increment huv
    rw [abs_of_nonpos (by linarith : nagCounterGradient u - nagCounterGradient v ≤ 0),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith
  · obtain ⟨h₁, h₂⟩ := nagCounterGradient_increment hvu
    rw [abs_of_nonneg (by linarith : 0 ≤ nagCounterGradient u - nagCounterGradient v),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact h₂

private noncomputable def nagCounterObjective (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, nagCounterGradient t

private theorem nagCounterObjective_deriv (u : ℝ) :
    HasDerivAt nagCounterObjective (nagCounterGradient u) u := by
  have hg := nagCounterGradient_lipschitz.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem nagCounterObjective_fderiv (u : ℝ) :
    HasFDerivAt nagCounterObjective (innerSL ℝ (nagCounterGradient u)) u := by
  rw [hasFDerivAt_iff_hasDerivAt]
  change HasDerivAt nagCounterObjective (1 * nagCounterGradient u) u
  simpa only [one_mul] using nagCounterObjective_deriv u

private theorem nagCounterObjective_convex {a : ℝ} (ha : a ≤ 81 / 2500) :
    ConvexOn ℝ Set.univ (fun u => nagCounterObjective u - a / 2 * u ^ 2) := by
  have hd (u : ℝ) : HasDerivAt (fun t => nagCounterObjective t - a / 2 * t ^ 2)
      (nagCounterGradient u - a * u) u := by
    convert (nagCounterObjective_deriv u).sub (((hasDerivAt_id u).pow 2).const_mul (a / 2))
      using 1 <;> simp <;> ring
  apply MonotoneOn.convexOn_of_deriv convex_univ
  · exact (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn
  · exact fun u _ => (hd u).differentiableAt.differentiableWithinAt
  · intro u _ v _ huv
    rw [(hd u).deriv, (hd v).deriv]
    have hh := (nagCounterGradient_increment huv).1
    linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr huv)]

private theorem nagCounterObjective_strong :
    IsStronglyConvex (81 / 2500) nagCounterObjective := by
  refine ⟨by norm_num, ?_⟩
  simpa [Real.norm_eq_abs, sq_abs] using nagCounterObjective_convex (a := 81 / 2500) le_rfl

private theorem nagCounterObjective_min :
    IsMinOn nagCounterObjective Set.univ 0 := by
  have hc : ConvexOn ℝ Set.univ nagCounterObjective := by
    simpa using nagCounterObjective_convex (a := 0) (by norm_num)
  have hg : nagCounterGradient 0 = 0 := by simp [nagCounterGradient, nagCorrection]
  have hd : HasDerivAt nagCounterObjective 0 0 := by
    simpa only [hg] using nagCounterObjective_deriv 0
  intro u _
  rcases lt_trichotomy 0 u with hu | rfl | hu
  · have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ u) hu hd
    have h' : 0 ≤ (nagCounterObjective u - nagCounterObjective 0) / u := by
      simpa [slope, div_eq_mul_inv, mul_comm] using h
    simpa using (le_div_iff₀ hu).mp h'
  · exact show nagCounterObjective 0 ≤ nagCounterObjective 0 from le_rfl
  · have h := hc.slope_le_of_hasDerivAt (Set.mem_univ u) (Set.mem_univ 0) hu hd
    have h' : (nagCounterObjective 0 - nagCounterObjective u) / (0 - u) ≤ 0 := by
      simpa [slope, div_eq_mul_inv, mul_comm] using h
    simpa using (div_le_iff₀ (sub_pos.mpr hu)).mp h'

private theorem nagCounterGradient_neg (u : ℝ) :
    nagCounterGradient (-u) = -nagCounterGradient u := by
  unfold nagCounterGradient nagCorrection
  rw [neg_neg]
  ring

private theorem nagCounterGradient_scaled (n j : ℕ) {u : ℝ}
    (hu : (1 / 40 : ℝ) * (1 / 60 : ℝ) ^ j ≤ -u)
    (hu' : -u ≤ (1 / 60 : ℝ) ^ j) :
    nagCounterGradient ((-(1 / 60) : ℝ) ^ n * u) =
      (-(1 / 60) : ℝ) ^ n * ((81 / 2500) * (u - (11 / 118) * (1 / 60 : ℝ) ^ j)) := by
  set b : ℝ := 1 / 60
  have hb : 0 < b := by norm_num [b]
  have hu0 : u ≤ 0 := by
    have : 0 ≤ (1 / 40 : ℝ) * b ^ j := by positivity
    linarith
  have he : nagEnvelope (-(b ^ n * u)) = b ^ (n + j) := by
    apply nagEnvelope_on_plateau
    · rw [pow_add]
      convert mul_le_mul_of_nonneg_left hu (pow_nonneg hb.le n) using 1 <;> ring
    · rw [pow_add]
      convert mul_le_mul_of_nonneg_left hu' (pow_nonneg hb.le n) using 1 <;> ring
  have hg : nagCounterGradient (b ^ n * u) =
      b ^ n * ((81 / 2500) * (u - (11 / 118) * b ^ j)) := by
    unfold nagCounterGradient nagCorrection
    rw [nagEnvelope_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hb.le n) hu0),
      he, pow_add]
    ring
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow, hg]
  · rw [hn.neg_pow, neg_mul, nagCounterGradient_neg, hg, neg_mul]

/-- Numerators and common denominator of the rational orbit under the affine branch steps. -/
private def nagOrbitData : ℕ → ℤ × ℤ × ℤ
  | 0 =>
      (330764685451030692313524723902530713475024496207112860447187274170056740909787838099,
       3468395792078737326644307929857804044744455877076263022190351336670056740909787838099,
       5285010017184269916092356219211459668933822008051621681667660929733335947941360445062)
  | i + 1 =>
      let u := (nagOrbitData i).1
      let v := (nagOrbitData i).2.1
      let d := (nagOrbitData i).2.2
      (29028000 * u - 11901480 * v + (if i < 23 then 53460 else 891) * d,
        17700000 * u, 17700000 * d)

private theorem nagOrbitData_den_pos (i : ℕ) : 0 < (nagOrbitData i).2.2 := by
  induction i with
  | zero => norm_num [nagOrbitData]
  | succ i ih => exact mul_pos (by norm_num) ih

private noncomputable def nagOrbit (i : ℕ) : ℝ × ℝ :=
  (((nagOrbitData i).1 : ℝ) / (nagOrbitData i).2.2,
   ((nagOrbitData i).2.1 : ℝ) / (nagOrbitData i).2.2)

private theorem nagOrbit_step (i : ℕ) :
    nagOrbit (i + 1) =
      ((41 / 50 : ℝ) * (2 * (nagOrbit i).1 - (41 / 50) * (nagOrbit i).2) +
        (81 / 2500) * (11 / 118) * (if i < 23 then 1 else 1 / 60), (nagOrbit i).1) := by
  have hd : (0 : ℝ) < (nagOrbitData i).2.2 := by exact_mod_cast nagOrbitData_den_pos i
  have hh := hd.ne'
  simp only [nagOrbit, nagOrbitData, Prod.mk.injEq, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat]
  split_ifs <;> push_cast <;> constructor <;> field_simp [hh] <;> ring

private def nagOrbitExtrapNumer (i : ℕ) : ℤ :=
  -100 * (nagOrbitData i).1 + 41 * (nagOrbitData i).2.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem nagOrbitData_on_plateau (i : ℕ) (hi : i < 25) :
    let num := nagOrbitExtrapNumer i
    let den := 59 * (nagOrbitData i).2.2
    let scale : ℤ := if i < 23 then 1 else 60
    den ≤ 40 * scale * num ∧ scale * num ≤ den := by
  interval_cases i <;> decide

private theorem nagOrbit_on_plateau (i : ℕ) (hi : i < 25) :
    let w := -(100 / 59 * (nagOrbit i).1 - 41 / 59 * (nagOrbit i).2)
    let b := (1 / 60 : ℝ) ^ (if i < 23 then (0 : ℕ) else 1)
    1 / 40 * b ≤ w ∧ w ≤ b := by
  have h := nagOrbitData_on_plateau i hi
  dsimp only at h ⊢
  have hd : (0 : ℝ) < (nagOrbitData i).2.2 := by exact_mod_cast nagOrbitData_den_pos i
  change
    (1 / 40 : ℝ) * (1 / 60 : ℝ) ^ (if i < 23 then (0 : ℕ) else 1) ≤
      -(100 / 59 * (((nagOrbitData i).1 : ℝ) / (nagOrbitData i).2.2) -
        41 / 59 * (((nagOrbitData i).2.1 : ℝ) / (nagOrbitData i).2.2)) ∧
    -(100 / 59 * (((nagOrbitData i).1 : ℝ) / (nagOrbitData i).2.2) -
        41 / 59 * (((nagOrbitData i).2.1 : ℝ) / (nagOrbitData i).2.2)) ≤
      (1 / 60 : ℝ) ^ (if i < 23 then (0 : ℕ) else 1)
  have h1 : ((59 * (nagOrbitData i).2.2 : ℤ) : ℝ) ≤
      ((40 * (if i < 23 then 1 else 60) * nagOrbitExtrapNumer i : ℤ) : ℝ) := by
    exact_mod_cast h.1
  have h2 : (((if i < 23 then 1 else 60) * nagOrbitExtrapNumer i : ℤ) : ℝ) ≤
      ((59 * (nagOrbitData i).2.2 : ℤ) : ℝ) := by
    exact_mod_cast h.2
  simp only [nagOrbitExtrapNumer, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] at h1 h2
  rw [show -(100 / 59 * (((nagOrbitData i).1 : ℝ) / (nagOrbitData i).2.2) -
      41 / 59 * (((nagOrbitData i).2.1 : ℝ) / (nagOrbitData i).2.2)) =
        (-(100 : ℝ) * (nagOrbitData i).1 + 41 * (nagOrbitData i).2.1) /
          (59 * (nagOrbitData i).2.2) by ring]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    split_ifs at h1 ⊢ <;> push_cast at h1 <;> norm_num at h1 ⊢ <;> linarith
  · apply (div_le_iff₀ (by positivity)).mpr
    split_ifs at h2 ⊢ <;> push_cast at h2 <;> norm_num at h2 ⊢ <;> linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem nagOrbit_closes :
    nagOrbit 25 = ((-(1 / 60) : ℝ) * (nagOrbit 0).1, (-(1 / 60) : ℝ) * (nagOrbit 0).2) := by
  generalize hA : nagOrbitData 25 = A
  generalize hB : nagOrbitData 0 = B
  have hnA : (0 : ℝ) < (A.2.2 : ℝ) := by
    rw [← hA]
    exact_mod_cast nagOrbitData_den_pos 25
  have hnB : (0 : ℝ) < (B.2.2 : ℝ) := by
    rw [← hB]
    exact_mod_cast nagOrbitData_den_pos 0
  have hz : 60 * A.1 * B.2.2 = -B.1 * A.2.2 ∧
      60 * A.2.1 * B.2.2 = -B.2.1 * A.2.2 := by
    rw [← hA, ← hB]
    decide
  have hz1 : (60 : ℝ) * A.1 * B.2.2 = -(B.1 : ℝ) * A.2.2 := by exact_mod_cast hz.1
  have hz2 : (60 : ℝ) * A.2.1 * B.2.2 = -(B.2.1 : ℝ) * A.2.2 := by exact_mod_cast hz.2
  simp only [nagOrbit, hA, hB, Prod.mk.injEq]
  constructor <;> field_simp [hnA.ne', hnB.ne'] <;> linarith

private noncomputable def nagCounterStep (state : ℝ × ℝ) : ℝ × ℝ :=
  let w := state.1 + (41 / 59) * (state.1 - state.2)
  (w - nagCounterGradient w, state.1)

private theorem nagCounterStep_on_orbit (n i : ℕ) (hi : i < 25) :
    nagCounterStep ((-(1 / 60) : ℝ) ^ n * (nagOrbit i).1,
        (-(1 / 60) : ℝ) ^ n * (nagOrbit i).2) =
      ((-(1 / 60) : ℝ) ^ n * (nagOrbit (i + 1)).1,
        (-(1 / 60) : ℝ) ^ n * (nagOrbit (i + 1)).2) := by
  let w : ℝ := 100 / 59 * (nagOrbit i).1 - 41 / 59 * (nagOrbit i).2
  have hw := nagOrbit_on_plateau i hi
  change 1 / 40 * (1 / 60 : ℝ) ^ (if i < 23 then (0 : ℕ) else 1) ≤ -w ∧
    -w ≤ (1 / 60 : ℝ) ^ (if i < 23 then (0 : ℕ) else 1) at hw
  have hg := nagCounterGradient_scaled n (if i < 23 then 0 else 1) hw.1 hw.2
  unfold nagCounterStep
  dsimp only
  rw [show (-(1 / 60) : ℝ) ^ n * (nagOrbit i).1 +
        41 / 59 * ((-(1 / 60) : ℝ) ^ n * (nagOrbit i).1 -
          (-(1 / 60) : ℝ) ^ n * (nagOrbit i).2) =
      (-(1 / 60) : ℝ) ^ n * w by dsimp only [w]; ring]
  rw [hg, nagOrbit_step i]
  apply Prod.ext
  · dsimp only [w]
    split_ifs <;> norm_num <;> ring
  · rfl

private noncomputable def nagCounterState : ℕ → ℝ × ℝ
  | 0 => nagOrbit 0
  | k + 1 => nagCounterStep (nagCounterState k)

private theorem nagCounterState_on_block (n i : ℕ) (hi : i ≤ 25) :
    nagCounterState (25 * n + i) =
      ((-(1 / 60) : ℝ) ^ n * (nagOrbit i).1,
        (-(1 / 60) : ℝ) ^ n * (nagOrbit i).2) := by
  have withinBlock (n : ℕ)
      (hstart : nagCounterState (25 * n + 0) =
        ((-(1 / 60) : ℝ) ^ n * (nagOrbit 0).1, (-(1 / 60) : ℝ) ^ n * (nagOrbit 0).2))
      (j : ℕ) (hj : j ≤ 25) : nagCounterState (25 * n + j) =
        ((-(1 / 60) : ℝ) ^ n * (nagOrbit j).1, (-(1 / 60) : ℝ) ^ n * (nagOrbit j).2) := by
    induction j with
    | zero => exact hstart
    | succ i ih =>
        change nagCounterStep (nagCounterState (25 * n + i)) = _
        rw [ih (by omega)]
        exact nagCounterStep_on_orbit n i (by omega)
  apply withinBlock n _ i hi
  induction n with
  | zero => simp [nagCounterState]
  | succ n ih =>
      rw [show 25 * (n + 1) + 0 = 25 * n + 25 by omega, withinBlock n ih 25 le_rfl,
        nagOrbit_closes, pow_succ]
      apply Prod.ext <;> dsimp only <;> ring

private noncomputable def nagCounterX : ℕ → ℝ
  | 0 => (nagOrbit 0).2
  | k + 1 => (nagCounterState k).1

private noncomputable def nagCounterY (k : ℕ) : ℝ :=
  nagCounterX k + (41 / 59) * (nagCounterX k - nagCounterX (k - 1))

private theorem nagCounterX_from_state (k : ℕ) : nagCounterX k = (nagCounterState k).2 := by
  cases k <;> rfl

private theorem nagCounterRecurrence :
    IsStronglyConvexNAG (41 / 59) 1 nagCounterObjective nagCounterX nagCounterY := by
  have hgradient : gradient nagCounterObjective = nagCounterGradient := by
    funext u
    exact (hasGradientAt_iff_hasFDerivAt.mpr (nagCounterObjective_fderiv u)).gradient
  refine ⟨one_ne_zero, fun k hk => ⟨(nagCounterObjective_fderiv _).differentiableAt, ?_, ?_⟩⟩
  · rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [nagCounterY, hgradient, inv_one, one_smul, Nat.succ_sub_one]
    change (nagCounterStep (nagCounterState i)).1 =
      (nagCounterState i).1 + 41 / 59 * ((nagCounterState i).1 - nagCounterX i) -
        nagCounterGradient ((nagCounterState i).1 + 41 / 59 * ((nagCounterState i).1 - nagCounterX i))
    rw [nagCounterX_from_state]
    rfl

private theorem nagCounter_displacement :
    ¬ Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖nagCounterX k - nagCounterX (k - 1)‖ ^ 2)
      (fun k => (41 / 59 : ℝ) ^ k) := by
  let a : ℝ := (1 / 60) ^ 2
  let b : ℝ := (41 / 59) ^ 25
  let d : ℝ := (nagOrbit 0).1 - (nagOrbit 0).2
  have hd : d ≠ 0 := by norm_num [d, nagOrbit, nagOrbitData, sub_eq_zero]
  have hsq : 0 < d ^ 2 := sq_pos_of_ne_zero hd
  have ha : 0 < a := by norm_num [a]
  have hb : 0 ≤ b / a := by norm_num [a, b]
  have hba : b / a < 1 := by norm_num [a, b]
  have hdisp (n : ℕ) :
      ‖nagCounterX (25 * n + 1) - nagCounterX (25 * n + 1 - 1)‖ ^ 2 = a ^ n * d ^ 2 := by
    have h := nagCounterState_on_block n 0 (by omega)
    rw [Nat.add_sub_cancel, nagCounterX_from_state (25 * n)]
    change ‖(nagCounterState (25 * n)).1 - (nagCounterState (25 * n)).2‖ ^ 2 = _
    rw [← Nat.add_zero (25 * n), h, Real.norm_eq_abs, sq_abs]
    change ((-(1 / 60) : ℝ) ^ n * (nagOrbit 0).1 -
      (-(1 / 60) : ℝ) ^ n * (nagOrbit 0).2) ^ 2 = a ^ n * d ^ 2
    calc
      _ = (((-(1 / 60) : ℝ) ^ n) ^ 2) * d ^ 2 := by dsimp [d]; ring
      _ = _ := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul, neg_sq]
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  have hev : ∀ᶠ n : ℕ in Filter.atTop, d ^ 2 ≤ (C * (41 / 59)) * (b / a) ^ n := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have h := hN (25 * n + 1) (by omega)
    change ‖‖nagCounterX (25 * n + 1) - nagCounterX (25 * n + 1 - 1)‖ ^ 2‖ ≤
      C * ‖(41 / 59 : ℝ) ^ (25 * n + 1)‖ at h
    rw [hdisp, Real.norm_of_nonneg (show 0 ≤ a ^ n * d ^ 2 by positivity),
      Real.norm_of_nonneg (by positivity : 0 ≤ (41 / 59 : ℝ) ^ (25 * n + 1))] at h
    rw [show (41 / 59 : ℝ) ^ (25 * n + 1) = b ^ n * (41 / 59) by
      rw [pow_succ, pow_mul]] at h
    change a ^ n * d ^ 2 ≤ C * (b ^ n * (41 / 59)) at h
    rw [div_pow, show (C * (41 / 59 : ℝ)) * (b ^ n / a ^ n) =
      (C * (b ^ n * (41 / 59))) / a ^ n by ring]
    exact (le_div_iff₀ (pow_pos ha n)).mpr (by simpa only [mul_comm (d ^ 2)] using h)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hba).const_mul (C * (41 / 59))
  rw [mul_zero] at hlim
  exact hsq.not_ge (ge_of_tendsto hlim hev)

/-- At equal curvature bounds the objective reaches its minimum after the first update. -/
private theorem nag_objective_rate_equal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {f : H → ℝ} {grad : H → H}
    {x y : ℕ → H} {xStar : H} (hstrong : IsStronglyConvex L f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (hNAG : IsStronglyConvexNAG 0 L f x y) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (x k) - f xStar) (fun k => (0 : ℝ) ^ k) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hcanonical : gradient f = grad := by
    funext z
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hgrad_is_gradient z)).gradient
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hstep := ((hNAG.2 j (by omega)).2.2)
  rw [hcanonical, nag_equal_curvature_step hstrong hgrad_is_gradient hgrad hmin] at hstep
  simp [hstep]

/-- A geometric bound on the objective gap implies the same bound on squared increments. -/
private theorem nag_displacement_rate_of_objective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ β : ℝ} {f : H → ℝ} {x : ℕ → H} {xStar : H}
    (hstrong : IsStronglyConvex μ f) (hmin : IsMinOn f Set.univ xStar) (hβ : 0 ≤ β)
    (hobj : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (x k) - f xStar) (fun k => β ^ k)) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖ ^ 2)
      (fun k => β ^ k) := by
  obtain ⟨C, hC⟩ := hobj.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  have hμ : 0 < μ := hstrong.1
  have hdist (k : ℕ) (hk : N ≤ k) : ‖x k - xStar‖ ^ 2 ≤ (4 / μ * C) * β ^ k := by
    have hgap : 0 ≤ f (x k) - f xStar := sub_nonneg.mpr (hmin (Set.mem_univ _))
    have hh := hN k hk
    change ‖f (x k) - f xStar‖ ≤ C * ‖β ^ k‖ at hh
    rw [Real.norm_of_nonneg hgap, Real.norm_of_nonneg (pow_nonneg hβ _)] at hh
    have hstrongGap := nag_strong_gap hstrong hmin (x k)
    have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4 / μ by positivity)
    have h1 : ‖x k - xStar‖ ^ 2 ≤ (4 / μ) * (f (x k) - f xStar) := by
      apply (le_of_mul_le_mul_right ?_ hμ)
      calc
        ‖x k - xStar‖ ^ 2 * μ ≤ 4 * (f (x k) - f xStar) := by
          linarith only [hstrongGap]
        _ = ((4 / μ) * (f (x k) - f xStar)) * μ := by
          field_simp
    exact h1.trans (by simpa [mul_assoc] using hscaled)
  have hstep (k : ℕ) : ‖x k - x (k - 1)‖ ^ 2 ≤
      2 * ‖x k - xStar‖ ^ 2 + 2 * ‖x (k - 1) - xStar‖ ^ 2 := by
    have ht := norm_sub_le (x k - xStar) (x (k - 1) - xStar)
    rw [sub_sub_sub_cancel_right] at ht
    have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ht
    nlinarith only [hsq, sq_nonneg (‖x k - xStar‖ - ‖x (k - 1) - xStar‖)]
  by_cases hz : β = 0
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Filter.eventually_ge_atTop (N + 2)] with k hk
    have hnow := hdist k (by omega)
    have hprev := hdist (k - 1) (by omega)
    rw [hz, zero_pow (by omega : k ≠ 0), mul_zero] at hnow
    rw [hz, zero_pow (by omega : k - 1 ≠ 0), mul_zero] at hprev
    rw [Real.norm_of_nonneg (sq_nonneg _), zero_mul]
    linarith only [hstep k, hnow, hprev]
  · refine Asymptotics.IsBigO.of_bound (2 * (4 / μ * C) * (1 + β⁻¹)) ?_
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with k hk
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    have hpow : β ^ (k - 1) = β ^ k * β⁻¹ := by
      conv_rhs => rw [← hk', pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hz, mul_one]
    have hnow := hdist k (by omega)
    have hprev := hdist (k - 1) (by omega)
    rw [hpow] at hprev
    change ‖‖x k - x (k - 1)‖ ^ 2‖ ≤ _ * ‖β ^ k‖
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg hβ _)]
    linarith only [hstep k, hnow, hprev]

/-- The Nesterov recurrence admits a strongly convex example violating both cited rates. -/
theorem strongly_convex_nag_rate :
    ∃ (μ L : ℝ) (f : ℝ → ℝ) (grad : ℝ → ℝ) (x y : ℕ → ℝ) (xStar : ℝ),
      let β := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
      0 < μ ∧ μ ≤ L ∧ ConvexOn ℝ Set.univ f ∧ IsStronglyConvex μ f ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z) ∧ LipschitzWith L.toNNReal grad ∧
      IsMinOn f Set.univ xStar ∧ IsStronglyConvexNAG β L f x y ∧
      (¬ Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (x k) - f xStar) (fun k => β ^ k)) ∧
      (¬ Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖ ^ 2) (fun k => β ^ k)) := by
  have hs : Real.sqrt (81 / 2500 : ℝ) = 9 / 50 := by
    rw [show (81 / 2500 : ℝ) = (9 / 50) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ : (Real.sqrt 1 - Real.sqrt (81 / 2500)) /
      (Real.sqrt 1 + Real.sqrt (81 / 2500)) = (41 / 59 : ℝ) := by norm_num [hs]
  have hc : ConvexOn ℝ Set.univ nagCounterObjective := by
    simpa using nagCounterObjective_convex (a := 0) (by norm_num)
  refine ⟨81 / 2500, 1, nagCounterObjective, nagCounterGradient, nagCounterX, nagCounterY, 0, ?_⟩
  dsimp only
  rw [hβ]
  refine ⟨by norm_num, by norm_num, hc, nagCounterObjective_strong, nagCounterObjective_fderiv,
    ?_, nagCounterObjective_min, nagCounterRecurrence, ?_, nagCounter_displacement⟩
  · simpa using nagCounterGradient_lipschitz
  · exact fun hgap => nagCounter_displacement
      (nag_displacement_rate_of_objective nagCounterObjective_strong nagCounterObjective_min
        (by norm_num) hgap)
