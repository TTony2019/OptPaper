import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.lem_1

/- The purely topological last step of Proposition 4.  Keeping it separate
   leaves the differential-inequality argument to establish the two strict
   tail excursions. -/
theorem weak_damping_endpoint_hits_of_tail_excursions
    {a b : ℝ} (hab : a < b) (x : ℝ → ℝ) (hx : Continuous x)
    (hlower : ∀ T : ℝ, ∃ t ≥ T, x t < a)
    (hupper : ∀ T : ℝ, ∃ t ≥ T, b < x t) :
    (∀ T, ∃ ta ≥ T, x ta = a) ∧ (∀ T, ∃ tb ≥ T, x tb = b) := by
  constructor
  · intro T
    rcases hlower T with ⟨s, hTs, hs⟩
    rcases hupper s with ⟨u, hsu, hu⟩
    have ha : a ∈ Set.Icc (x s) (x u) := by
      constructor <;> linarith
    rcases intermediate_value_Icc hsu hx.continuousOn ha with ⟨ta, hta, hxa⟩
    exact ⟨ta, le_trans hTs hta.1, hxa⟩
  · intro T
    rcases hlower T with ⟨s, hTs, hs⟩
    rcases hupper s with ⟨u, hsu, hu⟩
    have hb : b ∈ Set.Icc (x s) (x u) := by
      constructor <;> linarith
    rcases intermediate_value_Icc hsu hx.continuousOn hb with ⟨tb, htb, hxb⟩
    exact ⟨tb, le_trans hTs htb.1, hxb⟩

/- A time translation puts the differential inequality from Lemma 1 into its
   zero-based form. -/
theorem weak_damping_diverges_of_dd_lower (x : ℝ → ℝ) (t0 : ℝ)
    (hx : ContDiff ℝ 2 x) (hxdot : 0 < deriv x t0)
    (hdd : ∀ t, t0 ≤ t → -(deriv x t)^2 ≤ deriv (deriv x) t) :
    Filter.Tendsto x Filter.atTop Filter.atTop := by
  let y : ℝ → ℝ := fun s => x (s + t0)
  have hshift : ContDiff ℝ 2 (fun s : ℝ => s + t0) :=
    contDiff_id.add contDiff_const
  have hy : ContDiff ℝ 2 y := by
    simpa only [y] using hx.comp hshift
  have hyd : ∀ s : ℝ, deriv y s = deriv x (s + t0) := by
    intro s
    have hs : HasDerivAt (fun r : ℝ => r + t0) 1 s := by
      simpa using (hasDerivAt_id s).add_const t0
    have hxs : HasDerivAt x (deriv x (s + t0)) (s + t0) :=
      (hx.differentiable (by norm_num)).differentiableAt.hasDerivAt
    simpa only [y, mul_one] using (hxs.comp s hs).deriv
  have hydd : ∀ s : ℝ, deriv (deriv y) s = deriv (deriv x) (s + t0) := by
    intro s
    have hs : HasDerivAt (fun r : ℝ => r + t0) 1 s := by
      simpa using (hasDerivAt_id s).add_const t0
    have hxs : HasDerivAt (deriv x) (deriv (deriv x) (s + t0)) (s + t0) :=
      hx.differentiable_deriv_two.differentiableAt.hasDerivAt
    rw [show deriv y = fun r => deriv x (r + t0) from funext hyd]
    simpa only [mul_one] using (hxs.comp s hs).deriv
  have hy0 : 0 < deriv y 0 := by
    rw [hyd]
    simpa using hxdot
  have hydd_lower : ∀ s : ℝ, 0 ≤ s → -(deriv y s)^2 ≤ deriv (deriv y) s := by
    intro s hs
    rw [hyd, hydd]
    exact hdd (s + t0) (by linarith)
  have hset : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  have hd : Set.EqOn (derivWithin y (Set.Ici 0)) (deriv y) (Set.Ici 0) := by
    intro s hs
    exact ((hy.differentiable (by norm_num) s).hasDerivAt.hasDerivWithinAt).derivWithin
      (hset s hs)
  have hddWithin (s : ℝ) (hs : s ∈ Set.Ici (0 : ℝ)) :
      derivWithin (derivWithin y (Set.Ici 0)) (Set.Ici 0) s = deriv (deriv y) s := by
    have h := ((hy.differentiable_deriv_two s).hasDerivAt.hasDerivWithinAt
      (s := Set.Ici (0 : ℝ))).congr hd (hd hs)
    exact h.derivWithin (hset s hs)
  have htop :=
    (Attouch_Bot_Csetnek_Closed_loop_damping_2023.increasing_unbounded_of_second_derivative_bound
      y 1 zero_lt_one hy.contDiffOn (by rwa [hd (Set.mem_Ici.mpr le_rfl)])
      (by
        intro s hs
        rw [hd hs, hddWithin s hs]
        simpa using hydd_lower s hs)).2
  rw [Filter.tendsto_atTop] at htop ⊢
  intro B
  rcases Filter.eventually_atTop.1 (htop B) with ⟨S, hS⟩
  refine Filter.eventually_atTop.2 ⟨S + t0, fun t ht => ?_⟩
  have := hS (t - t0) (by linarith)
  simpa only [y, sub_add_cancel] using this

/- Near zero, the `p`-damping term is bounded by the quadratic one whenever
   `p ≥ 3`. -/
theorem weak_damping_rpow_le_sq (p q : ℝ) (hp : 3 ≤ p)
    (hq_nonneg : 0 ≤ q) (hq_le_one : q ≤ 1) : q ^ (p - 1) ≤ q ^ 2 := by
  have hp3 : 0 ≤ p - 3 := by linarith
  calc
    q ^ (p - 1) = q ^ (2 + (p - 3)) := by
      congr 1
      all_goals linarith
    _ = q ^ (2 : ℝ) * q ^ (p - 3) :=
      Real.rpow_add_of_nonneg hq_nonneg (by norm_num) hp3
    _ ≤ q ^ (2 : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_one hq_nonneg hq_le_one hp3) (Real.rpow_nonneg hq_nonneg _)
    _ = q ^ 2 := by simp

/- The endpoint exponent needs a separate estimate: differentiating `abs` at
   zero is not available, although the product `u |-> |u| * u` is Lipschitz on
   every bounded interval. -/
private theorem weak_damping_cubic_damping_lipschitzOn (R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨2 * R, by positivity⟩ (fun u : ℝ => |u| * u) (Set.Icc (-R) R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu w hw
  change abs (|u| * u - |w| * w) ≤ (2 * R) * |u - w|
  have huabs : |u| ≤ R := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
  have hwabs : |w| ≤ R := abs_le.2 ⟨by linarith [hw.1], hw.2⟩
  rcases le_total 0 u with hu0 | hu0 <;> rcases le_total 0 w with hw0 | hw0
  · by_cases huw : w ≤ u
    · rw [abs_of_nonneg hu0] at huabs
      rw [abs_of_nonneg hw0] at hwabs
      rw [abs_of_nonneg hu0, abs_of_nonneg hw0]
      rw [abs_of_nonneg (by nlinarith : 0 ≤ u * u - w * w),
        abs_of_nonneg (sub_nonneg.mpr huw)]
      nlinarith [sq_nonneg (u - w)]
    · have hwu : u ≤ w := le_of_not_ge huw
      rw [abs_of_nonneg hu0] at huabs
      rw [abs_of_nonneg hw0] at hwabs
      rw [abs_of_nonneg hu0, abs_of_nonneg hw0]
      rw [abs_of_nonpos (by nlinarith : u * u - w * w ≤ 0),
        abs_of_nonpos (sub_nonpos.mpr hwu)]
      nlinarith [sq_nonneg (u - w)]
  · rw [abs_of_nonneg hu0] at huabs
    rw [abs_of_nonpos hw0] at hwabs
    rw [abs_of_nonneg hu0, abs_of_nonpos hw0]
    have hsum : u * u - -w * w = u * u + w * w := by ring
    have hsum_nonneg : 0 ≤ u * u + w * w := by nlinarith [sq_nonneg u, sq_nonneg w]
    have huv : |u - w| = u - w := abs_of_nonneg (sub_nonneg.mpr (by linarith))
    rw [hsum, abs_of_nonneg hsum_nonneg, huv]
    nlinarith [sq_nonneg (u + w)]
  · rw [abs_of_nonpos hu0] at huabs
    rw [abs_of_nonneg hw0] at hwabs
    rw [abs_of_nonpos hu0, abs_of_nonneg hw0]
    have hsum : -u * u - w * w = -(u * u + w * w) := by ring
    have hsum_nonneg : 0 ≤ u * u + w * w := by nlinarith [sq_nonneg u, sq_nonneg w]
    have huv : |u - w| = w - u := by
      simpa [neg_sub] using abs_of_nonpos (sub_nonpos.mpr (le_trans hu0 hw0))
    rw [hsum, abs_of_nonpos (neg_nonpos.mpr hsum_nonneg), huv]
    nlinarith [sq_nonneg (u + w)]
  · by_cases huw : w ≤ u
    · rw [abs_of_nonpos hu0] at huabs
      rw [abs_of_nonpos hw0] at hwabs
      rw [abs_of_nonpos hu0, abs_of_nonpos hw0]
      rw [abs_of_nonneg (by nlinarith : 0 ≤ -u * u - (-w * w)),
        abs_of_nonneg (sub_nonneg.mpr huw)]
      nlinarith [sq_nonneg (u - w)]
    · have hwu : u ≤ w := le_of_not_ge huw
      rw [abs_of_nonpos hu0] at huabs
      rw [abs_of_nonpos hw0] at hwabs
      rw [abs_of_nonpos hu0, abs_of_nonpos hw0]
      rw [abs_of_nonpos (by nlinarith : -u * u - (-w * w) ≤ 0),
        abs_of_nonpos (sub_nonpos.mpr hwu)]
      nlinarith [sq_nonneg (u - w)]

/- For exponents strictly above the cubic endpoint, the damping map is `C¹`.
   Compactness then supplies the local Lipschitz bound needed for ODE uniqueness. -/
private theorem weak_damping_rpow_damping_lipschitzOn (p R : ℝ) (hp : 3 < p)
    (_hR : 0 ≤ R) :
    ∃ L : NNReal, LipschitzOnWith L (fun u : ℝ => |u| ^ (p - 2) * u) (Set.Icc (-R) R) := by
  have hq : 1 < p - 2 := by linarith
  have hd : ContDiff ℝ 1 (fun u : ℝ => |u| ^ (p - 2) * u) := by
    exact (contDiff_norm_rpow hq).mul contDiff_id
  exact hd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc (-R) R) isCompact_Icc

private theorem weak_damping_damping_lipschitzOn (p R : ℝ) (hp : 3 ≤ p)
    (hR : 0 ≤ R) :
    ∃ L : NNReal, LipschitzOnWith L (fun u : ℝ => |u| ^ (p - 2) * u) (Set.Icc (-R) R) := by
  rcases hp.eq_or_lt with rfl | hp
  · refine ⟨⟨2 * R, by positivity⟩, ?_⟩
    convert weak_damping_cubic_damping_lipschitzOn R hR using 1
    all_goals norm_num [Real.rpow_one]
  · exact weak_damping_rpow_damping_lipschitzOn p R hp hR

private theorem weak_damping_state_locally_lipschitz (p : ℝ) (hp : 3 ≤ p)
    (gradf : ℝ → ℝ)
    (hgrad_lip : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L gradf (Set.Icc (-R) R)) :
    ∀ z : ℝ × ℝ, ∃ U ∈ nhds z, ∃ L : NNReal,
      LipschitzOnWith L
        (fun q : ℝ × ℝ => (q.2, -(|q.2| ^ (p - 2) * q.2) - gradf q.1)) U := by
  intro z
  let X : ℝ := |z.1| + 1
  let V : ℝ := |z.2| + 1
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  rcases hgrad_lip X with ⟨Lg, hLg⟩
  rcases weak_damping_damping_lipschitzOn p V hp hV with ⟨Ld, hLd⟩
  let U : Set (ℝ × ℝ) := Set.Ioo (-X) X ×ˢ Set.Ioo (-V) V
  have hzU : U ∈ nhds z := by
    rw [nhds_prod_eq]
    exact Filter.mem_prod_iff.mpr ⟨Set.Ioo (-X) X,
      Ioo_mem_nhds (by dsimp [X]; linarith [neg_le_abs z.1])
        (by dsimp [X]; linarith [le_abs_self z.1]), Set.Ioo (-V) V,
      Ioo_mem_nhds (by dsimp [V]; linarith [neg_le_abs z.2])
        (by dsimp [V]; linarith [le_abs_self z.2]), by rfl⟩
  refine ⟨U, hzU, max 1 (Ld + Lg), ?_⟩
  have hsnd : LipschitzOnWith 1 (fun q : ℝ × ℝ => q.2) U :=
    LipschitzWith.prod_snd.lipschitzOnWith
  have hfst : LipschitzOnWith 1 (fun q : ℝ × ℝ => q.1) U :=
    LipschitzWith.prod_fst.lipschitzOnWith
  have hmapX : Set.MapsTo (fun q : ℝ × ℝ => q.1) U (Set.Icc (-X) X) := by
    intro q hq
    exact ⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩
  have hmapV : Set.MapsTo (fun q : ℝ × ℝ => q.2) U (Set.Icc (-V) V) := by
    intro q hq
    exact ⟨le_of_lt hq.2.1, le_of_lt hq.2.2⟩
  have hdamp : LipschitzOnWith Ld (fun q : ℝ × ℝ => |q.2| ^ (p - 2) * q.2) U := by
    simpa only [Function.comp_apply, mul_one] using hLd.comp hsnd hmapV
  have hgrad : LipschitzOnWith Lg (fun q : ℝ × ℝ => gradf q.1) U := by
    simpa only [Function.comp_apply, mul_one] using hLg.comp hfst hmapX
  have hsecond : LipschitzOnWith (Ld + Lg)
      (fun q : ℝ × ℝ => -(|q.2| ^ (p - 2) * q.2) - gradf q.1) U :=
    hdamp.neg.add hgrad.neg
  exact hsnd.prodMk hsecond

/- A derivative which is uniformly negative on a right-hand tail cannot
   coexist with a nonnegative value on that whole tail. -/
private theorem weak_damping_not_nonneg_of_deriv_le_neg (w : ℝ → ℝ) (S c : ℝ)
    (hw : Differentiable ℝ w) (hc : 0 < c)
    (hderiv : ∀ t, S ≤ t → deriv w t ≤ -c) :
    ¬ (∀ t, S ≤ t → 0 ≤ w t) := by
  intro hnonneg
  let U : ℝ := S + w S / c + 1
  have hUS : S < U := by
    dsimp [U]
    have hws : 0 ≤ w S := hnonneg S le_rfl
    have : 0 ≤ w S / c := div_nonneg hws hc.le
    linarith
  obtain ⟨ξ, hξ, hξderiv⟩ := exists_deriv_eq_slope w hUS
    (hw.continuous.continuousOn) hw.differentiableOn
  have hξS : S ≤ ξ := le_of_lt hξ.1
  have hderivξ : deriv w ξ ≤ -c := hderiv ξ hξS
  have hlen : 0 < U - S := sub_pos.mpr hUS
  have hmul : deriv w ξ * (U - S) ≤ (-c) * (U - S) :=
    mul_le_mul_of_nonneg_right hderivξ hlen.le
  have hslope : w U - w S = deriv w ξ * (U - S) := by
    rw [hξderiv]
    field_simp [ne_of_gt hlen]
  have hUneg : w U < 0 := by
    rw [← hslope] at hmul
    rw [show U - S = w S / c + 1 by dsimp [U]; ring] at hmul
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp [hcne] at hmul
    nlinarith
  exact (not_lt_of_ge (hnonneg U hUS.le)) hUneg

private theorem weak_damping_not_nonpos_of_pos_le_deriv (w : ℝ → ℝ) (S c : ℝ)
    (hw : Differentiable ℝ w) (hc : 0 < c)
    (hderiv : ∀ t, S ≤ t → c ≤ deriv w t) :
    ¬ (∀ t, S ≤ t → w t ≤ 0) := by
  intro hnonpos
  apply weak_damping_not_nonneg_of_deriv_le_neg (fun t => -w t) S c hw.neg hc
  · intro t ht
    have h := hderiv t ht
    have hneg : HasDerivAt (fun s => -w s) (-deriv w t) t :=
      (hw t).hasDerivAt.neg
    rw [hneg.deriv]
    linarith
  · intro t ht
    linarith [hnonpos t ht]

/- A solution which is at rest on a final interval is the constant equilibrium.
   Local Lipschitz uniqueness propagates that equality to every finite interval. -/
private theorem weak_damping_not_eventually_zero (p : ℝ) (hp : 3 ≤ p)
    (gradf : ℝ → ℝ)
    (hgrad_lip : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L gradf (Set.Icc (-R) R))
    (x v : ℝ → ℝ) (hx : ContDiff ℝ 2 x)
    (hvelocity : ∀ t, HasDerivAt x (v t) t)
    (hsystem : ∀ t, 0 ≤ t → deriv v t + |v t| ^ (p - 2) * v t + gradf (x t) = 0)
    (hnonconstant : ∃ s > 0, ∃ t > 0, x s ≠ x t) :
    ¬ ∃ S : ℝ, ∀ t : ℝ, S ≤ t → v t = 0 := by
  intro hrest
  rcases hrest with ⟨S, hS⟩
  have hv_eq : v = deriv x := funext fun t => (hvelocity t).deriv.symm
  have hv_deriv : ∀ t, HasDerivAt v (deriv v t) t := by
    intro t
    rw [hv_eq]
    exact hx.differentiable_deriv_two.differentiableAt.hasDerivAt
  let S0 : ℝ := max 0 S + 1
  have hS0 : 0 < S0 := by dsimp [S0]; linarith [le_max_left (0 : ℝ) S]
  have hSS0 : S < S0 := by dsimp [S0]; linarith [le_max_right (0 : ℝ) S]
  have hvS0 : v S0 = 0 := hS S0 hSS0.le
  have hv_loc : v =ᶠ[nhds S0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hSS0 (lt_add_one S0)] with t ht
    exact hS t (le_of_lt ht.1)
  have hdvS0 : deriv v S0 = 0 := by
    have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 S0 := hasDerivAt_const S0 0
    exact (hzero.congr_of_eventuallyEq hv_loc).deriv
  have hgS0 : gradf (x S0) = 0 := by
    have h := hsystem S0 hS0.le
    rw [hvS0, hdvS0] at h
    norm_num at h ⊢
    linarith
  have hstate : ∀ t, 0 ≤ t → HasDerivAt (fun s : ℝ => (x s, v s))
      (v t, -(|v t| ^ (p - 2) * v t) - gradf (x t)) t := by
    intro t ht
    have hsecond : HasDerivAt v (-(|v t| ^ (p - 2) * v t) - gradf (x t)) t := by
      convert hv_deriv t using 1
      all_goals linarith [hsystem t ht]
    exact (hvelocity t).prodMk hsecond
  have hconstant : ∀ r : ℝ, 0 < r → x r = x S0 := by
    intro r hr
    let A : ℝ := 0
    let B : ℝ := max r S0 + 1
    have hS0I : S0 ∈ Set.Ioo A B := by
      dsimp [A, B]
      constructor <;> linarith [le_max_right r S0]
    have hrI : r ∈ Set.Ioo A B := by
      dsimp [A, B]
      constructor <;> linarith [le_max_left r S0]
    have hvcont : Continuous v := by
      rw [hv_eq]
      exact hx.continuous_deriv (by norm_num)
    have hzcont : Continuous (fun t : ℝ => (x t, v t)) := hx.continuous.prodMk hvcont
    have hzbounded : Bornology.IsBounded ((fun t : ℝ => (x t, v t)) '' Set.Icc A B) :=
      (isCompact_Icc.image_of_continuousOn hzcont.continuousOn).isBounded
    obtain ⟨R, hR⟩ := hzbounded.subset_closedBall 0
    have hR0 : 0 ≤ R := by
      have hmem : (x S0, v S0) ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR ⟨S0, Set.Ioo_subset_Icc_self hS0I, rfl⟩
      have hmem' : |x S0| ≤ R ∧ |v S0| ≤ R := by
        simpa using Metric.mem_closedBall.mp hmem
      exact le_trans (abs_nonneg _) hmem'.1
    rcases hgrad_lip R with ⟨Lg, hLg⟩
    rcases weak_damping_damping_lipschitzOn p R hp hR0 with ⟨Ld, hLd⟩
    let U : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hLip : LipschitzOnWith (max 1 (Ld + Lg))
        (fun q : ℝ × ℝ => (q.2, -(|q.2| ^ (p - 2) * q.2) - gradf q.1)) U := by
      have hsnd : LipschitzOnWith 1 (fun q : ℝ × ℝ => q.2) U := LipschitzWith.prod_snd.lipschitzOnWith
      have hfst : LipschitzOnWith 1 (fun q : ℝ × ℝ => q.1) U := LipschitzWith.prod_fst.lipschitzOnWith
      have hmapX : Set.MapsTo (fun q : ℝ × ℝ => q.1) U (Set.Icc (-R) R) := fun _ hq => hq.1
      have hmapV : Set.MapsTo (fun q : ℝ × ℝ => q.2) U (Set.Icc (-R) R) := fun _ hq => hq.2
      have hdamp := hLd.comp hsnd hmapV
      have hgrad := hLg.comp hfst hmapX
      simpa using hsnd.prodMk (hdamp.neg.add hgrad.neg)
    have hzU : ∀ t ∈ Set.Ioo A B, (x t, v t) ∈ U := by
      intro t ht
      have hm := hR ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
      have hn : ‖(x t, v t)‖ ≤ R := by simpa using Metric.mem_closedBall.mp hm
      rcases norm_prod_le_iff.mp hn with ⟨hxR, hvR⟩
      exact ⟨abs_le.mp hxR, abs_le.mp hvR⟩
    let c : ℝ → ℝ × ℝ := fun _ => (x S0, 0)
    have hcU : ∀ t ∈ Set.Ioo A B, c t ∈ U := by
      intro t ht
      have hz := hzU S0 hS0I
      simpa [c, hvS0] using hz
    have hcderiv : ∀ t ∈ Set.Ioo A B, HasDerivAt c
        ((fun q : ℝ × ℝ => (q.2, -(|q.2| ^ (p - 2) * q.2) - gradf q.1)) (c t)) t := by
      intro t ht
      have hzero : HasDerivAt c (0, 0) t := by simpa [c] using hasDerivAt_const t (x S0, 0)
      convert hzero using 1
      all_goals simp [c, hgS0]
    have heq := ODE_solution_unique_of_mem_Ioo (fun _ _ => hLip) hS0I
      (fun t ht => ⟨hstate t ht.1.le, hzU t ht⟩)
      (fun t ht => ⟨hcderiv t ht, hcU t ht⟩) (by simp [c, hvS0]) hrI
    exact congrArg Prod.fst heq
  rcases hnonconstant with ⟨s, hs, t, ht, hst⟩
  exact hst ((hconstant s hs).trans (hconstant t ht).symm)

private theorem weak_damping_lower_tail_false (p a b : ℝ) (hab : a < b) (hp : 3 ≤ p)
    (gradf : ℝ → ℝ) (hgrad_mono : Monotone gradf)
    (hgrad_zero_iff : ∀ z, gradf z = 0 ↔ z ∈ Set.Icc a b)
    (hgrad_lip : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L gradf (Set.Icc (-R) R))
    (x v : ℝ → ℝ) (hx : ContDiff ℝ 2 x)
    (hvelocity : ∀ t, HasDerivAt x (v t) t)
    (hsystem : ∀ t, 0 ≤ t → deriv v t + |v t| ^ (p - 2) * v t + gradf (x t) = 0)
    (hbounded : Bornology.IsBounded (x '' Set.Ici 0))
    (hv_zero : Filter.Tendsto v Filter.atTop (nhds 0))
    (hnonconstant : ∃ s > 0, ∃ t > 0, x s ≠ x t) :
    ¬ ∃ T : ℝ, ∀ t : ℝ, T ≤ t → a ≤ x t := by
  rintro ⟨T, hlower⟩
  have hv_eq : v = deriv x := funext fun t => (hvelocity t).deriv.symm
  have hv_deriv : ∀ t, HasDerivAt v (deriv v t) t := by
    intro t
    rw [hv_eq]
    exact hx.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hga : gradf a = 0 := (hgrad_zero_iff a).2 ⟨le_rfl, hab.le⟩
  have hgrad_nonneg : ∀ t, T ≤ t → 0 ≤ gradf (x t) := by
    intro t ht
    rw [← hga]
    exact hgrad_mono (hlower t ht)
  have hnear : ∀ᶠ t in Filter.atTop, v t ∈ Metric.ball (0 : ℝ) 1 :=
    hv_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hnear
  have hsmall : ∀ t, N ≤ t → |v t| ≤ 1 := by
    intro t ht
    have := hN t ht
    change dist (v t) 0 < 1 at this
    simpa [Real.dist_eq] using this.le
  let N0 := max 0 (max N T)
  have hN00 : 0 ≤ N0 := le_max_left _ _
  have hN0T : T ≤ N0 := (le_max_right N T).trans (le_max_right _ _)
  have hN0N : N ≤ N0 := (le_max_left N T).trans (le_max_right _ _)
  by_cases hnonneg : ∀ t, N0 ≤ t → 0 ≤ v t
  · have hgrad_zero : ∀ t, N0 ≤ t → gradf (x t) = 0 := by
      intro s hs
      apply le_antisymm
      · exact le_of_not_gt (by
          intro hc
          have hmono : MonotoneOn x (Set.Ici s) :=
            monotoneOn_of_deriv_nonneg (convex_Ici s) hx.continuous.continuousOn
              (hx.differentiable (by norm_num)).differentiableOn (by
                intro t ht
                rw [(hvelocity t).deriv]
                exact hnonneg t (le_trans hs (interior_subset ht)))
          have hderiv : ∀ t, s ≤ t → deriv v t ≤ -gradf (x s) := by
            intro t ht
            have hg : gradf (x s) ≤ gradf (x t) := hgrad_mono (hmono (Set.mem_Ici.2 (le_refl s)) (Set.mem_Ici.2 ht) ht)
            have hdamp : 0 ≤ |v t| ^ (p - 2) * v t := by
              exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hnonneg t (le_trans hs ht))
            linarith [hsystem t (hN00.trans (hs.trans ht))]
          exact (weak_damping_not_nonneg_of_deriv_le_neg v s (gradf (x s))
            (fun t => (hv_deriv t).differentiableAt) hc hderiv)
            (fun t ht => hnonneg t (le_trans hs ht)))
      · exact hgrad_nonneg s (le_trans hN0T hs)
    have hnotrest := weak_damping_not_eventually_zero p hp gradf hgrad_lip x v hx hvelocity hsystem hnonconstant
    have hpos : ∃ t, N0 ≤ t ∧ 0 < v t := by
      by_contra h
      push Not at h
      apply hnotrest
      refine ⟨N0, fun t ht => ?_⟩
      have hvn := hnonneg t ht
      exact le_antisymm (h t ht) (by linarith)
    rcases hpos with ⟨t0, ht0, hv0⟩
    have hdd : ∀ t, t0 ≤ t → -(deriv x t)^2 ≤ deriv (deriv x) t := by
      intro t ht
      have hq : |v t| ≤ 1 := hsmall t (le_trans hN0N (le_trans ht0 ht))
      have hpw := weak_damping_rpow_le_sq p |v t| hp (abs_nonneg _) hq
      have hvn := hnonneg t (le_trans ht0 ht)
      have hz := hgrad_zero t (le_trans ht0 ht)
      have habs : |v t| = v t := abs_of_nonneg hvn
      have hrpow : |v t| ^ (p - 2) * v t = |v t| ^ (p - 1) := by
        let q := |v t|
        have hqv : v t = q := habs.symm
        change q ^ (p - 2) * v t = q ^ (p - 1)
        rw [hqv]
        calc
          q ^ (p - 2) * q = q ^ (p - 2) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = q ^ ((p - 2) + 1) := (Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_one).symm
          _ = q ^ (p - 1) := by
            congr 1
            all_goals ring
      have hsys := hsystem t (hN00.trans (ht0.trans ht))
      have hvder : deriv v t = -(|v t| ^ (p - 1)) := by rw [hz] at hsys; linarith [hrpow]
      rw [← hv_eq]
      have hsquare : |v t| ^ 2 = v t ^ 2 := by
        simp [sq_abs]
      rw [hsquare] at hpw
      linarith
    have htop := weak_damping_diverges_of_dd_lower x t0 hx (by rw [(hvelocity t0).deriv]; exact hv0) hdd
    have hba := hbounded.bddAbove
    rcases hba with ⟨B, hB⟩
    rw [Filter.tendsto_atTop] at htop
    rcases Filter.eventually_atTop.1 (htop (B + 1)) with ⟨S, hS⟩
    have hS0 : 0 ≤ max 0 S := le_max_left _ _
    exact (not_lt_of_ge (hB ⟨max 0 S, hS0, rfl⟩))
      (by linarith [hS (max 0 S) (le_max_right _ _)])
  · push Not at hnonneg
    rcases hnonneg with ⟨t0, ht0, hv0⟩
    have hineq : ∀ t, t0 ≤ t → deriv v t ≤ v t ^ 2 := by
      intro t ht
      have hq : |v t| ≤ 1 := hsmall t (le_trans hN0N (le_trans ht0 ht))
      have hpw := weak_damping_rpow_le_sq p |v t| hp (abs_nonneg _) hq
      have hg := hgrad_nonneg t (le_trans hN0T (le_trans ht0 ht))
      rcases le_total 0 (v t) with hv | hv
      · have hdamp : 0 ≤ |v t| ^ (p - 2) * v t := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hv
        have hs := hsystem t (hN00.trans (ht0.trans ht))
        nlinarith [sq_nonneg (v t)]
      · have habs : v t = -|v t| := by rw [abs_of_nonpos hv]; ring
        have hrpow : -(|v t| ^ (p - 2) * v t) = |v t| ^ (p - 1) := by
          let q := |v t|
          have hqv : v t = -q := habs
          change -(q ^ (p - 2) * v t) = q ^ (p - 1)
          rw [hqv]
          calc
            -(q ^ (p - 2) * -q) = q ^ (p - 2) * q := by ring
            _ = q ^ (p - 2) * q ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = q ^ ((p - 2) + 1) := (Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) zero_le_one).symm
            _ = q ^ (p - 1) := by
              congr 1
              all_goals ring
        have hs := hsystem t (hN00.trans (ht0.trans ht))
        have hsquare : |v t| ^ 2 = v t ^ 2 := by simp [sq_abs]
        linarith
    let w : ℝ → ℝ := fun t => -x t
    have hw : ContDiff ℝ 2 w := hx.neg
    have hw0 : 0 < deriv w t0 := by
      have hwder : deriv w t0 = -v t0 := by simpa [w] using (hvelocity t0).neg.deriv
      linarith
    have hwdd : ∀ t, t0 ≤ t → -(deriv w t)^2 ≤ deriv (deriv w) t := by
      intro t ht
      have hwd : ∀ s, deriv w s = -v s := fun s => by simpa [w] using (hvelocity s).neg.deriv
      have hwdd' : deriv (deriv w) t = -deriv v t := by
        rw [show deriv w = fun s => -v s from funext hwd]
        exact (hv_deriv t).neg.deriv
      rw [hwd t, hwdd']
      linarith [hineq t ht]
    have htop := weak_damping_diverges_of_dd_lower w t0 hw hw0 hwdd
    rw [Filter.tendsto_atTop] at htop
    rcases Filter.eventually_atTop.1 (htop (-a + 1)) with ⟨S, hS⟩
    let u := max S T
    have hu := hS u (le_max_left _ _)
    have hl := hlower u (le_max_right _ _)
    dsimp [w] at hu
    linarith

/-- For `p ≥ 3`, a nonconstant scalar trajectory crosses both endpoints infinitely often. -/
private theorem weak_damping_oscillates_of_bounded (p a b : ℝ) (hab : a < b) (hp : 3 ≤ p)
    (gradf : ℝ → ℝ) (_hgrad_cont : Continuous gradf)
    (hgrad_mono : Monotone gradf)
    (hgrad_zero_iff : ∀ z, gradf z = 0 ↔ z ∈ Set.Icc a b)
    (hgrad_lip : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L gradf (Set.Icc (-R) R))
    (x v : ℝ → ℝ) (hx : ContDiff ℝ 2 x)
    (hvelocity : ∀ t, HasDerivAt x (v t) t)
    (hsystem : ∀ t, 0 ≤ t → deriv v t + |v t| ^ (p - 2) * v t + gradf (x t) = 0)
    (hbounded : Bornology.IsBounded (x '' Set.Ici 0))
    (hv_zero : Filter.Tendsto v Filter.atTop (nhds 0))
    (hnonconstant : ∃ s > 0, ∃ t > 0, x s ≠ x t) :
    (∀ T, ∃ ta ≥ T, x ta = a) ∧ (∀ T, ∃ tb ≥ T, x tb = b) := by
  apply weak_damping_endpoint_hits_of_tail_excursions hab x hx.continuous
  · intro T
    by_contra h
    push Not at h
    exact weak_damping_lower_tail_false p a b hab hp gradf hgrad_mono hgrad_zero_iff hgrad_lip
      x v hx hvelocity hsystem hbounded hv_zero hnonconstant ⟨T, h⟩
  · intro T
    by_contra h
    push Not at h
    let xr : ℝ → ℝ := fun t => -x t
    let vr : ℝ → ℝ := fun t => -v t
    let gr : ℝ → ℝ := fun z => -gradf (-z)
    have hbr : -b < -a := by linarith
    have hgr_mono : Monotone gr := by
      intro u w huw
      dsimp [gr]
      have hg := hgrad_mono (neg_le_neg huw)
      linarith
    have hgr_zero : ∀ z, gr z = 0 ↔ z ∈ Set.Icc (-b) (-a) := by
      intro z
      dsimp [gr]
      rw [neg_eq_zero, hgrad_zero_iff]
      constructor <;> intro hz <;> constructor <;> linarith [hz.1, hz.2]
    have hgr_lip : ∀ R : ℝ, ∃ L : NNReal, LipschitzOnWith L gr (Set.Icc (-R) R) := by
      intro R
      rcases hgrad_lip R with ⟨L, hL⟩
      refine ⟨L, ?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu w hw
      have hu' : -u ∈ Set.Icc (-R) R := by constructor <;> linarith [hu.1, hu.2]
      have hw' : -w ∈ Set.Icc (-R) R := by constructor <;> linarith [hw.1, hw.2]
      simpa [gr, Real.dist_eq, abs_sub_comm] using hL.dist_le_mul (-u) hu' (-w) hw'
    have hxr : ContDiff ℝ 2 xr := hx.neg
    have hvelr : ∀ t, HasDerivAt xr (vr t) t := by
      intro t
      simpa [xr, vr] using (hvelocity t).neg
    have hsysr : ∀ t, 0 ≤ t → deriv vr t + |vr t| ^ (p - 2) * vr t + gr (xr t) = 0 := by
      intro t ht
      have hdv : deriv vr t = -deriv v t := by
        dsimp [vr]
        rw [show v = deriv x from funext fun s => (hvelocity s).deriv.symm]
        exact (hx.differentiable_deriv_two.differentiableAt.hasDerivAt).neg.deriv
      dsimp [xr, vr, gr]
      rw [hdv, abs_neg]
      have hs := hsystem t ht
      ring_nf at hs ⊢
      linarith
    have hboundr : Bornology.IsBounded (xr '' Set.Ici 0) := by
      convert hbounded.neg using 1
      ext y
      change (∃ t, 0 ≤ t ∧ -x t = y) ↔ ∃ t, 0 ≤ t ∧ x t = -y
      constructor <;> rintro ⟨t, ht, heq⟩ <;> exact ⟨t, ht, by linarith⟩
    have hzeror : Filter.Tendsto vr Filter.atTop (nhds 0) := by
      simpa [vr] using hv_zero.neg
    have hnonr : ∃ s > 0, ∃ t > 0, xr s ≠ xr t := by
      rcases hnonconstant with ⟨s, hs, t, ht, hst⟩
      refine ⟨s, hs, t, ht, ?_⟩
      intro heq
      apply hst
      dsimp [xr] at heq
      linarith
    apply weak_damping_lower_tail_false p (-b) (-a) hbr hp gr hgr_mono hgr_zero hgr_lip
      xr vr hxr hvelr hsysr hboundr hzeror hnonr
    exact ⟨T, fun t ht => by dsimp [xr]; linarith [h t ht]⟩

private theorem weak_damping_deriv_tendsto_zero {g : ℝ → ℝ} {l : ℝ}
    (hg : Differentiable ℝ g) (hlim : Filter.Tendsto g Filter.atTop (nhds l))
    (huc : UniformContinuousOn (deriv g) (Set.Ici 0)) :
    Filter.Tendsto (deriv g) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  let d : ℝ := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε * d / 4) (by positivity)
  refine ⟨max 0 N, ?_⟩
  intro t ht
  have ht₀ : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htN : N ≤ t := le_trans (le_max_right _ _) ht
  have htd : t < t + d := by linarith
  obtain ⟨r, hr, hr'⟩ := exists_deriv_eq_slope g htd hg.continuous.continuousOn hg.differentiableOn
  have hr₀ : 0 ≤ r := ht₀.trans hr.1.le
  have htr : dist t r < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.1.le)]
    change t < r ∧ r < t + d at hr
    dsimp [d] at hr
    linarith [hr.2]
  have hnear := hclose t ht₀ r hr₀ htr
  have hslope : |deriv g r| < ε / 2 := by
    rw [hr', show t + d - t = d by ring, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    have ha := hN t htN
    have hb := hN (t + d) (htN.trans htd.le)
    rw [Real.dist_eq] at ha hb
    calc
      |g (t + d) - g t| = |(g (t + d) - l) + -(g t - l)| := by congr 1; ring
      _ ≤ |g (t + d) - l| + |-(g t - l)| := abs_add_le _ _
      _ < ε / 2 * d := by rw [abs_neg]; linarith
  rw [Real.dist_eq, sub_zero]
  rw [Real.dist_eq] at hnear
  calc
    |deriv g t| = |(deriv g t - deriv g r) + deriv g r| := by congr 1; ring
    _ ≤ |deriv g t - deriv g r| + |deriv g r| := abs_add_le _ _
    _ < ε := by linarith

/-- A nonconstant trajectory of (44) with p ≥ 3 visits each endpoint arbitrarily late. -/
theorem weak_damping_oscillates (p a b : ℝ) (hab : a < b) (hp : 3 ≤ p)
    (f : ℝ → ℝ) (hf : Differentiable ℝ f) (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_lip : ∀ R : ℝ, ∃ L : NNReal,
      LipschitzOnWith L (deriv f) (Set.Icc (-R) R))
    (hgrad_zero : ∀ y, deriv f y = 0 ↔ y ∈ Set.Icc a b)
    (x v : ℝ → ℝ) (hxc : ContDiff ℝ 2 x)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hflow : ∀ t, 0 ≤ t → deriv v t + |v t| ^ (p - 2) * v t + deriv f (x t) = 0)
    (hnonconstant : ∃ s > 0, ∃ t > 0, x s ≠ x t) :
    (∀ T, ∃ ta ≥ T, x ta = a) ∧ (∀ T, ∃ tb ≥ T, x tb = b) := by
  have hp₂ : 2 ≤ p := by linarith
  have hv_eq : v = deriv x := funext fun t ↦ (hx t).deriv.symm
  have hv : Differentiable ℝ v := hv_eq.symm ▸ hxc.differentiable_deriv_two
  let E : ℝ → ℝ := fun t ↦ f (x t) + (v t) ^ 2 / 2
  have hE (t : ℝ) : HasDerivAt E (deriv f (x t) * v t + v t * deriv v t) t := by
    convert (((hf (x t)).hasDerivAt.comp t (hx t)).add (((hv t).hasDerivAt.pow 2).div_const 2))
      using 1
    ring
  have hdiss (t : ℝ) (ht : 0 ≤ t) :
      deriv E t = -(|v t| ^ (p - 2) * (v t) ^ 2) := by
    rw [(hE t).deriv]
    linear_combination v t * hflow t ht
  have hE_anti : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t ↦ (hE t).continuousAt).continuousOn
    · exact fun t _ ↦ (hE t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [hdiss t (interior_subset ht)]
      exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))
  have hgrad_mono : Monotone (deriv f) := by
    intro y z hyz
    exact hconvex.monotoneOn_deriv (fun y _ ↦ hf y) (Set.mem_univ y) (Set.mem_univ z) hyz
  have hga : deriv f a = 0 := (hgrad_zero a).2 ⟨le_rfl, hab.le⟩
  have hgb : deriv f b = 0 := (hgrad_zero b).2 ⟨hab.le, le_rfl⟩
  have hmin (y : ℝ) : f a ≤ f y := by
    rcases lt_trichotomy y a with hy | rfl | hy
    · have hs := hconvex.slope_le_deriv (Set.mem_univ y) (Set.mem_univ a) hy (hf a)
      rw [hga, slope_def_field, div_le_iff₀ (sub_pos.mpr hy), zero_mul] at hs
      exact sub_nonpos.mp hs
    · exact le_rfl
    · have hs := hconvex.deriv_le_slope (Set.mem_univ a) (Set.mem_univ y) hy (hf a)
      rw [hga, slope_def_field, le_div_iff₀ (sub_pos.mpr hy), zero_mul] at hs
      exact sub_nonneg.mp hs
  have henergy_bound (t : ℝ) (ht : 0 ≤ t) : E t ≤ E 0 :=
    hE_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hf_bound (t : ℝ) (ht : 0 ≤ t) : f (x t) ≤ E 0 := by
    have he := henergy_bound t ht
    change f (x t) + (v t) ^ 2 / 2 ≤ E 0 at he
    linarith [sq_nonneg (v t)]
  have hv_bound : ∃ V : ℝ, ∀ t, 0 ≤ t → |v t| ≤ V := by
    refine ⟨(E 0 - f a) + 1, ?_⟩
    intro t ht
    have he := henergy_bound t ht
    change f (x t) + (v t) ^ 2 / 2 ≤ E 0 at he
    nlinarith [hmin (x t), sq_nonneg (|v t| - 1), sq_abs (v t)]
  have hleft : deriv f (a - 1) < 0 := by
    apply lt_of_le_of_ne (le_trans (hgrad_mono (sub_le_self a zero_le_one)) hga.le)
    intro he
    have ha := ((hgrad_zero _).1 he).1
    linarith
  have hright : 0 < deriv f (b + 1) := by
    apply lt_of_le_of_ne (le_trans hgb.ge (hgrad_mono (le_add_of_nonneg_right zero_le_one)))
    intro he
    have hb := ((hgrad_zero _).1 he.symm).2
    linarith
  have hx_bound : ∃ X Y : ℝ, ∀ t, 0 ≤ t → x t ∈ Set.Icc X Y := by
    let A : ℝ := a - 1
    let B : ℝ := b + 1
    refine ⟨A - |(E 0 - f A) / (-deriv f A)|,
      B + |(E 0 - f B) / deriv f B|, ?_⟩
    intro t ht
    have hf_le := hf_bound t ht
    constructor
    · have hp : 0 < -deriv f A := neg_pos.mpr hleft
      by_cases hy : x t < A
      · have hs := hconvex.slope_le_deriv (Set.mem_univ (x t)) (Set.mem_univ A) hy (hf A)
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hy)] at hs
        have hdist : A - x t ≤ (E 0 - f A) / (-deriv f A) := by
          rw [le_div_iff₀ hp]
          linarith
        linarith [le_abs_self ((E 0 - f A) / (-deriv f A))]
      · linarith [abs_nonneg ((E 0 - f A) / (-deriv f A))]
    · by_cases hy : B < x t
      · have hs := hconvex.deriv_le_slope (Set.mem_univ B) (Set.mem_univ (x t)) hy (hf B)
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hy)] at hs
        have hdist : x t - B ≤ (E 0 - f B) / deriv f B := by
          rw [le_div_iff₀ (show 0 < deriv f B from hright)]
          linarith
        linarith [le_abs_self ((E 0 - f B) / deriv f B)]
      · linarith [abs_nonneg ((E 0 - f B) / deriv f B)]
  have hD_cont : Continuous (fun w : ℝ ↦ |w| ^ (p - 2) * w) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp₂))).mul continuous_id
  have hg_cont : Continuous (deriv f) := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨K, hK⟩ := hgrad_lip (|y| + 1)
    apply hK.continuousOn.continuousAt
    apply Filter.mem_of_superset (Ioo_mem_nhds (a := -(|y| + 1)) (b := |y| + 1) ?_ ?_)
      Set.Ioo_subset_Icc_self
    · linarith [neg_abs_le y]
    · linarith [le_abs_self y]
  obtain ⟨X, Y, hxy⟩ := hx_bound
  obtain ⟨V, hV⟩ := hv_bound
  let S : Set (ℝ × ℝ) := Set.Icc X Y ×ˢ Set.Icc (-V) V
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hstate (t : ℝ) (ht : t ∈ Set.Ici 0) : (x t, v t) ∈ S := by
    exact ⟨hxy t ht, abs_le.mp (hV t ht)⟩
  let A : ℝ × ℝ → ℝ := fun y ↦ -(|y.2| ^ (p - 2) * y.2) - deriv f y.1
  have hA : Continuous A := (hD_cont.comp continuous_snd).neg.sub (hg_cont.comp continuous_fst)
  have hacc (t : ℝ) (ht : t ∈ Set.Ici 0) : deriv v t = A (x t, v t) := by
    dsimp [A]
    linarith [hflow t ht]
  obtain ⟨M, hM⟩ := (hS.image hA.norm).bddAbove
  have hv_lip : LipschitzOnWith ⟨max M 0, le_max_right _ _⟩ v (Set.Ici 0) := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun t _ ↦ hv t) ?_ (convex_Ici 0)
    intro t ht
    change ‖deriv v t‖ ≤ max M 0
    rw [hacc t ht]
    exact (hM ⟨(x t, v t), hstate t ht, rfl⟩).trans (le_max_left _ _)
  let D : ℝ → ℝ := fun w ↦ -(|w| ^ (p - 2) * w ^ 2)
  have hD : Continuous D :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr (sub_nonneg.mpr hp₂))).mul
      (continuous_id.pow 2)).neg
  have hE_uc : UniformContinuousOn (deriv E) (Set.Ici 0) :=
    ((isCompact_Icc.uniformContinuousOn_of_continuous hD.continuousOn).comp
      hv_lip.uniformContinuousOn (fun t ht ↦ abs_le.mp (hV t ht))).congr
        (fun t ht ↦ (hdiss t ht).symm)
  let E₀ : ℝ → ℝ := fun t ↦ E (max 0 t)
  have hE₀_anti : Antitone E₀ := fun s t hst ↦
    hE_anti (Set.mem_Ici.mpr (le_max_left 0 s)) (Set.mem_Ici.mpr (le_max_left 0 t))
      (max_le_max le_rfl hst)
  have hE₀_bdd : BddBelow (Set.range E₀) := by
    refine ⟨f a, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hmin (x (max 0 t))).trans (le_add_of_nonneg_right (by positivity))
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds (⨅ t, E₀ t)) :=
    (tendsto_atTop_ciInf hE₀_anti hE₀_bdd).congr' <|
      (Filter.eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [E₀, max_eq_right ht]
  have hE_deriv_lim :=
    weak_damping_deriv_tendsto_zero (fun t ↦ (hE t).differentiableAt) hE_lim hE_uc
  have hv_lim : Filter.Tendsto v Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpos : 0 < ε ^ (p - 2) * ε ^ 2 := mul_pos (Real.rpow_pos_of_pos hε _) (sq_pos_of_pos hε)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hE_deriv_lim _ hpos
    refine ⟨max 0 T, ?_⟩
    intro t ht
    have he := hT t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq, sub_zero, hdiss t (le_trans (le_max_left _ _) ht), abs_neg,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))] at he
    rw [Real.dist_eq, sub_zero]
    by_contra! habs
    have hpow := Real.rpow_le_rpow hε.le habs (sub_nonneg.mpr hp₂)
    have hsq : ε ^ 2 ≤ (v t) ^ 2 := by nlinarith [sq_abs (v t)]
    exact (not_le_of_gt he) (mul_le_mul hpow hsq (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))
  have hbdd : Bornology.IsBounded (x '' Set.Ici 0) := by
    apply (isCompact_Icc.isBounded : Bornology.IsBounded (Set.Icc X Y)).subset
    rintro _ ⟨t, ht, rfl⟩
    exact hxy t ht
  exact weak_damping_oscillates_of_bounded p a b hab hp (deriv f) hg_cont hgrad_mono hgrad_zero
    hgrad_lip x v hxc hx hflow hbdd hv_lim hnonconstant
