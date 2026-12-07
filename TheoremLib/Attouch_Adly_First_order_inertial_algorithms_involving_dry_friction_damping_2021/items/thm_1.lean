import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.algo_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_2

open ERealFunction

/-- A finite-length orbit in a complete space has a strong limit. -/
private theorem ipgdf_tendsto_of_summable_successive_norm {H : Type*}
    [NormedAddCommGroup H] [CompleteSpace H] (x : ℕ → H)
    (hs : Summable (fun k => ‖x (k + 1) - x k‖)) :
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) := by
  have hdist : Summable (fun k => dist (x k) (x k.succ)) := by
    simpa [dist_eq_norm, Nat.succ_eq_add_one, norm_sub_rev] using hs
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)

/-- Strong limits of subgradients of a continuous real-valued function remain subgradients. -/
private theorem ipgdf_convexSubdifferential_closed_strong {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {phi : H → ℝ}
    (hcont : Continuous phi) {xn un : ℕ → H} {x u : H}
    (hxn : Filter.Tendsto xn Filter.atTop (nhds x))
    (hun : Filter.Tendsto un Filter.atTop (nhds u))
    (hmem : ∀ n, un n ∈ subdifferential (fun x => (phi x : EReal)) (xn n)) :
    u ∈ subdifferential (fun x => (phi x : EReal)) x := by
  rw [subdifferential]
  intro y
  have hxn' : Filter.Tendsto (fun n => y - xn n) Filter.atTop (nhds (y - x)) :=
    (continuous_const.sub continuous_id : Continuous fun z : H => y - z).tendsto x |>.comp hxn
  have hinter : Filter.Tendsto (fun n => inner ℝ (un n) (y - xn n)) Filter.atTop
      (nhds (inner ℝ u (y - x))) :=
    continuous_inner.tendsto (u, y - x) |>.comp (hun.prodMk_nhds hxn')
  have hright : Filter.Tendsto (fun n => phi (xn n) + inner ℝ (un n) (y - xn n))
      Filter.atTop (nhds (phi x + inner ℝ u (y - x))) :=
    (hcont.tendsto x |>.comp hxn).add hinter
  have hreal : phi x + inner ℝ u (y - x) ≤ phi y :=
    le_of_tendsto_of_tendsto hright
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => phi y) Filter.atTop (nhds (phi y)))
      (Filter.Eventually.of_forall fun n => by
        have hmem' : (phi y : EReal) ≥ (phi (xn n) : EReal) +
            (inner ℝ (un n) (y - xn n) : EReal) := by
          have hn := hmem n y
          change (inner ℝ (y - xn n) (un n) : EReal) + (phi (xn n) : EReal) ≤ (phi y : EReal) at hn
          rw [real_inner_comm, add_comm] at hn
          exact hn
        exact_mod_cast hmem')
  change (inner ℝ (y - x) u : EReal) + (phi x : EReal) ≤ (phi y : EReal)
  simpa [real_inner_comm, add_comm, ← EReal.coe_add] using hreal

/-- Finite length and equilibrium conclusion for IPGDF trajectories. -/
theorem ipgdf_finite_length {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℕ → H) (r h gamma L : ℝ) (phi f : H → ℝ) (grad : H → H)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hr : 0 < r) (hphi0 : phi 0 = 0)
    (_hphi_convex : ConvexOn ℝ Set.univ phi)
    (hphi_df : ∀ v : H, r * ‖v‖ ≤ phi v) (hphi_cont : Continuous phi)
    (hpos : 0 < h) (hgamma : 0 < gamma) (hL : 0 ≤ L)
    (hLip : LipschitzWith ⟨L, hL⟩ grad) (hstep : h ≤ 2 * gamma / L)
    (hlower : ∃ c, ∀ z, c ≤ f z)
    (hscheme : ∀ k : ℕ, 1 ≤ k →
      -(h⁻¹ ^ 2) • (x (k + 1) - 2 • x k + x (k - 1))
        - (gamma / h) • (x (k + 1) - x k) - grad (x k)
          ∈ subdifferential (fun x => (phi x : EReal)) (h⁻¹ • (x (k + 1) - x k)))
    (E1 : ℝ) (hE1 : E1 = (1 / 2) * ‖h⁻¹ • (x 1 - x 0)‖ ^ 2 + f (x 1) - sInf (Set.range f)) :
    Summable (fun k => ‖x (k + 1) - x k‖) ∧
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      (∑' k, ‖x (k + 2) - x (k + 1)‖) ≤ r⁻¹ * E1 ∧
      (∑' k, ‖x (k + 2) - 2 • x (k + 1) + x k‖ ^ 2) ≤ 2 * h ^ 2 * E1 ∧
      -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
  let d : ℕ → H := fun k => x (k + 1) - x k
  let v : ℕ → H := fun k => h⁻¹ • d k
  let a : ℕ → H := fun k => x (k + 2) - 2 • x (k + 1) + x k
  let E : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖v k‖ ^ 2 + f (x (k + 1)) - sInf (Set.range f)
  have hh0 : h ≠ 0 := ne_of_gt hpos
  have hLpos : 0 < L := by
    by_contra hnot
    have hL0 : L = 0 := le_antisymm (le_of_not_gt hnot) hL
    rw [hL0] at hstep
    norm_num at hstep
    linarith
  have hcoef : 0 ≤ gamma / h - L / 2 := by
    have hmul : h * L ≤ 2 * gamma := by
      field_simp [hLpos.ne'] at hstep
      nlinarith [hstep]
    field_simp [hh0]
    nlinarith [hmul]
  have hbounded : BddBelow (Set.range f) := by
    rcases hlower with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨z, rfl⟩; exact hc z⟩
  have hinf (z : H) : sInf (Set.range f) ≤ f z :=
    csInf_le hbounded ⟨z, rfl⟩
  have hdiff : Differentiable ℝ f := by
    exact fun z => (hgrad z).differentiableAt
  have hfderiv : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z :=
    fun z => (hgrad z).hasFDerivAt
  have hdv (k : ℕ) : d k = h • v k := by
    dsimp [d, v]
    rw [smul_smul]
    field_simp [hh0]
    simp
  have hacc (k : ℕ) : d (k + 1) - d k = a k := by
    dsimp [d, a]
    abel
  have hvacc (k : ℕ) : v (k + 1) - v k = h⁻¹ • a k := by
    have hv : v (k + 1) - v k = h⁻¹ • (d (k + 1) - d k) := by
      dsimp [v, d]
      rw [smul_sub]
      module
    rw [hv]
    rw [hacc]
  have hE_nonneg (k : ℕ) : 0 ≤ E k := by
    dsimp [E]
    have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v k‖ ^ 2 := by positivity
    linarith [hinf (x (k + 1))]
  have hE0 : E 0 = E1 := by
    dsimp [E, v, d]
    simpa using hE1.symm
  have hstep_energy (k : ℕ) :
      E (k + 1) - E k + (gamma / h - L / 2) * ‖d (k + 1)‖ ^ 2 +
        (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 + r * ‖d (k + 1)‖ ≤ 0 := by
    have hm := hscheme (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hq : phi (v (k + 1)) ≤
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1))) (v (k + 1)) := by
      rw [subdifferential] at hm
      have hmi := hm 0
      change (inner ℝ (0 - v (k + 1))
        (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1))) : EReal) +
        (phi (v (k + 1)) : EReal) ≤ (phi 0 : EReal) at hmi
      rw [real_inner_comm, add_comm] at hmi
      norm_cast at hmi
      simpa [v, d, a, Nat.add_assoc, hphi0] using hmi
    have hfric : r * ‖d (k + 1)‖ ≤ h *
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1))) (v (k + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans (hphi_df (v (k + 1))) hq) hpos.le
      have hnorm : ‖d (k + 1)‖ = h * ‖v (k + 1)‖ := by
        rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith [hmul, hnorm]
    have hdesc := descent_lemma f grad L hL hLip hdiff hfderiv (x (k + 1)) (x (k + 2))
    have hdesc' : f (x (k + 2)) - f (x (k + 1)) - (L / 2) * ‖d (k + 1)‖ ^ 2 ≤
        inner ℝ (grad (x (k + 1))) (d (k + 1)) := by
      dsimp [d]
      norm_num [Nat.add_assoc] at hdesc ⊢
      linarith
    have hinert : inner ℝ (v (k + 1) - v k) (v (k + 1)) =
        (1 / 2 : ℝ) * ‖v (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖v k‖ ^ 2 +
          (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (v k) (v (k + 1))]
      ring
    have hkin : (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 =
        (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
      rw [hvacc, norm_smul, Real.norm_eq_abs]
      have hinv : 0 < h⁻¹ := inv_pos.mpr hpos
      rw [abs_of_pos hinv]
      field_simp [hh0]
    have hdamp : (gamma / h) * ‖d (k + 1)‖ ^ 2 =
        gamma * h * ‖v (k + 1)‖ ^ 2 := by
      rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      field_simp [hh0]
    have hscalar : h * inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1))) (v (k + 1)) =
        -inner ℝ (v (k + 1) - v k) (v (k + 1)) - gamma * h * ‖v (k + 1)‖ ^ 2 -
          inner ℝ (grad (x (k + 1))) (d (k + 1)) := by
      rw [hvacc, hdv (k + 1)]
      simp only [inner_sub_left, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
      field_simp [hh0]
    dsimp [E]
    rw [hkin]
    linarith [hfric, hdesc', hscalar, hinert, hdamp]
  have hstep_short (k : ℕ) :
      E (k + 1) - E k + (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 + r * ‖d (k + 1)‖ ≤ 0 := by
    have hnonneg : 0 ≤ (gamma / h - L / 2) * ‖d (k + 1)‖ ^ 2 :=
      mul_nonneg hcoef (sq_nonneg _)
    linarith [hstep_energy k]
  have htel (N : ℕ) : E N + ∑ k ∈ Finset.range N,
      ((1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 + r * ‖d (k + 1)‖) ≤ E 0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep_short N]
  have hsum_d (N : ℕ) : ∑ k ∈ Finset.range N, ‖d (k + 1)‖ ≤ E1 / r := by
    have hacc_nonneg : 0 ≤ ∑ k ∈ Finset.range N, (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro k hk
      positivity
    have htel' := htel N
    rw [Finset.sum_add_distrib] at htel'
    have hfactor : (∑ k ∈ Finset.range N, r * ‖d (k + 1)‖) =
        r * (∑ k ∈ Finset.range N, ‖d (k + 1)‖) := by rw [Finset.mul_sum]
    rw [hfactor, hE0] at htel'
    apply (le_div_iff₀ hr).mpr
    linarith [hE_nonneg N]
  have hsum_a (N : ℕ) : ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 ≤ 2 * h ^ 2 * E1 := by
    have hlen_nonneg : 0 ≤ ∑ k ∈ Finset.range N, r * ‖d (k + 1)‖ := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg hr.le (norm_nonneg _)
    have htel' := htel N
    rw [Finset.sum_add_distrib, hE0] at htel'
    have hscale : (1 / (2 * h ^ 2)) * (∑ k ∈ Finset.range N, ‖a k‖ ^ 2) ≤ E1 := by
      rw [Finset.mul_sum]
      linarith [hE_nonneg N]
    have hp : 0 < 2 * h ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hscale hp.le
    have hcancel : (2 * h ^ 2) * ((1 / (2 * h ^ 2)) *
        (∑ k ∈ Finset.range N, ‖a k‖ ^ 2)) = ∑ k ∈ Finset.range N, ‖a k‖ ^ 2 := by
      field_simp [hh0]
    rw [hcancel] at hm
    simpa [mul_assoc] using hm
  have hs_d_tail : Summable (fun k => ‖d (k + 1)‖) :=
    summable_of_sum_range_le (fun k => norm_nonneg _) hsum_d
  have hs_d : Summable (fun k => ‖d k‖) :=
    (summable_nat_add_iff (f := fun k => ‖d k‖) 1).mp hs_d_tail
  have htsum_d : (∑' k, ‖d (k + 1)‖) ≤ E1 / r :=
    Real.tsum_le_of_sum_range_le (fun k => norm_nonneg _) hsum_d
  have htsum_a : (∑' k, ‖a k‖ ^ 2) ≤ 2 * h ^ 2 * E1 :=
    Real.tsum_le_of_sum_range_le (fun k => sq_nonneg _) hsum_a
  obtain ⟨xInf, hxInf⟩ := ipgdf_tendsto_of_summable_successive_norm x (by simpa [d] using hs_d)
  have hd0 : Filter.Tendsto d Filter.atTop (nhds (0 : H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact Summable.tendsto_atTop_zero hs_d
  have hshift : Filter.Tendsto (fun k : ℕ => k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_succ k) Filter.tendsto_id
  have hd1 : Filter.Tendsto (fun k : ℕ => d (k + 1)) Filter.atTop (nhds (0 : H)) :=
    hd0.comp hshift
  have hv1 : Filter.Tendsto (fun k : ℕ => v (k + 1)) Filter.atTop (nhds (0 : H)) := by
    simpa [v] using
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => h⁻¹) Filter.atTop (nhds h⁻¹)).smul hd1)
  have ha0 : Filter.Tendsto a Filter.atTop (nhds (0 : H)) := by
    have : Filter.Tendsto (fun k : ℕ => d (k + 1) - d k) Filter.atTop (nhds (0 : H)) := by
      simpa using hd1.sub hd0
    simpa [hacc] using this
  have hxshift : Filter.Tendsto (fun k : ℕ => x (k + 1)) Filter.atTop (nhds xInf) :=
    hxInf.comp hshift
  let p : ℕ → H := fun k =>
    -(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1))
  have hp : Filter.Tendsto p Filter.atTop (nhds (-grad xInf)) := by
    have hgradlim : Filter.Tendsto (fun k : ℕ => grad (x (k + 1))) Filter.atTop (nhds (grad xInf)) :=
      hLip.continuous.tendsto xInf |>.comp hxshift
    have htmp :=
      (((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => -(h⁻¹ ^ 2)) Filter.atTop
        (nhds (-(h⁻¹ ^ 2)))).smul ha0).sub
        (((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => gamma / h) Filter.atTop
          (nhds (gamma / h))).smul hd1).add hgradlim))
    convert htmp using 1
    · ext k
      simp [p]
      abel
    · simp
  have hmem : ∀ k, p k ∈ subdifferential (fun x => (phi x : EReal)) (v (k + 1)) := by
    intro k
    simpa [p, v, d, a, Nat.add_assoc] using
      hscheme (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hcrit : -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 :=
    ipgdf_convexSubdifferential_closed_strong hphi_cont hv1 hp hmem
  refine ⟨?_, xInf, hxInf, ?_, ?_, hcrit⟩
  · simpa [d] using hs_d
  · simpa [d, div_eq_inv_mul, mul_comm] using htsum_d
  · simpa [a] using htsum_a
