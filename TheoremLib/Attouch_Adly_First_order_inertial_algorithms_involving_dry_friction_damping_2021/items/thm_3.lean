import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.algo_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_2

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


private theorem closedBall_subset_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ) (r : ℝ)
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r) :
    Metric.closedBall (0 : H) r ⊆ subdifferential (fun x => (phi x : EReal)) 0 := by
  have hclosed : IsClosed (subdifferential (fun x => (phi x : EReal)) 0) := by
    rw [subdifferential]
    change IsClosed {u : H | ∀ y, (inner ℝ (y - 0) u : EReal) + (phi 0 : EReal) ≤ (phi y : EReal)}
    rw [show {u : H | ∀ y, (inner ℝ (y - 0) u : EReal) + (phi 0 : EReal) ≤ (phi y : EReal)} =
      ⋂ y : H, {u : H | inner ℝ (y - 0) u + phi 0 ≤ phi y} by
        ext u; simp [← EReal.coe_add]]
    exact isClosed_iInter fun y => isClosed_le (by fun_prop) continuous_const
  rw [← closure_ball (0 : H) hr.ne']
  exact closure_minimal hDF.ball_subset hclosed

/-- A dry-friction ball yields the linear coercive lower bound used in (33). -/
theorem dry_friction_linear_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ) (r : ℝ)
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r) (v : H) :
    r * ‖v‖ ≤ phi v := by
  by_cases hv : v = 0
  · simp [hv, hDF.value_at_zero]
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmem : (r / ‖v‖) • v ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
      apply closedBall_subset_subdifferential phi r hDF hr
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hnorm)]
      field_simp [hnorm.ne']
      norm_num
    have hs : (phi v : EReal) ≥ (phi 0 : EReal) +
        (inner ℝ ((r / ‖v‖) • v) (v - 0) : EReal) := by
      have hv' := hmem v
      change (inner ℝ (v - 0) ((r / ‖v‖) • v) : EReal) + (phi 0 : EReal) ≤ (phi v : EReal) at hv'
      rw [real_inner_comm, add_comm] at hv'
      change (phi v : EReal) ≥ (phi 0 : EReal) +
        (inner ℝ ((r / ‖v‖) • v) (v - 0) : EReal) at hv'
      exact hv'
    rw [hDF.value_at_zero, sub_zero, inner_smul_left,
      real_inner_self_eq_norm_sq] at hs
    rw [show (starRingEnd ℝ) (r / ‖v‖) = r / ‖v‖ by simp] at hs
    norm_cast at hs
    calc
      r * ‖v‖ = (r / ‖v‖) * ‖v‖ ^ 2 := by field_simp [hnorm.ne']
      _ ≤ phi v := by linarith

/-- The first-order condition encoded by a selected proximal minimizer. -/
private theorem proximal_minimizer_subgradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi : H → ℝ) (lam : ℝ) (z p : H) (hlam : 0 < lam)
    (hconv : ConvexOn ℝ Set.univ phi)
    (hmin : ∀ eta : H, lam * phi p + (1 / 2) * ‖z - p‖ ^ 2 ≤
      lam * phi eta + (1 / 2) * ‖z - eta‖ ^ 2) :
    lam⁻¹ • (z - p) ∈ subdifferential (fun x => (phi x : EReal)) p := by
  have hp : IsMinOn (fun w : H => phi w + ‖w - z‖ ^ 2 / (2 * lam)) Set.univ p := by
    intro w _
    change phi p + ‖p - z‖ ^ 2 / (2 * lam) ≤ phi w + ‖w - z‖ ^ 2 / (2 * lam)
    have hw := hmin w
    have hrewrite_p : ‖z - p‖ ^ 2 = ‖p - z‖ ^ 2 := by rw [norm_sub_rev]
    have hrewrite_w : ‖z - w‖ ^ 2 = ‖w - z‖ ^ 2 := by rw [norm_sub_rev]
    rw [hrewrite_p, hrewrite_w] at hw
    field_simp [hlam.ne']
    nlinarith [hw]
  rw [subdifferential]
  intro eta
  have hreal : phi p + inner ℝ (lam⁻¹ • (z - p)) (eta - p) ≤ phi eta := by
      by_contra h
      push Not at h
      simp only [inv_eq_one_div] at h
      let d : H := eta - p
      let gap : ℝ := phi p + inner ℝ ((1 / lam) • (z - p)) d - phi eta
      have hgap : 0 < gap := by
        dsimp [gap, d]
        linarith
      let C : ℝ := ‖d‖ ^ 2 / (2 * lam)
      have hC : 0 ≤ C := by
        dsimp [C]
        exact div_nonneg (sq_nonneg _) (by positivity)
      let t : ℝ := gap / (2 * (C + gap))
      have hden : 0 < 2 * (C + gap) := by positivity
      have ht : 0 < t := by
        dsimp [t]
        exact div_pos hgap hden
      have ht_lt_one : t < 1 := by
        have ht_le_half : t ≤ 1 / 2 := by
          apply (div_le_iff₀ hden).2
          dsimp [t]
          nlinarith [hC]
        linarith
      have htC_lt_gap : t * C < gap := by
        have ht_eq : t * (2 * (C + gap)) = gap := by
          dsimp [t]
          field_simp
        nlinarith [hC, hgap, ht]
      have hconv' := hconv.2 (Set.mem_univ p) (Set.mem_univ eta)
        (sub_nonneg.mpr (le_of_lt ht_lt_one)) (le_of_lt ht) (by ring)
      have hmin' := hp (Set.mem_univ ((1 - t) • p + t • eta))
      change phi p + ‖p - z‖ ^ 2 / (2 * lam) ≤
        phi ((1 - t) • p + t • eta) + ‖(1 - t) • p + t • eta - z‖ ^ 2 / (2 * lam) at hmin'
      have hcomb :
          phi p + ‖p - z‖ ^ 2 / (2 * lam) ≤
            (1 - t) * phi p + t * phi eta + ‖(1 - t) • p + t • eta - z‖ ^ 2 / (2 * lam) := by
        calc
          phi p + ‖p - z‖ ^ 2 / (2 * lam) ≤
              phi ((1 - t) • p + t • eta) + ‖(1 - t) • p + t • eta - z‖ ^ 2 / (2 * lam) := hmin'
          _ ≤ (1 - t) * phi p + t * phi eta + ‖(1 - t) • p + t • eta - z‖ ^ 2 / (2 * lam) := by
            have hc : phi ((1 - t) • p + t • eta) ≤ (1 - t) * phi p + t * phi eta := by
              simpa [smul_eq_mul] using hconv'
            linarith
      have hu : (1 - t) • p + t • eta - z = (p - z) + t • d := by
        dsimp [d]
        module
      have hnorm : ‖(1 - t) • p + t • eta - z‖ ^ 2 =
          ‖p - z‖ ^ 2 + 2 * t * inner ℝ (p - z) d + t ^ 2 * ‖d‖ ^ 2 := by
        rw [hu, norm_add_sq_real]
        rw [inner_smul_right]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        ring
      have hlinear : inner ℝ ((1 / lam) • (z - p)) d = - inner ℝ (p - z) d / lam := by
        rw [inner_smul_left]
        have hpz : z - p = -(p - z) := by module
        rw [hpz, inner_neg_left]
        rw [div_eq_mul_inv]
        rw [starRingEnd_apply, star_trivial]
        ring
      have hdescent : 0 ≤ -gap + t * C := by
        rw [hnorm] at hcomb
        dsimp [gap, C]
        rw [hlinear]
        field_simp [ne_of_gt hlam] at hcomb ⊢
        nlinarith
      linarith
  change (inner ℝ (eta - p) (lam⁻¹ • (z - p)) : EReal) + (phi p : EReal) ≤ (phi eta : EReal)
  simpa [real_inner_comm, add_comm, ← EReal.coe_add] using hreal


/-- Vanishing perturbations preserve the IPGDF convergence conclusions. -/
theorem perturbed_ipgdf_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x e : ℕ → H) (phi : H → ℝ) (grad : H → H) (r h gamma : ℝ)
    (f : H → ℝ) (L : ℝ) (hL : 0 ≤ L) (hgrad : ∀ z, HasGradientAt f (grad z) z) (hLip : LipschitzWith ⟨L, hL⟩ grad)
    (hbase : HasDryFrictionAtRadius phi r) (hf_phi : phi.toEReal ∈ Γ₀(H))
    (hlower : ∃ c, ∀ z, c ≤ f z)
    (hr : 0 < r) (hparams : 0 < h ∧ 0 < gamma ∧ h ≤ 2 * gamma / L)
    (lam : ℝ) (hlam : 0 < lam) (hlam_def : lam = h / (1 + h * gamma))
    (hupdate : ∀ k : ℕ, 1 ≤ k → x (k + 1) = x k + h • Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi]
      ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - lam • grad (x k) + lam • e k))
    (he : Filter.Tendsto e Filter.atTop (nhds 0)) :
    ∃ xInf, Summable (fun k => ‖x (k + 1) - x k‖) ∧ Filter.Tendsto x Filter.atTop (nhds xInf) ∧
    -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 ∧
    (-grad xInf ∈ interior (subdifferential (fun x => (phi x : EReal)) 0) → ∃ k0, ∀ k ≥ k0,
      ‖x k - xInf‖ ≤ (1 / Real.sqrt (1 + 2 * h * gamma)) ^ k * ‖x (k0 + 1) - x k0‖ /
        (1 - 1 / Real.sqrt (1 + 2 * h * gamma))) ∧
    (‖grad xInf‖ < r → ∃ k0, ∀ k ≥ k0, x k = xInf) := by
  rcases hparams with ⟨hh, hgamma, hstep⟩
  have hh0 : h ≠ 0 := hh.ne'
  have hscheme (k : ℕ) (hk : 1 ≤ k) :
      -(h⁻¹ ^ 2) • (x (k + 1) - 2 • x k + x (k - 1)) -
          (gamma / h) • (x (k + 1) - x k) - grad (x k) + e k
        ∈ subdifferential (fun x => (phi x : EReal)) (h⁻¹ • (x (k + 1) - x k)) := by
    let z : H := (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
      lam • grad (x k) + lam • e k
    let γ : PosReal := ⟨lam, hlam⟩
    have hγf (y : H) : ((γ • phi.toEReal) y : EReal) = (((lam * phi y : ℝ) : EReal)) := by
      simp [γ, Function.toEReal_apply, EReal.coe_mul]
    have hprox_z : ∀ eta, lam * phi (Prox[γ, phi.toEReal, hf_phi] z) +
        (1 / 2) * ‖z - Prox[γ, phi.toEReal, hf_phi] z‖ ^ 2 ≤
        lam * phi eta + (1 / 2) * ‖z - eta‖ ^ 2 := by
      have hpz : IsProxPoint (γ • phi.toEReal) z (Prox[γ, phi.toEReal, hf_phi] z) := by
        exact proximityOperator_isProxPoint (f := γ • phi.toEReal)
          (hasUniqueProxPoint_of_mem_gammaZero (smul_mem_gammaZero phi.toEReal hf_phi γ)) z
      rw [IsProxPoint, proximalPoints, mem_argmin_iff, isMinOn_univ_iff] at hpz
      intro eta
      have heta := hpz eta
      simp only [proximalObjective, hγf] at heta
      exact_mod_cast heta
    have hv : h⁻¹ • (x (k + 1) - x k) = Prox[γ, phi.toEReal, hf_phi] z := by
      rw [hupdate k hk]
      dsimp [z, γ]
      rw [add_sub_cancel_left, smul_smul]
      field_simp [hh0]
      simp
    have hbridge := proximal_minimizer_subgradient_local phi lam z
      (Prox[γ, phi.toEReal, hf_phi] z) hlam hbase.convex hprox_z
    rw [← hv] at hbridge
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hfirst : lam⁻¹ * (h * (1 + h * gamma))⁻¹ = h⁻¹ ^ 2 := by
      rw [hlam_def]
      field_simp [hh0, hlam0]
    have hsecond : lam⁻¹ * h⁻¹ = h⁻¹ ^ 2 + gamma / h := by
      rw [hlam_def]
      field_simp [hh0, hlam0]
    have hrewrite : lam⁻¹ • (z - h⁻¹ • (x (k + 1) - x k)) =
        -(h⁻¹ ^ 2) • (x (k + 1) - 2 • x k + x (k - 1)) -
          (gamma / h) • (x (k + 1) - x k) - grad (x k) + e k := by
      dsimp [z]
      rw [smul_sub, smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
      have hcancel : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam0
      simp only [hcancel, one_smul]
      rw [hfirst]
      rw [smul_smul]
      rw [hsecond]
      module
    rwa [hrewrite] at hbridge
  let d : ℕ → H := fun k => x (k + 1) - x k
  let v : ℕ → H := fun k => h⁻¹ • d k
  let a : ℕ → H := fun k => x (k + 2) - 2 • x (k + 1) + x k
  let E : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖v k‖ ^ 2 +
    f (x (k + 1)) - sInf (Set.range f)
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
  have hinf (z : H) : sInf (Set.range f) ≤ f z := csInf_le hbounded ⟨z, rfl⟩
  have hdiff : Differentiable ℝ f := fun z => (hgrad z).differentiableAt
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
    rw [hv, hacc]
  have hE_nonneg (k : ℕ) : 0 ≤ E k := by
    dsimp [E]
    have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v k‖ ^ 2 := by positivity
    linarith [hinf (x (k + 1))]
  have hstep_energy (k : ℕ) :
      E (k + 1) - E k + (gamma / h - L / 2) * ‖d (k + 1)‖ ^ 2 +
        (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 + r * ‖d (k + 1)‖ ≤
          inner ℝ (e (k + 1)) (d (k + 1)) := by
    have hm := hscheme (k + 1) (Nat.succ_pos k)
    have hq : phi (v (k + 1)) ≤
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1)) + e (k + 1)) (v (k + 1)) := by
      rw [subdifferential] at hm
      have hmi := hm 0
      change (inner ℝ (0 - v (k + 1)) (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1)) + e (k + 1)) : EReal) +
        (phi (v (k + 1)) : EReal) ≤ (phi 0 : EReal) at hmi
      rw [real_inner_comm, add_comm] at hmi
      norm_cast at hmi
      simpa [v, d, a, Nat.add_assoc, hbase.value_at_zero] using hmi
    have hfric : r * ‖d (k + 1)‖ ≤ h *
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1)) + e (k + 1)) (v (k + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans (dry_friction_linear_lower_bound phi r hbase hr (v (k + 1))) hq) hh.le
      have hnorm : ‖d (k + 1)‖ = h * ‖v (k + 1)‖ := by
        rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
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
      have hinv : 0 < h⁻¹ := inv_pos.mpr hh
      rw [abs_of_pos hinv]
      field_simp [hh0]
    have hdamp : (gamma / h) * ‖d (k + 1)‖ ^ 2 =
        gamma * h * ‖v (k + 1)‖ ^ 2 := by
      rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      field_simp [hh0]
    have hscalar : h * inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
        grad (x (k + 1)) + e (k + 1)) (v (k + 1)) =
        -inner ℝ (v (k + 1) - v k) (v (k + 1)) - gamma * h * ‖v (k + 1)‖ ^ 2 -
          inner ℝ (grad (x (k + 1))) (d (k + 1)) + inner ℝ (e (k + 1)) (d (k + 1)) := by
      rw [hvacc, hdv (k + 1)]
      simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
      field_simp [hh0]
    dsimp [E]
    rw [hkin]
    linarith [hfric, hdesc', hscalar, hinert, hdamp]

  have he_small : ∀ᶠ k in Filter.atTop, ‖e (k + 1)‖ < r / 2 := by
    have hshift : Filter.Tendsto (fun k : ℕ => k + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => Nat.le_succ k) Filter.tendsto_id
    have hnorm : Filter.Tendsto (fun k => ‖e (k + 1)‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using (he.comp hshift).norm
    exact hnorm.eventually (eventually_lt_nhds (half_pos hr))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he_small
  have hshort (k : ℕ) (hk : N ≤ k) : E (k + 1) + (r / 2) * ‖d (k + 1)‖ ≤ E k := by
    have hnonneg := mul_nonneg hcoef (sq_nonneg ‖d (k + 1)‖)
    have hinert : 0 ≤ (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 := by positivity
    have hup : inner ℝ (e (k + 1)) (d (k + 1)) ≤ (r / 2) * ‖d (k + 1)‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hN k hk).le (norm_nonneg _))
    linarith [hstep_energy k]
  have htel (M : ℕ) : E (N + M) + (r / 2) * (∑ k ∈ Finset.range M, ‖d (N + k + 1)‖) ≤ E N := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := hshort (N + M) (Nat.le_add_right _ _)
      rw [Nat.add_succ]
      linarith
  have hsum (M : ℕ) : ∑ k ∈ Finset.range M, ‖d (N + k + 1)‖ ≤ E N / (r / 2) := by
    apply (le_div_iff₀ (half_pos hr)).mpr
    linarith [htel M, hE_nonneg (N + M)]
  have hsTail : Summable (fun k : ℕ => ‖d (k + (N + 1))‖) := by
    have heq : (fun k : ℕ => ‖d (k + (N + 1))‖) = fun k => ‖d (N + k + 1)‖ := by
      funext k
      rw [show k + (N + 1) = N + k + 1 by omega]
    rw [heq]
    exact summable_of_sum_range_le (fun k => norm_nonneg _) hsum
  have hs_d : Summable (fun k => ‖d k‖) :=
    (summable_nat_add_iff (f := fun k => ‖d k‖) (N + 1)).mp hsTail
  obtain ⟨xInf, hxInf⟩ := ipgdf_tendsto_of_summable_successive_norm x hs_d
  have hd0 : Filter.Tendsto d Filter.atTop (nhds (0 : H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact Summable.tendsto_atTop_zero hs_d
  have hshift : Filter.Tendsto (fun k : ℕ => k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_succ k) Filter.tendsto_id
  have hd1 : Filter.Tendsto (fun k : ℕ => d (k + 1)) Filter.atTop (nhds (0 : H)) :=
    hd0.comp hshift
  have hv1 : Filter.Tendsto (fun k : ℕ => v (k + 1)) Filter.atTop (nhds (0 : H)) := by
    simpa [v] using hd1.const_smul h⁻¹
  have ha0 : Filter.Tendsto a Filter.atTop (nhds (0 : H)) := by
    have hh' : Filter.Tendsto (fun k : ℕ => d (k + 1) - d k) Filter.atTop (nhds (0 : H)) := by
      simpa using hd1.sub hd0
    simpa only [hacc] using hh'
  have hxshift : Filter.Tendsto (fun k : ℕ => x (k + 1)) Filter.atTop (nhds xInf) :=
    hxInf.comp hshift
  let p : ℕ → H := fun k =>
    -(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1)) + e (k + 1)
  have hp : Filter.Tendsto p Filter.atTop (nhds (-grad xInf)) := by
    have hgradlim : Filter.Tendsto (fun k : ℕ => grad (x (k + 1))) Filter.atTop (nhds (grad xInf)) :=
      (hLip.continuous.tendsto xInf).comp hxshift
    have hp0 := ((((ha0.const_smul (-(h⁻¹ ^ 2))).sub (hd1.const_smul (gamma / h))).sub
      hgradlim).add (he.comp hshift))
    simpa [p] using hp0
  have hmem : ∀ k, p k ∈ subdifferential (fun z => (phi z : EReal)) (v (k + 1)) := by
    intro k
    simpa [p, v, d, a, Nat.add_assoc] using hscheme (k + 1) (Nat.succ_pos k)
  have hcrit : -grad xInf ∈ subdifferential (fun z => (phi z : EReal)) 0 :=
    ipgdf_convexSubdifferential_closed_strong hbase.continuous hv1 hp hmem
  have hstop (hinterior : -grad xInf ∈ interior (subdifferential (fun z => (phi z : EReal)) 0)) :
      ∃ K, ∀ k ≥ K, x k = xInf := by
    have hprev : Filter.Tendsto (fun k : ℕ => x k - x (k - 1)) Filter.atTop (nhds 0) := by
      simpa using hxInf.sub (hxInf.comp (Filter.tendsto_sub_atTop_nat 1))
    let z : ℕ → H := fun k => (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
      lam • grad (x k) + lam • e k
    have hgradlim : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds (grad xInf)) :=
      (hLip.continuous.tendsto xInf).comp hxInf
    have hzlim : Filter.Tendsto (fun k => lam⁻¹ • z k) Filter.atTop (nhds (-grad xInf)) := by
      have hfirst := hprev.const_smul (lam⁻¹ * (h * (1 + h * gamma))⁻¹)
      have hcancel : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hlam.ne'
      have hlim := (hfirst.sub hgradlim).add he
      simpa only [z, smul_add, smul_sub, smul_smul, hcancel, one_smul, smul_zero, zero_sub, add_zero]
        using hlim
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (hzlim.eventually (mem_interior_iff_mem_nhds.mp hinterior))
    let K := max K₀ 1
    have hstationary (k : ℕ) (hk : K ≤ k) : x (k + 1) = x k := by
      have hz : Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi] (z k) = 0 := by
        simpa using (proximityOperator_eq_zero_of_inv_smul_mem_subdifferential
          (fun z : H => (phi z : EReal)) (isProper_coe_real phi) hf_phi ⟨lam, hlam⟩ (z k) (hK₀ k ((le_max_left K₀ 1).trans hk)))
      rw [hupdate k ((le_max_right K₀ 1).trans hk)]
      change x k + h • Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi] (z k) = x k
      simp [hz]
    have htail : ∀ n : ℕ, x (K + n) = x K := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [← Nat.add_assoc, hstationary _ (Nat.le_add_right K n), ih]
    have htail' (k : ℕ) (hk : K ≤ k) : x k = x K := by
      rw [show k = K + (k - K) by omega]
      exact htail (k - K)
    have hxK : x K = xInf := tendsto_nhds_unique (tendsto_atTop_of_eventually_const htail') hxInf
    exact ⟨K, fun k hk => (htail' k hk).trans hxK⟩
  refine ⟨xInf, hs_d, hxInf, hcrit, ?_, ?_⟩
  · intro hinterior
    obtain ⟨K, hK⟩ := hstop hinterior
    refine ⟨K, fun k hk => ?_⟩
    rw [hK k hk, hK (K + 1) (Nat.le_succ K), hK K le_rfl]
    simp
  · intro hnorm
    apply hstop
    apply interior_maximal hbase.ball_subset Metric.isOpen_ball
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hnorm
