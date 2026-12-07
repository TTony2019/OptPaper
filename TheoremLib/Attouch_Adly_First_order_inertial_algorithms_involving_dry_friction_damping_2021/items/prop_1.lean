import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_3
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_1

open ERealFunction

private theorem summable_norm_of_nonnegative_energy_descent {H : Type*}
    [NormedAddCommGroup H] {E : ℕ → ℝ} {d : ℕ → H} {c : ℝ} (hc : 0 < c)
    (hE : ∀ k, 0 ≤ E k)
    (hstep : ∀ k, E (k + 1) - E k + c * ‖d k‖ ≤ 0) :
    Summable (fun k => ‖d k‖) := by
  apply summable_of_sum_range_le (fun _ => norm_nonneg _)
  intro n
  have hterm : ∀ k, c * ‖d k‖ ≤ E k - E (k + 1) := by
    intro k
    linarith [hstep k]
  have hsum := (Finset.range n).sum_le_sum fun k hk => hterm k
  have htel : ∑ k ∈ Finset.range n, (E k - E (k + 1)) = E 0 - E n := by
    rw [show (fun k => E k - E (k + 1)) = fun k => -(E (k + 1) - E k) by
      funext k
      ring_nf]
    rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
    ring_nf
  rw [htel] at hsum
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, ‖d k‖ := by positivity
  rw [← Finset.mul_sum] at hsum
  have hbound : c * ∑ k ∈ Finset.range n, ‖d k‖ ≤ E 0 := by
    linarith [hE n]
  apply (le_div_iff₀ hc).2
  simpa [mul_comm] using hbound

private theorem tendsto_of_summable_successive_norm {H : Type*} [NormedAddCommGroup H]
    [CompleteSpace H] {x : ℕ → H}
    (hs : Summable (fun k => ‖x (k + 1) - x k‖)) :
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  simpa [dist_eq_norm_sub, norm_sub_rev] using hs

private theorem real_convexSubdifferential_strong_weak_closed {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ)
    (hcont : Continuous phi) {xn un : ℕ → H} {x u : H}
    (hxn : Filter.Tendsto xn Filter.atTop (nhds x))
    (hun : Filter.Tendsto (fun n => toWeakSpace ℝ H (un n)) Filter.atTop
      (nhds (toWeakSpace ℝ H u)))
    (hmem : ∀ n, un n ∈ subdifferential (fun x => (phi x : EReal)) (xn n)) :
    u ∈ subdifferential (fun x => (phi x : EReal)) x := by
  rw [subdifferential]
  intro y
  have hdelta : Filter.Tendsto (fun n => x - xn n) Filter.atTop (nhds (0 : H)) := by
    simpa [sub_self] using
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (nhds x)).sub hxn)
  rcases isBounded_iff_forall_norm_le.mp (bounded_range_of_tendsto_weakly hun) with ⟨M, hM⟩
  have hnorm : Filter.Tendsto (fun n => ‖x - xn n‖) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hdelta.norm
  have habs : Filter.Tendsto (fun n => |inner ℝ (un n) (x - xn n)|) Filter.atTop
      (nhds 0) := by
    have hprod : Filter.Tendsto (fun n => M * ‖x - xn n‖) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using hnorm.const_mul M
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
      hprod
    · exact fun _ => abs_nonneg _
    · intro n
      calc
        |inner ℝ (un n) (x - xn n)| ≤ ‖un n‖ * ‖x - xn n‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖x - xn n‖ :=
          mul_le_mul_of_nonneg_right (hM _ (Set.mem_range_self _)) (norm_nonneg _)
  have hzero : Filter.Tendsto (fun n => inner ℝ (un n) (x - xn n)) Filter.atTop
      (nhds 0) := (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hfixed := (weakConvergence_iff_forall_tendsto_inner_right un u).1 hun (y - x)
  have hinner : Filter.Tendsto (fun n => inner ℝ (un n) (y - xn n)) Filter.atTop
      (nhds (inner ℝ u (y - x))) := by
    have hdecomp : (fun n => inner ℝ (un n) (y - xn n)) =
        (fun n => inner ℝ (un n) (y - x) + inner ℝ (un n) (x - xn n)) := by
      funext n
      rw [show y - xn n = (y - x) + (x - xn n) by abel, inner_add_right]
    rw [hdecomp]
    simpa using hfixed.add hzero
  have hright : Filter.Tendsto (fun n => phi (xn n) + inner ℝ (un n) (y - xn n))
      Filter.atTop (nhds (phi x + inner ℝ u (y - x))) :=
    (hcont.tendsto x |>.comp hxn).add hinner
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
    rw [norm_sub_rev z p, norm_sub_rev z w] at hw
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
      have ht : 0 < t := div_pos hgap hden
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
        rw [hu, norm_add_sq_real, inner_smul_right]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        ring_nf
      have hlinear : inner ℝ ((1 / lam) • (z - p)) d = - inner ℝ (p - z) d / lam := by
        rw [inner_smul_left]
        have hpz : z - p = -(p - z) := by module
        rw [hpz, inner_neg_left, div_eq_mul_inv, starRingEnd_apply, star_trivial]
        ring_nf
      have hdescent : 0 ≤ -gap + t * C := by
        rw [hnorm] at hcomb
        dsimp [gap, C]
        rw [hlinear]
        field_simp [ne_of_gt hlam] at hcomb ⊢
        nlinarith
      linarith
  change (inner ℝ (eta - p) (lam⁻¹ • (z - p)) : EReal) + (phi p : EReal) ≤ (phi eta : EReal)
  simpa [real_inner_comm, add_comm, ← EReal.coe_add] using hreal


/-- Uniformly bounded perturbations below the dry-friction threshold yield a residual equilibrium. -/
theorem bounded_perturbation_residual_equilibrium {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x e : ℕ → H) (phi : H → ℝ) (grad : H → H) (r r' : ℝ)
    (f : H → ℝ) (L h gamma : ℝ) (hr : 0 < r) (hthreshold : 0 < r' ∧ r' < r) (he : ∀ k, ‖e k‖ ≤ r')
    (hDF : HasDryFrictionAtRadius phi r) (hf_phi : phi.toEReal ∈ Γ₀(H))
    (hlower : ∃ c, ∀ z, c ≤ f z)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hL : 0 ≤ L)
    (hLip : LipschitzWith ⟨L, hL⟩ grad)
    (hparams : 0 < h ∧ 0 < gamma ∧ h ≤ 2 * gamma / L)
    (lam : ℝ) (hlam : 0 < lam) (hlam_def : lam = h / (1 + h * gamma))
    (hupdate : ∀ k : ℕ, 1 ≤ k → x (k + 1) = x k + h • Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi]
      ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - lam • grad (x k) + lam • e k)) :
    ∃ xInf, Summable (fun k => ‖x (k + 1) - x k‖) ∧ Filter.Tendsto x Filter.atTop (nhds xInf) ∧
    ∃ residual, ‖residual‖ ≤ r' ∧ residual - grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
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
      (Prox[γ, phi.toEReal, hf_phi] z) hlam hDF.toHasDryFriction.convex hprox_z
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
      rw [hfirst, smul_smul, hsecond]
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
    have hm := hscheme (k + 1) (by omega)
    have hq : phi (v (k + 1)) ≤ inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1)) + e (k + 1)) (v (k + 1)) := by
      rw [subdifferential] at hm
      have hmi := hm 0
      change (inner ℝ (0 - v (k + 1)) (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1)) + e (k + 1)) : EReal) +
        (phi (v (k + 1)) : EReal) ≤ (phi 0 : EReal) at hmi
      rw [real_inner_comm, add_comm] at hmi
      norm_cast at hmi
      simpa [v, d, a, Nat.add_assoc, hDF.toHasDryFriction.value_at_zero] using hmi
    have hfric : r * ‖d (k + 1)‖ ≤ h * inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) •
        d (k + 1) - grad (x (k + 1)) + e (k + 1)) (v (k + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans (dry_friction_linear_lower_bound phi r hDF hr (v (k + 1))) hq) hh.le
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
      ring_nf
    have hkin : (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 =
        (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
      rw [hvacc, norm_smul, Real.norm_eq_abs]
      have hinv : 0 < h⁻¹ := inv_pos.mpr hh
      rw [abs_of_pos hinv]
      field_simp [hh0]
    have hdamp : (gamma / h) * ‖d (k + 1)‖ ^ 2 = gamma * h * ‖v (k + 1)‖ ^ 2 := by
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
  have hstrict (k : ℕ) : E (k + 1) - E k + (r - r') * ‖d (k + 1)‖ ≤ 0 := by
    have hinter : inner ℝ (e (k + 1)) (d (k + 1)) ≤ r' * ‖d (k + 1)‖ := by
      calc
        inner ℝ (e (k + 1)) (d (k + 1)) ≤ ‖e (k + 1)‖ * ‖d (k + 1)‖ := real_inner_le_norm _ _
        _ ≤ r' * ‖d (k + 1)‖ := mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)
    have hq := hstep_energy k
    have hq1 : 0 ≤ (gamma / h - L / 2) * ‖d (k + 1)‖ ^ 2 := mul_nonneg hcoef (sq_nonneg _)
    have hq2 : 0 ≤ (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 := by positivity
    linarith
  have hs : Summable (fun k => ‖d k‖) := by
    apply (summable_nat_add_iff 1).1
    apply summable_norm_of_nonnegative_energy_descent (E := E)
      (d := fun k => d (k + 1)) (c := r - r') (by linarith [hthreshold.2])
    · exact hE_nonneg
    · exact hstrict
  have hs' : Summable (fun k => ‖x (k + 1) - x k‖) := by simpa [d] using hs
  rcases tendsto_of_summable_successive_norm hs' with ⟨xInf, hx⟩
  have hd0 : Filter.Tendsto d Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hn : Filter.Tendsto (fun k => (‖d k‖).toNNReal) Filter.atTop (nhds 0) :=
      NNReal.tendsto_atTop_zero_of_summable hs.toNNReal
    simpa using (NNReal.continuous_coe.continuousAt.tendsto.comp hn)
  have heshift_bdd : Bornology.IsBounded (Set.range (fun k => e (k + 1))) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨r', ?_⟩
    rintro _ ⟨k, rfl⟩
    exact he _
  rcases bounded_sequence_has_weakly_convergent_subsequence (fun k => e (k + 1)) heshift_bdd with
    ⟨residual, idx, hidx, hweak⟩
  have hres_norm : ‖residual‖ ≤ r' := by
    by_cases hz : residual = 0
    · simpa [hz] using hthreshold.1.le
    have htest := (weakConvergence_iff_forall_tendsto_inner_right
      (fun j => e (idx j + 1)) residual).1 hweak residual
    have hupper : ∀ j, inner ℝ (e (idx j + 1)) residual ≤ r' * ‖residual‖ := by
      intro j
      calc
        inner ℝ (e (idx j + 1)) residual ≤ ‖e (idx j + 1)‖ * ‖residual‖ := real_inner_le_norm _ _
        _ ≤ r' * ‖residual‖ := mul_le_mul_of_nonneg_right (he _) (norm_nonneg _)
    have hlim : ‖residual‖ ^ 2 ≤ r' * ‖residual‖ := by
      have := le_of_tendsto htest (Filter.Eventually.of_forall hupper)
      simpa [real_inner_self_eq_norm_sq] using this
    have hpos : 0 < ‖residual‖ := norm_pos_iff.mpr hz
    nlinarith
  refine ⟨xInf, hs', hx, residual, hres_norm, ?_⟩
  have hdidx : Filter.Tendsto (fun j => d (idx j)) Filter.atTop (nhds 0) :=
    hd0.comp hidx.tendsto_atTop
  have hdidx1 : Filter.Tendsto (fun j => d (idx j + 1)) Filter.atTop (nhds 0) := by
    have hdshift : Filter.Tendsto (fun k => d (k + 1)) Filter.atTop (nhds 0) :=
      hd0.comp (Filter.tendsto_add_atTop_nat 1)
    exact hdshift.comp hidx.tendsto_atTop
  have haidx : Filter.Tendsto (fun j => a (idx j)) Filter.atTop (nhds 0) := by
    have hdiff := hdidx1.sub hdidx
    simpa [hacc] using hdiff
  have hxidx1 : Filter.Tendsto (fun j => x (idx j + 1)) Filter.atTop (nhds xInf) := by
    have hxshift : Filter.Tendsto (fun k => x (k + 1)) Filter.atTop (nhds xInf) :=
      hx.comp (Filter.tendsto_add_atTop_nat 1)
    exact hxshift.comp hidx.tendsto_atTop
  have hgradidx1 : Filter.Tendsto (fun j => grad (x (idx j + 1))) Filter.atTop
      (nhds (grad xInf)) :=
    (hLip.continuous.tendsto xInf).comp hxidx1
  let u : ℕ → H := fun j =>
    -(h⁻¹ ^ 2) • a (idx j) - (gamma / h) • d (idx j + 1) -
      grad (x (idx j + 1)) + e (idx j + 1)
  have huweak : Filter.Tendsto (fun j => toWeakSpace ℝ H (u j)) Filter.atTop
      (nhds (toWeakSpace ℝ H (residual - grad xInf))) := by
    apply (weakConvergence_iff_forall_tendsto_inner_right u (residual - grad xInf)).2
    intro w
    have ha0 : Filter.Tendsto (fun j => -(h⁻¹ ^ 2) • a (idx j)) Filter.atTop (nhds 0) := by
      simpa only [smul_zero] using haidx.const_smul (-(h⁻¹ ^ 2))
    have hd0' : Filter.Tendsto (fun j => (gamma / h) • d (idx j + 1)) Filter.atTop (nhds 0) := by
      simpa using hdidx1.const_smul (gamma / h)
    have hia : Filter.Tendsto (fun j => inner ℝ (-(h⁻¹ ^ 2) • a (idx j)) w) Filter.atTop
        (nhds 0) := by simpa using ha0.inner (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => w) Filter.atTop (nhds w))
    have hid : Filter.Tendsto (fun j => inner ℝ ((gamma / h) • d (idx j + 1)) w) Filter.atTop
        (nhds 0) := by simpa using hd0'.inner (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => w) Filter.atTop (nhds w))
    have hig : Filter.Tendsto (fun j => inner ℝ (grad (x (idx j + 1))) w) Filter.atTop
        (nhds (inner ℝ (grad xInf) w)) :=
      hgradidx1.inner (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => w) Filter.atTop (nhds w))
    have hie := (weakConvergence_iff_forall_tendsto_inner_right
      (fun j => e (idx j + 1)) residual).1 hweak w
    have hsum := hia.sub hid |>.sub hig |>.add hie
    convert hsum using 1
    · ext j
      simp only [u, inner_add_left, inner_sub_left]
    · rw [inner_sub_left]
      ring_nf
  have hvshift : Filter.Tendsto (fun j => v (idx j + 1)) Filter.atTop (nhds 0) := by
    simpa [v] using hdidx1.const_smul h⁻¹
  apply real_convexSubdifferential_strong_weak_closed phi hDF.toHasDryFriction.continuous
    hvshift huweak
  intro j
  simpa [u, v, d, a, Nat.add_assoc] using hscheme (idx j + 1) (by omega)
