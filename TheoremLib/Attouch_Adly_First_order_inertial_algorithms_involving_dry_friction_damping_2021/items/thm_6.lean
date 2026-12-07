import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_4
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.algo_6
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.rem_1
import Foundation.Convex.ProximalOperator

open ERealFunction

/-- A subgradient membership forces the value at the base point to be below `+∞` for a proper
function. -/
private theorem subgradient_ne_top_of_proper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → EReal} {p u : H}
    (hproper : ERealFunction.IsProper g) (hu : u ∈ subdifferential g p) : g p ≠ ⊤ := by
  rcases hproper with ⟨_, ⟨w, hw⟩⟩
  intro htop
  have hw0 := hu w
  change (inner ℝ (w - p) u : EReal) + (g p : EReal) ≤ g w at hw0
  rw [htop] at hw0
  have hle : (⊤ : EReal) ≤ g w := by simpa using hw0
  exact ((ERealFunction.mem_dom_iff g w).1 hw).ne (top_unique hle)

private theorem composite_phi_subgradient_strong_weak_closed {H : Type*}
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

/-- A dry-friction potential dominates the radius times the norm. -/
private theorem composite_dry_friction_lower_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {phi : H → ℝ} {r : ℝ}
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r) (q : H) :
    r * ‖q‖ ≤ phi q := by
  by_cases hq : q = 0
  · simp [hq, hDF.toHasDryFriction.value_at_zero]
  · have hnq : 0 < ‖q‖ := norm_pos_iff.mpr hq
    by_contra hbound
    push Not at hbound
    let eps : ℝ := (r * ‖q‖ - phi q) / 2
    have hphi : 0 ≤ phi q := hDF.toHasDryFriction.minimum_at_zero q
    have hrn : 0 < r * ‖q‖ := mul_pos hr hnq
    have heps : 0 < eps := by
      dsimp [eps]
      linarith
    let t : ℝ := (r - eps / ‖q‖) / ‖q‖
    have ht : 0 < t := by
      dsimp [t]
      apply div_pos
      · have : eps / (2 * ‖q‖) < r := by
          apply (div_lt_iff₀ (by positivity)).mpr
          dsimp [eps]
          nlinarith
        have : eps / ‖q‖ < r := by
          apply (div_lt_iff₀ hnq).mpr
          dsimp [eps]
          nlinarith
        linarith
      · exact hnq
    have hball : t • q ∈ Metric.ball (0 : H) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht]
      dsimp [t]
      field_simp [hnq.ne']
      linarith
    have hs := hDF.ball_subset hball q
    change (inner ℝ (q - 0) (t • q) : EReal) + (phi 0 : EReal) ≤ (phi q : EReal) at hs
    rw [real_inner_comm, add_comm] at hs
    change (phi q : EReal) ≥ (phi 0 : EReal) + (inner ℝ (t • q) (q - 0) : EReal) at hs
    rw [hDF.toHasDryFriction.value_at_zero, inner_smul_left] at hs
    simp only [sub_zero, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq] at hs
    norm_cast at hs
    dsimp [t] at hs
    field_simp [hnq.ne'] at hs
    dsimp [eps] at hs
    nlinarith

/-- The finite-valued real form of the support inequality for an extended subgradient. -/
private theorem composite_extended_subgradient_toReal_support {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : H → EReal} {p q u : H}
    (hg : ERealFunction.IsProper g) (hu : u ∈ subdifferential g p)
    (hq : q ∈ ERealFunction.effectiveDom g) :
    (g p).toReal - (g q).toReal ≤ inner ℝ u (p - q) := by
  rw [subdifferential, Set.mem_setOf_eq] at hu
  rw [ERealFunction.mem_effectiveDom_iff] at hq
  have hu_top : g p ≠ ⊤ := subgradient_ne_top_of_proper hg hu
  have hu_bot : g p ≠ ⊥ := hg.1 p
  have hsupport : g p + (inner ℝ u (q - p) : EReal) ≤ g q := by
    have hq0 := hu q
    change (inner ℝ (q - p) u : EReal) + (g p : EReal) ≤ g q at hq0
    rw [real_inner_comm, add_comm] at hq0
    exact hq0
  have hsupport' := EReal.toReal_le_toReal hsupport
    (EReal.add_ne_bot_iff.mpr ⟨hu_bot, EReal.coe_ne_bot _⟩) hq.1
  rw [EReal.toReal_add hu_top hu_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hsupport'
  simp only [EReal.toReal_coe] at hsupport'
  have hinner : inner ℝ u (q - p) = -inner ℝ u (p - q) := by
    rw [← inner_neg_right]
    congr 1
    abel
  rw [hinner] at hsupport'
  linarith

/-- Convert a lower bound on a finite extended-real objective to real numbers. -/
private theorem composite_objective_toReal_lower {H : Type*} (f : H → ℝ)
    (g : H → EReal) (c : ℝ) (z : H)
    (hc : (c : EReal) ≤ (f z : EReal) + g z)
    (hfin : (f z : EReal) + g z ≠ ⊤ ∧ (f z : EReal) + g z ≠ ⊥) :
    c ≤ ((f z : EReal) + g z).toReal := by
  have hreal := EReal.toReal_le_toReal hc (EReal.coe_ne_bot _) hfin.1
  simpa using hreal

/-- A summable sequence of successive distances converges in a complete space. -/
private theorem composite_tendsto_of_summable_successive_norm {H : Type*}
    [NormedAddCommGroup H] [CompleteSpace H] (x : ℕ → H)
    (hs : Summable (fun k => ‖x (k + 1) - x k‖)) :
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) := by
  have hdist : Summable (fun k => dist (x k) (x k.succ)) := by
    simpa [dist_eq_norm, Nat.succ_eq_add_one, norm_sub_rev] using hs
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)

/-- Subgradients of a finite continuous convex function are locally bounded. -/
private theorem composite_convex_subgradient_bounded_near_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (phi : H → ℝ)
    (hcont : Continuous phi) :
    ∃ rho C : ℝ, 0 < rho /\ 0 ≤ C /\ ∀ z u, ‖z‖ ≤ rho / 4 →
      u ∈ subdifferential (fun x => (phi x : EReal)) z → ‖u‖ ≤ C := by
  have hnear : {y : H | |phi y - phi 0| < 1} ∈ nhds (0 : H) := by
    have := hcont.continuousAt (x := (0 : H))
    simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using
      this.preimage_mem_nhds (Metric.ball_mem_nhds (phi 0) zero_lt_one)
  rcases Metric.mem_nhds_iff.1 hnear with ⟨rho, hrho, hball⟩
  let M : ℝ := |phi 0| + 1
  refine ⟨rho, max 0 (4 * M / rho), hrho, le_max_left _ _, ?_⟩
  intro z u hz hu
  by_cases hu0 : u = 0
  · simp [hu0]
  let e : H := ‖u‖⁻¹ • u
  let y : H := z + (rho / 2) • e
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hne : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu),
      inv_mul_cancel₀ hnu.ne']
  have hyball : y ∈ Metric.ball (0 : H) rho := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖y‖ ≤ ‖z‖ + ‖(rho / 2) • e‖ := norm_add_le _ _
      _ = ‖z‖ + (rho / 2) * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      _ < rho := by rw [hne]; linarith
  have hyupper : phi y ≤ M := by
    have := hball hyball
    dsimp [M]
    change |phi y - phi 0| < 1 at this
    rw [abs_lt] at this
    linarith [le_abs_self (phi 0)]
  have hzball : z ∈ Metric.ball (0 : H) rho := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hzlower : -M ≤ phi z := by
    have := hball hzball
    dsimp [M]
    change |phi z - phi 0| < 1 at this
    rw [abs_lt] at this
    linarith [neg_le_abs (phi 0)]
  rw [subdifferential] at hu
  have hs := hu y
  change (inner ℝ (y - z) u : EReal) + (phi z : EReal) ≤ (phi y : EReal) at hs
  rw [real_inner_comm, add_comm] at hs
  have hdir : inner ℝ u ((rho / 2) • e) = (rho / 2) * ‖u‖ := by
    dsimp [e]
    rw [inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnu.ne']
  have hsub : phi z + (rho / 2) * ‖u‖ ≤ phi y := by
    have hs' : ((phi z + (rho / 2) * ‖u‖ : ℝ) : EReal) ≤ (phi y : EReal) := by
      simpa [y, hdir, ← EReal.coe_mul, ← EReal.coe_add] using hs
    exact_mod_cast hs'
  apply le_max_of_le_right
  apply (le_div_iff₀ hrho).2
  dsimp [M] at hzlower hyupper ⊢
  nlinarith

/-- Composite IPGDF has finite length and the stated composite equilibrium condition. -/
theorem composite_ipgdf_equilibrium {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : ℕ → H) (phi f : H → ℝ) (g : H → EReal)
    (grad : H → H)
    (r h gamma L : ℝ) (hDF : HasDryFrictionAtRadius phi r) (hf_phi : phi.toEReal ∈ Γ₀(H))
    (hL : 0 ≤ L)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hr : 0 < r)
    (hLip : LipschitzWith ⟨L, hL⟩ grad)
    (hproper : ERealFunction.IsProper g)
    (hconvex : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous g)
    (hlower : ∃ c : ℝ, ∀ z, (c : EReal) ≤ (f z : EReal) + g z)
    (hparams : 0 < h ∧ 0 < gamma ∧ h * L ≤ 2 * gamma)
    (hscheme : ∀ k : ℕ, 1 ≤ k → ∃ xi eta : H,
      xi ∈ subdifferential (fun x => (phi x : EReal)) (h⁻¹ • (x (k + 1) - x k)) ∧
      eta ∈ subdifferential g (x (k + 1)) ∧
      -(h⁻¹ ^ 2) • (x (k + 1) - 2 • x k + x (k - 1)) -
        (gamma / h) • (x (k + 1) - x k) - grad (x k) = xi + eta ∧
      x (k + 1) = x k + h •
        Prox[⟨h / (1 + h * gamma), by
          rcases hparams with ⟨hh, hgamma, _⟩
          exact div_pos hh (by nlinarith [mul_pos hh hgamma])⟩,
          phi.toEReal, hf_phi]
        ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
          (h / (1 + h * gamma)) • (grad (x k) + eta))) :
    Summable (fun k => ‖x (k + 1) - x k‖) ∧
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      (∃ u ∈ subdifferential (fun x => (phi x : EReal)) 0,
        ∃ v ∈ subdifferential g xInf,
        u + grad xInf + v = 0) ∧
      (FiniteDimensional ℝ H →
        (∀ v ∈ subdifferential g xInf,
          -(grad xInf + v) ∈ interior (subdifferential (fun x => (phi x : EReal)) 0)) →
        ∃ k0, ∀ k ≥ k0, x k = xInf) := by
  rcases hparams with ⟨hh, hgamma, hstep⟩
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hcoef : 0 ≤ gamma / h - L / 2 := by
    field_simp [hh0]
    nlinarith [hstep]
  rcases hlower with ⟨c, hc⟩
  let d : ℕ → H := fun k => x (k + 1) - x k
  let v : ℕ → H := fun k => h⁻¹ • d k
  let a : ℕ → H := fun k => x (k + 2) - 2 • x (k + 1) + x k
  let F : ℕ → ℝ := fun k => ((f (x (k + 1)) : EReal) + g (x (k + 1))).toReal
  let E : ℕ → ℝ := fun k => (1 / 2) * ‖v k‖ ^ 2 + (F k - c)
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
  have hE_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ E k := by
    rcases hscheme k hk with ⟨xi, eta, hxi, heta, hres, hupdate⟩
    rw [subdifferential, Set.mem_setOf_eq] at heta
    have heta_top : g (x (k + 1)) ≠ ⊤ := subgradient_ne_top_of_proper hproper heta
    have heta_bot : g (x (k + 1)) ≠ ⊥ := hproper.1 (x (k + 1))
    have hfin : (f (x (k + 1)) : EReal) + g (x (k + 1)) ≠ ⊤ ∧
        (f (x (k + 1)) : EReal) + g (x (k + 1)) ≠ ⊥ := by
      constructor
      · exact EReal.add_ne_top (EReal.coe_ne_top _) heta_top
      · exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, heta_bot⟩
    have hobj : c ≤ F k := by
      apply composite_objective_toReal_lower f g c (x (k + 1)) (hc _) hfin
    have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v k‖ ^ 2 := by positivity
    dsimp [E]
    linarith
  have hfric (k : ℕ) : ∃ xi : H,
      xi ∈ subdifferential (fun x => (phi x : EReal)) (v (k + 1)) ∧
      r * ‖d (k + 1)‖ ≤ h * inner ℝ xi (v (k + 1)) := by
    rcases hscheme (k + 1) (by omega) with ⟨xi, eta, hxi, heta, hres, hupdate⟩
    refine ⟨xi, ?_, ?_⟩
    · simpa [v, d, Nat.add_assoc] using hxi
    · have hq : phi (v (k + 1)) ≤ inner ℝ xi (v (k + 1)) := by
        rw [subdifferential] at hxi
        have hqi := hxi 0
        change (inner ℝ (0 - v (k + 1)) xi : EReal) + (phi (v (k + 1)) : EReal) ≤
          (phi 0 : EReal) at hqi
        rw [real_inner_comm, add_comm] at hqi
        norm_cast at hqi
        simpa [v, d, Nat.add_assoc, hDF.toHasDryFriction.value_at_zero] using hqi
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans (composite_dry_friction_lower_bound hDF hr (v (k + 1))) hq) hh.le
      have hnorm : ‖d (k + 1)‖ = h * ‖v (k + 1)‖ := by
        rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      nlinarith
  have hstep_energy (k : ℕ) (hk : 1 ≤ k) :
      E (k + 1) - E k + (gamma / h - L / 2) * ‖d (k + 1)‖ ^ 2 +
        (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 + r * ‖d (k + 1)‖ ≤ 0 := by
    rcases hscheme (k + 1) (by omega) with ⟨xi, eta, hxi, heta, hres, hupdate⟩
    rcases hscheme k hk with ⟨xi', eta', hxi', heta', hres', hupdate'⟩
    have heta'_eff : x (k + 1) ∈ ERealFunction.effectiveDom g := by
      rw [ERealFunction.mem_effectiveDom_iff]
      exact ⟨subgradient_ne_top_of_proper hproper heta', hproper.1 (x (k + 1))⟩
    have hg := composite_extended_subgradient_toReal_support hproper heta heta'_eff
    have hg' : (g (x (k + 2))).toReal - (g (x (k + 1))).toReal ≤
        inner ℝ eta (d (k + 1)) := by
      simpa [d, Nat.add_assoc] using hg
    have hdesc := descent_lemma f grad L hL hLip
      (fun z => (hgrad z).differentiableAt) (fun z => (hgrad z).hasFDerivAt)
      (x (k + 1)) (x (k + 2))
    have hdesc' : f (x (k + 2)) - f (x (k + 1)) - (L / 2) * ‖d (k + 1)‖ ^ 2 ≤
        inner ℝ (grad (x (k + 1))) (d (k + 1)) := by
      dsimp [d]
      norm_num [Nat.add_assoc] at hdesc ⊢
      linarith
    have heta_fin_top : g (x (k + 2)) ≠ ⊤ := subgradient_ne_top_of_proper hproper heta
    have heta_fin_bot : g (x (k + 2)) ≠ ⊥ := hproper.1 (x (k + 2))
    have heta'_fin_top : g (x (k + 1)) ≠ ⊤ := subgradient_ne_top_of_proper hproper heta'
    have heta'_fin_bot : g (x (k + 1)) ≠ ⊥ := hproper.1 (x (k + 1))
    have hobj : F (k + 1) - F k - (L / 2) * ‖d (k + 1)‖ ^ 2 ≤
        inner ℝ (grad (x (k + 1)) + eta) (d (k + 1)) := by
      dsimp [F]
      rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) heta_fin_top heta_fin_bot,
        EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) heta'_fin_top heta'_fin_bot]
      rw [inner_add_left]
      norm_num [Nat.add_assoc]
      linarith [hdesc', hg']
    have hfric' : r * ‖d (k + 1)‖ ≤ h * inner ℝ xi (v (k + 1)) := by
      have hq : phi (v (k + 1)) ≤ inner ℝ xi (v (k + 1)) := by
        rw [subdifferential] at hxi
        have hqi := hxi 0
        change (inner ℝ (0 - v (k + 1)) xi : EReal) + (phi (v (k + 1)) : EReal) ≤
          (phi 0 : EReal) at hqi
        rw [real_inner_comm, add_comm] at hqi
        norm_cast at hqi
        simpa [v, d, Nat.add_assoc, hDF.toHasDryFriction.value_at_zero] using hqi
      have hmul := mul_le_mul_of_nonneg_left
        (le_trans (composite_dry_friction_lower_bound hDF hr (v (k + 1))) hq) hh.le
      have hnorm : ‖d (k + 1)‖ = h * ‖v (k + 1)‖ := by
        rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      nlinarith
    have hinert : inner ℝ (v (k + 1) - v k) (v (k + 1)) =
        (1 / 2 : ℝ) * ‖v (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖v k‖ ^ 2 +
          (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (v k) (v (k + 1))]
      ring
    have hkin : (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 =
        (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
      rw [hvacc, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (inv_pos.mpr hh)]
      field_simp [hh0]
    have hdamp : (gamma / h) * ‖d (k + 1)‖ ^ 2 =
        gamma * h * ‖v (k + 1)‖ ^ 2 := by
      rw [hdv, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      field_simp [hh0]
    have hscalar : h * inner ℝ xi (v (k + 1)) =
        -inner ℝ (v (k + 1) - v k) (v (k + 1)) - gamma * h * ‖v (k + 1)‖ ^ 2 -
          inner ℝ (grad (x (k + 1)) + eta) (d (k + 1)) := by
      have hres' : xi + eta = -(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1)) := by
        simpa [a, d, Nat.add_assoc] using hres.symm
      have hxi : xi = (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) -
          grad (x (k + 1))) - eta := by
        apply (eq_sub_iff_add_eq).mpr
        simpa [add_comm] using hres'
      rw [hxi]
      rw [hvacc, hdv (k + 1)]
      simp only [inner_sub_left, inner_smul_left, inner_smul_right,
        inner_add_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
      field_simp [hh0]
      ring
    dsimp [E]
    rw [hkin]
    linarith [hfric', hobj, hscalar, hinert, hdamp]
  have hstep_short (k : ℕ) (hk : 1 ≤ k) :
      E (k + 1) - E k + (1 / (2 * h ^ 2)) * ‖a k‖ ^ 2 + r * ‖d (k + 1)‖ ≤ 0 := by
    have hnonneg : 0 ≤ (gamma / h - L / 2) * ‖d (k + 1)‖ ^ 2 :=
      mul_nonneg hcoef (sq_nonneg _)
    linarith [hstep_energy k hk]
  -- The first active update puts x 2 in the domain of g.
  have htel (N : ℕ) : E (N + 1) + ∑ k ∈ Finset.range N,
      ((1 / (2 * h ^ 2)) * ‖a (k + 1)‖ ^ 2 + r * ‖d (k + 2)‖) ≤ E 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep_short (N + 1) (by omega)]
  have hsum_d (N : ℕ) : ∑ k ∈ Finset.range N, ‖d (k + 2)‖ ≤ E 1 / r := by
    have hacc_nonneg : 0 ≤ ∑ k ∈ Finset.range N, (1 / (2 * h ^ 2)) * ‖a (k + 1)‖ ^ 2 := by
      apply Finset.sum_nonneg
      intro k hk
      positivity
    have htel' := htel N
    rw [Finset.sum_add_distrib] at htel'
    have hfactor : (∑ k ∈ Finset.range N, r * ‖d (k + 2)‖) =
        r * (∑ k ∈ Finset.range N, ‖d (k + 2)‖) := by rw [Finset.mul_sum]
    rw [hfactor] at htel'
    apply (le_div_iff₀ hr).mpr
    linarith [hE_nonneg (N + 1) (by omega)]
  have hs_d_tail : Summable (fun k => ‖d (k + 2)‖) :=
    summable_of_sum_range_le (fun k => norm_nonneg _) hsum_d
  have hs_d : Summable (fun k => ‖d k‖) :=
    (summable_nat_add_iff (f := fun k => ‖d k‖) 2).mp hs_d_tail
  refine ⟨?_, ?_⟩
  · simpa [d] using hs_d
  · obtain ⟨xInf, hxInf⟩ := composite_tendsto_of_summable_successive_norm x (by
      simpa [d] using hs_d)
    have hd0 : Filter.Tendsto d Filter.atTop (nhds (0 : H)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hs_d.tendsto_atTop_zero
    have hshift : Filter.Tendsto (fun k : ℕ => k + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => Nat.le_succ k) Filter.tendsto_id
    have hd1 : Filter.Tendsto (fun k : ℕ => d (k + 1)) Filter.atTop (nhds (0 : H)) := by
      simpa using hd0.comp hshift
    have hv1 : Filter.Tendsto (fun k : ℕ => v (k + 1)) Filter.atTop (nhds (0 : H)) := by
      simpa [v, smul_zero] using
        ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => h⁻¹) Filter.atTop
          (nhds h⁻¹)).smul hd1)
    have ha0 : Filter.Tendsto a Filter.atTop (nhds (0 : H)) := by
      have hdiff : Filter.Tendsto (fun k : ℕ => d (k + 1) - d k) Filter.atTop
          (nhds (0 : H)) := by
        simpa using hd1.sub hd0
      simpa only [hacc, sub_self] using hdiff
    have hxshift : Filter.Tendsto (fun k : ℕ => x (k + 1)) Filter.atTop (nhds xInf) := by
      simpa using hxInf.comp hshift
    refine ⟨xInf, hxInf, ?_⟩
    choose! xi eta hxi heta hres hupdate using hscheme
    let p : ℕ → H := fun k =>
      -(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (x (k + 1))
    have hp_eq (k : ℕ) : p k = xi (k + 1) + eta (k + 1) := by
      simpa [p, a, d, Nat.add_assoc] using hres (k + 1) (by omega)
    have hgradlim : Filter.Tendsto (fun k : ℕ => grad (x (k + 1))) Filter.atTop
        (nhds (grad xInf)) :=
      hLip.continuous.tendsto xInf |>.comp hxshift
    have hp : Filter.Tendsto p Filter.atTop (nhds (-grad xInf)) := by
      have ha : Filter.Tendsto (fun k : ℕ => -(h⁻¹ ^ 2) • a k) Filter.atTop
          (nhds (0 : H)) := by
        simpa using
          ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => -(h⁻¹ ^ 2))
            Filter.atTop (nhds (-(h⁻¹ ^ 2)))).smul ha0)
      have hd : Filter.Tendsto (fun k : ℕ => (gamma / h) • d (k + 1))
          Filter.atTop (nhds (0 : H)) := by
        simpa using
          ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => gamma / h)
            Filter.atTop (nhds (gamma / h))).smul hd1)
      simpa [p, smul_zero, sub_zero] using ha.sub hd |>.sub hgradlim
    rcases composite_convex_subgradient_bounded_near_zero phi hDF.toHasDryFriction.continuous with
      ⟨rho, Cxi, hrho, hCxi, hboundxi⟩
    have hvsmall : ∀ᶠ k in Filter.atTop, ‖v (k + 1)‖ ≤ rho / 4 := by
      filter_upwards [hv1.eventually (Metric.ball_mem_nhds _ (by positivity : rho / 4 > 0))]
        with k hk
      simpa [Metric.mem_ball, dist_eq_norm] using le_of_lt hk
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hvsmall
    let X : ℕ → H := fun n => xi (N + n + 1)
    let Q : ℕ → H := fun n => eta (N + n + 1)
    have hXbdd : Bornology.IsBounded (Set.range X) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨Cxi, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact hboundxi _ _ (hN (N + n) (Nat.le_add_right _ _))
        (by simpa [X, Nat.add_assoc] using hxi (N + n + 1) (by omega))
    have hpN : Filter.Tendsto (fun n : ℕ => p (N + n)) Filter.atTop
        (nhds (-grad xInf)) := by
      have hNshift : Filter.Tendsto (fun n : ℕ => N + n) Filter.atTop Filter.atTop :=
        by simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat N
      exact hp.comp hNshift
    have hQbdd : Bornology.IsBounded (Set.range Q) := by
      rcases isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hpN) with
        ⟨Cp, hCp⟩
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨Cp + Cxi, ?_⟩
      rintro _ ⟨n, rfl⟩
      have heq := hp_eq (N + n)
      have hxib : ‖xi (N + n + 1)‖ ≤ Cxi := hboundxi _ _
        (hN (N + n) (Nat.le_add_right _ _))
        (by simpa [Nat.add_assoc] using hxi (N + n + 1) (by omega))
      have hpb : ‖p (N + n)‖ ≤ Cp := hCp _ (Set.mem_range_self _)
      have heta_eq : eta (N + n + 1) = p (N + n) - xi (N + n + 1) :=
        (eq_sub_iff_add_eq).mpr (by simpa [add_comm] using heq.symm)
      dsimp [Q]
      rw [heta_eq]
      exact le_trans (norm_sub_le _ _) (add_le_add hpb hxib)
    rcases bounded_sequence_has_weakly_convergent_subsequence X hXbdd with
      ⟨u, sigma, hsigma, hX⟩
    have hQsubbdd : Bornology.IsBounded (Set.range (fun n => Q (sigma n))) := by
      apply hQbdd.subset
      rintro _ ⟨n, rfl⟩
      exact Set.mem_range_self _
    rcases bounded_sequence_has_weakly_convergent_subsequence (fun n => Q (sigma n)) hQsubbdd with
      ⟨w, tau, htau, hQ⟩
    let idx : ℕ → ℕ := fun n => N + sigma (tau n)
    have hidx : StrictMono idx := by
      intro m n hmn
      exact Nat.add_lt_add_left (hsigma (htau hmn)) _
    have hxiweak : Filter.Tendsto (fun n => toWeakSpace ℝ H (xi (idx n + 1))) Filter.atTop
        (nhds (toWeakSpace ℝ H u)) := by
      simpa [idx, X, Nat.add_assoc] using hX.comp htau.tendsto_atTop
    have hetaweak : Filter.Tendsto (fun n => toWeakSpace ℝ H (eta (idx n + 1))) Filter.atTop
        (nhds (toWeakSpace ℝ H w)) := by
      simpa [idx, Q, Nat.add_assoc] using hQ
    have hvweak : Filter.Tendsto (fun n => v (idx n + 1)) Filter.atTop (nhds 0) := by
      simpa using hv1.comp hidx.tendsto_atTop
    have hxweak : Filter.Tendsto (fun n => x (idx n + 1)) Filter.atTop (nhds xInf) := by
      simpa using hxshift.comp hidx.tendsto_atTop
    have hxweak' : Filter.Tendsto (fun n => x (idx n + 2)) Filter.atTop (nhds xInf) := by
      simpa [show (fun n => idx n + 2) = (fun n => (idx n + 1) + 1) by
        funext n; omega] using hxshift.comp (hidx.add_const 1).tendsto_atTop
    have hu : u ∈ subdifferential (fun x => (phi x : EReal)) 0 :=
      composite_phi_subgradient_strong_weak_closed phi hDF.toHasDryFriction.continuous hvweak hxiweak
        (fun n => by simpa [v, d, Nat.add_assoc] using hxi (idx n + 1) (by omega))
    have hw : w ∈ subdifferential g xInf :=
      convexSubdifferential_strong_weak_closed g xInf w (fun n => x (idx n + 2))
        (fun n => eta (idx n + 1)) hproper hconvex hlsc hxweak' hetaweak
        (fun n => heta (idx n + 1) (by omega))
    have hpweak : Filter.Tendsto (fun n => p (idx n)) Filter.atTop (nhds (-grad xInf)) :=
      hp.comp hidx.tendsto_atTop
    have heqzero : u + grad xInf + w = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← real_inner_self_eq_norm_sq]
      have hinner := (weakConvergence_iff_forall_tendsto_inner_right _ _).1 hxiweak
        (u + grad xInf + w)
      have hinner' := (weakConvergence_iff_forall_tendsto_inner_right _ _).1 hetaweak
        (u + grad xInf + w)
      have hpinner : Filter.Tendsto (fun n => inner ℝ (p (idx n)) (u + grad xInf + w))
          Filter.atTop (nhds (inner ℝ (-grad xInf) (u + grad xInf + w))) :=
        hpweak.inner (tendsto_const_nhds : Filter.Tendsto
          (fun _ : ℕ => u + grad xInf + w) Filter.atTop (nhds (u + grad xInf + w)))
      have hsum : Filter.Tendsto (fun n => inner ℝ (xi (idx n + 1) + eta (idx n + 1))
          (u + grad xInf + w)) Filter.atTop
          (nhds (inner ℝ (u + w) (u + grad xInf + w))) := by
        simpa [inner_add_left] using hinner.add hinner'
      have hsame : (fun n => inner ℝ (xi (idx n + 1) + eta (idx n + 1))
          (u + grad xInf + w)) = (fun n => inner ℝ (p (idx n)) (u + grad xInf + w)) := by
        funext n
        rw [← hp_eq (idx n)]
      rw [hsame] at hsum
      have hlim := tendsto_nhds_unique hsum hpinner
      have hinnerzero : inner ℝ (u + grad xInf + w) (u + grad xInf + w) = 0 := by
        simp only [inner_add_left, inner_neg_left] at hlim ⊢
        linarith
      exact hinnerzero
    refine ⟨⟨u, hu, w, hw, heqzero⟩, ?_⟩
    intro hfd hint
    letI : FiniteDimensional ℝ H := hfd
    letI : ProperSpace H := FiniteDimensional.proper ℝ H
    have hone : 0 < 1 + h * gamma := by nlinarith [mul_pos hh hgamma]
    let lam : ℝ := h / (1 + h * gamma)
    have hlam : 0 < lam := div_pos hh hone
    let z : ℕ → H := fun k =>
      (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
        lam • (grad (x k) + eta k)
    let s : ℕ → H := fun k => lam⁻¹ • z k
    have hs_expand (k : ℕ) : s k =
        (lam⁻¹ * (h * (1 + h * gamma))⁻¹) • (x k - x (k - 1)) -
          (grad (x k) + eta k) := by
      simp [s, z, smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne']
    have hgrad0 : Filter.Tendsto (fun k : ℕ => grad (x k)) Filter.atTop
        (nhds (grad xInf)) := hLip.continuous.tendsto xInf |>.comp hxInf
    have hprev : Filter.Tendsto (fun k : ℕ => x k - x (k - 1)) Filter.atTop
        (nhds (0 : H)) := by
      simpa using hxInf.sub (hxInf.comp (Filter.tendsto_sub_atTop_nat 1))
    have hs_event : ∀ᶠ k in Filter.atTop, s k ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
      by_contra hnot
      have hnotshift : ¬ ∀ᶠ n in Filter.atTop,
          s (N + n + 1) ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
        intro htail
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 htail
        apply hnot
        refine Filter.eventually_atTop.2 ⟨N + K + 1, ?_⟩
        intro k hk
        have hk' : K ≤ k - (N + 1) := by omega
        have := hK (k - (N + 1)) hk'
        have hNk : N + 1 ≤ k := by omega
        have heq : N + (k - (N + 1)) + 1 = k := by
          simpa [Nat.add_assoc, Nat.add_comm (k - (N + 1))] using
            Nat.add_sub_of_le hNk
        rw [← heq]
        exact this
      have hfreq : ∃ᶠ n in Filter.atTop,
          s (N + n + 1) ∉ subdifferential (fun x => (phi x : EReal)) 0 := by
        rw [Filter.Frequently]
        simpa only [not_not] using hnotshift
      obtain ⟨sigma, hsigma, houtside⟩ :=
        Filter.subseq_forall_of_frequently (x := fun n : ℕ => n)
          (p := fun n : ℕ => s (N + n + 1) ∉ subdifferential (fun x => (phi x : EReal)) 0)
          Filter.tendsto_id hfreq
      let Qsigma : ℕ → H := fun n => Q (sigma n)
      have hQsigbdd : Bornology.IsBounded (Set.range Qsigma) := by
        apply hQbdd.subset
        rintro _ ⟨n, rfl⟩
        exact Set.mem_range_self _
      rcases tendsto_subseq_of_bounded hQsigbdd (x := Qsigma) (fun n => Set.mem_range_self _) with
        ⟨w', hw'mem, tau, htau, hQlim⟩
      let idx : ℕ → ℕ := fun n => N + sigma (tau n)
      have hidxlim : Filter.Tendsto idx Filter.atTop Filter.atTop := by
        simpa [idx, Function.comp_def, Nat.add_comm] using
          (Filter.tendsto_add_atTop_nat N).comp (hsigma.comp htau.tendsto_atTop)
      have hetaStrong : Filter.Tendsto (fun n => eta (idx n + 1)) Filter.atTop
          (nhds w') := by
        simpa only [idx, Q, Qsigma, Function.comp_apply, Nat.add_assoc] using hQlim
      have hxiStrong : Filter.Tendsto (fun n => xi (idx n + 1)) Filter.atTop
          (nhds (-grad xInf - w')) := by
        have hpidx := hp.comp hidxlim
        have hsum : Filter.Tendsto (fun n => xi (idx n + 1) + eta (idx n + 1))
            Filter.atTop (nhds (-grad xInf)) := by
          simpa only [← hp_eq] using hpidx
        have := hsum.sub hetaStrong
        have hrewrite : (fun n => xi (idx n + 1) + eta (idx n + 1) - eta (idx n + 1)) =
            (fun n => xi (idx n + 1)) := by
          funext n
          abel
        rw [hrewrite] at this
        simpa only [sub_eq_add_neg] using this
      have hxiWeak : Filter.Tendsto (fun n => toWeakSpace ℝ H (xi (idx n + 1)))
          Filter.atTop (nhds (toWeakSpace ℝ H (-grad xInf - w'))) := by
        exact ((toWeakSpaceCLM ℝ H).continuous.tendsto _).comp hxiStrong
      have hetaWeak : Filter.Tendsto (fun n => toWeakSpace ℝ H (eta (idx n + 1)))
          Filter.atTop (nhds (toWeakSpace ℝ H w')) := by
        exact ((toWeakSpaceCLM ℝ H).continuous.tendsto _).comp hetaStrong
      have hvidx : Filter.Tendsto (fun n => v (idx n + 1)) Filter.atTop (nhds 0) :=
        hv1.comp hidxlim
      have hxidx : Filter.Tendsto (fun n => x (idx n + 1)) Filter.atTop (nhds xInf) :=
        hxshift.comp hidxlim
      have hidxadd : Filter.Tendsto (fun n => idx n + 1) Filter.atTop Filter.atTop :=
        by simpa [Function.comp_def, Nat.add_comm] using
          (Filter.tendsto_add_atTop_nat 1).comp hidxlim
      have hxidx' : Filter.Tendsto (fun n => x (idx n + 2)) Filter.atTop (nhds xInf) := by
        simpa [show (fun n => idx n + 2) = (fun n => (idx n + 1) + 1) by
          funext n; omega] using hxshift.comp hidxadd
      have hphi : -grad xInf - w' ∈ subdifferential (fun x => (phi x : EReal)) 0 :=
        composite_phi_subgradient_strong_weak_closed phi hDF.toHasDryFriction.continuous hvidx hxiWeak
          (fun n => by simpa [v, d, Nat.add_assoc] using hxi (idx n + 1) (by omega))
      have hw' : w' ∈ subdifferential g xInf :=
        convexSubdifferential_strong_weak_closed g xInf w' (fun n => x (idx n + 2))
          (fun n => eta (idx n + 1)) hproper hconvex hlsc hxidx' hetaWeak
          (fun n => heta (idx n + 1) (by omega))
      have hinterior := hint w' hw'
      have hfirst : Filter.Tendsto (fun n =>
          (lam⁻¹ * (h * (1 + h * gamma))⁻¹) •
            (x (idx n + 1) - x (idx n))) Filter.atTop (nhds (0 : H)) := by
        have hprevidx := hd0.comp hidxlim
        simpa using
          ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ =>
            lam⁻¹ * (h * (1 + h * gamma))⁻¹) Filter.atTop
              (nhds (lam⁻¹ * (h * (1 + h * gamma))⁻¹))).smul hprevidx)
      have hmain : Filter.Tendsto (fun n => grad (x (idx n + 1)) + eta (idx n + 1))
          Filter.atTop (nhds (grad xInf + w')) := by
        have hgradidx := hgrad0.comp hidxadd
        exact hgradidx.add hetaStrong
      have hslim : Filter.Tendsto (fun n => s (idx n + 1)) Filter.atTop
          (nhds (-(grad xInf + w'))) := by
        rw [show (fun n => s (idx n + 1)) = (fun n =>
          (lam⁻¹ * (h * (1 + h * gamma))⁻¹) • (x (idx n + 1) - x (idx n)) -
            (grad (x (idx n + 1)) + eta (idx n + 1))) by
          funext n; exact hs_expand _]
        simpa [sub_eq_add_neg, zero_sub] using hfirst.sub hmain
      have hinside : ∀ᶠ n in Filter.atTop,
          s (idx n + 1) ∈ subdifferential (fun x => (phi x : EReal)) 0 :=
        hslim.eventually (mem_interior_iff_mem_nhds.mp hinterior)
      obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 hinside
      exact houtside (tau j) (by simpa [idx] using hj j le_rfl)
    obtain ⟨K', hK'⟩ := Filter.eventually_atTop.1 hs_event
    let K := max K' 1
    have hstationary (k : ℕ) (hk : K ≤ k) : x (k + 1) = x k := by
      have hz : Prox[⟨lam, hlam⟩, phi.toEReal, hf_phi] (z k) = 0 := by
        simpa using (proximityOperator_eq_zero_of_inv_smul_mem_subdifferential
          (fun x : H => (phi x : EReal)) (isProper_coe_real phi) hf_phi ⟨lam, hlam⟩
          (z k) (hK' k ((le_max_left K' 1).trans hk)))
      have hz' : Prox[⟨h / (1 + h * gamma), by exact div_pos hh hone⟩, phi.toEReal, hf_phi]
          ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
            (h / (1 + h * gamma)) • (grad (x k) + eta k)) = 0 := by
        simpa [z, lam] using hz
      rw [hupdate k ((le_max_right K' 1).trans hk), hz']
      simp
    have htail : ∀ n : ℕ, x (K + n) = x K := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← Nat.add_assoc, hstationary (K + n) (Nat.le_add_right K n), ih]
    have htail' (k : ℕ) (hk : K ≤ k) : x k = x K := by
      rw [show k = K + (k - K) by omega]
      exact htail (k - K)
    have htail_lim : Filter.Tendsto x Filter.atTop (nhds (x K)) :=
      tendsto_atTop_of_eventually_const htail'
    have hxK : x K = xInf := tendsto_nhds_unique htail_lim hxInf
    exact ⟨K, fun k hk => (htail' k hk).trans hxK⟩
