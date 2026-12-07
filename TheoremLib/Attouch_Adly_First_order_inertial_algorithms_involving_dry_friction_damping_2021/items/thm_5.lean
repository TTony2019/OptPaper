import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_3
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.algo_5
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_2

open ERealFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem ipp_df_gamma (F : H → EReal) (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) : properIoi F hproper ∈ Γ₀(H) := by
  have hFconv : IsConvex F := isConvex_of_convex_epigraph hproper hconvex
  rw [mem_gammaZero_iff]
  obtain ⟨z, hz⟩ := hproper.2
  refine ⟨hlsc, ⟨z, mem_effectiveDomain_iff.mpr ((mem_dom_iff F z).mp hz)⟩, subset_rfl, ?_⟩
  intro x hx y hy a ha ha'
  exact hFconv ha.le ha'.le

private theorem ipp_df_friction_gamma (phi : H → ℝ) (hDF : HasDryFriction phi) :
    phi.toEReal ∈ Γ₀(H) := by
  apply ipp_df_gamma (fun x => (phi x : EReal)) (isProper_coe_real phi)
  · intro p hp q hq a b ha hb hab
    change (phi (a • p.1 + b • q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    have hp' : phi p.1 ≤ p.2 := by exact_mod_cast hp
    have hq' : phi q.1 ≤ q.2 := by exact_mod_cast hq
    exact_mod_cast (hDF.convex.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb))
  · exact (continuous_coe_real_ereal.comp hDF.continuous).lowerSemicontinuous

private theorem ipp_df_friction_bound {phi : H → ℝ} {r : ℝ}
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r) (v : H) :
    r * ‖v‖ ≤ phi v := by
  by_cases hv : v = 0
  · simp [hv, hDF.toHasDryFriction.value_at_zero]
  · have hvnorm := norm_pos_iff.mpr hv
    by_contra! hlt
    let t := (r + phi v / ‖v‖) / 2
    have hquot : phi v / ‖v‖ < r := (div_lt_iff₀ hvnorm).mpr hlt
    have ht : 0 < t := by
      dsimp [t]
      linarith [div_nonneg (hDF.toHasDryFriction.minimum_at_zero v) hvnorm.le]
    have hball : (t * ‖v‖⁻¹) • v ∈ Metric.ball (0 : H) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos ht (inv_pos.mpr hvnorm)), mul_assoc,
        inv_mul_cancel₀ hvnorm.ne', mul_one]
      dsimp [t]
      linarith
    have hs := hDF.ball_subset hball v
    change (inner ℝ (v - 0) ((t * ‖v‖⁻¹) • v) : EReal) + (phi 0 : EReal) ≤ (phi v : EReal) at hs
    rw [hDF.toHasDryFriction.value_at_zero, sub_zero, inner_smul_right,
      real_inner_self_eq_norm_sq] at hs
    have hs' : t * ‖v‖ ≤ phi v := by
      have heq : (t * ‖v‖⁻¹) * ‖v‖ ^ 2 = t * ‖v‖ := by field_simp
      rw [heq] at hs
      exact_mod_cast (show ((t * ‖v‖ : ℝ) : EReal) ≤ (phi v : EReal) by simpa using hs)
    have := (le_div_iff₀ hvnorm).2 hs'
    dsimp [t] at this
    linarith

/-- IPP-DF convergence, with the stopping estimate obtained by substituting the
Moreau gradient Lipschitz constant into the corrected Theorem 2. -/
theorem ipp_df_converges (x : ℕ → H) (r h gamma lam : ℝ) (phi : H → ℝ) (F : H → EReal)
    (hDF : HasDryFrictionAtRadius phi r) (hr : 0 < r)
    (hproper : ERealFunction.IsProper F)
    (hconvex : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous F) (hlower : ∃ c : ℝ, ∀ z, (c : EReal) ≤ F z)
    (hh : 0 < h) (hgamma : 0 < gamma) (hlam : 0 < lam) (hstep : h ≤ 2 * gamma * lam) :
    let lambda : PosReal := ⟨lam, hlam⟩
    let Fproper := properIoi F hproper
    let prox := Prox[lambda, Fproper, ipp_df_gamma F hproper hconvex hlsc]
    let grad := fun z => lam⁻¹ • (z - prox z)
    let tau : PosReal := ⟨h / (1 + h * gamma), div_pos hh (by positivity)⟩
    let E1 := (1 / 2 : ℝ) * ‖h⁻¹ • (x 1 - x 0)‖ ^ 2 +
      (({}^[lambda] F) (x 1)).toReal - (sInf (Set.range F)).toReal
    let q := 1 / Real.sqrt (1 + 2 * h * gamma)
    let rates (xInf : H) (k0 : ℕ) :=
      (∀ k ≥ k0, ‖x (k + 1) - x k‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖) ∧
      (∀ k ≥ k0, ‖x k - xInf‖ ≤ q ^ (k - k0) * ‖x (k0 + 1) - x k0‖ / (1 - q))
    (∀ k : ℕ, 1 ≤ k → x (k + 1) = x k +
      h • Prox[tau, phi.toEReal, ipp_df_friction_gamma phi hDF.toHasDryFriction]
        ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - (tau : ℝ) • grad (x k))) →
    Summable (fun k => ‖x (k + 1) - x k‖) ∧
    (E1 : EReal) ≤ (((1 / 2 : ℝ) * ‖h⁻¹ • (x 1 - x 0)‖ ^ 2 : ℝ) : EReal) +
      F (x 1) - (((sInf (Set.range F)).toReal : ℝ) : EReal) ∧
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      (∑' k, ‖x (k + 2) - x (k + 1)‖) ≤ r⁻¹ * E1 ∧
      -grad xInf ∈ subdifferential (fun z => (phi z : EReal)) 0 ∧
      (-grad xInf ∈ interior (subdifferential (fun z => (phi z : EReal)) 0) →
        ∃ k0, 1 ≤ k0 ∧ rates xInf k0) ∧
      (‖grad xInf‖ < r → ∃ k0, 1 ≤ k0 ∧ rates xInf k0 ∧
        (∃ K, ∀ j ≥ K, x j = xInf) ∧
        ∀ kStop ≥ k0 + 1,
          q ^ (kStop - 1 - k0) *
            ((h⁻¹ ^ 2 + lam⁻¹ * q / (1 - q)) * ‖x (k0 + 1) - x k0‖)
            ≤ r - ‖grad xInf‖ → ∀ j ≥ kStop, x j = xInf) := by
  intro lambda Fproper prox grad tau E1 q rates hupdate
  let f : H → ℝ := fun z => (({}^[lambda] F) z).toReal
  have hfF := ipp_df_gamma F hproper hconvex hlsc
  have hfphi := ipp_df_friction_gamma phi hDF.toHasDryFriction
  have hprox (z : H) : prox z ∈ proximalPoints (lambda • Fproper) z :=
    proximityOperator_isProxPoint _ (hasUniqueProxPoint_of_mem_gammaZero
      (smul_mem_gammaZero Fproper hfF lambda)) z
  have hstationary (z : H) :
      0 ∈ (fun u => lam • u + prox z - z) '' subdifferential F (prox z) := by
    refine ⟨grad z, scaledProximityOperator_residual_mem hfF lambda z, ?_⟩
    change lam • (lam⁻¹ • (z - prox z)) + prox z - z = 0
    rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    abel
  have hgrad : ∀ z, HasGradientAt f (grad z) z :=
    moreauEnvelope_gradient F lam hlam prox hproper hconvex hlsc hprox hstationary
  have hL : 0 ≤ lam⁻¹ := by positivity
  have hLip : LipschitzWith ⟨lam⁻¹, hL⟩ grad := by
    obtain ⟨hunique, _, p, envelope, hp, _, _, hLip⟩ :=
      proximal_mapping_moreau_facts F lam hlam hproper hconvex hlsc
    have heq (z : H) : p z = prox z :=
      (hunique z).unique (hp z) ⟨hprox z, hstationary z⟩
    simpa only [heq] using hLip
  have hstep' : h ≤ 2 * gamma / lam⁻¹ := by simpa using hstep
  have henvelope_le (z : H) : ({}^[lambda] F) z ≤ F z := by
    rw [moreauEnvelope_apply]
    change (⨅ y : H, F y + (((1 / (2 * (lambda : ℝ))) * ‖z - y‖ ^ 2 : ℝ) : EReal)) ≤ F z
    refine (iInf_le _ z).trans_eq ?_
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      EReal.coe_zero, add_zero]
  have hinf_le (z : H) : sInf (Set.range F) ≤ ({}^[lambda] F) z := by
    rw [moreauEnvelope_apply]
    exact le_iInf fun y => (sInf_le (Set.mem_range_self y)).trans
      (le_add_of_nonneg_right (by exact_mod_cast
        (show 0 ≤ (1 / (2 * (lambda : ℝ))) * ‖z - y‖ ^ 2 by positivity)))
  obtain ⟨c, hc⟩ := hlower
  have hmin_bot : sInf (Set.range F) ≠ ⊥ := by
    have hbound : (c : EReal) ≤ sInf (Set.range F) := le_sInf (by rintro _ ⟨z, rfl⟩; exact hc z)
    exact ne_of_gt ((EReal.bot_lt_coe c).trans_le hbound)
  obtain ⟨w, hw⟩ := hproper.2
  have hwtop : F w < ⊤ := (mem_dom_iff F w).mp hw
  have hmin_top : sInf (Set.range F) ≠ ⊤ :=
    ne_of_lt ((sInf_le (Set.mem_range_self w)).trans_lt hwtop)
  have hfcast (z : H) : (f z : EReal) = ({}^[lambda] F) z := by
    refine EReal.coe_toReal ?_ ?_
    · rw [moreauEnvelope_apply]
      have h := iInf_le (fun y : H => F y +
        (((1 / (2 * (lambda : ℝ))) * ‖z - y‖ ^ 2 : ℝ) : EReal)) w
      exact ne_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr
        (EReal.add_ne_top hwtop.ne (EReal.coe_ne_top _))))
    · exact ne_of_gt ((bot_lt_iff_ne_bot.mpr hmin_bot).trans_le (hinf_le z))
  let m := (sInf (Set.range F)).toReal
  have hmcast : (m : EReal) = sInf (Set.range F) := EReal.coe_toReal hmin_top hmin_bot
  have hmlower (z : H) : m ≤ f z := by
    exact_mod_cast (show (m : EReal) ≤ (f z : EReal) by rw [hmcast, hfcast]; exact hinf_le z)
  have hfLower : ∃ c, ∀ z, c ≤ f z := ⟨m, hmlower⟩
  have hsInf : sInf (Set.range f) = m := by
    apply le_antisymm
    · have hbdd : BddBelow (Set.range f) := ⟨m, by rintro _ ⟨z, rfl⟩; exact hmlower z⟩
      have hle : (↑(sInf (Set.range f)) : EReal) ≤ sInf (Set.range F) := by
        refine le_sInf ?_
        rintro _ ⟨z, rfl⟩
        have h : (↑(sInf (Set.range f)) : EReal) ≤ (f z : EReal) := by
          exact_mod_cast csInf_le hbdd (Set.mem_range_self z)
        rw [hfcast] at h
        exact h.trans (henvelope_le z)
      rw [← hmcast] at hle
      exact_mod_cast hle
    · exact le_csInf (Set.range_nonempty f) (by rintro _ ⟨z, rfl⟩; exact hmlower z)
  have hE1 : E1 = (1 / 2 : ℝ) * ‖h⁻¹ • (x 1 - x 0)‖ ^ 2 + f (x 1) - sInf (Set.range f) := by
    rw [hsInf]
  have henergy : (E1 : EReal) ≤ (((1 / 2 : ℝ) * ‖h⁻¹ • (x 1 - x 0)‖ ^ 2 : ℝ) : EReal) +
      F (x 1) - (m : EReal) := by
    rw [hE1, hsInf, EReal.coe_sub, EReal.coe_add, hfcast]
    simp only [sub_eq_add_neg]
    gcongr
    exact henvelope_le (x 1)
  have hscheme (k : ℕ) (hk : 1 ≤ k) :
      -(h⁻¹ ^ 2) • (x (k + 1) - 2 • x k + x (k - 1)) -
        (gamma / h) • (x (k + 1) - x k) - grad (x k) ∈
      subdifferential (fun z => (phi z : EReal)) (h⁻¹ • (x (k + 1) - x k)) := by
    let z := (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) - (tau : ℝ) • grad (x k)
    let p := Prox[tau, phi.toEReal, hfphi] z
    have hup : x (k + 1) = x k + h • p := hupdate k hk
    have hvel : h⁻¹ • (x (k + 1) - x k) = p := by
      rw [hup, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    rw [hvel]
    have hres := scaledProximityOperator_residual_mem hfphi tau z
    suffices heq : (tau : ℝ)⁻¹ • (z - p) =
        -(h⁻¹ ^ 2) • (x (k + 1) - 2 • x k + x (k - 1)) -
          (gamma / h) • (x (k + 1) - x k) - grad (x k) by
      exact heq ▸ hres
    have hden : 0 < 1 + h * gamma := by positivity
    have hA : (tau : ℝ)⁻¹ * (h * (1 + h * gamma))⁻¹ = h⁻¹ ^ 2 := by
      change (h / (1 + h * gamma))⁻¹ * (h * (1 + h * gamma))⁻¹ = h⁻¹ ^ 2
      field_simp [hh.ne', hden.ne']
    have hB : (tau : ℝ)⁻¹ * h⁻¹ = h⁻¹ ^ 2 + gamma / h := by
      change (h / (1 + h * gamma))⁻¹ * h⁻¹ = h⁻¹ ^ 2 + gamma / h
      field_simp [hh.ne', hden.ne'] <;> ring
    rw [← hvel]
    dsimp only [z]
    simp only [smul_sub, smul_smul, hA, hB, inv_mul_cancel₀ (show (tau : ℝ) ≠ 0 from tau.2.ne'),
      one_smul]
    module
  obtain ⟨hlen, xInf, hlim, hlength, _, hcrit⟩ :=
    ipgdf_finite_length x r h gamma lam⁻¹ phi f grad hgrad hr
      hDF.toHasDryFriction.value_at_zero hDF.toHasDryFriction.convex
      (ipp_df_friction_bound hDF hr) hDF.toHasDryFriction.continuous
      hh hgamma hL hLip hstep' hfLower hscheme E1 hE1
  obtain ⟨_, _, hgeo, hstop⟩ :=
    ipgdf_geometric_and_finite_convergence x xInf h gamma r lam⁻¹ phi grad f hgrad
      hDF hr hfphi hL hLip hfLower hcrit ⟨hh, hgamma, hstep'⟩ tau tau.2 rfl hupdate hlim
  exact ⟨hlen, henergy, xInf, hlim, hlength, hcrit, hgeo, hstop⟩
