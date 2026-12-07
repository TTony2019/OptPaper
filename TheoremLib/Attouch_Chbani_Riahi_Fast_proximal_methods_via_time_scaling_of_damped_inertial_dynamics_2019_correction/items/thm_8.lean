import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.thm_7
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.lem_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.lem_2
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.prop_2
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

open Filter
open scoped BigOperators

private theorem theta_distance_tendsto (h p : ℕ → ℝ)
    (hnonneg : ∀ k, 0 ≤ h k) (hpnonneg : ∀ k, 0 ≤ p k)
    (hpsum : Summable p) (hstep : ∀ k, h (k + 1) - h k ≤ p k) :
    ∃ c : ℝ, Tendsto h atTop (nhds c) := by
  let s : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, p i
  let b : ℕ → ℝ := fun k => h k - s k
  have hb : Antitone b := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [b, s]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have hbdd : BddBelow (Set.range b) := by
    refine ⟨-∑' i, p i, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hs := hpsum.sum_le_tsum (Finset.range k) (fun i _ => hpnonneg i)
    dsimp [b, s]
    linarith [hnonneg k]
  refine ⟨(⨅ k, b k) + ∑' i, p i, ?_⟩
  apply ((tendsto_atTop_ciInf hb hbdd).add hpsum.hasSum.tendsto_sum_nat).congr
  intro k
  dsimp [b, s]
  ring

private theorem theta_real_sublevel_weakly_closed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal)
    (hc : Convex ℝ (ERealFunction.epigraph Φ)) (hlsc : LowerSemicontinuous Φ) (r : ℝ) :
    IsClosed ((toWeakSpace ℝ H) '' {z | Φ z ≤ (r : EReal)}) := by
  let S : Set H := {z | Φ z ≤ (r : EReal)}
  have hS : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    have hm := hc (show (u, r) ∈ ERealFunction.epigraph Φ from hu)
      (show (v, r) ∈ ERealFunction.epigraph Φ from hv) ha hb hab
    change Φ (a • u + b • v) ≤ ((a * r + b * r : ℝ) : EReal) at hm
    rwa [← add_mul, hab, one_mul] at hm
  refine isClosed_of_closure_subset ?_
  intro w hw
  let z : H := (toWeakSpace ℝ H).symm w
  have hwz : toWeakSpace ℝ H z = w := (toWeakSpace ℝ H).apply_symm_apply w
  by_contra hn
  have hz : z ∉ S := fun hz => hn ⟨z, hz, hwz⟩
  obtain ⟨f, c, hf, hfc⟩ :=
    geometric_hahn_banach_closed_point hS (hlsc.isClosed_preimage (r : EReal)) hz
  let g : WeakSpace ℝ H → ℝ := fun w => f ((toWeakSpace ℝ H).symm w)
  have hg : Continuous g := WeakBilin.eval_continuous ((topDualPairing ℝ H).flip) f
  have hsubset : (toWeakSpace ℝ H) '' S ⊆ {w | g w ≤ c} := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : g (toWeakSpace ℝ H u) = f u := by dsimp [g]; rw [LinearEquiv.symm_apply_apply]
    exact hu'.le.trans (hf u hu).le
  have hclosed : IsClosed {w | g w ≤ c} := isClosed_le hg continuous_const
  exact (not_le_of_gt hfc) (closure_minimal hsubset hclosed hw)

set_option maxHeartbeats 1600000 in
-- The rate, weak cluster point, and distance estimates elaborate in one declaration.
/-- Theorem 7.5: weak convergence of the theta scheme. -/
theorem theta_ipa_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α θ : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hα : 1 + θ / 2 < α) (hαbase : 1 < α)
    (hβ : SatisfiesThetaGrowthConditionPlus α θ β)
    (hβlower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ β k)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - θ) / ((k : ℝ) + α - θ) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - θ))
    (hIPA : ∀ k : ℕ, 0 < k → (k : ℝ) + α - θ ≠ 0 ∧ 0 < a k ∧ 0 < l k)
    (hstep : ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (k : ℝ) • (x (k + 1) - 2 • x k + x (k - 1)) + (α - θ) • (x (k + 1) - x k) +
        θ • (x k - x (k - 1)) + (k : ℝ) • (β k • ξ k) = 0) :
    ∃ z ∈ ERealFunction.argminOn Φ Set.univ, Filter.Tendsto
      (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H z)) := by
  let m := ERealFunction.minimumValue Φ
  have hmin (u : H) : m ≤ Φ u := csInf_le' ⟨u, rfl⟩
  have hfinite (k : ℕ) (hk : 0 < k) : Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    refine ⟨?_, hΦ.1.1 _⟩
    obtain ⟨u, hu⟩ := hΦ.1.2
    rw [ERealFunction.mem_dom_iff] at hu
    intro hx
    have hs := (hstep k hk).1 u
    change Φ u ≥ Φ (x (k + 1)) + (inner ℝ (ξ k) (u - x (k + 1)) : EReal) at hs
    exact hu.ne (by simpa [hx] using hs)
  have hgap (k : ℕ) (hk : 0 < k) :
      0 ≤ (Φ (x (k + 1))).toReal - m.toReal :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) hminfinite.2 (hfinite k hk).1)
  have hθlt : θ < 1 := by
    by_contra! hθ
    have hk : 1 ≤ ⌊θ⌋₊ := Nat.le_floor (by exact_mod_cast hθ)
    have hden : 0 < (⌊θ⌋₊ : ℝ) + α - θ := by
      linarith [Nat.lt_floor_add_one θ]
    have hn : (⌊θ⌋₊ : ℝ) - θ ≤ 0 := sub_nonpos.mpr (Nat.floor_le (by linarith))
    have ha := (hIPA ⌊θ⌋₊ hk).2.1
    rw [(hparams ⌊θ⌋₊ hk).1] at ha
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn hden.le)) ha
  obtain ⟨b, hb, hblower⟩ := hβlower
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hblower
  let c : ℝ := b / 2
  have hc : 0 < c := half_pos hb
  have hrate := theta_ipa_little_o_rate Φ α θ β a l x ξ hΦ hΦlsc hminfinite hargmin
    hα hαbase hparams hβ hIPA hstep
  have hvalue : Tendsto (fun k => (Φ (x k)).toReal) atTop (nhds m.toReal) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hrate.2 (ε * c) (mul_pos hε hc)
    refine ⟨max J K, fun k hk => ?_⟩
    have hβk : c < β (k + 1) := (half_lt_self hb).trans_le (hJ (k + 1) (by omega))
    have hkone : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hden : c < ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) := by
      have hs : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)^2 := by nlinarith
      exact hβk.trans_le (by simpa using mul_le_mul_of_nonneg_right hs (hc.trans hβk).le)
    calc
      dist (Φ (x (k + 1))).toReal m.toReal ≤
          ε * c * (1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
        simpa only [Real.dist_eq] using hK k (by omega)
      _ < ε := by
        rw [mul_one_div]
        exact (div_lt_iff₀ (hc.trans hden)).2 (mul_lt_mul_of_pos_left hden hε)
  have heventually_sublevel (r : ℝ) (hr : m.toReal < r) :
      ∀ᶠ k in atTop, Φ (x k) ≤ (r : EReal) := by
    filter_upwards [hvalue (Iio_mem_nhds hr), eventually_ge_atTop (2 : ℕ)] with k hv hk
    have hk' : k - 1 + 1 = k := by omega
    have hfk := hfinite (k - 1) (by omega)
    rw [hk'] at hfk
    rw [← EReal.coe_toReal hfk.1 hfk.2]
    exact EReal.coe_le_coe_iff.mpr (show (Φ (x k)).toReal < r from hv).le
  have htraj : IsInertialProximalTrajectory Φ a l x := by
    refine ⟨hΦ, fun k hk => (hIPA k hk).2.1, fun k hk => (hIPA k hk).2.2, ?_⟩
    intro k hk
    have hp := hparams k hk
    have hl : 0 < (k : ℝ) * β k / ((k : ℝ) + α - θ) := hp.2 ▸ (hIPA k hk).2.2
    rw [hp.1, hp.2]
    apply (thetaIPA_proximal_iff_inclusion Φ hΦ α θ (β k) hk (hIPA k hk).1 hl
      (x (k - 1)) (x k) (x (k + 1))).mpr
    exact ⟨ξ k, (hstep k hk).1, by simpa only [mul_smul] using (hstep k hk).2⟩
  have hv := (theta_ipa_velocity_summability Φ α θ β a l x ξ hα hαbase
    hΦ hΦlsc hminfinite hargmin hβ hparams hIPA hstep).1
  apply opial_lemma_A2 _ x hargmin
  · intro z hz
    obtain ⟨φ, hφ, hφt⟩ := hz
    apply attouch_mem_argmin_iff.mpr
    refine le_antisymm ?_ (hmin z)
    by_contra! hlt
    obtain ⟨r, hmr, hrz⟩ := exists_between hlt
    have hr₁ : r ≠ ⊤ := ne_of_lt (hrz.trans_le le_top)
    have hr₂ : r ≠ ⊥ := ne_of_gt (bot_lt_iff_ne_bot.mpr hminfinite.2 |>.trans hmr)
    have hr : m.toReal < r.toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hminfinite.1 hminfinite.2,
        EReal.coe_toReal hr₁ hr₂]
      exact hmr
    have he := hφ.tendsto_atTop.eventually (heventually_sublevel r.toReal hr)
    have hzmem := (theta_real_sublevel_weakly_closed Φ hΦ.2 hΦlsc r.toReal).mem_of_tendsto
      hφt (he.mono fun n hn => ⟨x (φ n), hn, rfl⟩)
    obtain ⟨u, hu, huz⟩ := hzmem
    have heq : u = z := (toWeakSpace ℝ H).injective huz
    subst u
    exact hrz.not_ge ((EReal.coe_toReal hr₁ hr₂) ▸ hu)
  · intro z hz
    let h : ℕ → ℝ := fun k => ‖x k - z‖ ^ 2 / 2
    let p : ℕ → ℝ := fun k => max (h k - h (k - 1)) 0
    let w : ℕ → ℝ := fun k => if k = 0 then p 1 else ‖x k - x (k - 1)‖ ^ 2
    have hp (k : ℕ) : 0 ≤ p k := le_max_right _ _
    have hw (k : ℕ) : 0 ≤ w k := by
      dsimp [w]
      split <;> positivity
    have hws : Summable (fun k : ℕ => (k : ℝ) * w k) := by
      apply hv.congr
      intro k
      by_cases hk : k = 0 <;> simp [w, hk]
    have hrec (k : ℕ) (_ : (k : ℝ) + α - θ ≠ 0) :
        p (k + 1) ≤ ((k : ℝ) - θ) / ((k : ℝ) + α - θ) * p k + w k := by
      by_cases hk : k = 0
      · subst k
        simp [p, w]
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hkreal : 0 < (k : ℝ) := by exact_mod_cast hkpos
      have hapos := (hIPA k hkpos).2.1
      have ha₁ : a k ≤ 1 := by
        rw [(hparams k hkpos).1]
        apply (div_le_iff₀ (by linarith : 0 < (k : ℝ) + α - θ)).mpr
        linarith
      have hdist := (inertial_proximal_distance_inequality Φ a l x htraj hΦlsc z
        k hkpos).2 hz
      change h (k + 1) - h k - a k * (h k - h (k - 1)) ≤ _ at hdist
      have hcoef : (a k ^ 2 + a k) / 2 ≤ 1 := by
        nlinarith [mul_nonneg hapos.le (sub_nonneg.mpr ha₁)]
      have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x k - x (k - 1)‖)
      have hlg := mul_nonneg (hIPA k hkpos).2.2.le (hgap k hkpos)
      have hrem : 0 ≤ ‖x k + a k • (x k - x (k - 1)) - x (k + 1)‖ ^ 2 / 2 := by
        positivity
      rw [← (hparams k hkpos).1]
      have hmul := mul_le_mul_of_nonneg_left
        (show h k - h (k - 1) ≤ p k from le_max_left _ _) hapos.le
      change max (h (k + 1) - h (k + 1 - 1)) 0 ≤ a k * p k + w k
      rw [Nat.add_sub_cancel, show w k = ‖x k - x (k - 1)‖ ^ 2 by simp [w, hk]]
      apply max_le
      · dsimp [m] at hlg
        linarith only [hdist, hm, hlg, hrem, hmul]
      · positivity
    have hps := weighted_recurrence_summable α θ p w hαbase hp hw hrec hws
    have hps' := (summable_nat_add_iff 1).mpr hps
    obtain ⟨d, hd⟩ := theta_distance_tendsto h (fun k => p (k + 1))
      (fun _ => by dsimp [h]; positivity) (fun k => hp (k + 1)) hps' (by
        intro k
        change h (k + 1) - h k ≤ max (h (k + 1) - h (k + 1 - 1)) 0
        rw [Nat.add_sub_cancel]
        exact le_max_left _ _)
    refine ⟨Real.sqrt (2 * d), ?_⟩
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul hd)).congr
    intro k
    have heq : 2 * h k = ‖x k - z‖ ^ 2 := by dsimp [h]; ring
    change Real.sqrt (2 * h k) = ‖x k - z‖
    rw [heq, Real.sqrt_sq (norm_nonneg _)]
