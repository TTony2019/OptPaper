import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.prop_2
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.lem_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.def_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_3
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.thm_3
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.prop_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.lem_2
import Foundation.Convex.WeakClosed

open Filter
open scoped BigOperators

/-! Local extended-real bridges for the final IPA convergence argument. -/

private theorem finite_value_of_extended_subgradient_thm4 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : H → EReal)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    {y ξ : H} (hξ : ξ ∈ extendedConvexSubdifferential Φ hΦ y) :
    Φ y ≠ ⊤ ∧ Φ y ≠ ⊥ := by
  constructor
  · rcases hΦ.1.2 with ⟨u, hu⟩
    rw [ERealFunction.mem_dom_iff] at hu
    intro hy
    have hsub := hξ u
    change Φ u ≥ Φ y + (inner ℝ ξ (u - y) : EReal) at hsub
    rw [hy] at hsub
    simp at hsub
    exact hu.ne hsub
  · exact hΦ.1.1 y

private theorem ipa_scaled_discrete_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (α : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hα : 3 / 2 < α)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1))
    (hinc : (∀ k, 0 < β k) ∧ (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1)) ∧ ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0)
    {k : ℕ} (hk : 0 < k) :
    x k + a k • (x k - x (k - 1)) - x (k + 1) = l k • ξ k := by
  rcases hparams k hk with ⟨ha, hl⟩
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hden : (k : ℝ) + α - 1 ≠ 0 := by
    have hpos : 0 < (k : ℝ) + α - 1 := by
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
      linarith
    exact ne_of_gt hpos
  have hdisc := (hinc.2.2 k hk).2
  have hscaled := congrArg (fun q : H => (k : ℝ) • q) hdisc
  simp only [smul_add, smul_sub, smul_smul, smul_zero] at hscaled
  rw [show (k : ℝ) * ((α - 1) / (k : ℝ)) = α - 1 by field_simp [hkR],
    show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp [hkR]] at hscaled
  rw [ha, hl]
  have hcoef : ((k : ℝ) + α - 1) * (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) =
      (k : ℝ) - 1 := by field_simp [hden]
  have hD : ((k : ℝ) + α - 1) •
      (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) • (x k - x (k - 1)) - x (k + 1)) =
      ((k : ℝ) * β k) • ξ k := by
    have hneg : -(((k : ℝ) + α - 1) •
        (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) • (x k - x (k - 1)) - x (k + 1))) +
        ((k : ℝ) * β k) • ξ k = 0 := by
      simp only [smul_add, smul_sub, smul_smul, hcoef]
      convert hscaled using 1; module
    exact neg_injective (eq_neg_of_add_eq_zero_left hneg)
  calc
    x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) • (x k - x (k - 1)) - x (k + 1) =
        ((k : ℝ) + α - 1)⁻¹ • (((k : ℝ) + α - 1) •
          (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) • (x k - x (k - 1)) - x (k + 1))) := by
          rw [smul_smul, inv_mul_cancel₀ hden, one_smul]
    _ = ((k : ℝ) + α - 1)⁻¹ • (((k : ℝ) * β k) • ξ k) := congrArg _ hD
    _ = (((k : ℝ) * β k / ((k : ℝ) + α - 1)) • ξ k) := by
      rw [smul_smul]
      congr 1
      field_simp [hden]

/-- The elementary parameter bounds used when passing to positive distance
increments.  Keeping them separate avoids repeating the natural-number casts
in the final recurrence argument. -/
private theorem ipa_inertia_parameter_bounds (α : ℝ) (a : ℕ → ℝ)
    (hα : 3 / 2 < α)
    (hparams : ∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1))
    {k : ℕ} (hk : 0 < k) : 0 ≤ a k ∧ a k ≤ 1 := by
  rw [hparams k hk]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hkone : 1 ≤ (k : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hk)
  have hden : 0 < (k : ℝ) + α - 1 := by linarith
  constructor
  · exact div_nonneg (by linarith) hden.le
  · apply (div_le_one₀ hden).mpr
    linarith

set_option maxHeartbeats 1600000 in
/-- Theorem 4.2: weak convergence for the IPA. -/
theorem ipa_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hα : 3 / 2 < α) (hβ : SatisfiesGrowthConditionPlus α β)
    (hliminf : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ β k)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1))
    (hinc : (∀ k, 0 < β k) ∧ (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1)) ∧ ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0) :
    ∃ z ∈ ERealFunction.argminOn Φ Set.univ, Filter.Tendsto
      (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H z)) := by
  let m := ERealFunction.minimumValue Φ
  have hmin (u : H) : m ≤ Φ u := csInf_le' ⟨u, rfl⟩
  have hfinite (k : ℕ) (hk : 0 < k) : Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ :=
    finite_value_of_extended_subgradient_thm4 Φ hΦ (hinc.2.2 k hk).1
  have hgap (k : ℕ) (hk : 0 < k) :
      0 ≤ (Φ (x (k + 1))).toReal - m.toReal :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hmin _) hminfinite.2 (hfinite k hk).1)
  obtain ⟨c, hc, hclower⟩ := hliminf
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hclower
  have hrate := ipa_little_o_rate Φ α β a l x ξ hα hΦ hΦlsc hminfinite hargmin
    hparams hβ hinc
  have hvalue : Tendsto (fun k => (Φ (x k)).toReal) atTop (nhds m.toReal) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := hrate.2 (ε * c / 2) (by positivity)
    refine ⟨max J K, fun k hk => ?_⟩
    have hβk : c ≤ β (k + 1) := hJ (k + 1) (by omega)
    have hkone : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hden : c ≤ ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) := by
      have hs : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)^2 := by nlinarith
      exact hβk.trans (by simpa using mul_le_mul_of_nonneg_right hs (hc.le.trans hβk))
    calc
      dist (Φ (x (k + 1))).toReal m.toReal ≤
          (ε * c / 2) * (1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
        simpa only [Real.dist_eq] using hK k (by omega)
      _ < ε := by
        rw [mul_one_div]
        exact (div_lt_iff₀ (hc.trans_le hden)).2
          ((half_lt_self (mul_pos hε hc)).trans_le (mul_le_mul_of_nonneg_left hden hε.le))
  have heventually_sublevel (r : ℝ) (hr : m.toReal < r) :
      ∀ᶠ k in atTop, Φ (x k) ≤ (r : EReal) := by
    filter_upwards [hvalue (Iio_mem_nhds hr), eventually_ge_atTop (2 : ℕ)] with k hv hk
    have hk' : k - 1 + 1 = k := by omega
    have hfk := hfinite (k - 1) (by omega)
    rw [hk'] at hfk
    rw [← EReal.coe_toReal hfk.1 hfk.2]
    exact EReal.coe_le_coe_iff.mpr (show (Φ (x k)).toReal < r from hv).le
  have hl (k : ℕ) (hk : 0 < k) : 0 < l k := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    rw [(hparams k hk).2]
    exact div_pos (mul_pos hkR (hinc.1 k)) (by linarith)
  -- At k = 1 the paper's coefficient is zero. Replacing the unused initial point by x₁
  -- permits a positive coefficient there and leaves the proximal input and all later steps intact.
  let X : ℕ → H := fun k => if k = 0 then x 1 else x k
  let A : ℕ → ℝ := fun k => if k = 1 then 1 else a k
  have hX (k : ℕ) (hk : k ≠ 0) : X k = x k := by simp [X, hk]
  have hA (k : ℕ) (hk : k ≠ 1) : A k = a k := by simp [A, hk]
  have htraj : IsInertialProximalTrajectory Φ A l X := by
    refine ⟨hΦ, ?_, hl, ?_⟩
    · intro k hk
      by_cases hk1 : k = 1
      · simp [A, hk1]
      rw [hA k hk1, (hparams k hk).1]
      have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
      exact div_pos (by linarith) (by linarith)
    · intro k hk
      have hstep := ipa_scaled_discrete_step Φ α β a l x ξ hΦ hα hparams hinc hk
      have hinput : X k + A k • (X k - X (k - 1)) =
          x k + a k • (x k - x (k - 1)) := by
        by_cases hk1 : k = 1
        · subst k
          have ha : a 1 = 0 := by rw [(hparams 1 (by decide)).1]; norm_num
          simp [X, A, ha]
        · rw [hX k hk.ne', hX (k - 1) (by omega), hA k hk1]
      rw [hinput, hX (k + 1) (by omega),
        isExtendedProximalPoint_iff_subdifferential Φ hΦ (hl k hk), hstep,
        smul_smul, inv_mul_cancel₀ (hl k hk).ne', one_smul]
      exact (hinc.2.2 k hk).1
  have hv := (ipa_velocity_summability Φ α β a l x ξ hα hΦ hΦlsc hminfinite hargmin
    (fun k _ => hinc.1 k) hβ hinc.2).1
  apply opial_lemma_A2 _ x hargmin
  · intro z hz
    obtain ⟨φ, hφ, hφt⟩ := hz
    apply attouch_mem_argmin_iff.mpr
    refine le_antisymm ?_ (hmin z)
    by_contra! hlt
    obtain ⟨r, hmr, hrz⟩ := exists_between hlt
    have hr₁ : r ≠ ⊤ := ne_of_lt (hrz.trans_le le_top)
    have hr₂ : r ≠ ⊥ := ne_of_gt ((bot_lt_iff_ne_bot.mpr hminfinite.2).trans hmr)
    have hr : m.toReal < r.toReal := by
      rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hminfinite.1 hminfinite.2,
        EReal.coe_toReal hr₁ hr₂]
      exact hmr
    let S : Set H := {u | Φ u ≤ (r.toReal : EReal)}
    have hS : Convex ℝ S := by
      intro u hu v hv a b ha hb hab
      have hm := hΦ.2 (show (u, r.toReal) ∈ ERealFunction.epigraph Φ from hu)
        (show (v, r.toReal) ∈ ERealFunction.epigraph Φ from hv) ha hb hab
      change Φ (a • u + b • v) ≤ ((a * r.toReal + b * r.toReal : ℝ) : EReal) at hm
      rwa [← add_mul, hab, one_mul] at hm
    have hclosed : IsClosed ((toWeakSpace ℝ H) '' S) :=
      (isClosed_iff_weak_image_isClosed_of_convex hS).mp
        (hΦlsc.isClosed_preimage (r.toReal : EReal))
    have he := hφ.tendsto_atTop.eventually (heventually_sublevel r.toReal hr)
    obtain ⟨u, hu, huz⟩ := hclosed.mem_of_tendsto hφt (he.mono fun n hn => ⟨x (φ n), hn, rfl⟩)
    have heq : u = z := (toWeakSpace ℝ H).injective huz
    subst u
    change Φ z ≤ (r.toReal : EReal) at hu
    exact hrz.not_ge ((EReal.coe_toReal hr₁ hr₂) ▸ hu)
  · intro z hz
    let h : ℕ → ℝ := fun k => ‖x k - z‖ ^ 2 / 2
    let p : ℕ → ℝ := fun k => max (h k - h (k - 1)) 0
    let w : ℕ → ℝ := fun k => if k < 2 then p (k + 1) else ‖x k - x (k - 1)‖ ^ 2
    have hp (k : ℕ) : 0 ≤ p k := le_max_right _ _
    have hw (k : ℕ) : 0 ≤ w k := by
      dsimp [w]
      split
      · exact hp _
      · positivity
    have hws : Summable (fun k : ℕ => (k : ℝ) * w k) := by
      apply (summable_nat_add_iff 2).mp
      apply ((summable_nat_add_iff 2).mpr hv).congr
      intro k
      simp [w]
    have hrec (k : ℕ) (_ : (k : ℝ) + α - 1 ≠ 0) :
        p (k + 1) ≤ ((k : ℝ) - 1) / ((k : ℝ) + α - 1) * p k + w k := by
      by_cases hk : k < 2
      · interval_cases k
        · simp [p, w]
        · simp [w]
      have hkpos : 0 < k := by omega
      have ⟨ha₀, ha₁⟩ := ipa_inertia_parameter_bounds α a hα
        (fun j hj => (hparams j hj).1) hkpos
      have hdist := (inertial_proximal_distance_inequality Φ A l X htraj hΦlsc z k hkpos).2 hz
      dsimp only at hdist
      rw [hX (k + 1) (by omega), hX k hkpos.ne', hX (k - 1) (by omega),
        hA k (by omega)] at hdist
      change h (k + 1) - h k - a k * (h k - h (k - 1)) ≤ _ at hdist
      have hcoef : (a k ^ 2 + a k) / 2 ≤ 1 := by
        nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ha₁)]
      have hm := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x k - x (k - 1)‖)
      have hlg := mul_nonneg (hl k hkpos).le (hgap k hkpos)
      have hrem : 0 ≤ ‖x k + a k • (x k - x (k - 1)) - x (k + 1)‖ ^ 2 / 2 := by
        positivity
      rw [← (hparams k hkpos).1]
      have hmul := mul_le_mul_of_nonneg_left
        (show h k - h (k - 1) ≤ p k from le_max_left _ _) ha₀
      change max (h (k + 1) - h (k + 1 - 1)) 0 ≤ a k * p k + w k
      rw [Nat.add_sub_cancel, show w k = ‖x k - x (k - 1)‖ ^ 2 from if_neg hk]
      apply max_le
      · dsimp [m] at hlg
        linarith only [hdist, hm, hlg, hrem, hmul]
      · exact add_nonneg (mul_nonneg ha₀ (hp k)) (sq_nonneg _)
    have hps := weighted_recurrence_summable α 1 p w (by linarith) hp hw hrec hws
    have hps' := (summable_nat_add_iff 1).mpr hps
    let s : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, p (i + 1)
    let d : ℕ → ℝ := fun k => h k - s k
    have hd : Antitone d := by
      apply antitone_nat_of_succ_le
      intro k
      have hstep : h (k + 1) - h k ≤ p (k + 1) := by
        change h (k + 1) - h k ≤ max (h (k + 1) - h (k + 1 - 1)) 0
        rw [Nat.add_sub_cancel]
        exact le_max_left _ _
      dsimp [d, s]
      rw [Finset.sum_range_succ]
      linarith
    have hbdd : BddBelow (Set.range d) := by
      refine ⟨-∑' i, p (i + 1), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hs := hps'.sum_le_tsum (Finset.range k) (fun i _ => hp (i + 1))
      have hh : 0 ≤ h k := by dsimp [h]; positivity
      dsimp [d, s]
      linarith
    have hlim : Tendsto h atTop (nhds ((⨅ k, d k) + ∑' i, p (i + 1))) := by
      apply ((tendsto_atTop_ciInf hd hbdd).add hps'.hasSum.tendsto_sum_nat).congr
      intro k
      dsimp [d, s]
      ring
    refine ⟨Real.sqrt (2 * ((⨅ k, d k) + ∑' i, p (i + 1))), ?_⟩
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlim)).congr
    intro k
    have heq : 2 * h k = ‖x k - z‖ ^ 2 := by dsimp [h]; ring
    change Real.sqrt (2 * h k) = ‖x k - z‖
    rw [heq, Real.sqrt_sq (norm_nonneg _)]
