import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.cor_4
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.cor_5
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_4

namespace AttouchChbaniRiahi2019

open Filter Asymptotics

private theorem hasDerivAt_power_log_scale (β0 a b t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => β0 * s ^ a * (Real.log s) ^ b)
      (β0 * (a * t ^ (a - 1) * (Real.log t) ^ b +
        t ^ a * (b * (Real.log t) ^ (b - 1) * t⁻¹))) t := by
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have hp := Real.hasDerivAt_rpow_const (x := t) (p := a) (Or.inl htpos.ne')
  have hl := Real.hasDerivAt_log htpos.ne'
  have hq := hl.rpow_const (Or.inl hlogpos.ne') (p := b)
  convert ((hp.const_mul β0).mul hq) using 1
  all_goals ring

private theorem quotient_power_log_scale (β0 a b t : ℝ) (hβ0 : 0 < β0) (ht : 1 < t) :
    t * deriv (fun s : ℝ => β0 * s ^ a * (Real.log s) ^ b) t /
        (β0 * t ^ a * (Real.log t) ^ b) = a + b / Real.log t := by
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have hlogpos : 0 < Real.log t := Real.log_pos ht
  have htpow : t ^ (a - 1) * t = t ^ a := by
    calc
      t ^ (a - 1) * t = t ^ (a - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ ((a - 1) + 1) := (Real.rpow_add htpos (a - 1) 1).symm
      _ = t ^ a := by ring_nf
  have hlogpow : (Real.log t) ^ (b - 1) * Real.log t = (Real.log t) ^ b := by
    calc
      (Real.log t) ^ (b - 1) * Real.log t =
          (Real.log t) ^ (b - 1) * (Real.log t) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (Real.log t) ^ ((b - 1) + 1) := (Real.rpow_add hlogpos (b - 1) 1).symm
      _ = (Real.log t) ^ b := by ring_nf
  rw [(hasDerivAt_power_log_scale β0 a b t ht).deriv]
  field_simp [ne_of_gt hβ0, ne_of_gt htpos, ne_of_gt hlogpos,
    ne_of_gt (Real.rpow_pos_of_pos htpos a),
    ne_of_gt (Real.rpow_pos_of_pos hlogpos b)]
  rw [← htpow, ← hlogpow]
  ring

private theorem continuousOn_power_log_scale (β0 a b t0 : ℝ) (ht0 : 1 < t0) :
    ContinuousOn (fun t : ℝ => β0 * t ^ a * (Real.log t) ^ b) (Set.Ici t0) := by
  intro t ht
  exact (hasDerivAt_power_log_scale β0 a b t (lt_of_lt_of_le ht0 ht)).continuousAt.continuousWithinAt

/-- Corollary 6 for the scale `β₀ tᵃ (log t)ᵇ`. -/
private theorem corollary_6_on_ray {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 α β0 a b : ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z) (hα : 1 < α)
    (hβ0 : 0 < β0) (ht0 : 1 < t0)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-(α / t) • v t -
        (β0 * t ^ a * (Real.log t) ^ b) • gradΦ (x t)) (Set.Ici t0) t) :
    (a ≤ α - 3 → b ≤ 0 →
      ∃ C : ℝ, ∀ᶠ t in atTop, |Φ (x t) - m| ≤ C / (t ^ (a + 2) * (Real.log t) ^ b)) ∧
    (a < α - 3 → (fun t => Φ (x t) - m) =o[atTop] (fun t => (t ^ (a + 2) * (Real.log t) ^ b)⁻¹)) := by
  let β : ℝ → ℝ := fun t => β0 * t ^ a * (Real.log t) ^ b
  have hβcont : ContinuousOn β (Set.Ici t0) :=
    continuousOn_power_log_scale β0 a b t0 ht0
  have hβ : ∀ t ≥ t0, 0 < β t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le ht0 ht
    exact mul_pos (mul_pos hβ0 (Real.rpow_pos_of_pos (lt_trans zero_lt_one ht1) _))
      (Real.rpow_pos_of_pos (Real.log_pos ht1) _)
  have hβdiff : ∀ t ≥ t0, HasDerivWithinAt β (deriv β t) (Set.Ici t0) t := by
    intro t ht
    have hd := hasDerivAt_power_log_scale β0 a b t (lt_of_lt_of_le ht0 ht)
    exact hd.hasDerivWithinAt.congr_deriv hd.deriv.symm
  have hquot : ∀ t ≥ t0, t * derivWithin β (Set.Ici t0) t / β t = a + b / Real.log t := by
    intro t ht
    rw [(hβdiff t ht).derivWithin (uniqueDiffOn_Ici t0 t ht)]
    exact quotient_power_log_scale β0 a b t hβ0 (lt_of_lt_of_le ht0 ht)
  constructor
  · intro ha hb
    have hH2 : H2 t0 α (fun t => α / t) β := by
      refine ⟨hα, lt_trans zero_lt_one ht0, fun _ => rfl, fun t => hβ t t.property, ?_⟩
      intro t ht
      refine ⟨deriv β t, hβdiff t ht, ?_⟩
      apply (div_le_iff₀ (hβ t ht)).mp
      change t * deriv (fun s : ℝ => β0 * s ^ a * (Real.log s) ^ b) t /
        (β0 * t ^ a * (Real.log t) ^ b) ≤ α - 3
      rw [quotient_power_log_scale β0 a b t hβ0 (lt_of_lt_of_le ht0 ht)]
      have hnonpos := div_nonpos_of_nonpos_of_nonneg hb (Real.log_pos (lt_of_lt_of_le ht0 ht)).le
      linarith
    rcases corollary_4 t0 α β Φ gradΦ m x v hconvex hC1 hmin
      hβcont hgrad hxdiff hvdiff hH2 with ⟨C, hC⟩
    refine ⟨C / β0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop t0] with t htC ht
    have ht1 : 1 < t := lt_of_lt_of_le ht0 ht
    have htpos : 0 < t := lt_trans zero_lt_one ht1
    have hpow : t ^ 2 * t ^ a = t ^ (a + 2) := by
      rw [← Real.rpow_natCast t 2]
      rw [← Real.rpow_add htpos]
      ring_nf
    change |Φ (x t) - m| ≤ C / (t ^ 2 * (β0 * t ^ a * (Real.log t) ^ b)) at htC
    rw [show t ^ 2 * (β0 * t ^ a * (Real.log t) ^ b) =
      β0 * (t ^ (a + 2) * (Real.log t) ^ b) by
        calc
          t ^ 2 * (β0 * t ^ a * (Real.log t) ^ b) =
              β0 * ((t ^ 2 * t ^ a) * (Real.log t) ^ b) := by ring
          _ = β0 * (t ^ (a + 2) * (Real.log t) ^ b) := by rw [hpow]] at htC
    calc
      |Φ (x t) - m| ≤ C / (β0 * (t ^ (a + 2) * (Real.log t) ^ b)) := htC
      _ = (C / β0) / (t ^ (a + 2) * (Real.log t) ^ b) := by ring
  · intro hstrict
    have hdivlim : Tendsto (fun t : ℝ => b / Real.log t) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hquotlim : Tendsto
        (fun t : ℝ => t * derivWithin β (Set.Ici t0) t / β t) atTop (nhds a) := by
      apply (show Tendsto (fun t : ℝ => a + b / Real.log t) atTop (nhds a) by
        simpa using (tendsto_const_nhds (x := a)).add hdivlim).congr'
      filter_upwards [eventually_ge_atTop t0] with t ht
      exact (hquot t ht).symm
    have hquotlim' : Tendsto
        (fun t : ℝ => (↑(t * derivWithin β (Set.Ici t0) t / β t) : EReal))
        atTop (nhds (↑a : EReal)) :=
      (continuous_coe_real_ereal.tendsto a).comp hquotlim
    have hH2Plus : H2Plus t0 α (fun t => α / t) β := by
      refine ⟨hα, lt_trans zero_lt_one ht0, fun _ _ => rfl, hβ,
        ⟨t0, le_rfl, fun t ht => (hβdiff t ht).differentiableWithinAt⟩, ?_⟩
      rw [hquotlim'.limsup_eq]
      exact EReal.coe_lt_coe_iff.mpr hstrict
    have hsmall := (corollary_5 t0 α β Φ gradΦ m x v hconvex hC1 hmin
      hβcont hgrad hxdiff hvdiff hH2Plus).1
    have hsmall' : (fun t => Φ (x t) - m) =o[atTop]
        (fun t => β0⁻¹ * (t ^ (a + 2) * (Real.log t) ^ b)⁻¹) := by
      apply (isLittleO_congr (Filter.Eventually.of_forall fun _ => rfl) ?_).mp hsmall
      filter_upwards [eventually_ge_atTop t0] with t ht
      have ht1 : 1 < t := lt_of_lt_of_le ht0 ht
      have htpos : 0 < t := lt_trans zero_lt_one ht1
      change (t ^ 2 * (β0 * t ^ a * (Real.log t) ^ b))⁻¹ = _
      have hpow : t ^ 2 * t ^ a = t ^ (a + 2) := by
        rw [← Real.rpow_natCast t 2]
        rw [← Real.rpow_add htpos]
        ring_nf
      rw [show t ^ 2 * (β0 * t ^ a * (Real.log t) ^ b) =
        β0 * (t ^ (a + 2) * (Real.log t) ^ b) by
          calc
            t ^ 2 * (β0 * t ^ a * (Real.log t) ^ b) =
                β0 * ((t ^ 2 * t ^ a) * (Real.log t) ^ b) := by ring
            _ = β0 * (t ^ (a + 2) * (Real.log t) ^ b) := by rw [hpow]]
      field_simp [hβ0.ne']
    exact (isLittleO_const_mul_right_iff (inv_ne_zero hβ0.ne')).mp hsmall'

/-- Corollary 6 with the power-log equation on the positive-log part of the trajectory. -/
theorem corollary_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 α β0 a b : ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z) (hα : 1 < α)
    (hβ0 : 0 < β0) (ht0 : 0 < t0)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0, 1 < t →
      HasDerivWithinAt v (-(α / t) • v t -
        (β0 * t ^ a * (Real.log t) ^ b) • gradΦ (x t)) (Set.Ici t0) t) :
    (a ≤ α - 3 → b ≤ 0 →
      ∃ C : ℝ, ∀ᶠ t in atTop, |Φ (x t) - m| ≤ C / (t ^ (a + 2) * (Real.log t) ^ b)) ∧
    (a < α - 3 → (fun t => Φ (x t) - m) =o[atTop] (fun t => (t ^ (a + 2) * (Real.log t) ^ b)⁻¹)) := by
  let T := t0 + 1
  have hT : t0 ≤ T := by
    dsimp [T]
    linarith
  have hT' : 1 < T := by
    dsimp [T]
    linarith
  have hsubset : Set.Ici T ⊆ Set.Ici t0 := Set.Ici_subset_Ici.mpr hT
  exact corollary_6_on_ray T α β0 a b Φ gradΦ m x v hconvex hC1 hmin hα hβ0 hT' hgrad
    (fun t ht => (hxdiff t (hT.trans ht)).mono hsubset)
    (fun t ht => (hvdiff t (hT.trans ht) (hT'.trans_le ht)).mono hsubset)

end AttouchChbaniRiahi2019
