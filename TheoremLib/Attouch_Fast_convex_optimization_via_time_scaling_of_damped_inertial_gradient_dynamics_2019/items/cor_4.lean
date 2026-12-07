import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_4

namespace AttouchChbaniRiahi2019

open Filter

private theorem p_alpha_over_t (t0 α u : ℝ) (ht0 : 0 < t0) (hu : t0 ≤ u) :
    p t0 (fun s : ℝ => α / s) u = (u / t0) ^ α := by
  have hu0 : 0 < u := lt_of_lt_of_le ht0 hu
  unfold p
  rw [show (∫ s in t0..u, α / s) = α * ∫ s in t0..u, 1 / s by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    ring]
  rw [integral_one_div_of_pos ht0 hu0]
  rw [Real.rpow_def_of_pos (div_pos hu0 ht0)]
  congr 1
  ring

private theorem h0_alpha_over_t (t0 α : ℝ) (ht0 : 0 < t0) (hα : 1 < α) :
    H0 t0 (fun t : ℝ => α / t) := by
  unfold H0
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.IntegrableOn.congr_fun
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) ht0).const_mul (t0 ^ α)
  · intro u hu
    have hu0 : 0 < u := lt_trans ht0 hu
    change t0 ^ α * u ^ (-α) = (p t0 (fun t : ℝ => α / t) u)⁻¹
    rw [p_alpha_over_t t0 α u ht0 hu.le, Real.div_rpow hu0.le ht0.le, inv_div,
      Real.rpow_neg hu0.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hu0 α), ne_of_gt (Real.rpow_pos_of_pos ht0 α)]
  · exact measurableSet_Ioi

private theorem gamma_alpha_over_t (t0 α t : ℝ) (ht0 : 0 < t0) (hα : 1 < α)
    (ht : t0 ≤ t) : Gamma t0 (fun s : ℝ => α / s) t = t / (α - 1) := by
  have htpos : 0 < t := lt_of_lt_of_le ht0 ht
  have htail : (∫ u in Set.Ici t, (p t0 (fun s : ℝ => α / s) u)⁻¹) =
      t0 ^ α * (-t ^ ((-α) + 1) / ((-α) + 1)) := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    calc
      (∫ u in Set.Ioi t, (p t0 (fun s : ℝ => α / s) u)⁻¹) =
          ∫ u in Set.Ioi t, t0 ^ α * u ^ (-α) := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi]
        intro u hu
        have hu0 : 0 < u := lt_trans htpos hu
        change (p t0 (fun s : ℝ => α / s) u)⁻¹ = t0 ^ α * u ^ (-α)
        rw [p_alpha_over_t t0 α u ht0 (ht.trans hu.le), Real.div_rpow hu0.le ht0.le,
          inv_div, Real.rpow_neg hu0.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hu0 α), ne_of_gt (Real.rpow_pos_of_pos ht0 α)]
      _ = t0 ^ α * ∫ u in Set.Ioi t, u ^ (-α) := MeasureTheory.integral_const_mul _ _
      _ = t0 ^ α * (-t ^ ((-α) + 1) / ((-α) + 1)) := by
        rw [integral_Ioi_rpow_of_lt (by linarith : -α < -1) htpos]
  unfold Gamma
  rw [p_alpha_over_t t0 α t ht0 ht, htail]
  rw [Real.div_rpow htpos.le ht0.le]
  have ht0pow : 0 < t0 ^ α := Real.rpow_pos_of_pos ht0 α
  have tpow : 0 < t ^ α := Real.rpow_pos_of_pos htpos α
  have htcombine : t ^ α * t ^ ((-α) + 1) = t := by
    rw [← Real.rpow_add htpos]
    norm_num
  field_simp [ne_of_gt ht0pow, ne_of_gt tpow]
  rw [htcombine]
  rw [show -α + 1 = -(α - 1) by ring]
  field_simp [show α - 1 ≠ 0 by linarith]

private theorem hgamma_beta_of_h2 (t0 α : ℝ) (β : ℝ → ℝ) (ht0 : 0 < t0) (hα : 1 < α)
    (hβgrowth : ∀ t ≥ t0, t * derivWithin β (Set.Ici t0) t ≤ (α - 3) * β t) :
    HGammaBetaOn t0 (fun t : ℝ => α / t) β := by
  intro t ht
  rw [gamma_alpha_over_t t0 α t ht0 hα ht]
  have htpos : 0 < t := lt_of_lt_of_le ht0 ht
  have ha : 0 < α - 1 := by linarith
  have hcoef : 3 - 2 * (α / t) * (t / (α - 1)) = (α - 3) / (α - 1) := by
    field_simp [ne_of_gt htpos, ne_of_gt ha]
    ring
  rw [hcoef]
  have hdiv : (t * derivWithin β (Set.Ici t0) t) / (α - 1) ≤
      ((α - 3) * β t) / (α - 1) :=
    (div_le_div_iff_of_pos_right ha).2 (hβgrowth t ht)
  convert hdiv using 1 <;> field_simp [ne_of_gt ha]

/-- Corollary 4: the specialized `O(1 / (t² β(t)))` value rate. -/
theorem corollary_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 α : ℝ) (β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hβcont : ContinuousOn β (Set.Ici t0))
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-(α / t) • v t - β t • gradΦ (x t)) (Set.Ici t0) t)
    (h : H2 t0 α (fun t => α / t) β) : ∃ C : ℝ, ∀ᶠ t in atTop, |Φ (x t) - m| ≤ C / (t ^ 2 * β t) := by
  rcases h with ⟨hα, ht0, -, hβ, hβgrowth⟩
  have ha : 0 < α - 1 := by linarith
  have hγcont : ContinuousOn (fun t : ℝ => α / t) (Set.Ici t0) := by
    intro t ht
    exact (continuousAt_const.div continuousAt_id (ne_of_gt (lt_of_lt_of_le ht0 ht))).continuousWithinAt
  have hγnonneg : ∀ t ≥ t0, 0 ≤ α / t := by
    intro t ht
    exact div_nonneg (by linarith) (lt_of_lt_of_le ht0 ht).le
  have hβpos : ∀ t ≥ t0, 0 < β t := by
    intro t ht
    exact hβ ⟨t, ht⟩
  have hβdiff : ∀ t ≥ t0, DifferentiableWithinAt ℝ β (Set.Ici t0) t := by
    intro t ht
    obtain ⟨dβ, hdβ, _⟩ := hβgrowth t ht
    exact hdβ.differentiableWithinAt
  have hHG : HGammaBetaOn t0 (fun t : ℝ => α / t) β :=
    hgamma_beta_of_h2 t0 α β ht0 hα (fun t ht => by
      obtain ⟨dβ, hdβ, hle⟩ := hβgrowth t ht
      rw [hdβ.derivWithin (uniqueDiffOn_Ici t0 t ht)]
      exact hle)
  rcases (theorem_2_1_on t0 (fun t : ℝ => α / t) β Φ gradΦ m x v hconvex hC1 hmin
    hγcont hβcont hγnonneg hβpos (h0_alpha_over_t t0 α ht0 hα) hgrad hβdiff hxdiff hvdiff
    hHG).1 with ⟨C0, hC0⟩
  refine ⟨C0 * (α - 1) ^ 2, ?_⟩
  filter_upwards [hC0, eventually_ge_atTop t0] with t ht htime
  rw [gamma_alpha_over_t t0 α t ht0 hα htime] at ht
  convert ht using 1
  field_simp [ne_of_gt ha]

end AttouchChbaniRiahi2019
