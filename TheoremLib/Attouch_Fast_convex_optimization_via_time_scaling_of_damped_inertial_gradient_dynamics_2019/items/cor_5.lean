import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_2
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.cor_4
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_4

namespace AttouchChbaniRiahi2019

open Filter Asymptotics

private theorem p_alpha_over_t_cor5 (t0 α u : ℝ) (ht0 : 0 < t0) (hu : t0 ≤ u) :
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

private theorem h0_alpha_over_t_cor5 (t0 α : ℝ) (ht0 : 0 < t0) (hα : 1 < α) :
    H0 t0 (fun t : ℝ => α / t) := by
  unfold H0
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.IntegrableOn.congr_fun
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) ht0).const_mul (t0 ^ α)
  · intro u hu
    have hu0 : 0 < u := lt_trans ht0 hu
    change t0 ^ α * u ^ (-α) = (p t0 (fun t : ℝ => α / t) u)⁻¹
    rw [p_alpha_over_t_cor5 t0 α u ht0 hu.le, Real.div_rpow hu0.le ht0.le, inv_div,
      Real.rpow_neg hu0.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hu0 α), ne_of_gt (Real.rpow_pos_of_pos ht0 α)]
  · exact measurableSet_Ioi

private theorem gamma_alpha_over_t_cor5 (t0 α t : ℝ) (ht0 : 0 < t0) (hα : 1 < α)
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
        rw [p_alpha_over_t_cor5 t0 α u ht0 (ht.trans hu.le), Real.div_rpow hu0.le ht0.le,
          inv_div, Real.rpow_neg hu0.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hu0 α), ne_of_gt (Real.rpow_pos_of_pos ht0 α)]
      _ = t0 ^ α * ∫ u in Set.Ioi t, u ^ (-α) := MeasureTheory.integral_const_mul _ _
      _ = t0 ^ α * (-t ^ ((-α) + 1) / ((-α) + 1)) := by
        rw [integral_Ioi_rpow_of_lt (by linarith : -α < -1) htpos]
  unfold Gamma
  rw [p_alpha_over_t_cor5 t0 α t ht0 ht, htail]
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

/-- Corollary 5, the strict specialized rates. -/
theorem corollary_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 α : ℝ) (β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hβcont : ContinuousOn β (Set.Ici t0))
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-(α / t) • v t - β t • gradΦ (x t)) (Set.Ici t0) t)
    (h : H2Plus t0 α (fun t => α / t) β) :
    (fun t => Φ (x t) - m) =o[atTop] (fun t => (t ^ 2 * β t)⁻¹) ∧
    ((¬ MeasureTheory.IntegrableOn (fun t => t * β t) (Set.Ici t0)) ∧
      (∀ t ≥ t0, ∃ dβ : ℝ, HasDerivWithinAt β dβ (Set.Ici t0) t ∧
        0 ≤ 2 * α * β t + t * dβ) →
      (fun t => Φ (x t) - m) =o[atTop] (fun t => (∫ s in Set.Icc t0 t, s * β s)⁻¹) ∧
      (fun t => ‖v t‖ ^ 2) =o[atTop] (fun t => β t / (∫ s in Set.Icc t0 t, s * β s))) := by
  rcases h with ⟨hα, ht0, -, hβpos, ⟨S, hS, hdiff⟩, hlim⟩
  have ha : 0 < α - 1 := by linarith
  have hane : α - 1 ≠ 0 := ne_of_gt ha
  have hγcont : ContinuousOn (fun t : ℝ => α / t) (Set.Ici t0) := by
    intro t ht
    exact (continuousAt_const.div continuousAt_id
      (ne_of_gt (lt_of_lt_of_le ht0 ht))).continuousWithinAt
  have hγpos : ∀ t ≥ t0, 0 < α / t := by
    intro t ht
    exact div_pos (by linarith) (lt_of_lt_of_le ht0 ht)
  have hH0 := h0_alpha_over_t_cor5 t0 α ht0 hα
  have hplus : HGammaBetaPlus t0 (fun t : ℝ => α / t) β := by
    obtain ⟨c, hLc, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hlim
    have hc' : c < α - 3 := EReal.coe_lt_coe_iff.mp hc
    let δ := α - 3 - c
    have hδ : 0 < δ := sub_pos.mpr hc'
    have hev : ∀ᶠ t : ℝ in atTop, t * derivWithin β (Set.Ici t0) t / β t < c := by
      filter_upwards [eventually_lt_of_limsup_lt hLc] with t ht
      exact EReal.coe_lt_coe_iff.mp ht
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
    refine ⟨hH0, hγpos, hβpos, max S T, hS.trans (le_max_left _ _),
      δ / (α - 1), div_pos hδ ha, ?_⟩
    intro t ht
    have hSt := (le_max_left S T).trans ht
    have ht' := hS.trans hSt
    have htpos := ht0.trans_le ht'
    have hTt := (le_max_right S T).trans ht
    have hq := (div_lt_iff₀ (hβpos t ht')).mp (hT t hTt)
    refine ⟨_, (hdiff t hSt).hasDerivWithinAt, ?_⟩
    rw [gamma_alpha_over_t_cor5 t0 α t ht0 hα ht']
    have hcoef : 2 * (α / t) * (t / (α - 1)) - 3 = (3 - α) / (α - 1) := by
      field_simp [hane, htpos.ne'] <;> ring
    rw [hcoef]
    apply (mul_le_mul_iff_right₀ ha).mp
    field_simp [hane]
    dsimp [δ]
    nlinarith only [hq]
  have hgeneral := theorem_2_2 t0 (fun t : ℝ => α / t) β Φ gradΦ m x v
    hconvex hC1 hmin hβcont hγcont hβpos (fun t ht => (hγpos t ht).le)
    hxdiff hvdiff hH0 hgrad hplus
  have hnotGamma : ¬ MeasureTheory.IntegrableOn
      (fun t => (Gamma t0 (fun s : ℝ => α / s) t)⁻¹) (Set.Ici t0) := by
    intro hInt
    apply not_integrableOn_Ici_inv
    apply MeasureTheory.IntegrableOn.congr_fun (hInt.const_mul (α - 1)⁻¹)
    · intro t ht
      change (α - 1)⁻¹ * (Gamma t0 (fun s : ℝ => α / s) t)⁻¹ = t⁻¹
      rw [gamma_alpha_over_t_cor5 t0 α t ht0 hα ht]
      field_simp [hane, ne_of_gt (lt_of_lt_of_le ht0 ht)]
    · exact measurableSet_Ici
  rcases hgeneral.1 hnotGamma with ⟨hgap, -⟩
  constructor
  · have hgap' : (fun t => Φ (x t) - m) =o[atTop]
        (fun t => (α - 1) ^ 2 * (t ^ 2 * β t)⁻¹) := by
      apply (isLittleO_congr (Filter.Eventually.of_forall fun t => rfl) ?_).mp hgap
      filter_upwards [eventually_ge_atTop t0] with t ht
      rw [gamma_alpha_over_t_cor5 t0 α t ht0 hα ht]
      have htpos : 0 < t := lt_of_lt_of_le ht0 ht
      field_simp [hane, ne_of_gt htpos]
    exact (isLittleO_const_mul_right_iff (pow_ne_zero 2 hane)).mp hgap'
  · intro hcond
    have hnotWeighted : ¬ MeasureTheory.IntegrableOn
        (fun t => β t * Gamma t0 (fun s : ℝ => α / s) t) (Set.Ici t0) := by
      intro hInt
      apply hcond.1
      apply MeasureTheory.IntegrableOn.congr_fun (hInt.const_mul (α - 1))
      · intro t ht
        change (α - 1) * (β t * Gamma t0 (fun s : ℝ => α / s) t) = t * β t
        rw [gamma_alpha_over_t_cor5 t0 α t ht0 hα ht]
        field_simp [hane]
      · exact measurableSet_Ici
    have hmono : ∀ t ≥ t0, ∃ dβ : ℝ, HasDerivWithinAt β dβ (Set.Ici t0) t ∧
        0 ≤ 2 * (α / t) * β t + dβ := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ht0 ht
      obtain ⟨dβ, hdβ, hh⟩ := hcond.2 t ht
      refine ⟨dβ, hdβ, ?_⟩
      have hd := div_nonneg hh (le_of_lt htpos)
      convert hd using 1
      field_simp [ne_of_gt htpos]
    rcases hgeneral.2 ⟨hnotWeighted, hmono⟩ with ⟨hval, hspeed⟩
    have hJ : ∀ t : ℝ, (∫ s in Set.Icc t0 t,
        β s * Gamma t0 (fun u : ℝ => α / u) s) =
        (α - 1)⁻¹ * ∫ s in Set.Icc t0 t, s * β s := by
      intro t
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      rw [gamma_alpha_over_t_cor5 t0 α s ht0 hα hs.1]
      field_simp [hane]
    constructor
    · have hval' : (fun t => Φ (x t) - m) =o[atTop]
          (fun t => (α - 1) * (∫ s in Set.Icc t0 t, s * β s)⁻¹) := by
        apply (isLittleO_congr (Filter.Eventually.of_forall fun t => rfl)
          (Filter.Eventually.of_forall ?_)).mp hval
        intro t
        rw [hJ]
        field_simp [hane]
      exact (isLittleO_const_mul_right_iff hane).mp hval'
    · have hspeed' : (fun t => ‖v t‖ ^ 2) =o[atTop]
          (fun t => (α - 1) * (β t / (∫ s in Set.Icc t0 t, s * β s))) := by
        apply (isLittleO_congr (Filter.Eventually.of_forall fun t => rfl)
          (Filter.Eventually.of_forall ?_)).mp hspeed
        intro t
        rw [hJ]
        field_simp [hane]
      exact (isLittleO_const_mul_right_iff hane).mp hspeed'

end AttouchChbaniRiahi2019
