import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_7
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_5

namespace AttouchBalhagChbaniRiahi2022

/-- Theorem 5.3 for polynomial time scaling. -/
theorem theorem_5_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ c₀ q α : ℝ) (f : H → ℝ) (x : ℝ → H) (hα : 1 < α ∧ α ≤ 3 + q)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f)
    (z : H) (hz : z ∈ Optimization.argminSet f) (hx : IsModel48 t₀ c₀ q α f x) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => t ^ (-((2 * α + q) / 3))) := by
  obtain ⟨ht₀, hc₀, hq, hα0, hxd, hODE⟩ := hx
  let I := Set.Ici t₀
  let γ := fun t : ℝ => α / t
  let p₀ := q / (3 * α)
  have hαne : α ≠ 0 := hα0.ne'
  have hp₀ : 0 ≤ p₀ := div_nonneg hq (by positivity)
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t := ht₀.trans_le ht
  have hγ_model : (∀ t ∈ I, 0 ≤ γ t) ∧ AntitoneOn γ I ∧ ContDiffOn ℝ 2 γ I := by
    refine ⟨fun t ht => div_nonneg hα0.le (htpos t ht).le, ?_, ?_⟩
    · intro s hs t _ hst
      exact div_le_div_of_nonneg_left hα0.le (htpos s hs) hst
    · exact contDiffOn_const.div contDiffOn_id (fun t ht => (htpos t ht).ne')
  have hmin_lower : -(1 / α) ≤ min 0 (p₀ - 1 / 3) := by
    apply le_min (neg_nonpos.mpr (div_nonneg zero_le_one hα0.le))
    dsimp [p₀]
    apply (le_of_sub_nonneg ?_)
    field_simp [hαne]
    linarith [hα.2]
  have hsq : (min 0 (p₀ - 1 / 3)) ^ 2 ≤ (1 / α) ^ 2 := by
    have hmin_upper := min_le_left (0 : ℝ) (p₀ - 1 / 3)
    have hneg : -(min 0 (p₀ - 1 / 3)) ≤ 1 / α := neg_le.mp hmin_lower
    nlinarith [mul_nonneg (sub_nonneg.mpr hneg)
      (sub_nonneg.mpr (hmin_upper.trans (div_nonneg zero_le_one hα0.le)))]
  have h44 (t : ℝ) (ht : t ∈ I) :
      2 * (min 0 (p₀ - 1 / 3)) ^ 2 * γ t ^ 3 ≤ derivWithin (derivWithin γ I) I t := by
    have hfirst : Set.EqOn (derivWithin γ I) (fun s => -α / s ^ 2) I := by
      intro s hs
      have h := (hasDerivAt_const s α).div (hasDerivAt_id s) (htpos s hs).ne'
      simpa [γ, id] using h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ s hs)
    have hsecond : HasDerivAt (fun s : ℝ => -α / s ^ 2) (2 * α / t ^ 3) t := by
      convert (hasDerivAt_const t (-α)).div ((hasDerivAt_id t).pow 2)
        (pow_ne_zero _ (htpos t ht).ne') using 1
      dsimp
      field_simp [(htpos t ht).ne']
      <;> ring
    rw [derivWithin_congr hfirst (hfirst ht),
      hsecond.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t ht)]
    calc
      2 * (min 0 (p₀ - 1 / 3)) ^ 2 * γ t ^ 3 ≤ 2 * (1 / α) ^ 2 * γ t ^ 3 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (pow_nonneg (hγ_model.1 t ht) _)
      _ = 2 * α / t ^ 3 := by
        dsimp [γ]
        field_simp [hαne, (htpos t ht).ne']
  have hmodel : IsModel43 t₀ (c₀ * t₀ ^ q) p₀ f x γ := by
    refine ⟨hp₀, hxd, ?_⟩
    intro t ht
    have hI : Set.uIcc t₀ t ⊆ I := by
      rw [Set.uIcc_of_le (Set.mem_Ici.mp ht)]
      exact fun _ hs => hs.1
    refine ⟨(hγ_model.2.2.continuousOn.mono hI).intervalIntegrable, (hODE t ht).1, ?_⟩
    have hb : modelCoefficient t₀ (c₀ * t₀ ^ q) p₀ γ t = c₀ * t ^ q := by
      rw [modelCoefficient, pGamma_model48 t₀ t α ht₀ ht,
        ← Real.rpow_mul (div_nonneg (htpos t ht).le ht₀.le)]
      have hexp : α * (3 * p₀) = q := by
        dsimp [p₀]
        field_simp [hαne]
      rw [hexp, Real.div_rpow (htpos t ht).le ht₀.le]
      field_simp [(Real.rpow_pos_of_pos ht₀ q).ne']
    rw [hb]
    exact (hODE t ht).2
  have hbase := theorem_5_1 t₀ (c₀ * t₀ ^ q) p₀ ((1 : ℝ) / 3) f x γ hγ_model
    (mul_pos hc₀ (Real.rpow_pos_of_pos ht₀ q)) hp₀ (by norm_num) h44 hf z hz hmodel
  change HasRate _ (fun t => (pGamma t₀ (fun s => α / s) t) ^
    (-(2 * ((1 : ℝ) / 3) + q / (3 * α)))) at hbase
  rw [HasRate] at hbase ⊢
  have hexp : 2 * ((1 : ℝ) / 3) + q / (3 * α) = (2 * α + q) / (3 * α) := by
    field_simp [hαne]
  have heq : ∀ᶠ t : ℝ in Filter.atTop,
      (pGamma t₀ (fun s : ℝ => α / s) t) ^ (-(2 * ((1 : ℝ) / 3) + q / (3 * α))) =
        t₀ ^ ((2 * α + q) / 3) * t ^ (-((2 * α + q) / 3)) := by
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    rw [pGamma_model48 t₀ t α ht₀ ht, hexp]
    have htpos : 0 < t := lt_of_lt_of_le ht₀ ht
    rw [← Real.rpow_mul (div_nonneg htpos.le ht₀.le)]
    have he : α * (-((2 * α + q) / (3 * α))) = -((2 * α + q) / 3) := by
      field_simp [hαne]
    rw [he, Real.div_rpow htpos.le ht₀.le, Real.rpow_neg ht₀.le]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  rw [Asymptotics.isBigO_iff] at hbase ⊢
  rcases hbase with ⟨C, hC⟩
  refine ⟨C * ‖t₀ ^ ((2 * α + q) / 3)‖, ?_⟩
  filter_upwards [hC, heq] with t ht hteq
  rw [hteq, norm_mul] at ht
  simpa [mul_assoc] using ht

end AttouchBalhagChbaniRiahi2022
