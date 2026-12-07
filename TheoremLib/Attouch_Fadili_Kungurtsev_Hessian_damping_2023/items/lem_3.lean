import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1

open ERealFunction
open Set MeasureTheory
namespace AttouchFadiliKungurtsevHessianDamping2023

private theorem exists_time_change (t₀ : ℝ) (β : ℝ → ℝ)
    (hβ : ∀ t ∈ Ici t₀, 0 < β t) (hcont : ContinuousOn β (Ici t₀))
    (hdiv : ¬ IntegrableOn β (Ici t₀)) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici t₀) ∧ τ t₀ = t₀ ∧
      MapsTo τ (Ici t₀) (Ici t₀) ∧ SurjOn τ (Ici t₀) (Ici t₀) ∧
      ∀ s ∈ Ici t₀, HasDerivWithinAt τ (β (τ s))⁻¹ (Ici t₀) s := by
  let βExt : ℝ → ℝ := fun t ↦ β (max t₀ t)
  have hβExt : Continuous βExt :=
    hcont.comp_continuous (continuous_const.max continuous_id) (fun t ↦ le_max_left t₀ t)
  let p : ℝ → ℝ := fun t ↦ ∫ r in t₀..t, βExt r
  have hp : ∀ t, HasDerivAt p (βExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hβExt.intervalIntegrable t₀ t)
      hβExt.aestronglyMeasurable.stronglyMeasurableAtFilter hβExt.continuousAt
  have hpos : ∀ t, 0 < βExt t := fun t ↦ hβ _ (le_max_left t₀ t)
  have hmono : StrictMono p := by
    apply strictMono_of_deriv_pos
    intro t
    rw [(hp t).deriv]
    exact hpos t
  have hbase : p t₀ = 0 := intervalIntegral.integral_same
  have hAbove : ¬ BddAbove (range p) := by
    intro hbounded
    have hint := integrableOn_Ioi_deriv_of_nonneg' (a := t₀) (fun t _ ↦ hp t)
      (fun t _ ↦ (hpos t).le) (tendsto_atTop_ciSup hmono.monotone hbounded)
    apply hdiv
    apply (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp
    apply (integrableOn_congr_fun _ measurableSet_Ioi).mp hint
    intro t ht
    exact congrArg β (max_eq_right (le_of_lt ht))
  have hleft : ∀ t ≤ t₀, p t = (t - t₀) * β t₀ := by
    intro t ht
    calc
      p t = ∫ _ in t₀..t, β t₀ := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_ge ht] at hr
        exact congrArg β (max_eq_left hr.2)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsurj : Function.Surjective p := by
    intro r
    have hcont_p : Continuous p := continuous_iff_continuousAt.mpr
      fun t ↦ (hp t).continuousAt
    by_cases hr : 0 ≤ r
    · have hmissing : ∃ t, r < p t := by
        by_contra! hn
        exact hAbove ⟨r, fun _ ⟨t, h⟩ ↦ h ▸ hn t⟩
      obtain ⟨t, ht⟩ := hmissing
      obtain ⟨u, _, hu⟩ := hcont_p.continuousOn.surjOn_Icc
        (s := (Set.univ : Set ℝ)) (Set.mem_univ t₀) (Set.mem_univ t)
        (show r ∈ Icc (p t₀) (p t) from ⟨hbase.symm ▸ hr, ht.le⟩)
      exact ⟨u, hu⟩
    · have hn := ne_of_gt (hβ t₀ self_mem_Ici)
      refine ⟨t₀ + r / β t₀, ?_⟩
      have hneg : r / β t₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hr) (hβ t₀ self_mem_Ici).le
      rw [hleft _ (by linarith), add_sub_cancel_left, div_mul_cancel₀ _ hn]
  let pIso := hmono.orderIsoOfSurjective p hsurj
  let τ : ℝ → ℝ := fun s ↦ pIso.symm (s - t₀)
  have hτ₀ : τ t₀ = t₀ := by
    change pIso.symm (t₀ - t₀) = t₀
    rw [sub_self, ← hbase]
    exact pIso.symm_apply_apply t₀
  have hτMono : StrictMono τ := fun _ _ hab ↦ pIso.symm.strictMono (sub_lt_sub_right hab t₀)
  have hτMaps : MapsTo τ (Ici t₀) (Ici t₀) := fun s hs ↦ by
    change t₀ ≤ τ s
    rw [← hτ₀]
    exact hτMono.monotone hs
  refine ⟨τ, hτMono.strictMonoOn _, hτ₀, hτMaps, ?_, ?_⟩
  · intro t ht
    refine ⟨p t + t₀, ?_, ?_⟩
    · change t₀ ≤ p t + t₀
      have hpnonneg : 0 ≤ p t := hbase ▸ hmono.monotone (show t₀ ≤ t from ht)
      linarith
    · change pIso.symm (p t + t₀ - t₀) = t
      rw [add_sub_cancel_right]
      exact pIso.symm_apply_apply t
  · intro s hs
    have hτCont : Continuous τ := pIso.symm.continuous.comp (continuous_id.sub continuous_const)
    have hInv : HasDerivAt τ (βExt (τ s))⁻¹ s := by
      apply HasDerivAt.of_local_left_inverse (f := fun t ↦ p t + t₀) hτCont.continuousAt
        ((hp (τ s)).add_const t₀) (hpos _).ne'
      exact Filter.Eventually.of_forall fun a ↦ by
        change pIso (pIso.symm (a - t₀)) + t₀ = a
        rw [pIso.apply_symm_apply, sub_add_cancel]
    simpa only [βExt, max_eq_right (show t₀ ≤ τ s from hτMaps hs)] using
      hInv.hasDerivWithinAt (s := Ici t₀)

/-- Lemma A.4: the positive time-change equivalence for a scaled subdifferential inclusion. -/
theorem time_change_scaled_inclusion {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (β : ℝ → ℝ) (Φ : H → EReal) (F : ℝ → H → H)
    (_hΦ : IsGamma0 Φ) (hβ : ∀ t ∈ Ici t₀, 0 < β t)
    (hcont : ContinuousOn β (Ici t₀)) (hdiv : ¬ IntegrableOn β (Ici t₀)) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici t₀) ∧ τ t₀ = t₀ ∧
      MapsTo τ (Ici t₀) (Ici t₀) ∧ SurjOn τ (Ici t₀) (Ici t₀) ∧
      (∀ s ∈ Ici t₀, HasDerivWithinAt τ (β (τ s))⁻¹ (Ici t₀) s) ∧
      ∀ (z dz : ℝ → H), (∀ t ∈ Ici t₀, HasDerivWithinAt z (dz t) (Ici t₀) t) →
        let w := z ∘ τ
        let G := fun s u ↦ (β (τ s))⁻¹ • F (τ s) u
        (∀ s ∈ Ici t₀, HasDerivWithinAt w ((β (τ s))⁻¹ • dz (τ s)) (Ici t₀) s) ∧
        ((∀ t ∈ Ici t₀, ∃ ξ ∈ subdifferential Φ (z t), -dz t - F t (z t) = β t • ξ) ↔
          (∀ s ∈ Ici t₀, -derivWithin w (Ici t₀) s - G s (w s) ∈
            subdifferential Φ (w s))) := by
  obtain ⟨τ, hmono, hbase, hmaps, hsurj, hτ⟩ := exists_time_change t₀ β hβ hcont hdiv
  refine ⟨τ, hmono, hbase, hmaps, hsurj, hτ, ?_⟩
  intro z dz hz
  have hw : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (z ∘ τ) ((β (τ s))⁻¹ • dz (τ s)) (Ici t₀) s := fun s hs ↦
    (hz (τ s) (hmaps hs)).scomp s (hτ s hs) hmaps
  refine ⟨hw, ?_⟩
  have hres (s : ℝ) (hs : s ∈ Ici t₀) :
      -derivWithin (z ∘ τ) (Ici t₀) s - (β (τ s))⁻¹ • F (τ s) (z (τ s)) =
        (β (τ s))⁻¹ • (-dz (τ s) - F (τ s) (z (τ s))) := by
    rw [(hw s hs).derivWithin (uniqueDiffOn_Ici t₀ s hs), smul_sub, smul_neg]
  constructor
  · intro horig s hs
    obtain ⟨ξ, hξmem, hξeq⟩ := horig (τ s) (hmaps hs)
    change -derivWithin (z ∘ τ) (Ici t₀) s - (β (τ s))⁻¹ • F (τ s) (z (τ s)) ∈
      subdifferential Φ (z (τ s))
    rw [hres s hs, hξeq, smul_smul, inv_mul_cancel₀ (hβ (τ s) (hmaps hs)).ne', one_smul]
    exact hξmem
  · intro hnew t ht
    obtain ⟨s, hs, rfl⟩ := hsurj ht
    have hmem := hnew s hs
    change -derivWithin (z ∘ τ) (Ici t₀) s - (β (τ s))⁻¹ • F (τ s) (z (τ s)) ∈
      subdifferential Φ (z (τ s)) at hmem
    rw [hres s hs] at hmem
    refine ⟨_, hmem, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (hβ (τ s) (hmaps hs)).ne', one_smul]
end AttouchFadiliKungurtsevHessianDamping2023
