import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_3

namespace AttouchBalhagChbaniRiahi2022

set_option maxHeartbeats 800000

private theorem section4_pGamma_hasDerivWithinAt (t₀ : ℝ) (γ₀ : ℝ → ℝ)
    (hγ₀ : ContinuousOn γ₀ (Set.Ici t₀)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (pGamma t₀ γ₀) (γ₀ t * pGamma t₀ γ₀ t) (Set.Ici t₀) t := by
  have hc : Continuous (fun u : ℝ => γ₀ (max u t₀)) :=
    hγ₀.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u t₀)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : Set.EqOn (fun s => ∫ u in t₀..s, γ₀ u)
      (fun s => ∫ u in t₀..s, γ₀ (max u t₀)) (Set.Ici t₀) := by
    intro s hs
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hs] at hu
    change γ₀ u = γ₀ (max u t₀)
    rw [max_eq_left hu.1]
  have hI : HasDerivWithinAt (fun s => ∫ u in t₀..s, γ₀ u) (γ₀ t) (Set.Ici t₀) t := by
    simpa only [max_eq_left (Set.mem_Ici.mp ht)] using
      hd.hasDerivWithinAt.congr heq (heq ht)
  simpa [pGamma, mul_comm] using hI.exp

/-- The Section 4 specialization with the dissipation coefficients given by Theorem 2.1. -/
theorem theorem_4_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r m : ℝ) (f : H → ℝ) (x : ℝ → H) (γ β b : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (z : H)
    (hz : z ∈ Optimization.argminSet f) (hx : IsClassicalIGSSolution t₀ f x γ β b)
    (hH : Section4Hypotheses r m γ β b t₀)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ici t₀))
    (hβ : ContDiffOn ℝ 1 β (Set.Ici t₀))
    (hb : ContDiffOn ℝ 2 b (Set.Ici t₀))
    (hb_mono : MonotoneOn b (Set.Ici t₀))
    (hγ_pos : ∀ t ∈ Set.Ici t₀, 0 < γ t)
    (hβ_nonneg : ∀ t ∈ Set.Ici t₀, 0 ≤ β t)
    (hw_pos : ∀ t ∈ Set.Ici t₀,
      0 < b t - derivWithin β (Set.Ici t₀) t +
        β t * (m * γ t + derivWithin b (Set.Ici t₀) t / (3 * b t)) +
        (1 - 2 * r - 2 * m) * γ t * β t) :
    let I := Set.Ici t₀
    let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
    let w := fun t => b t - derivWithin β I t + β t * σ t + (1 - 2 * r - 2 * m) * γ t * β t
    let θ := fun t => (pGamma t₀ γ t) ^ (2 * r) * (b t) ^ (-2 / 3 : ℝ)
    HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => (θ t * w t)⁻¹) ∧
      TailIntegrable t₀ (fun t =>
        (θ t * b t * σ t - derivWithin (fun s => θ s * (w s + β s * σ s)) I t) *
          (f (x t) - Optimization.minimumValue f)) ∧
      TailIntegrable t₀ (fun t =>
        (b t * θ t * β t - derivWithin (fun s => θ s * β s ^ 2) I t / 2) *
          ‖gradient f (x t)‖ ^ 2) := by
  let I := Set.Ici t₀
  let p := pGamma t₀ γ
  let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
  let ξ₀ := fun t => ((1 - 2 * (r + m)) * γ t + σ t) * σ t - derivWithin σ I t
  let w := fun t => b t - derivWithin β I t + β t * σ t + (1 - 2 * r - 2 * m) * γ t * β t
  let θ := fun t => (p t) ^ (2 * r) * (b t) ^ (-2 / 3 : ℝ)
  let ξ := fun t => θ t * ξ₀ t
  let W := fun t => θ t * w t
  let c := fun t => Real.sqrt (W t / b t)
  let F₂ := fun t => θ t * (w t + β t * σ t)
  change HasRate _ _ ∧ TailIntegrable _ _ ∧ TailIntegrable _ _
  obtain ⟨hr, _, hrm, hm, hdata, hb_diff, hβ_diff, hσ_diff, hξ₀_diff, hF₂,
    h₁, h₂, h₃, h₄⟩ := hH
  have hu := uniqueDiffOn_Ici t₀
  have hb_pos (t : ℝ) (ht : t ∈ I) : 0 < b t := (hdata t ht).1
  have hp_pos (t : ℝ) : 0 < p t := Real.exp_pos _
  have hθ_pos (t : ℝ) (ht : t ∈ I) : 0 < θ t :=
    mul_pos (Real.rpow_pos_of_pos (hp_pos t) _) (Real.rpow_pos_of_pos (hb_pos t ht) _)
  have hW_pos (t : ℝ) (ht : t ∈ I) : 0 < W t := mul_pos (hθ_pos t ht) (hw_pos t ht)
  have hσ_pos (t : ℝ) (ht : t ∈ I) : 0 < σ t := by
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hγ_pos t ht))
      (div_nonneg hb_mono.derivWithin_nonneg (mul_nonneg (by norm_num) (hb_pos t ht).le))
  have hweight : Set.EqOn (fun t => c t ^ 2 * b t) W I := by
    intro t ht
    dsimp [c]
    rw [Real.sq_sqrt (div_nonneg (hW_pos t ht).le (hb_pos t ht).le)]
    field_simp [(hb_pos t ht).ne']
  have hWt (t : ℝ) (ht : t ∈ I) : c t ^ 2 * b t = W t := hweight ht
  have hF₂_eq : Set.EqOn (fun s => c s ^ 2 * b s + β s * θ s * σ s) F₂ I := by
    intro s hs
    change c s ^ 2 * b s + β s * θ s * σ s = θ s * (w s + β s * σ s)
    rw [hWt s hs]
    dsimp [W]
    ring
  have hθ' (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt θ (2 * θ t * ((r + m) * γ t - σ t)) I t := by
    have hp' := section4_pGamma_hasDerivWithinAt t₀ γ hγ.continuousOn ht
    have hpowp := hp'.rpow_const (p := 2 * r) (Or.inl (hp_pos t).ne')
    have hpowb := (hb_diff t ht).hasDerivWithinAt.rpow_const (p := (-2 / 3 : ℝ))
      (Or.inl (hb_pos t ht).ne')
    convert hpowp.mul hpowb using 1
    have hpn : pGamma t₀ γ t ≠ 0 := (hp_pos t).ne'
    simp only [Real.rpow_sub_one hpn, Real.rpow_sub_one (hb_pos t ht).ne']
    dsimp [θ, σ, p]
    field_simp [hpn, (hb_pos t ht).ne'] <;> ring
  have hθ_diff : DifferentiableOn ℝ θ I := fun t ht => (hθ' t ht).differentiableWithinAt
  have hξ_diff : DifferentiableOn ℝ ξ I := hθ_diff.mul hξ₀_diff
  have hL : LyapunovConditionsOn t₀ γ β b c θ σ ξ := by
    refine ⟨(hβ_diff.mul hθ_diff).mul hσ_diff, hF₂.congr hF₂_eq,
      hβ_diff.mul hθ_diff, hθ_diff.mul hσ_diff,
      (hθ_diff.mul (hσ_diff.pow 2)).add hξ_diff, hθ_diff, hβ_diff, ?_⟩
    intro t ht
    have hθd := hθ' t ht
    have hσd := (hσ_diff t ht).hasDerivWithinAt
    have hβd := (hβ_diff t ht).hasDerivWithinAt
    have hξd := (hξ₀_diff t ht).hasDerivWithinAt
    have dθ := hθd.derivWithin (hu t ht)
    have dF₃ : derivWithin (fun s => β s * θ s) I t =
        derivWithin β I t * θ t + β t * (2 * θ t * ((r + m) * γ t - σ t)) := by
      simpa only [Pi.mul_apply] using (hβd.mul hθd).derivWithin (hu t ht)
    have dK : derivWithin (fun s => θ s * σ s) I t =
        2 * θ t * ((r + m) * γ t - σ t) * σ t + θ t * derivWithin σ I t := by
      simpa only [Pi.mul_apply] using (hθd.mul hσd).derivWithin (hu t ht)
    have hK : derivWithin (fun s => θ s * σ s) I t =
        θ t * σ t * (γ t - σ t) - ξ t := by
      rw [dK]
      dsimp [ξ, ξ₀]
      ring
    have hsign := h₃ t ht
    have hγt := (hγ_pos t ht).le
    have hβt := hβ_nonneg t ht
    have hθt := (hθ_pos t ht).le
    have hmt : 0 ≤ 1 - r - m := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have dF₁ : derivWithin (fun s => β s * θ s * σ s) I t =
          derivWithin β I t * (θ t * σ t) +
            β t * (θ t * σ t * (γ t - σ t) - ξ t) := by
        have hKd : HasDerivWithinAt (fun s => θ s * σ s)
            (θ t * σ t * (γ t - σ t) - ξ t) I t := by
          rw [← hK]
          exact (hθd.mul hσd).differentiableWithinAt.hasDerivWithinAt
        have heq : (fun s => β s * θ s * σ s) = fun s => β s * (θ s * σ s) := by
          funext s
          exact mul_assoc _ _ _
        rw [heq]
        simpa only [Pi.mul_apply] using (hβd.mul hKd).derivWithin (hu t ht)
      rw [dF₁]
      have hparts := add_nonneg
        (mul_nonneg (mul_nonneg hθt (hσ_pos t ht).le) hsign)
        (mul_nonneg hβt (mul_nonneg hθt (h₁ t ht)))
      change 0 ≤ θ t * σ t * (b t - derivWithin β I t + β t * (σ t - γ t)) +
        β t * (θ t * ξ₀ t) at hparts
      dsimp [ξ]
      linarith only [hparts]
    · rw [derivWithin_congr hF₂_eq (hF₂_eq ht)]
      exact sub_nonpos.mpr (h₄ t ht)
    · rw [dF₃]
      have hbc : b t * (c t ^ 2 - θ t) = W t - b t * θ t := by
        calc
          _ = c t ^ 2 * b t - b t * θ t := by ring
        _ = _ := by rw [hWt t ht]
      rw [hbc]
      dsimp [W, w]
      ring
    · rw [hK]
      ring
    · have hd := ((hθd.mul (hσd.pow 2)).add (hθd.mul hξd)).derivWithin (hu t ht)
      simp only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one] at hd
      change derivWithin (fun s => θ s * σ s ^ 2 + ξ s) I t ≤ 0
      rw [show derivWithin (fun s => θ s * σ s ^ 2 + ξ s) I t = _ from hd]
      have hineq := mul_nonneg hθt (h₂ t ht)
      change 0 ≤ θ t * (ξ₀ t * (2 * σ t - (m + r) * γ t) -
        derivWithin ξ₀ I t / 2 + (m - (1 - r)) * γ t * σ t ^ 2) at hineq
      dsimp [ξ₀] at hineq ⊢
      linarith only [hineq]
    · rw [dθ]
      have hs := mul_nonneg (mul_nonneg hθt hmt) hγt
      linarith only [hs]
    · rw [dθ]
      have hsum := add_nonneg hsign (mul_nonneg (mul_nonneg hmt hγt) hβt)
      have hprod := mul_nonneg (mul_nonneg hβt hθt) hsum
      linarith only [hprod]
  have hden (t : ℝ) (ht : t ∈ I) : 0 < c t ^ 2 * b t := by
    rw [hWt t ht]
    exact hW_pos t ht
  have hσ_ne (t : ℝ) (ht : t ∈ I) : σ t ≠ 0 := (hσ_pos t ht).ne'
  let E := fun t : Set.Ici t₀ => lyapunovEnergyOn t₀ f x z hz b c θ σ ξ β t
    (hx.1.differentiableOn (by norm_num) t t.property) (hf.2 (x t)) (hσ_ne t t.property)
  obtain ⟨_, hpoint, _, hvalue, hgradient⟩ :=
    theorem_2_1_on t₀ f x γ β b c θ σ ξ z hf hz hx hL hγ hβ (hb.of_le (by norm_num))
      (fun t ht => (hθ_pos t ht).le) (fun t ht => mul_nonneg (hθ_pos t ht).le (h₁ t ht))
      hσ_ne hden
  refine ⟨?_, ?_, hgradient⟩
  · rw [HasRate, Asymptotics.isBigO_iff]
    refine ⟨E ⟨t₀, Set.self_mem_Ici⟩, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    rw [Optimization.minimumValue_eq_of_mem_argminSet f hz, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hz (x t))), Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (hW_pos t ht).le)]
    have hpoint' := hpoint ⟨t, ht⟩
    change f (x t) - f z ≤ E ⟨t₀, Set.self_mem_Ici⟩ / (c t ^ 2 * b t) at hpoint'
    rw [hWt t ht] at hpoint'
    simpa only [div_eq_mul_inv] using hpoint'
  · unfold TailIntegrable at hvalue ⊢
    apply hvalue.congr_fun _ measurableSet_Ici
    intro t ht
    change (θ t * b t * σ t - derivWithin (fun s => c s ^ 2 * b s + β s * θ s * σ s) I t) *
      (f (x t) - Optimization.minimumValue f) =
        (θ t * b t * σ t - derivWithin F₂ I t) * (f (x t) - Optimization.minimumValue f)
    rw [derivWithin_congr hF₂_eq (hF₂_eq ht)]

end AttouchBalhagChbaniRiahi2022
