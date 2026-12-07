import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_4
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_3

namespace AttouchBalhagChbaniRiahi2022

theorem zero_hessian_rate_weight (b : ℝ → ℝ) (hb : ∀ t, 0 < b t) :
    (fun t => (b t) ^ (-2 / 3 : ℝ) * b t) = fun t => (b t) ^ (1 / 3 : ℝ) := by
  funext t
  calc
    (b t) ^ (-2 / 3 : ℝ) * b t =
        (b t) ^ (-2 / 3 : ℝ) * (b t) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (b t) ^ ((-2 / 3 : ℝ) + 1) := (Real.rpow_add (hb t) _ _).symm
    _ = (b t) ^ (1 / 3 : ℝ) := by
      congr 1
      ring

private theorem zero_hessian_pGamma_deriv (t₀ : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (pGamma t₀ γ) (γ t * pGamma t₀ γ t) (Set.Ici t₀) t := by
  have hc : Continuous (fun u : ℝ => γ (max u t₀)) :=
    hγ.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u t₀)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : Set.EqOn (fun s => ∫ u in t₀..s, γ u)
      (fun s => ∫ u in t₀..s, γ (max u t₀)) (Set.Ici t₀) := by
    intro s hs
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hs] at hu
    exact congrArg γ (max_eq_left hu.1).symm
  have hI : HasDerivWithinAt (fun s => ∫ u in t₀..s, γ u) (γ t) (Set.Ici t₀) t := by
    simpa only [max_eq_left (Set.mem_Ici.mp ht)] using
      hd.hasDerivWithinAt.congr heq (heq ht)
  simpa [pGamma, mul_comm] using hI.exp

/-- Theorem 4.3, the zero-Hessian specialization. -/
theorem theorem_4_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ r m : ℝ) (f : H → ℝ) (x : ℝ → H) (γ b : ℝ → ℝ)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (z : H)
    (hz : z ∈ Optimization.argminSet f) (hx : IsClassicalIGSSolution t₀ f x γ (fun _ => 0) b)
    (hr : 0 < r) (hr₃ : r ≤ 1 / 3) (hrm : 2 * r ≤ m) (hm : m ≤ 1 - r)
    (hγ : ContDiffOn ℝ 1 γ (Set.Ici t₀)) (hb : ContDiffOn ℝ 2 b (Set.Ici t₀))
    (hb_mono : MonotoneOn b (Set.Ici t₀))
    (hγ_pos : ∀ t ∈ Set.Ici t₀, 0 < γ t) (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t)
    (h₁₂ : let I := Set.Ici t₀
           let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
           let ξ₀ := fun t => ((1 - 2 * (r + m)) * γ t + σ t) * σ t - derivWithin σ I t
           DifferentiableOn ℝ ξ₀ I ∧ (∀ t ∈ I, 0 ≤ ξ₀ t) ∧
             ∀ t ∈ I, 0 ≤ ξ₀ t * (2 * σ t - (m + r) * γ t) -
               derivWithin ξ₀ I t / 2 + (m - (1 - r)) * γ t * σ t ^ 2) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => ((pGamma t₀ γ t) ^ (2 * r) * (b t) ^ (1 / 3 : ℝ))⁻¹) ∧
      (m > 2 * r → TailIntegrable t₀ (fun t =>
        (pGamma t₀ γ t) ^ (2 * r) * (b t) ^ (1 / 3 : ℝ) * γ t *
          (f (x t) - Optimization.minimumValue f))) := by
  let I := Set.Ici t₀
  let p := pGamma t₀ γ
  let σ := fun t => m * γ t + derivWithin b I t / (3 * b t)
  let θ := fun t => (p t) ^ (2 * r) * (b t) ^ (-2 / 3 : ℝ)
  let W := fun t => (p t) ^ (2 * r) * (b t) ^ (1 / 3 : ℝ)
  let F := fun t => θ t * b t
  have hu := uniqueDiffOn_Ici t₀
  have hb_diff := hb.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hσ_diff : DifferentiableOn ℝ σ I :=
    (hγ.differentiableOn one_ne_zero).const_mul m |>.add
      (((hb.derivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero).div
        (hb_diff.const_mul 3) (fun t ht => mul_ne_zero (by norm_num) (hb_pos t ht).ne'))
  have hFW : Set.EqOn F W I := by
    intro t ht
    dsimp [F, θ, W]
    rw [mul_assoc]
    congr 1
    nth_rw 2 [← Real.rpow_one (b t)]
    rw [← Real.rpow_add (hb_pos t ht)]
    congr 1
    ring
  have hF' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt F
      (W t * (2 * r * γ t + derivWithin b I t / (3 * b t))) I t := by
    have hp_pos : 0 < p t := Real.exp_pos _
    have hp' := zero_hessian_pGamma_deriv t₀ γ hγ.continuousOn ht
    have hp_pow := hp'.rpow_const (p := 2 * r) (Or.inl hp_pos.ne')
    have hb_pow := (hb_diff t ht).hasDerivWithinAt.rpow_const
      (p := (1 / 3 : ℝ)) (Or.inl (hb_pos t ht).ne')
    apply (show HasDerivWithinAt W _ I t from ?_).congr hFW (hFW ht)
    convert hp_pow.mul hb_pow using 1
    dsimp [W]
    change _ = (γ t * p t * (2 * r) * p t ^ (2 * r - 1)) * (b t ^ (1 / 3 : ℝ)) +
      p t ^ (2 * r) * (derivWithin b I t * (1 / 3 : ℝ) * b t ^ ((1 / 3 : ℝ) - 1))
    rw [Real.rpow_sub_one hp_pos.ne', Real.rpow_sub_one (hb_pos t ht).ne']
    field_simp [hp_pos.ne', (hb_pos t ht).ne']
  have hdiss (t : ℝ) (ht : t ∈ I) :
      θ t * b t * σ t - derivWithin F I t = (m - 2 * r) * W t * γ t := by
    change F t * σ t - derivWithin F I t = _
    rw [hFW ht, (hF' t ht).derivWithin (hu t ht)]
    dsimp [σ]
    ring
  have hH : Section4Hypotheses r m γ (fun _ => 0) b t₀ := by
    obtain ⟨hξ, h₁, h₂⟩ := h₁₂
    have hdata (t : ℝ) (ht : t ∈ I) :
        0 < b t ∧ IntervalIntegrable γ MeasureTheory.volume t₀ t := by
      refine ⟨hb_pos t ht, ContinuousOn.intervalIntegrable (hγ.continuousOn.mono ?_)⟩
      rw [Set.uIcc_of_le (Set.mem_Ici.mp ht)]
      exact fun _ h => h.1
    refine ⟨hr, hr₃, hrm, hm, hdata, hb_diff, differentiableOn_const 0, hσ_diff, hξ,
      ?_, h₁, h₂, ?_, ?_⟩
    · simpa using (show DifferentiableOn ℝ F I from fun t ht => (hF' t ht).differentiableWithinAt)
    · intro t ht
      simpa using (hb_pos t ht).le
    · intro t ht
      have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hrm)
        (show 0 ≤ W t from mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
          (Real.rpow_nonneg (hb_pos t ht).le _))) (hγ_pos t ht).le
      rw [← hdiss t ht] at h
      simpa using sub_nonneg.mp h
  obtain ⟨hrate, htail, _⟩ :=
    theorem_4_2 t₀ r m f x γ (fun _ => 0) b hf z hz hx hH hγ contDiffOn_const
      hb hb_mono hγ_pos (fun _ _ => le_rfl) (by simpa using hb_pos)
  refine ⟨?_, ?_⟩
  · have hrateF : HasRate (fun t => f (x t) - Optimization.minimumValue f)
        (fun t => (F t)⁻¹) := by simpa [F, θ, p] using hrate
    exact hrateF.congr' Filter.EventuallyEq.rfl (by
      filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
      exact congrArg Inv.inv (hFW ht))
  · intro hm'
    have hscaled : TailIntegrable t₀ (fun t =>
        (m - 2 * r) * (W t * γ t * (f (x t) - Optimization.minimumValue f))) := by
      have htailF : TailIntegrable t₀ (fun t =>
          (θ t * b t * σ t - derivWithin F I t) * (f (x t) - Optimization.minimumValue f)) := by
        simpa [F, θ, σ, I, p] using htail
      apply htailF.congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      rw [hdiss t ht]
      ring
    unfold TailIntegrable MeasureTheory.IntegrableOn at hscaled ⊢
    exact (MeasureTheory.integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hm'.ne')) _).mp hscaled

end AttouchBalhagChbaniRiahi2022
