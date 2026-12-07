import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3

namespace AttouchBalhagChbaniRiahi2022

open Filter MeasureTheory Set
open scoped Topology

/-- `Γ_γ(t) = p_γ(t) ∫_t^∞ 1/p_γ(u) du`. -/
noncomputable def gammaScale (t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  pGamma t₀ γ t * ∫ u in Ici t, (pGamma t₀ γ u)⁻¹

/-- The canonical integrating factor and scale, with their integrability and identities. -/
def SatisfiesGammaScaleIdentity (t₀ : ℝ) (γ Γ p : ℝ → ℝ) : Prop :=
  (IntegrableOn (fun s => (p s)⁻¹) (Ici t₀) ∧ p = pGamma t₀ γ ∧ Γ = gammaScale t₀ γ) ∧
  (∀ t ∈ Ici t₀, derivWithin Γ (Ici t₀) t - γ t * Γ t + 1 = 0) ∧
  Tendsto (fun t => Γ t / p t) atTop (𝓝 0)

private theorem hasDerivWithinAt_integral_from_base {a t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici a)) (ht : a ≤ t) :
    HasDerivWithinAt (fun s => ∫ u in a..s, f u) (f t) (Ici a) t := by
  -- Extend continuously by the value at the left endpoint.
  have hc : Continuous (fun u : ℝ => f (max u a)) :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u a)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : EqOn (fun s => ∫ u in a..s, f u)
      (fun s => ∫ u in a..s, f (max u a)) (Ici a) := by
    intro s hs
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hs] at hu
    change f u = f (max u a)
    rw [max_eq_left hu.1]
  simpa only [max_eq_left ht] using hd.hasDerivWithinAt.congr heq (heq ht)

/-- Under `(H₀)`, the ratio of the Gamma scale to its integrating factor tends to zero. -/
theorem gammaScale_div_pGamma_tendsto_zero {t₀ : ℝ} {γ : ℝ → ℝ}
    (h₀ : IntegrableOn (fun s => (pGamma t₀ γ s)⁻¹) (Ici t₀)) :
    Tendsto (fun t => gammaScale t₀ γ t / pGamma t₀ γ t) atTop (𝓝 0) := by
  have htail := tendsto_setIntegral_of_antitone
    (f := fun s => (pGamma t₀ γ s)⁻¹) (μ := volume) (s := Ici)
    (fun _ => measurableSet_Ici) (fun _ _ h => Ici_subset_Ici.mpr h) ⟨t₀, h₀⟩
  have hempty : (⋂ t : ℝ, Ici t) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_le_of_gt (lt_add_one x)) (mem_iInter.mp hx (x + 1))
  rw [hempty, setIntegral_empty] at htail
  refine htail.congr fun t => ?_
  have hp : pGamma t₀ γ t ≠ 0 := (Real.exp_pos _).ne'
  simp [gammaScale, mul_div_cancel_left₀, hp]

/-- For continuous damping, `(H₀)` implies the Gamma scale's differential and terminal identities. -/
theorem gammaScale_identity {t₀ : ℝ} {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Ici t₀))
    (h₀ : IntegrableOn (fun s => (pGamma t₀ γ s)⁻¹) (Ici t₀)) :
    SatisfiesGammaScaleIdentity t₀ γ (gammaScale t₀ γ) (pGamma t₀ γ) := by
  refine ⟨⟨h₀, rfl, rfl⟩, ?_, gammaScale_div_pGamma_tendsto_zero h₀⟩
  let p := pGamma t₀ γ
  let q := fun s => (p s)⁻¹
  let tail := fun t => ∫ u in Ici t, q u
  have hp (t : ℝ) (ht : t ∈ Ici t₀) :
      HasDerivWithinAt p (p t * γ t) (Ici t₀) t :=
    (hasDerivWithinAt_integral_from_base hγ ht).exp
  have hp_ne (t : ℝ) : p t ≠ 0 := (Real.exp_pos _).ne'
  have hp_cont : ContinuousOn p (Ici t₀) := fun t ht => (hp t ht).continuousWithinAt
  have hq : ContinuousOn q (Ici t₀) := hp_cont.inv₀ (fun t _ => hp_ne t)
  have hsplit : EqOn tail (fun t => tail t₀ - ∫ u in t₀..t, q u) (Ici t₀) := by
    intro t ht
    change (∫ u in Ici t, q u) = (∫ u in Ici t₀, q u) - ∫ u in t₀..t, q u
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (h₀.mono_set Ioi_subset_Ici_self) ht]
    ring
  intro t ht
  have hd : HasDerivWithinAt tail (-q t) (Ici t₀) t := by
    simpa only [zero_sub] using
      ((hasDerivWithinAt_const t (Ici t₀) (tail t₀)).sub
        (hasDerivWithinAt_integral_from_base hq ht)).congr hsplit (hsplit ht)
  change derivWithin (p * tail) (Ici t₀) t -
    γ t * (p t * tail t) + 1 = 0
  rw [((hp t ht).mul hd).derivWithin (uniqueDiffOn_Ici t₀ t ht)]
  have hcancel : p t * q t = 1 := mul_inv_cancel₀ (hp_ne t)
  calc
    p t * γ t * tail t + p t * -q t - γ t * (p t * tail t) + 1 =
        1 - p t * q t := by ring
    _ = 0 := by rw [hcancel, sub_self]

end AttouchBalhagChbaniRiahi2022
