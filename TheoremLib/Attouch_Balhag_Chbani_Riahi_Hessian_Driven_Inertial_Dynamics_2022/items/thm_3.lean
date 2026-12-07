import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_3
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2

namespace AttouchBalhagChbaniRiahi2022

private theorem pGamma_hasDerivWithinAt (t₀ : ℝ) (γ₀ : ℝ → ℝ)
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

/-- Theorem 4.1 on the solution interval, with the dissipation from Theorem 2.1. -/
theorem theorem_4_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ₀ b : ℝ → ℝ) (z : H)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (hz : z ∈ Optimization.argminSet f)
    (hγ₀ : ContDiffOn ℝ 1 γ₀ (Set.Ici t₀)) (hb_reg : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t)
    (hb : ∀ t ∈ Set.Ici t₀, pGamma t₀ γ₀ t * derivWithin b (Set.Ici t₀) t +
      (2 * γ₀ t * pGamma t₀ γ₀ t - 1) * b t ≤ 0)
    (hx : IsClassicalIGSSolution t₀ f x (fun t => γ₀ t + (pGamma t₀ γ₀ t)⁻¹) 0 b) :
    let p₀ := pGamma t₀ γ₀
    HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => (p₀ t ^ 2 * b t)⁻¹) ∧
      TailIntegrable t₀ (fun t =>
        -(p₀ t * derivWithin b (Set.Ici t₀) t + (2 * γ₀ t * p₀ t - 1) * b t) * p₀ t *
          (f (x t) - Optimization.minimumValue f)) := by
  let I := Set.Ici t₀
  let p₀ := pGamma t₀ γ₀
  let σ := fun t => (p₀ t)⁻¹
  let θ := fun t => p₀ t ^ 2
  let γ := fun t => γ₀ t + σ t
  change HasRate _ _ ∧ TailIntegrable _ _
  have hp_pos (t : ℝ) : 0 < p₀ t := Real.exp_pos _
  have hp_ne (t : ℝ) : p₀ t ≠ 0 := (hp_pos t).ne'
  have hu := uniqueDiffOn_Ici t₀
  have hp' (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt p₀ (γ₀ t * p₀ t) I t :=
    pGamma_hasDerivWithinAt t₀ γ₀ hγ₀.continuousOn ht
  have hp : DifferentiableOn ℝ p₀ I := fun t ht => (hp' t ht).differentiableWithinAt
  have hθ : DifferentiableOn ℝ θ I := hp.pow 2
  have hσ : DifferentiableOn ℝ σ I := hp.inv fun t _ => hp_ne t
  have hp_reg : ContDiffOn ℝ 1 p₀ I := by
    refine (contDiffOn_succ_iff_derivWithin (n := 0) hu).2 ⟨hp, by simp, ?_⟩
    have heq : Set.EqOn (fun t => γ₀ t * p₀ t) (derivWithin p₀ I) I :=
      fun t ht => ((hp' t ht).derivWithin (hu t ht)).symm
    exact contDiffOn_zero.mpr ((hγ₀.continuousOn.mul hp.continuousOn).congr heq.symm)
  have hγ : ContDiffOn ℝ 1 γ I := hγ₀.add (hp_reg.inv fun t _ => hp_ne t)
  have hbd := hb_reg.differentiableOn one_ne_zero
  have hK : (fun t => θ t * σ t) = p₀ := by
    funext t
    dsimp [θ, σ]
    field_simp [hp_ne t] <;> ring
  have hA : (fun t => θ t * σ t ^ 2 + (0 : ℝ)) = fun _ => (1 : ℝ) := by
    funext t
    dsimp [θ, σ]
    field_simp [hp_ne t] <;> ring
  have hweight_deriv (t : ℝ) (ht : t ∈ I) :
      derivWithin (fun s => p₀ s ^ 2 * b s) I t =
        2 * p₀ t * (γ₀ t * p₀ t) * b t + p₀ t ^ 2 * derivWithin b I t := by
    simpa only [Pi.mul_apply, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one] using
      (((hp' t ht).pow 2).mul (hbd t ht).hasDerivWithinAt).derivWithin (hu t ht)
  have hcoeff (t : ℝ) (ht : t ∈ I) :
      derivWithin (fun s => p₀ s ^ 2 * b s) I t - θ t * b t * σ t =
        p₀ t * (p₀ t * derivWithin b I t + (2 * γ₀ t * p₀ t - 1) * b t) := by
    rw [hweight_deriv t ht]
    dsimp [θ, σ]
    field_simp [hp_ne t]
    <;> ring
  have hL : LyapunovConditionsOn t₀ γ 0 b p₀ θ σ 0 := by
    refine ⟨?_, ?_, ?_, hθ.mul hσ, ?_, hθ, ?_, ?_⟩
    · simpa using (differentiableOn_const (c := (0 : ℝ)) (s := I))
    · simpa only [Pi.zero_apply, zero_mul, add_zero] using (hp.pow 2).mul hbd
    · simpa using (differentiableOn_const (c := (0 : ℝ)) (s := I))
    · simpa only [Pi.zero_apply, hA] using (differentiableOn_const (c := (1 : ℝ)) (s := I))
    · exact differentiableOn_const 0
    intro t ht
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Pi.zero_apply, zero_mul]
      simp only [derivWithin_fun_const, Pi.zero_apply, zero_sub, neg_nonpos]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (hb_pos t ht).le)
        (inv_nonneg.mpr (hp_pos t).le)
    · simp only [Pi.zero_apply, zero_mul, add_zero]
      rw [hcoeff t ht]
      exact mul_nonpos_of_nonneg_of_nonpos (hp_pos t).le (hb t ht)
    · simp [θ]
    · rw [hK, (hp' t ht).derivWithin (hu t ht)]
      have hKt : θ t * σ t = p₀ t := congrFun hK t
      rw [hKt]
      dsimp [γ]
      ring
    · simp only [Pi.zero_apply, hA]
      simp only [derivWithin_fun_const, Pi.zero_apply, le_refl]
    · have hd : derivWithin θ I t = 2 * p₀ t * (γ₀ t * p₀ t) := by
        simpa only [θ, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, pow_one] using
          ((hp' t ht).pow 2).derivWithin (hu t ht)
      rw [hd]
      dsimp [γ, θ]
      nlinarith only [show 2 * p₀ t * (γ₀ t * p₀ t) +
        2 * (σ t - (γ₀ t + σ t)) * p₀ t ^ 2 = 0 by ring]
    · simp
  have hden (t : ℝ) (ht : t ∈ I) : 0 < p₀ t ^ 2 * b t :=
    mul_pos (sq_pos_of_pos (hp_pos t)) (hb_pos t ht)
  let E := fun t : Set.Ici t₀ => lyapunovEnergyOn t₀ f x z hz b p₀ θ σ 0 0 t
    (hx.1.differentiableOn (by norm_num) t t.property) (hf.2 (x t))
    (inv_ne_zero (hp_ne t))
  obtain ⟨_, hpoint, _, hintValue, _⟩ :=
    theorem_2_1_on t₀ f x γ 0 b p₀ θ σ 0 z hf hz hx hL hγ
      contDiffOn_const hb_reg (fun t _ => sq_nonneg (p₀ t)) (fun _ _ => le_rfl)
      (fun t _ => inv_ne_zero (hp_ne t)) hden
  have hminimum := Optimization.minimumValue_eq_of_mem_argminSet f hz
  constructor
  · rw [HasRate, Asymptotics.isBigO_iff]
    refine ⟨E ⟨t₀, Set.self_mem_Ici⟩, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    rw [hminimum, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hz (x t))),
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hden t ht).le)]
    simpa only [div_eq_mul_inv] using hpoint ⟨t, ht⟩
  · unfold TailIntegrable at hintValue ⊢
    apply hintValue.congr_fun _ measurableSet_Ici
    intro t ht
    simp only [Pi.zero_apply, zero_mul, add_zero]
    have h := hcoeff t ht
    rw [show θ t * b t * σ t - derivWithin (fun s => p₀ s ^ 2 * b s) I t =
      -(p₀ t * derivWithin b I t + (2 * γ₀ t * p₀ t - 1) * b t) * p₀ t by linarith]

end AttouchBalhagChbaniRiahi2022
