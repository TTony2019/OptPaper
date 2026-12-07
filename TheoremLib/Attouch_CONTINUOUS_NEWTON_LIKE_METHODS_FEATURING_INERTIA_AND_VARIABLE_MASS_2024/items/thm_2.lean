import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_1
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.def_2
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_1
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_2
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_1
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_2
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_6
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_7
import Foundation.FixedPoint.Nonexpansive

import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.proof_support

set_option maxHeartbeats 3000000

namespace AttouchContinuousNewton

/-- The energy estimate bounds the velocity of a vector-valued trajectory. -/
theorem velocity_bound_norm_E
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (ε α : ℝ → ℝ) (x : ℝ → E) (grad : E → E) (hessVel : ℝ → E) (U : ℝ → ℝ) (β : ℝ)
    (f : E → ℝ) (xstar : E)
    (hmodel : VMDINAVD f grad ε α β x hessVel)
    (hA : Assumption1 f grad α ε)
    (hxstar : ∀ y : E, f xstar ≤ f y)
    (hUdef : ∀ t, 0 ≤ t → U t = ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t) - f xstar)
    (henergy : ∀ t, 0 ≤ t → U t ≤ U 0) :
    ∀ t, 0 ≤ t → ε t * ‖deriv x t‖ ≤ Real.sqrt (2 * U 0) * Real.sqrt (ε t) := by
  intro t ht
  have _ := hmodel
  have hεpos : 0 < ε t := hA.epsilon_positive t ht
  have hε : 0 ≤ ε t := hεpos.le
  have hUt : U t ≤ U 0 := henergy t ht
  rw [hUdef t ht] at hUt
  have hkin : ε t / 2 * ‖deriv x t‖ ^ 2 ≤ U 0 := by
    nlinarith [sub_nonneg.mpr (hxstar (x t))]
  have hU0 : 0 ≤ U 0 := by
    rw [hUdef 0 (by norm_num)]
    have hkin0 : 0 ≤ ε 0 / 2 * ‖deriv x 0‖ ^ 2 := by
      exact mul_nonneg
        (div_nonneg (hA.epsilon_positive 0 (by norm_num)).le (by norm_num))
        (sq_nonneg _)
    nlinarith [sub_nonneg.mpr (hxstar (x 0))]
  have hscaled : ε t ^ 2 * ‖deriv x t‖ ^ 2 ≤ (2 * U 0) * ε t := by
    have hmul := mul_le_mul_of_nonneg_left hkin hε
    nlinarith
  have htwoU0 : 0 ≤ 2 * U 0 := by nlinarith
  have hsq : (ε t * ‖deriv x t‖) ^ 2 ≤
      (Real.sqrt (2 * U 0) * Real.sqrt (ε t)) ^ 2 := by
    calc
      (ε t * ‖deriv x t‖) ^ 2 = ε t ^ 2 * ‖deriv x t‖ ^ 2 := by ring
      _ ≤ (2 * U 0) * ε t := hscaled
      _ = (Real.sqrt (2 * U 0) * Real.sqrt (ε t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt htwoU0, Real.sq_sqrt hε]
  exact le_of_sq_le_sq hsq
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Assumption 2 gives the coefficient estimate used in the forcing term. -/
theorem forcing_coefficient_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β c₁ c₂ : ℝ) (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (ε α : ℝ → ℝ) (f : E → ℝ) (grad : E → E)
    (hA : Assumption1 f grad α ε)
    (hbound : ∀ t, 0 ≤ t → |deriv ε t| ≤ c₁ * ε t ∧ α t ≤ c₂ * ε t)
    (s : ℝ) (hs : 0 ≤ s) :
    |(1 / β) * ε s + deriv ε s - α s| ≤ (1 / β + c₁ + c₂) * ε s := by
  have hε : 0 ≤ ε s := (hA.epsilon_positive s hs).le
  have hα : 0 ≤ α s := hA.alpha_nonnegative s hs
  have hderiv := (hbound s hs).1
  have hdamp := (hbound s hs).2
  calc
    |(1 / β) * ε s + deriv ε s - α s| ≤
        |(1 / β) * ε s + deriv ε s| + |α s| := by
      simpa using (abs_sub_le ((1 / β) * ε s + deriv ε s) 0 (α s))
    _ ≤ (|(1 / β) * ε s| + |deriv ε s|) + |α s| :=
      by simpa [add_comm, add_left_comm, add_assoc] using
        add_le_add_left (abs_add_le ((1 / β) * ε s) (deriv ε s)) |α s|
    _ ≤ (1 / β + c₁ + c₂) * ε s := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hε), abs_of_nonneg hα]
      nlinarith

/-- Theorem 3.1 for genuine classical trajectories. Energy decay, bounded
sublevels and the momentum identity are derived in the proof; none is an
additional hypothesis. The constants are uniform over admissible coefficients. -/
theorem theorem_3_1_comparison_CN
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (grad : E → E) (β ε₀ c₁ c₂ : ℝ)
    (xN : ℝ → E) (v₀ : E) (hessVelN : ℝ → E)
    (hCN : ContinuousNewton f grad β xN hessVelN)
    (hCNclassical : ClassicalHalfLineTrajectory xN)
    (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ C₀ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ (ε α : ℝ → ℝ) (x hessVel : ℝ → E),
      Assumption1 f grad α ε →
      (∀ t, 0 ≤ t → |deriv ε t| ≤ c₁ * ε t ∧ α t ≤ c₂ * ε t) →
      VMDINAVD f grad ε α β x hessVel →
      ClassicalHalfLineTrajectory x →
      (∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) →
      ε 0 = ε₀ → x 0 = xN 0 → deriv x 0 = v₀ →
      ∀ t, 0 ≤ t →
      ‖x t - xN t‖ ≤ C₀ * Real.exp (-t / β) * ε₀ * ‖v₀‖ +
        C₁ * Real.sqrt (ε t) +
        C₂ * ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * Real.sqrt (ε s) := by
  classical
  by_cases hex : ∃ α ε, Assumption1 f grad α ε ∧ ε 0 = ε₀
  · obtain ⟨ar, er, hAr, her⟩ := hex
    obtain ⟨z, hz⟩ := comparison_exists_minimizer f grad ar er hAr
    have he0pos : 0 < ε₀ := her ▸ hAr.epsilon_positive 0 le_rfl
    let M := f (xN 0) + ε₀ / 2 * ‖v₀‖ ^ 2
    let S := {y : E | f y ≤ M}
    have hS : Bornology.IsBounded S := hAr.coercive M
    obtain ⟨μ, hμ, hm⟩ := hAr.strongly_convex_on_bounded S hS
    let V := Real.sqrt (2 * (M - f z))
    let K := (1 / β + c₁ + c₂) * V
    have hV : 0 ≤ V := Real.sqrt_nonneg _
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨1 / (β * μ), V / (β * μ), K / (β * μ),
      by positivity, by positivity, by positivity, ?_⟩
    intro ε α x hessVel hA hbound hvm hx hxx he0 hx0 hv0
    have he : ContinuousOn ε (Set.Ici 0) := hA.epsilon_twice_continuously_differentiable.continuousOn
    have hv := comparison_velocity_continuousOn f grad α ε β x hessVel hA hvm hx hxx
    have hg : Continuous grad := (comparison_grad_contDiff f grad
      hA.twice_continuously_differentiable hvm.1).continuous
    have henergy := comparison_energy_antitone f grad α ε β x hessVel hA hβ.le hvm hx hxx
    have hraw : ∀ t, 0 ≤ t → ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t) ≤ M := by
      intro t ht
      have h := henergy (show 0 ≤ (0:ℝ) from le_rfl) ht ht
      simpa only [he0, hx0, hv0, M, add_comm] using h
    have hxS : ∀ t, 0 ≤ t → x t ∈ S := by
      intro t ht
      have hk := mul_nonneg (div_nonneg (hA.epsilon_positive t ht).le (by norm_num : (0:ℝ) ≤ 2))
        (sq_nonneg ‖deriv x t‖)
      have hh := hraw t ht
      exact le_trans (by linarith : f (x t) ≤ ε t / 2 * ‖deriv x t‖ ^ 2 + f (x t)) hh
    have hxNS : ∀ t, 0 ≤ t → xN t ∈ S := by
      intro t ht
      have hh := comparison_cn_sublevel f grad α ε β xN hessVelN hA hβ.le hCN hCNclassical t ht
      change f (xN t) ≤ M
      dsimp [M]
      nlinarith [sq_nonneg ‖v₀‖]
    have hvel : ∀ t, 0 ≤ t → ε t * ‖deriv x t‖ ≤ V * Real.sqrt (ε t) := by
      intro t ht
      have hepos := hA.epsilon_positive t ht
      have hk : ε t / 2 * ‖deriv x t‖ ^ 2 ≤ M - f z := by
        have hh := hraw t ht
        have hmin := hz (x t)
        linarith
      have hM : 0 ≤ M - f z := by nlinarith [sq_nonneg ‖deriv x t‖]
      have hs := mul_le_mul_of_nonneg_left hk hepos.le
      have hVsq : V ^ 2 = 2 * (M - f z) := Real.sq_sqrt (by linarith)
      have hEsq := Real.sq_sqrt hepos.le
      apply le_of_sq_le_sq _ (mul_nonneg hV (Real.sqrt_nonneg _))
      rw [mul_pow, mul_pow, hVsq, hEsq]
      nlinarith
    let w := fun t => Real.sqrt (ε t)
    have hw : ContinuousOn w (Set.Ici 0) := Real.continuous_sqrt.comp_continuousOn he
    have hgN := comparison_cn_gradient_deriv f grad β xN hessVelN
      hA.twice_continuously_differentiable hβ.ne' hCN hCNclassical
    let e := fun t => ε t • deriv x t
    let u := fun t => β • (grad (x t) - grad (xN t)) + e t
    let du := fun t => (ε t / β + deriv ε t - α t) • deriv x t
    have hu : ContinuousOn u (Set.Ici 0) :=
      (((hg.comp_continuousOn hx.continuous_x).sub
        (hg.comp_continuousOn hCNclassical.continuous_x)).const_smul β).add (he.smul hv)
    have hdu : ∀ t, 0 < t → HasDerivAt u (-(1 / β) • u t + du t) t := by
      intro t ht
      have hep := ((hA.epsilon_twice_continuously_differentiable.differentiableOn
        (by norm_num)).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
      have hgp := comparison_gradient_path_hasDerivAt f grad x
        hA.twice_continuously_differentiable hvm.1 hx t ht.le
      have hh := comparison_hessVel_eq f grad x hessVel
        hA.twice_continuously_differentiable hvm.1 hx (fun _ ht => hvm.2.2 ht) t ht.le
      have hhg : HasDerivAt (fun s => grad (x s)) (hessVel t) t := hh ▸ hgp
      have hcalc := ((hhg.sub (hgN t ht.le)).const_smul β).add (hep.smul (hxx t ht))
      convert hcalc using 1
      dsimp [u, du, e]
      have heq := hvm.2.1 ht.le
      apply sub_eq_zero.mp
      trans -(ε t • deriv (deriv x) t + α t • deriv x t + β • hessVel t + grad (x t))
      · match_scalars <;> field_simp <;> ring
      · rw [heq, neg_zero]
    have hdub : ∀ t, 0 < t → ‖du t‖ ≤ K * w t := by
      intro t ht
      have hcoeff := forcing_coefficient_bound β c₁ c₂ hβ hc₁ hc₂ ε α f grad hA hbound t ht.le
      have hcoeff' : |ε t / β + deriv ε t - α t| ≤ (1 / β + c₁ + c₂) * ε t := by
        convert hcoeff using 1 <;> congr 1 <;> ring
      have h1 := mul_le_mul_of_nonneg_right hcoeff' (norm_nonneg (deriv x t))
      have h2 := mul_le_mul_of_nonneg_left (hvel t ht.le)
        (by positivity : 0 ≤ 1 / β + c₁ + c₂)
      change ‖(ε t / β + deriv ε t - α t) • deriv x t‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      dsimp [K, w]
      nlinarith only [h1, h2]
    have heb : ∀ t, 0 ≤ t → ‖e t‖ ≤ V * w t := by
      intro t ht
      change ‖ε t • deriv x t‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hA.epsilon_positive t ht)]
      exact hvel t ht
    have hu0 : ‖u 0‖ ≤ ε₀ * ‖v₀‖ := by
      dsimp [u, e]
      rw [hx0, sub_self, smul_zero, zero_add, he0, hv0, norm_smul, Real.norm_eq_abs, abs_of_pos he0pos]
    have hcomp := comparison_from_defect_sharp grad x xN e u du w β μ V K (ε₀ * ‖v₀‖)
      hβ hμ hV hK (mul_nonneg he0pos.le (norm_nonneg _)) hu hdu hw
      (fun t _ => Real.sqrt_nonneg _) hdub heb hu0
      (by intro t ht; dsimp [u]; abel)
      (fun t ht => hm _ (hxS t ht) _ (hxNS t ht))
    intro t ht
    have hh := hcomp t ht
    convert hh using 1 <;> dsimp [w] <;> ring
  · refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, ?_⟩
    intro ε α x hessVel hA hbound hvm hx hxx he0
    exact (hex ⟨α, ε, hA, he0⟩).elim

end AttouchContinuousNewton
