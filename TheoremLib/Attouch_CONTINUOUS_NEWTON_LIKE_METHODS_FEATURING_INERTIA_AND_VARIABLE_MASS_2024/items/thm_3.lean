import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.thm_2
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.proof_support

set_option maxHeartbeats 4000000

namespace AttouchContinuousNewton

/-- Assumption 3 with fixed constants, uniform over the coefficient pair. -/
structure Assumption3WithConstants
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (grad : E → E) (α ε : ℝ → ℝ) (c₁ c₂ : ℝ) : Prop where
  assumption1 : Assumption1 f grad α ε
  hc₁ : 0 ≤ c₁
  hc₂ : 0 ≤ c₂
  epsilon_bound : ∀ t, 0 ≤ t → |deriv ε t| ≤ c₁ * ε t
  alpha_bound : ∀ t, 0 ≤ t → |deriv α t| ≤ c₂ * α t

/-- Theorem 3.8. Classical regularity is explicit, and LM is quantified only
for the admissible damping under consideration. Constants precede both
coefficients and trajectories, as required by the paper's uniform assertion. -/
theorem theorem_3_8_comparison_CN_LM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (grad : E → E) (β c₁ c₂ ε₀ α₀ : ℝ) (x₀ v₀ : E)
    (xN hessVelN : ℝ → E)
    (hCN : ContinuousNewton f grad β xN hessVelN)
    (hCNclassical : ClassicalHalfLineTrajectory xN)
    (hCNinitial : xN 0 = x₀)
    (hβ : 0 < β) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∃ C Ctilde : ℝ, 0 ≤ C ∧ 0 ≤ Ctilde ∧
      ∀ (ε α : ℝ → ℝ) (x xLM hessVel hessVelLM : ℝ → E),
      Assumption3WithConstants f grad α ε c₁ c₂ →
      ε 0 = ε₀ → α 0 = α₀ →
      VMDINAVD f grad ε α β x hessVel →
      ClassicalHalfLineTrajectory x →
      (∀ t, 0 < t → HasDerivAt (deriv x) (deriv (deriv x) t) t) →
      LevenbergMarquardt f grad α β xLM hessVelLM →
      ClassicalHalfLineTrajectory xLM →
      x 0 = x₀ → deriv x 0 = v₀ → xLM 0 = x₀ →
      ∀ t, 0 ≤ t →
      ‖x t - xN t‖ ≤ C * (Real.exp (-t / β) + Real.sqrt (ε t) + α t +
        ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * (Real.sqrt (ε s) + α s)) ∧
      ‖x t - xLM t‖ ≤ Ctilde * (Real.exp (-t / β) + Real.sqrt (ε t) + α t +
        ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * (Real.sqrt (ε s) + α s)) := by
  classical
  by_cases hex : ∃ α ε, Assumption1 f grad α ε ∧ ε 0 = ε₀
  · obtain ⟨ar, er, hAr, her⟩ := hex
    obtain ⟨z, hz⟩ := comparison_exists_minimizer f grad ar er hAr
    let M := f x₀ + ε₀ / 2 * ‖v₀‖ ^ 2
    let S := {y : E | f y ≤ M}
    have hS : Bornology.IsBounded S := hAr.coercive M
    obtain ⟨μ, hμ, hm⟩ := hAr.strongly_convex_on_bounded S hS
    obtain ⟨R, hR, hnorm⟩ := hS.exists_pos_norm_le
    let V := Real.sqrt (2 * (M - f z))
    let J := |ε₀| * ‖v₀‖ + |α₀| * ‖x₀‖
    let JL := |α₀| * ‖x₀‖
    let D := V + R
    let K := (1 / β + c₁) * V + (1 / β + c₂) * R
    let KL := (1 / β + c₂) * R
    let C := (J + D + K) / (β * μ)
    let CL := (JL + R + KL) / (β * μ)
    have hV : 0 ≤ V := Real.sqrt_nonneg _
    have hJ : 0 ≤ J := by dsimp [J]; positivity
    have hJL : 0 ≤ JL := by dsimp [JL]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hKL : 0 ≤ KL := by dsimp [KL]; positivity
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hCL : 0 ≤ CL := by dsimp [CL]; positivity
    refine ⟨C, C + CL, hC, add_nonneg hC hCL, ?_⟩
    intro ε α x xLM hessVel hessVelLM hA3 he0 ha0 hvm hx hxx hlm hxlm hx0 hv0 hxlm0
    let hA := hA3.assumption1
    have he : ContinuousOn ε (Set.Ici 0) := hA.epsilon_twice_continuously_differentiable.continuousOn
    have ha : ContinuousOn α (Set.Ici 0) := hA.alpha_differentiable.continuousOn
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
      rw [hCNinitial] at hh
      have hepos : 0 < ε₀ := he0 ▸ hA.epsilon_positive 0 le_rfl
      change f (xN t) ≤ M
      dsimp [M]
      nlinarith [sq_nonneg ‖v₀‖]
    have hxLS : ∀ t, 0 ≤ t → xLM t ∈ S := by
      intro t ht
      have hh := comparison_lm_sublevel f grad α ε β xLM hessVelLM hA hβ.le hlm hxlm t ht
      rw [hxlm0] at hh
      have hepos : 0 < ε₀ := he0 ▸ hA.epsilon_positive 0 le_rfl
      change f (xLM t) ≤ M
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
    let w := fun t => Real.sqrt (ε t) + α t
    have hw : ContinuousOn w (Set.Ici 0) := (Real.continuous_sqrt.comp_continuousOn he).add ha
    have hwp : ∀ t, 0 ≤ t → 0 ≤ w t := fun t ht => add_nonneg
      (Real.sqrt_nonneg _) (hA.alpha_nonnegative t ht)
    have hgN := comparison_cn_gradient_deriv f grad β xN hessVelN
      hA.twice_continuously_differentiable hβ.ne' hCN hCNclassical
    let e := fun t => ε t • deriv x t + α t • x t
    let u := fun t => β • (grad (x t) - grad (xN t)) + e t
    let du := fun t => (ε t / β + deriv ε t) • deriv x t + (α t / β + deriv α t) • x t
    have hecont : ContinuousOn e (Set.Ici 0) := (he.smul hv).add (ha.smul hx.continuous_x)
    have hu : ContinuousOn u (Set.Ici 0) :=
      ((hg.comp_continuousOn hx.continuous_x).sub
        (hg.comp_continuousOn hCNclassical.continuous_x)).const_smul β |>.add hecont
    have hdu : ∀ t, 0 < t → HasDerivAt u (-(1 / β) • u t + du t) t := by
      intro t ht
      have hep := ((hA.epsilon_twice_continuously_differentiable.differentiableOn
        (by norm_num)).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
      have hap := (hA.alpha_differentiable.differentiableAt (Ici_mem_nhds ht)).hasDerivAt
      have hgp := comparison_gradient_path_hasDerivAt f grad x
        hA.twice_continuously_differentiable hvm.1 hx t ht.le
      have hh := comparison_hessVel_eq f grad x hessVel
        hA.twice_continuously_differentiable hvm.1 hx (fun _ ht => hvm.2.2 ht) t ht.le
      have hhg : HasDerivAt (fun s => grad (x s)) (hessVel t) t := hh ▸ hgp
      have hcalc := ((hhg.sub (hgN t ht.le)).const_smul β).add
        ((hep.smul (hxx t ht)).add (hap.smul (hx.hasDeriv_x t ht.le)))
      convert hcalc using 1
      dsimp [u, du, e]
      have heq := hvm.2.1 ht.le
      have hb : (1 / β) * β = 1 := by field_simp
      simp only [smul_add, smul_sub, smul_smul, sub_smul, add_smul, div_eq_mul_inv,
        one_div, inv_mul_cancel₀ hβ.ne', one_smul]
      apply sub_eq_zero.mp
      trans -(ε t • deriv (deriv x) t + α t • deriv x t + β • hessVel t + grad (x t))
      · match_scalars <;> field_simp <;> ring
      · rw [heq, neg_zero]
    have hcoef : ∀ a da c : ℝ, 0 ≤ a → |da| ≤ c * a →
        |a / β + da| ≤ (1 / β + c) * a := by
      intro a da c hap hdp
      calc
        |a / β + da| ≤ |a / β| + |da| := abs_add_le _ _
        _ ≤ a / β + c * a := by rw [abs_of_nonneg (div_nonneg hap hβ.le)]; simpa only [add_comm] using add_le_add_left hdp (a / β)
        _ = (1 / β + c) * a := by ring
    have hdub : ∀ t, 0 < t → ‖du t‖ ≤ K * w t := by
      intro t ht
      have h1 := hcoef (ε t) (deriv ε t) c₁ (hA.epsilon_positive t ht.le).le (hA3.epsilon_bound t ht.le)
      have h2 := hcoef (α t) (deriv α t) c₂ (hA.alpha_nonnegative t ht.le) (hA3.alpha_bound t ht.le)
      have hvb := hvel t ht.le
      have hxb := hnorm (x t) (hxS t ht.le)
      calc
        ‖du t‖ ≤ |ε t / β + deriv ε t| * ‖deriv x t‖ +
            |α t / β + deriv α t| * ‖x t‖ := by
          simpa only [du, norm_smul, Real.norm_eq_abs] using
            norm_add_le ((ε t / β + deriv ε t) • deriv x t) ((α t / β + deriv α t) • x t)
        _ ≤ (1 / β + c₁) * (ε t * ‖deriv x t‖) +
            (1 / β + c₂) * α t * R := by
          have ha' := mul_nonneg (by positivity : 0 ≤ 1 / β + c₂) (hA.alpha_nonnegative t ht.le)
          have hp := mul_le_mul_of_nonneg_right h1 (norm_nonneg (deriv x t))
          have hq := mul_le_mul h2 hxb (norm_nonneg _) ha'
          nlinarith only [hp, hq]
        _ ≤ (1 / β + c₁) * (V * Real.sqrt (ε t)) +
            (1 / β + c₂) * α t * R := by
          simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left hvb
            (by positivity : 0 ≤ 1 / β + c₁)) ((1 / β + c₂) * α t * R)
        _ ≤ K * w t := by
          dsimp [K, w]
          nlinarith [mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 / β + c₁) hV)
            (hA.alpha_nonnegative t ht.le),
            mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 / β + c₂) hR.le)
              (Real.sqrt_nonneg (ε t))]
    have heb : ∀ t, 0 ≤ t → ‖e t‖ ≤ D * w t := by
      intro t ht
      calc
        ‖e t‖ ≤ ε t * ‖deriv x t‖ + α t * ‖x t‖ := by
          simpa only [e, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hA.epsilon_positive t ht), abs_of_nonneg (hA.alpha_nonnegative t ht)]
            using norm_add_le (ε t • deriv x t) (α t • x t)
        _ ≤ V * Real.sqrt (ε t) + α t * R := by
          exact add_le_add (hvel t ht) (mul_le_mul_of_nonneg_left
            (hnorm (x t) (hxS t ht)) (hA.alpha_nonnegative t ht))
        _ ≤ D * w t := by
          dsimp [D, w]
          nlinarith [mul_nonneg hV (hA.alpha_nonnegative t ht),
            mul_nonneg hR.le (Real.sqrt_nonneg (ε t))]
    have hu0 : ‖u 0‖ ≤ J := by
      dsimp [u, e, J]
      rw [hx0, hCNinitial, sub_self, smul_zero, zero_add, he0, ha0, hv0]
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (ε₀ • v₀) (α₀ • x₀)
    have hvmcomp := comparison_from_defect grad x xN e u du w β μ D K J
      hβ hμ hD hK hJ hu hdu hw hwp hdub heb hu0
      (by intro t ht; dsimp [u]; abel)
      (fun t ht => hm _ (hxS t ht) _ (hxNS t ht))
    let eL := fun t => α t • xLM t
    let uL := fun t => β • (grad (xLM t) - grad (xN t)) + eL t
    let duL := fun t => (α t / β + deriv α t) • xLM t
    have huL : ContinuousOn uL (Set.Ici 0) :=
      (((hg.comp_continuousOn hxlm.continuous_x).sub
        (hg.comp_continuousOn hCNclassical.continuous_x)).const_smul β).add
        (ha.smul hxlm.continuous_x)
    have hduL : ∀ t, 0 < t → HasDerivAt uL (-(1 / β) • uL t + duL t) t := by
      intro t ht
      have hap := (hA.alpha_differentiable.differentiableAt (Ici_mem_nhds ht)).hasDerivAt
      have hgp := comparison_gradient_path_hasDerivAt f grad xLM
        hA.twice_continuously_differentiable hlm.1 hxlm t ht.le
      have hh := comparison_hessVel_eq f grad xLM hessVelLM
        hA.twice_continuously_differentiable hlm.1 hxlm (fun _ ht => hlm.2.2 ht) t ht.le
      have hhg : HasDerivAt (fun s => grad (xLM s)) (hessVelLM t) t := hh ▸ hgp
      have hcalc := ((hhg.sub (hgN t ht.le)).const_smul β).add (hap.smul (hxlm.hasDeriv_x t ht.le))
      convert hcalc using 1
      dsimp [uL, duL, eL]
      have heq := hlm.2.1 ht.le
      simp only [smul_add, smul_sub, smul_smul, sub_smul, add_smul, div_eq_mul_inv,
        one_div, inv_mul_cancel₀ hβ.ne', one_smul]
      apply sub_eq_zero.mp
      trans -(α t • deriv xLM t + β • hessVelLM t + grad (xLM t))
      · match_scalars <;> field_simp <;> ring
      · rw [heq, neg_zero]
    have hduLb : ∀ t, 0 < t → ‖duL t‖ ≤ KL * w t := by
      intro t ht
      have hcoeff := hcoef (α t) (deriv α t) c₂
        (hA.alpha_nonnegative t ht.le) (hA3.alpha_bound t ht.le)
      calc
        ‖duL t‖ = |α t / β + deriv α t| * ‖xLM t‖ := norm_smul _ _
        _ ≤ (1 / β + c₂) * α t * R := mul_le_mul hcoeff
          (hnorm _ (hxLS t ht.le)) (norm_nonneg _) (mul_nonneg (by positivity) (hA.alpha_nonnegative t ht.le))
        _ ≤ KL * w t := by
          dsimp [KL, w]
          nlinarith [mul_nonneg hKL (Real.sqrt_nonneg (ε t))]
    have heLb : ∀ t, 0 ≤ t → ‖eL t‖ ≤ R * w t := by
      intro t ht
      calc
        ‖eL t‖ = α t * ‖xLM t‖ := by
          change ‖α t • xLM t‖ = _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hA.alpha_nonnegative t ht)]
        _ ≤ α t * R := mul_le_mul_of_nonneg_left (hnorm _ (hxLS t ht)) (hA.alpha_nonnegative t ht)
        _ ≤ R * w t := by dsimp [w]; nlinarith [mul_nonneg hR.le (Real.sqrt_nonneg (ε t))]
    have huL0 : ‖uL 0‖ ≤ JL := by
      dsimp [uL, eL, JL]
      rw [hxlm0, hCNinitial, sub_self, smul_zero, zero_add, ha0, norm_smul, Real.norm_eq_abs]
    have hlmcomp := comparison_from_defect grad xLM xN eL uL duL w β μ R KL JL
      hβ hμ hR.le hKL hJL huL hduL hw hwp hduLb heLb huL0
      (by intro t ht; dsimp [uL]; abel)
      (fun t ht => hm _ (hxLS t ht) _ (hxNS t ht))
    intro t ht
    have h1 := hvmcomp t ht
    have h2 := hlmcomp t ht
    change ‖x t - xN t‖ ≤ C * _ at h1
    change ‖xLM t - xN t‖ ≤ CL * _ at h2
    constructor
    · simpa only [w, add_assoc] using h1
    · have htri := norm_sub_le_norm_sub_add_norm_sub (x t) (xN t) (xLM t)
      rw [norm_sub_rev (xN t) (xLM t)] at htri
      have hb : ‖x t - xLM t‖ ≤ (C + CL) *
          (Real.exp (-t / β) + w t +
            ∫ s in (0 : ℝ)..t, Real.exp ((s - t) / β) * w s) := by nlinarith
      simpa only [w, add_assoc] using hb
  · refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro ε α x xLM hessVel hessVelLM hA he0
    exact (hex ⟨α, ε, hA.assumption1, he0⟩).elim

end AttouchContinuousNewton
