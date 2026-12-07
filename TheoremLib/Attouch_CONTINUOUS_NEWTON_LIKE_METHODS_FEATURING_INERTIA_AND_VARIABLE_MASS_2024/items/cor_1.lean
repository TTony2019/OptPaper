import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.thm_2
import Foundation.Analysis.Integral

namespace AttouchContinuousNewton

/-- Corollary 3.6, after absorbing the convolution term under `c₁ < 2/β`. -/
theorem corollary_3_6_comparison_CN
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (grad : E → E) (ε α : ℝ → ℝ) (β ε₀ c₁ c₂ C₀ : ℝ)
    (x xN : ℝ → E) (v₀ : E) (hessVelN hessVel : ℝ → E)
    (hA : Assumption1 f grad α ε) (h2 : Assumption2 ε α)
    (h2c : ∀ t, 0 ≤ t → |deriv ε t| ≤ c₁ * ε t ∧ α t ≤ c₂ * ε t)
    (hCN : ContinuousNewton f grad β xN hessVelN)
    (hVM : VMDINAVD f grad ε α β x hessVel)
    (hβ : 0 < β) (hε₀ : ε₀ = ε 0) (hx₀ : x 0 = xN 0)
    (hv₀ : v₀ = deriv x 0) (hc₁ : c₁ < 2 / β)
    (hC₀ : ∃ C₁ C₂ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ t, 0 ≤ t →
      ‖x t - xN t‖ ≤ C₀ * Real.exp (-t / β) * ε₀ * ‖v₀‖ +
        C₁ * Real.sqrt (ε t) + C₂ * ∫ s in (0 : ℝ)..t,
          Real.exp ((s - t) / β) * Real.sqrt (ε s)) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ t, 0 ≤ t →
      ‖x t - xN t‖ ≤ C₀ * Real.exp (-t / β) * ε₀ * ‖v₀‖ + C₃ * Real.sqrt (ε t) := by
  rcases hC₀ with ⟨C₁, C₂, hC₀nonneg, hC₁nonneg, hC₂nonneg, hcomparison⟩
  have hεzero : 0 < ε 0 := hA.epsilon_positive 0 (by norm_num)
  have hboundzero : |deriv ε 0| ≤ c₁ * ε 0 := (h2c 0 (by norm_num)).1
  have hc₁nonneg : 0 ≤ c₁ := by
    nlinarith [abs_nonneg (deriv ε 0)]
  have hcβ : c₁ * β < 2 := (lt_div_iff₀ hβ).mp hc₁
  have hdenom : 0 < 2 - c₁ * β := by linarith
  let K : ℝ := 2 * β / (2 - c₁ * β)
  have hKnonneg : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (by positivity) hdenom.le
  refine ⟨C₁ + C₂ * K + 1, by nlinarith, ?_⟩
  intro t ht
  have hconv := exponential_sqrt_epsilon_convolution_le ε β c₁
    (fun s hs => hA.epsilon_positive s hs)
    hA.epsilon_twice_continuously_differentiable
    (fun s hs => (h2c s hs).1) hβ hc₁ t ht
  have hbase := hcomparison t ht
  have hsqrt : 0 ≤ Real.sqrt (ε t) := Real.sqrt_nonneg _
  have hscaled : C₂ * (∫ s in (0 : ℝ)..t,
      Real.exp ((s - t) / β) * Real.sqrt (ε s)) ≤
      C₂ * (K * Real.sqrt (ε t)) := by
    dsimp [K]
    exact mul_le_mul_of_nonneg_left hconv hC₂nonneg
  calc
    ‖x t - xN t‖ ≤ C₀ * Real.exp (-t / β) * ε₀ * ‖v₀‖ +
        C₁ * Real.sqrt (ε t) + C₂ * ∫ s in (0 : ℝ)..t,
          Real.exp ((s - t) / β) * Real.sqrt (ε s) := hbase
    _ ≤ C₀ * Real.exp (-t / β) * ε₀ * ‖v₀‖ +
        (C₁ + C₂ * K + 1) * Real.sqrt (ε t) := by
      nlinarith

end AttouchContinuousNewton
