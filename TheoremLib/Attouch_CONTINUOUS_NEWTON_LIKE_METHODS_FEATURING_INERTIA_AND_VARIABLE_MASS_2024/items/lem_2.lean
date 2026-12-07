import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_1

namespace AttouchContinuousNewton

/-- The energy estimate bounds the velocity of a vector-valued trajectory. -/
theorem lemma_3_5_velocity_bound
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


end AttouchContinuousNewton
