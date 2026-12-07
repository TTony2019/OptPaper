import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1

namespace AttouchChbaniRiahi2019

private theorem p_hasDerivWithinAt (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (s : ℝ) (hs : t0 ≤ s) :
    HasDerivWithinAt (p t0 γ) (γ s * p t0 γ s) (Set.Ici t0) s := by
  have hInt : IntervalIntegrable γ MeasureTheory.volume t0 s :=
    (hγ.mono (by
      intro r hr
      rw [Set.uIcc_of_le hs] at hr
      exact hr.1)).intervalIntegrable
  have hprim : HasDerivWithinAt (fun u => ∫ τ in t0..u, γ τ) (γ s) (Set.Ici t0) s := by
    rcases hs.eq_or_lt with rfl | hlt
    · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
        (s := Set.Ici t0) (t := Set.Ioi t0)
      · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
          (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
      · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
    · exact (intervalIntegral.integral_hasDerivAt_right hInt
        ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
        (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
  convert (Real.hasDerivAt_exp (∫ τ in t0..s, γ τ)).comp_hasDerivWithinAt s hprim using 1
  simp [p]
  ring

/-- The lower bound (29) resulting from the within-ray inequality. -/
theorem beta_lower_bound
    (t0 : ℝ) (γ β : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hβ : DifferentiableOn ℝ β (Set.Ici t0))
    (h : ∀ t ≥ t0, 0 ≤ 2 * γ t * β t + derivWithin β (Set.Ici t0) t) :
    ∀ t ≥ t0, β t0 / p t0 γ t ^ 2 ≤ β t := by
  intro t ht
  let F : ℝ → ℝ := fun s => p t0 γ s ^ 2 * β s
  have hF_deriv (s : ℝ) (hs : t0 ≤ s) : HasDerivWithinAt F
      (p t0 γ s ^ 2 * (2 * γ s * β s + derivWithin β (Set.Ici t0) s)) (Set.Ici t0) s := by
    have hB := (hβ s hs).hasDerivWithinAt
    convert ((p_hasDerivWithinAt t0 γ hγ s hs).pow 2).mul hB using 1
    simp only [Pi.pow_apply]
    ring
  have hInterior (s : ℝ) (hs : s ∈ interior (Set.Icc t0 t)) : t0 < s := by
    rw [interior_Icc] at hs
    exact hs.1
  have hF_nonneg : ∀ s ∈ interior (Set.Icc t0 t), 0 ≤ deriv F s := by
    intro s hs
    have hs' := hInterior s hs
    rw [((hF_deriv s hs'.le).hasDerivAt (Ici_mem_nhds hs')).deriv]
    exact mul_nonneg (sq_nonneg _) (h s hs'.le)
  have hFdiff : DifferentiableOn ℝ F (interior (Set.Icc t0 t)) := by
    intro s hs
    have hs' := hInterior s hs
    exact ((hF_deriv s hs'.le).hasDerivAt (Ici_mem_nhds hs')).differentiableAt.differentiableWithinAt
  have hFcont : ContinuousOn F (Set.Icc t0 t) := by
    intro s hs
    exact (hF_deriv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hmono : F t0 ≤ F t :=
    monotoneOn_of_deriv_nonneg (convex_Icc t0 t) hFcont hFdiff hF_nonneg
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hendpoint : β t0 ≤ p t0 γ t ^ 2 * β t := by
    simpa only [F, p, intervalIntegral.integral_same, Real.exp_zero, one_pow, one_mul] using hmono
  have hp_pos : 0 < p t0 γ t := Real.exp_pos _
  apply (div_le_iff₀ (sq_pos_of_pos hp_pos)).2
  simpa [mul_comm] using hendpoint

/-- Equality of the exponential and integrating-factor forms in (29). -/
theorem beta_initial_weight_identity (t0 t : ℝ) (γ β : ℝ → ℝ) :
    β t0 * Real.exp (-2 * (∫ s in t0..t, γ s)) = β t0 / p t0 γ t ^ 2 := by
  let A := ∫ s in t0..t, γ s
  change β t0 * Real.exp (-2 * A) = β t0 / (Real.exp A) ^ 2
  rw [pow_two, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring


end AttouchChbaniRiahi2019
