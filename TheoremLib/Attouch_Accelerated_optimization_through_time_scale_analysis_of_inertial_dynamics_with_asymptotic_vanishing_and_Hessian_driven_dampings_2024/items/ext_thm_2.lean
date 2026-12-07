import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_1
import Foundation.Operator.Linear

/-- Stability of a monotone gradient flow under an integrable perturbation. -/
theorem gradient_flow_stability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → H) (u v du dv g : ℝ → H) (a b : ℝ)
    (hmono : ∀ x y, 0 ≤ inner ℝ (A x - A y) (x - y))
    (hu : ∀ t, a ≤ t → t ≤ b → du t + A (u t) = g t)
    (hv : ∀ t, a ≤ t → t ≤ b → dv t + A (v t) = 0)
    (hdu : ∀ t, a ≤ t → t ≤ b → HasDerivAt u (du t) t)
    (hdv : ∀ t, a ≤ t → t ≤ b → HasDerivAt v (dv t) t)
    (hureg : ContDiffOn ℝ 1 u (Set.uIcc a b))
    (hvreg : ContDiffOn ℝ 1 v (Set.uIcc a b))
    (hgint : IntervalIntegrable (fun t => ‖g t‖) MeasureTheory.volume a b) :
    ∀ s, a ≤ s → s ≤ b → ‖u s - v s‖ ≤ ‖u a - v a‖ + ∫ t in a..s, ‖g t‖ := by
  intro s has hsb
  let d : ℝ → H := fun t => u t - v t
  have hab : a ≤ b := has.trans hsb
  have hgints : IntervalIntegrable (fun t => ‖g t‖) MeasureTheory.volume a s :=
    hgint.mono_set (by
      rw [Set.uIcc_of_le has, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl hsb)
  refine le_of_forall_pos_le_add fun eps heps => ?_
  let r : ℝ → ℝ := fun t => Real.sqrt (‖d t‖ ^ 2 + eps ^ 2)
  have hr_deriv : ∀ t, a < t → t < s → HasDerivAt r
      (inner ℝ (d t) (du t - dv t) / r t) t := by
    intro t hta hts
    have ht0 : a ≤ t := hta.le
    have ht1 : t ≤ b := hts.le.trans hsb
    have hd : HasDerivAt d (du t - dv t) t := by
      simpa [d] using (hdu t ht0 ht1).sub (hdv t ht0 ht1)
    have hpos : 0 < ‖d t‖ ^ 2 + eps ^ 2 := by positivity
    have hsqrt : Real.sqrt (‖d t‖ ^ 2 + eps ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    have h := ((hd.norm_sq.const_add (eps ^ 2)).sqrt (by simpa [add_comm] using ne_of_gt hpos))
    convert h using 1 <;> simp [r, add_comm]; field_simp
  have hr_cont : ContinuousOn r (Set.Icc a s) := by
    intro t ht
    have ht0 : a ≤ t := ht.1
    have ht1 : t ≤ b := ht.2.trans hsb
    have hd : HasDerivAt d (du t - dv t) t := by
      simpa [d] using (hdu t ht0 ht1).sub (hdv t ht0 ht1)
    have hpos : 0 < ‖d t‖ ^ 2 + eps ^ 2 := by positivity
    simpa [r, add_comm] using
      ((hd.norm_sq.const_add (eps ^ 2)).sqrt (by simpa [add_comm] using ne_of_gt hpos)).continuousAt.continuousWithinAt
  have hr_diff : DifferentiableOn ℝ r (Set.Ioo a s) := by
    intro t ht
    exact (hr_deriv t ht.1 ht.2).differentiableAt.differentiableWithinAt
  have hr_bound : ∀ t, a < t → t < s → deriv r t ≤ ‖g t‖ := by
    intro t hta hts
    have ht0 : a ≤ t := hta.le
    have ht1 : t ≤ b := hts.le.trans hsb
    have hode : du t - dv t = g t - (A (u t) - A (v t)) := by
      have hu' := hu t ht0 ht1
      have hv' := hv t ht0 ht1
      calc
        du t - dv t = (du t + A (u t)) - (dv t + A (v t)) - (A (u t) - A (v t)) := by abel
        _ = g t - (A (u t) - A (v t)) := by rw [hu', hv']; simp
    have hmono' : 0 ≤ inner ℝ (A (u t) - A (v t)) (d t) := by
      simpa [d] using hmono (u t) (v t)
    have hinner : inner ℝ (d t) (du t - dv t) ≤ inner ℝ (d t) (g t) := by
      rw [hode, inner_sub_right]
      rw [real_inner_comm] at hmono'
      linarith
    have hpos : 0 < r t := by
      dsimp [r]
      apply Real.sqrt_pos.2
      positivity
    have hnorm : ‖d t‖ ≤ r t := by
      dsimp [r]
      have hsquare : (Real.sqrt (‖d t‖ ^ 2 + eps ^ 2)) ^ 2 = ‖d t‖ ^ 2 + eps ^ 2 :=
        Real.sq_sqrt (by positivity)
      nlinarith [norm_nonneg (d t), sq_nonneg eps]
    have hquot : inner ℝ (d t) (du t - dv t) / r t ≤ ‖g t‖ := by
      calc
        inner ℝ (d t) (du t - dv t) / r t ≤ inner ℝ (d t) (g t) / r t :=
          (div_le_div_of_nonneg_right hinner hpos.le)
        _ ≤ (‖d t‖ * ‖g t‖) / r t :=
          (div_le_div_of_nonneg_right (real_inner_le_norm _ _) hpos.le)
        _ ≤ ‖g t‖ := by
          rw [show ‖d t‖ * ‖g t‖ / r t = (‖d t‖ / r t) * ‖g t‖ by ring]
          have : ‖d t‖ / r t ≤ 1 := (div_le_one₀ hpos).2 hnorm
          exact mul_le_of_le_one_left (norm_nonneg _) this
    rw [(hr_deriv t hta hts).deriv]
    exact hquot
  have hr_step : r s - r a ≤ ∫ t in a..s, ‖g t‖ := by
    have hdreg : ContDiffOn ℝ 1 d (Set.uIcc a s) :=
      (hureg.sub hvreg).mono (by
        rw [Set.uIcc_of_le has, Set.uIcc_of_le hab]
        exact Set.Icc_subset_Icc le_rfl hsb)
    have hrreg : ContDiffOn ℝ 1 r (Set.uIcc a s) := by
      simpa [r, add_comm] using ((contDiffOn_const.add (hdreg.norm_sq ℝ)).sqrt (by
        intro t ht
        apply ne_of_gt
        positivity))
    rw [← hrreg.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_on_of_le_Ioo has hrreg.absolutelyContinuousOnInterval.intervalIntegrable_deriv hgints
      (fun t ht => by simpa only [(hr_deriv t ht.1 ht.2).deriv] using hr_bound t ht.1 ht.2)
  have hrs : ‖d s‖ ≤ r s := by
    dsimp [r]
    have hsquare : (Real.sqrt (‖d s‖ ^ 2 + eps ^ 2)) ^ 2 = ‖d s‖ ^ 2 + eps ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [norm_nonneg (d s), sq_nonneg eps, Real.sqrt_nonneg (‖d s‖ ^ 2 + eps ^ 2)]
  have hra : r a ≤ ‖d a‖ + eps := by
    dsimp [r]
    have hsquare : (Real.sqrt (‖d a‖ ^ 2 + eps ^ 2)) ^ 2 = ‖d a‖ ^ 2 + eps ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsum : 0 ≤ ‖d a‖ + eps := by positivity
    nlinarith [norm_nonneg (d a), sq_nonneg eps, Real.sqrt_nonneg (‖d a‖ ^ 2 + eps ^ 2)]
  rw [show r s = Real.sqrt (‖d s‖ ^ 2 + eps ^ 2) by rfl] at hrs
  calc
    ‖u s - v s‖ = ‖d s‖ := by rfl
    _ ≤ r s := hrs
    _ ≤ r a + (∫ t in a..s, ‖g t‖) := by linarith
    _ ≤ (‖d a‖ + eps) + (∫ t in a..s, ‖g t‖) := by
      simpa [add_comm] using add_le_add_right hra (∫ t in a..s, ‖g t‖)
    _ = ‖d a‖ + (∫ t in a..s, ‖g t‖) + eps := by ring
    _ = ‖u a - v a‖ + (∫ t in a..s, ‖g t‖) + eps := by rfl
    _ = (‖u a - v a‖ + ∫ t in a..s, ‖g t‖) + eps := by ring
