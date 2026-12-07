import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.def_1
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_3
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.ext_def_4
import TheoremLib.Attouch_Accelerated_optimization_through_time_scale_analysis_of_inertial_dynamics_with_asymptotic_vanishing_and_Hessian_driven_dampings_2024.items.thm_2

namespace Attouch2024

/-- All rescaled initial times lie in one fixed initial interval. -/
private theorem zero_velocity_start_bounds (t0 alpha : ℝ)
    (ht0 : 0 < t0) (halpha : 3 ≤ alpha) :
    0 < t0 ^ 2 / (2 * (alpha + 1)) ∧
      t0 ^ 2 / (2 * (alpha + 1)) ≤ t0 ^ 2 / 8 := by
  have hd : 0 < 2 * (alpha + 1) := by linarith
  constructor
  · exact div_pos (sq_pos_of_pos ht0) hd
  · apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 8)).2
    nlinarith [sq_nonneg t0]

/-- Scalar normalization of the zero-velocity coefficient in Theorem 4.1. -/
private theorem zero_velocity_coefficient_scalar (t0 alpha : ℝ)
    (ht0 : 0 < t0) (halpha : 3 ≤ alpha) :
    (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
        (alpha + 1) ^ ((alpha - 1) / 2))) *
      (t0 ^ (alpha + 1) / (alpha + 1)) =
      (t0 ^ 2 / (2 * (alpha + 1))) ^ ((alpha + 1) / 2) := by
  have ha : 0 < alpha + 1 := by linarith
  have ht : (t0 ^ 2 : ℝ) ^ ((alpha + 1) / 2) = t0 ^ (alpha + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht0.le]
    congr 1
    ring
  have hp : (alpha + 1) / 2 = (alpha - 1) / 2 + 1 := by ring
  rw [Real.div_rpow (sq_nonneg t0) (by positivity), ht,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
  rw [hp, Real.rpow_add_one ha.ne']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The vector coefficient from Theorem 4.1 at zero initial velocity. -/
private theorem zero_velocity_coefficient {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 alpha : ℝ) (g : H) (ht0 : 0 < t0) (halpha : 3 ≤ alpha) :
    (1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
        (alpha + 1) ^ ((alpha - 1) / 2))) •
      (t0 ^ alpha • (0 : H) + (t0 ^ (alpha + 1) / (alpha + 1)) • g) =
      (t0 ^ 2 / (2 * (alpha + 1))) ^ ((alpha + 1) / 2) • g := by
  simp only [smul_zero, zero_add, smul_smul]
  rw [zero_velocity_coefficient_scalar t0 alpha ht0 halpha]

/-- The perturbation term in (33) has the improved zero-velocity bound. -/
private theorem zero_velocity_perturbation_bound {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 alpha : ℝ) (g : H) (ht0 : 0 < t0) (halpha : 3 ≤ alpha) :
    (2 / ((alpha - 1) *
        (t0 ^ 2 / (2 * (alpha + 1))) ^ ((alpha - 1) / 2))) *
      ‖(1 / ((2 : ℝ) ^ ((alpha + 1) / 2) *
          (alpha + 1) ^ ((alpha - 1) / 2))) •
        (t0 ^ alpha • (0 : H) + (t0 ^ (alpha + 1) / (alpha + 1)) • g)‖ ≤
      (t0 ^ 2 / (2 * (alpha + 1))) * ‖g‖ := by
  have hs := (zero_velocity_start_bounds t0 alpha ht0 halpha).1
  have ha : 0 < alpha - 1 := by linarith
  have hpow := Real.rpow_pos_of_pos hs ((alpha - 1) / 2)
  rw [zero_velocity_coefficient t0 alpha g ht0 halpha, norm_smul,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs _)]
  have hp : (alpha + 1) / 2 = (alpha - 1) / 2 + 1 := by ring
  rw [hp, Real.rpow_add_one hs.ne']
  have heq :
      (2 / ((alpha - 1) * (t0 ^ 2 / (2 * (alpha + 1))) ^ ((alpha - 1) / 2))) *
        ((t0 ^ 2 / (2 * (alpha + 1))) ^ ((alpha - 1) / 2) *
          (t0 ^ 2 / (2 * (alpha + 1))) * ‖g‖) =
      (2 / (alpha - 1)) * ((t0 ^ 2 / (2 * (alpha + 1))) * ‖g‖) := by
    field_simp
  rw [heq]
  apply mul_le_of_le_one_left (mul_nonneg hs.le (norm_nonneg g))
  exact (div_le_one ha).2 (by linarith)

/-- A classical steepest-descent trajectory has bounded speed on each
fixed compact initial interval, using bounded-set gradient Lipschitzness. -/
private theorem steepest_descent_initial_speed_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x0 : H)
    (Y : SteepestDescentTrajectory H P x0) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) T, ‖Y.dy s‖ ≤ M := by
  have hc : ContinuousOn Y.y (Set.Icc (0 : ℝ) T) := by
    intro s hs
    exact (Y.derivative s hs.1).continuousAt.continuousWithinAt
  have hK := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).image_of_continuousOn hc
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) T)).exists_bound_of_continuousOn hc
  obtain ⟨L, hL, hLip⟩ := P.gradientLipschitzOnBounded _ hK.isBounded
  refine ⟨L * (max B 0 + ‖x0‖) + ‖P.gradient x0‖, by positivity, ?_⟩
  intro s hs
  have hx0 : x0 ∈ Y.y '' Set.Icc (0 : ℝ) T :=
    ⟨0, ⟨le_rfl, hT⟩, Y.initial⟩
  have hdist : ‖Y.y s - x0‖ ≤ max B 0 + ‖x0‖ :=
    (norm_sub_le _ _).trans (add_le_add ((hB s hs).trans (le_max_left B 0)) le_rfl)
  have hg : ‖P.gradient (Y.y s)‖ ≤
      L * (max B 0 + ‖x0‖) + ‖P.gradient x0‖ := by
    calc
      ‖P.gradient (Y.y s)‖ =
          ‖(P.gradient (Y.y s) - P.gradient x0) + P.gradient x0‖ := by rw [sub_add_cancel]
      _ ≤ ‖P.gradient (Y.y s) - P.gradient x0‖ + ‖P.gradient x0‖ := norm_add_le _ _
      _ ≤ L * ‖Y.y s - x0‖ + ‖P.gradient x0‖ :=
        add_le_add (hLip ⟨s, hs, rfl⟩ hx0) le_rfl
      _ ≤ L * (max B 0 + ‖x0‖) + ‖P.gradient x0‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hdist hL) le_rfl
  have hdy : Y.dy s = -P.gradient (Y.y s) := by
    have heq := congrArg (fun v => v - P.gradient (Y.y s)) (Y.satisfies s hs.1)
    simpa only [add_sub_cancel_right, zero_sub] using heq
  simpa only [hdy, norm_neg] using hg

/-- Linear initial displacement, strong enough for the rate in Remark 4.1. -/
private theorem steepest_descent_initial_displacement {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (x0 : H)
    (Y : SteepestDescentTrajectory H P x0) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ‖Y.y s - x0‖ ≤ M * s := by
  obtain ⟨M, hM, hbound⟩ := steepest_descent_initial_speed_bound P x0 Y T hT
  refine ⟨M, hM, ?_⟩
  intro s hs
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (Y.derivative u hu.1).hasDerivWithinAt)
    (fun u hu => hbound u ⟨hu.1, hu.2.le⟩) s hs
  simpa only [Y.initial, sub_zero] using h

private theorem uniform_rate_implies_uniform_convergence {H S : Type*} [NormedAddCommGroup H]
    (F : {a : ℝ // 3 ≤ a} → S → H) (f : S → H) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ a s, ‖F a s - f s‖ ≤ C / ((a : ℝ) + 1)) :
    TendstoUniformly F f Filter.atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro eps heps
  let b : {a : ℝ // 3 ≤ a} := ⟨max 3 (C / eps), le_max_left _ _⟩
  filter_upwards [Filter.eventually_ge_atTop b] with a hab
  intro s
  have hab' : C / eps ≤ (a : ℝ) := (le_max_right 3 (C / eps)).trans hab
  have hA : 0 < (a : ℝ) + 1 := by linarith only [a.property]
  have hlt : C / ((a : ℝ) + 1) < eps := by
    apply (div_lt_iff₀ hA).2
    have h := (div_le_iff₀ heps).1 hab'
    nlinarith only [h, heps]
  rw [dist_eq_norm, norm_sub_rev]
  exact (hbound a s).trans_lt hlt

/-- Remark 4.1. With zero initial velocity, the constant extensions of the
rescaled trajectories have an error bounded by `C / (alpha + 1)`, with one
positive constant for every real `alpha ≥ 3` and every nonnegative time.
Consequently they converge uniformly on the entire nonnegative half-line
as the real parameter tends to positive infinity. -/
theorem zero_initial_velocity_improves_rescaled_rate {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : SmoothConvexProblem H) (t0 : ℝ) (x0 : H) (ht0 : 0 < t0)
    (X : ∀ a : {alpha : ℝ // 3 ≤ alpha},
      DinAvdTrajectory H P t0 (a : ℝ) (fun t => t / ((a : ℝ) + 1))
        (fun _ => 1) x0 0)
    (Y : SteepestDescentTrajectory H P x0) :
    let halpha : ∀ a : {alpha : ℝ // 3 ≤ alpha}, -1 < (a : ℝ) := fun a => by linarith only [a.property]
    let y : {alpha : ℝ // 3 ≤ alpha} → ℝ → H :=
      fun a s => (X a).trajectory.x (Real.sqrt (2 * ((a : ℝ) + 1) * s))
    let tilde : {alpha : ℝ // 3 ≤ alpha} → Set.Ici (0 : ℝ) → H :=
      fun a => constantExtension x0 t0 (a : ℝ) (y a) (halpha a)
    (∃ C : ℝ, 0 < C ∧ ∀ (a : {alpha : ℝ // 3 ≤ alpha}) (s : Set.Ici (0 : ℝ)),
      ‖tilde a s - Y.y (s : ℝ)‖ ≤ C / ((a : ℝ) + 1)) ∧
    TendstoUniformly tilde (fun s => Y.y (s : ℝ)) Filter.atTop  := by
  let ha : ∀ a : {alpha : ℝ // 3 ≤ alpha}, -1 < (a : ℝ) :=
    fun a => by linarith only [a.property]
  let y : {alpha : ℝ // 3 ≤ alpha} → ℝ → H :=
    fun a s => (X a).trajectory.x (Real.sqrt (2 * ((a : ℝ) + 1) * s))
  let tilde : {alpha : ℝ // 3 ≤ alpha} → Set.Ici (0 : ℝ) → H :=
    fun a => constantExtension x0 t0 (a : ℝ) (y a) (ha a)
  change (∃ C : ℝ, 0 < C ∧ ∀ a s, ‖tilde a s - Y.y (s : ℝ)‖ ≤ C / ((a : ℝ) + 1)) ∧
    TendstoUniformly tilde (fun s => Y.y (s : ℝ)) Filter.atTop
  have hthm := linear_time_hessian_rescaling_is_perturbed_sd P t0 x0 (0 : H) ht0 X Y
  dsimp only at hthm
  obtain ⟨C0, hC0, hcomp⟩ := hthm.2.2.2
  obtain ⟨M, hM, hdisp⟩ := steepest_descent_initial_displacement P x0 Y (t0 ^ 2 / 8) (by positivity)
  let D := C0 + ‖P.gradient x0‖ + M
  let C := 1 + (t0 ^ 2 / 2) * D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : ∀ a s, ‖tilde a s - Y.y (s : ℝ)‖ ≤ C / ((a : ℝ) + 1) := by
    intro a s
    let r := rescalingStart t0 (a : ℝ) (ha a)
    have hgeom := zero_velocity_start_bounds t0 (a : ℝ) ht0 a.property
    have hr : 0 < r := hgeom.1
    have hA : 0 < (a : ℝ) + 1 := by linarith only [a.property]
    have hlate : ∀ u : ℝ, r ≤ u → ‖y a u - Y.y u‖ ≤ D * r := by
      intro u hu
      have hb := hcomp a u hu
      have hp := zero_velocity_perturbation_bound t0 (a : ℝ) (P.gradient x0) ht0 a.property
      change _ ≤ r * ‖P.gradient x0‖ at hp
      have h := hb.trans (add_le_add (le_refl (C0 * r)) hp)
      calc
        _ ≤ C0 * r + r * ‖P.gradient x0‖ := h
        _ ≤ D * r := by dsimp [D]; nlinarith [mul_nonneg hM hr.le]
    have hnorm : ‖tilde a s - Y.y (s : ℝ)‖ ≤ D * r := by
      change ‖(if (s : ℝ) < r then x0 else y a s) - Y.y (s : ℝ)‖ ≤ D * r
      by_cases hs : (s : ℝ) < r
      · rw [if_pos hs, norm_sub_rev]
        have hd := hdisp (s : ℝ) ⟨s.property, hs.le.trans hgeom.2⟩
        calc
          _ ≤ M * (s : ℝ) := hd
          _ ≤ M * r := mul_le_mul_of_nonneg_left hs.le hM
          _ ≤ D * r := by
            apply mul_le_mul_of_nonneg_right _ hr.le
            dsimp [D]
            linarith [norm_nonneg (P.gradient x0)]
      · rw [if_neg hs]
        exact hlate s (le_of_not_gt hs)
    calc
      _ ≤ D * r := hnorm
      _ = ((t0 ^ 2 / 2) * D) / ((a : ℝ) + 1) := by
        dsimp [r, rescalingStart]
        field_simp
        <;> ring
      _ ≤ C / ((a : ℝ) + 1) := by
        apply div_le_div_of_nonneg_right _ hA.le
        dsimp [C]
        linarith
  refine ⟨⟨C, hC, hbound⟩, ?_⟩
  exact uniform_rate_implies_uniform_convergence tilde (fun s => Y.y (s : ℝ)) C hC.le hbound

end Attouch2024
