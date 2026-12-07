import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1

namespace AttouchComplexity

open Filter

private theorem position_bound_of_velocity_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (x v : ℝ -> H) {t0 t C : ℝ}
    (hx : ∀ s, t0 ≤ s -> HasDerivAt x (v s) s)
    (hv : ∀ s, t0 ≤ s -> DifferentiableAt ℝ v s) (ht : t0 ≤ t)
    (hC : ∀ s, s ∈ Set.Icc t0 t -> ‖v s‖ ≤ C) :
    ‖x t - x t0‖ ≤ (t - t0) * C := by
  have hvcont : ContinuousOn v (Set.uIcc t0 t) := by
    intro s hs
    have hsIcc : s ∈ Set.Icc t0 t := by
      simpa [Set.uIcc_of_le ht] using hs
    exact (hv s hsIcc.1).continuousAt.continuousWithinAt
  have hftc : ∫ s in t0..t, v s = x t - x t0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hx s ((by simpa [Set.uIcc_of_le ht] using hs : s ∈ Set.Icc t0 t)).1)
      hvcont.intervalIntegrable
  rw [← hftc]
  calc
    ‖∫ s in t0..t, v s‖ ≤ C * |t - t0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (by
        intro s hs
        have hsIcc : s ∈ Set.Icc t0 t := by
          simpa [Set.uIcc_of_le ht] using Set.uIoc_subset_uIcc hs
        exact hC s hsIcc)
    _ = (t - t0) * C := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht), mul_comm]

private theorem mechanical_energy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (alpha t0 : ℝ) (x v a : ℝ → H)
    (hgrad : ∀ y : H, HasFDerivAt P.f (innerSL ℝ (P.grad y)) y)
    (ht0pos : 0 < t0) (hx : ∀ t, t0 ≤ t → HasDerivAt x (v t) t)
    (hv : ∀ t, t0 ≤ t → HasDerivAt v (a t) t)
    (hode : ∀ t, t0 ≤ t → a t + (alpha / t) • v t + P.grad (x t) = 0)
    (t : ℝ) (ht : t0 ≤ t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ‖v s‖ ^ 2 + P.f (x s))
      (-(alpha / t) * ‖v t‖ ^ 2) t := by
  have htpos : 0 < t := lt_of_lt_of_le ht0pos ht
  have hpot : HasDerivAt (fun s => P.f (x s))
      (inner ℝ (P.grad (x t)) (v t)) t := by
    simpa only [innerSL_apply_apply] using (hgrad (x t)).comp_hasDerivAt t (hx t ht)
  have hkin := (hv t ht).norm_sq.const_mul (1 / 2 : ℝ)
  have hacc : a t = -((alpha / t) • v t) - P.grad (x t) := by
    calc
      a t = -((alpha / t) • v t + P.grad (x t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode t ht)
      _ = -((alpha / t) • v t) - P.grad (x t) := by module
  convert hkin.add hpot using 1
  rw [hacc]
  simp only [inner_sub_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (v t) (P.grad (x t))]
  ring

private theorem mechanical_energy_antitone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (alpha t0 : ℝ) (x v a : ℝ → H)
    (hgrad : ∀ y : H, HasFDerivAt P.f (innerSL ℝ (P.grad y)) y)
    (ht0pos : 0 < t0) (hx : ∀ t, t0 ≤ t → HasDerivAt x (v t) t)
    (hv : ∀ t, t0 ≤ t → HasDerivAt v (a t) t)
    (hode : ∀ t, t0 ≤ t → a t + (alpha / t) • v t + P.grad (x t) = 0)
    (halpha : 0 ≤ alpha) : ∀ ⦃s t⦄, t0 ≤ s → s ≤ t →
      (1 / 2 : ℝ) * ‖v t‖ ^ 2 + P.f (x t) ≤ (1 / 2 : ℝ) * ‖v s‖ ^ 2 + P.f (x s) := by
  let E : ℝ → ℝ := fun q => (1 / 2 : ℝ) * ‖v q‖ ^ 2 + P.f (x q)
  have hE : ∀ q, t0 ≤ q → HasDerivAt E (-(alpha / q) * ‖v q‖ ^ 2) q := by
    intro q hq
    exact mechanical_energy_hasDerivAt P alpha t0 x v a hgrad ht0pos hx hv hode q hq
  have hcont : ContinuousOn E (Set.Ici t0) := by
    intro q hq
    exact (hE q hq).continuousAt.continuousWithinAt
  have hanti : AntitoneOn E (Set.Ici t0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t0) hcont
    · intro q hq
      exact (hE q (interior_subset hq)).differentiableAt.differentiableWithinAt
    · intro q hq
      rw [(hE q (interior_subset hq)).deriv]
      have hqpos : 0 < q := lt_of_lt_of_le ht0pos (interior_subset hq)
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg halpha hqpos.le)) (sq_nonneg _)
  intro s t hs hst
  exact hanti hs (le_trans hs hst) hst

private theorem energy_velocity_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (hbelow : BddBelow (Set.range P.f))
    {alpha t0 : ℝ} (x v a : ℝ → H) (x0 x1 : H) (halpha : 3 ≤ alpha)
    (htraj : IsAVDTrajectory P alpha t0 x v a) (hx0 : x t0 = x0) (hv0 : v t0 = x1) :
    ∀ s, t0 ≤ s -> ‖v s‖ ≤ Real.sqrt
      (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2) := by
  rcases htraj with ⟨⟨hdiff, hgrad0⟩, ht0pos, hx, hv, hode⟩
  have hgrad : ∀ y : H, HasFDerivAt P.f (innerSL ℝ (P.grad y)) y := by
    intro y
    apply (hdiff y).hasFDerivAt.congr_fderiv
    ext w
    simpa [innerSL_apply_apply] using hgrad0 y w
  have hinf (y : H) : sInf (Set.range P.f) ≤ P.f y :=
    csInf_le hbelow ⟨y, rfl⟩
  have hrad : 0 ≤ 2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2 := by
    nlinarith [sub_nonneg.mpr (hinf x0), sq_nonneg ‖x1‖]
  intro s hs
  have hmono := mechanical_energy_antitone P alpha t0 x v a hgrad ht0pos hx hv hode
    (by linarith : 0 ≤ alpha) (s := t0) (t := s) le_rfl hs
  rw [hx0, hv0] at hmono
  have hpot : 0 ≤ P.f (x s) - sInf (Set.range P.f) := sub_nonneg.mpr (hinf (x s))
  have hsquare : ‖v s‖ ^ 2 ≤ 2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2 := by
    nlinarith
  have hsqroot := Real.sq_sqrt hrad
  nlinarith [sq_nonneg ‖v s‖, norm_nonneg (v s), Real.sqrt_nonneg
    (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2)]

/-- The integrating-factor derivative for an AVD velocity. -/
private theorem avd_weighted_velocity_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (alpha t0 : ℝ) (x v a : ℝ → H)
    (ht0pos : 0 < t0) (hv : ∀ s, t0 ≤ s → HasDerivAt v (a s) s)
    (hode : ∀ s, t0 ≤ s → a s + (alpha / s) • v s + P.grad (x s) = 0) :
    ∀ s, t0 ≤ s →
      HasDerivAt (fun q => q ^ alpha • v q) (-(s ^ alpha) • P.grad (x s)) s := by
  intro s hs
  have hspos : 0 < s := ht0pos.trans_le hs
  have hd := (Real.hasDerivAt_rpow_const (p := alpha) (Or.inl hspos.ne')).smul (hv s hs)
  have hpow : s ^ (alpha - 1) * s = s ^ alpha := by
    calc
      s ^ (alpha - 1) * s = s ^ (alpha - 1) * s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = s ^ ((alpha - 1) + 1) := (Real.rpow_add hspos _ _).symm
      _ = s ^ alpha := by congr 1 <;> ring
  have hcoeff : s ^ alpha • a s + (alpha * s ^ (alpha - 1)) • v s =
      -(s ^ alpha) • P.grad (x s) := by
    have hdiv : s ^ alpha * (alpha / s) = alpha * s ^ (alpha - 1) := by
      field_simp [hspos.ne']
      ring_nf
      rw [← hpow]
      ring_nf
    have hscaled := congrArg (fun z : H => s ^ alpha • z) (hode s hs)
    dsimp at hscaled
    change s ^ alpha • (a s + (alpha / s) • v s + P.grad (x s)) = s ^ alpha • (0 : H) at hscaled
    rw [smul_add, smul_add, smul_smul, hdiv, smul_zero] at hscaled
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left hscaled
  convert hd using 1
  exact hcoeff.symm

/-- Finite-interval integrating-factor identity for an AVD velocity. -/
private theorem avd_velocity_integrating_factor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : AVDProblem H) (alpha t0 : ℝ) (x v a : ℝ → H)
    (x1 : H) (ht0pos : 0 < t0) (hv : ∀ s, t0 ≤ s → HasDerivAt v (a s) s)
    (hode : ∀ s, t0 ≤ s → a s + (alpha / s) • v s + P.grad (x s) = 0)
    (hv0 : v t0 = x1) : ∀ t, t0 ≤ t →
      IntervalIntegrable (fun s => -(s ^ alpha) • P.grad (x s)) MeasureTheory.volume t0 t →
      v t = t ^ (-alpha) • (t0 ^ alpha • x1 +
        ∫ s in t0..t, -(s ^ alpha) • P.grad (x s)) := by
  intro t ht hint
  have htpos : 0 < t := ht0pos.trans_le ht
  have hftc : (∫ s in t0..t, -(s ^ alpha) • P.grad (x s)) =
      t ^ alpha • v t - t0 ^ alpha • v t0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
    · intro s hs'
      rw [Set.uIcc_of_le ht] at hs'
      exact avd_weighted_velocity_deriv P alpha t0 x v a ht0pos hv hode s hs'.1
    · exact hint
  rw [hftc, hv0]
  have hsum : t0 ^ alpha • x1 + (t ^ alpha • v t - t0 ^ alpha • x1) =
      t ^ alpha • v t := by abel
  rw [hsum, smul_smul]
  have hpow : t ^ (-alpha) * t ^ alpha = 1 := by
    rw [← Real.rpow_add htpos]
    norm_num
  rw [hpow, one_smul]

/-- A finite-interval velocity estimate obtained from the AVD integrating factor. -/
private theorem avd_velocity_bound_on_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : AVDProblem H) (alpha t0 T : ℝ)
    (x v a : ℝ → H) (x1 : H) (halpha : 3 ≤ alpha) (ht0pos : 0 < t0)
    (hv : ∀ s, t0 ≤ s → HasDerivAt v (a s) s)
    (hode : ∀ s, t0 ≤ s → a s + (alpha / s) • v s + P.grad (x s) = 0)
    (hv0 : v t0 = x1) (hgradcont : ContinuousOn (fun s => P.grad (x s)) (Set.Icc t0 T))
    (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ s ∈ Set.Icc t0 T, ‖P.grad (x s)‖ ≤ G) :
    ∀ t ∈ Set.Icc t0 T, ‖v t‖ ≤ (t0 / t) ^ alpha * ‖x1‖ + G * t / (alpha + 1) := by
  intro t ht
  have htpos : 0 < t := ht0pos.trans_le ht.1
  have hp : ContinuousOn (fun s : ℝ => s ^ alpha) (Set.Icc t0 t) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro s hs
    exact Or.inl (ne_of_gt (ht0pos.trans_le hs.1))
  have hFcont : ContinuousOn (fun s : ℝ => -(s ^ alpha) • P.grad (x s))
      (Set.Icc t0 t) := by
    exact hp.neg.smul (hgradcont.mono (Set.Icc_subset_Icc le_rfl ht.2))
  have hint : IntervalIntegrable (fun s : ℝ => -(s ^ alpha) • P.grad (x s))
      MeasureTheory.volume t0 t := hFcont.intervalIntegrable_of_Icc ht.1
  have hrepr := avd_velocity_integrating_factor P alpha t0 x v a x1 ht0pos hv hode hv0 t ht.1 hint
  rw [hrepr, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
  have hnormint : ‖∫ s in t0..t, -(s ^ alpha) • P.grad (x s)‖ ≤
      ∫ s in t0..t, s ^ alpha * ‖P.grad (x s)‖ := by
    calc
      ‖∫ s in t0..t, -(s ^ alpha) • P.grad (x s)‖ ≤
          ∫ s in t0..t, ‖-(s ^ alpha) • P.grad (x s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in t0..t, s ^ alpha * ‖P.grad (x s)‖ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le ht.1] at hs
        rw [norm_smul, norm_neg,
          Real.norm_of_nonneg (Real.rpow_nonneg (ht0pos.trans_le hs.1.le).le _)]
  have hpoint : ∫ s in t0..t, s ^ alpha * ‖P.grad (x s)‖ ≤
      ∫ s in t0..t, s ^ alpha * G := by
    apply intervalIntegral.integral_mono_on ht.1
    · exact (hp.mul (hgradcont.mono (Set.Icc_subset_Icc le_rfl ht.2)).norm).intervalIntegrable_of_Icc ht.1
    · have hconst : ContinuousOn (fun _ : ℝ => G) (Set.Icc t0 t) := continuousOn_const
      simpa [mul_comm] using (hconst.mul hp).intervalIntegrable_of_Icc ht.1
    intro s hs
    exact mul_le_mul_of_nonneg_left (hG s ⟨hs.1, le_trans hs.2 ht.2⟩)
      (Real.rpow_nonneg (ht0pos.trans_le hs.1).le _)
  have hrpowint : ∫ s in t0..t, s ^ alpha * G =
      G * ((t ^ (alpha + 1) - t0 ^ (alpha + 1)) / (alpha + 1)) := by
    rw [show (fun s : ℝ => s ^ alpha * G) = fun s => G * s ^ alpha by funext s; ring]
    rw [intervalIntegral.integral_const_mul]
    rw [integral_rpow (Or.inl (by linarith : -1 < alpha))]
  have htail : G * ((t ^ (alpha + 1) - t0 ^ (alpha + 1)) / (alpha + 1)) ≤
      G * t ^ (alpha + 1) / (alpha + 1) := by
    have hpow0 : 0 ≤ t0 ^ (alpha + 1) := Real.rpow_nonneg ht0pos.le _
    have hden : 0 < alpha + 1 := by linarith
    calc
      G * ((t ^ (alpha + 1) - t0 ^ (alpha + 1)) / (alpha + 1)) ≤
          G * (t ^ (alpha + 1) / (alpha + 1)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self _ hpow0) hden.le) hG0
      _ = G * t ^ (alpha + 1) / (alpha + 1) := by ring
  have hpow : t ^ (-alpha) * t ^ (alpha + 1) = t := by
    rw [← Real.rpow_add htpos]
    convert Real.rpow_one t using 1 <;> ring
  have hdivpow : t ^ (-alpha) * t0 ^ alpha = (t0 / t) ^ alpha := by
    rw [Real.div_rpow ht0pos.le htpos.le]
    rw [Real.rpow_neg htpos.le, div_eq_mul_inv]
    ring
  have hmain : ‖t0 ^ alpha • x1 + ∫ s in t0..t, -(s ^ alpha) • P.grad (x s)‖ ≤
      t0 ^ alpha * ‖x1‖ + G * t ^ (alpha + 1) / (alpha + 1) := by
    calc
      _ ≤ ‖t0 ^ alpha • x1‖ + ‖∫ s in t0..t, -(s ^ alpha) • P.grad (x s)‖ := norm_add_le _ _
      _ ≤ t0 ^ alpha * ‖x1‖ + ∫ s in t0..t, s ^ alpha * ‖P.grad (x s)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0pos.le _)]
        linarith
      _ ≤ _ := by linarith
  calc
    t ^ (-alpha) * ‖t0 ^ alpha • x1 + ∫ s in t0..t, -(s ^ alpha) • P.grad (x s)‖ ≤
        t ^ (-alpha) * (t0 ^ alpha * ‖x1‖ + G * t ^ (alpha + 1) / (alpha + 1)) :=
      mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg htpos.le _)
    _ = (t0 / t) ^ alpha * ‖x1‖ + G * t / (alpha + 1) := by
      rw [mul_add]
      conv_lhs => rw [show t ^ (-alpha) * (t0 ^ alpha * ‖x1‖) =
        (t ^ (-alpha) * t0 ^ alpha) * ‖x1‖ by ring, hdivpow]
      rw [show t ^ (-alpha) * (G * t ^ (alpha + 1) / (alpha + 1)) =
        G * (t ^ (-alpha) * t ^ (alpha + 1)) / (alpha + 1) by ring, hpow]

/-- A locally Lipschitz gradient is continuous along a curve whose range stays in the ball. -/
private theorem continuousOn_grad_comp_of_lipschitz {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (grad : H → H) (x : ℝ → H) (r L : ℝ) (S : Set ℝ)
    (hL0 : 0 ≤ L) (hL : ∀ u w : H, ‖u‖ ≤ r → ‖w‖ ≤ r →
      ‖grad u - grad w‖ ≤ L * ‖u - w‖)
    (hx : ContinuousOn x S) (hrange : ∀ s ∈ S, ‖x s‖ ≤ r) :
    ContinuousOn (fun s => grad (x s)) S := by
  let K : NNReal := ⟨L, hL0⟩
  have hLip : LipschitzOnWith K grad (Metric.closedBall (0 : H) r) := by
    intro u hu w hw
    rw [edist_dist, edist_dist]
    rw [ENNReal.coe_nnreal_eq]
    rw [← ENNReal.ofReal_mul NNReal.zero_le_coe]
    apply ENNReal.ofReal_le_ofReal
    simpa [K, dist_eq_norm] using hL u w (by simpa [dist_zero_right] using hu)
      (by simpa [dist_zero_right] using hw)
  exact hLip.continuousOn.comp' hx (by
    intro s hs
    simpa [Metric.mem_closedBall, dist_zero_right] using hrange s hs)

/-- Proposition 1: large damping freezes AVD trajectories on bounded intervals. -/
theorem avd_trajectories_tend_to_initial_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : AVDProblem H)
    (hbelow : BddBelow (Set.range P.f)) (t0 : ℝ) (x0 x1 : H)
    (x v a : ℝ → ℝ → H)
    (hgrad_lipschitz : ∀ r : ℝ, 0 ≤ r → ∃ L : ℝ, 0 ≤ L ∧ ∀ u w : H,
      ‖u‖ ≤ r → ‖w‖ ≤ r → ‖P.grad u - P.grad w‖ ≤ L * ‖u - w‖)
    (hsol : ∀ α, 3 ≤ α → IsAVDTrajectory P α t0 (x α) (v α) (a α) ∧
      x α t0 = x0 ∧ v α t0 = x1) :
    (∀ t, t0 ≤ t → Tendsto (fun α : ℝ => x α t) atTop (nhds x0)) ∧
    ∀ T, t0 < T → ∃ Lr : ℝ, 0 ≤ Lr ∧
      (∀ u w : H,
        ‖u‖ ≤ ‖x0‖ + T * Real.sqrt
          (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2) →
        ‖w‖ ≤ ‖x0‖ + T * Real.sqrt
          (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2) →
        ‖P.grad u - P.grad w‖ ≤ Lr * ‖u - w‖) ∧
      ∀ α, 3 ≤ α → ∀ t ∈ Set.Icc t0 T,
        ‖x α t - x0‖ ≤
          (t0 * ‖x1‖ + T ^ 2 *
            (‖P.grad x0‖ + Lr * T * Real.sqrt
              (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2))) / (α - 1) := by
  rcases hsol 3 (by norm_num) with ⟨htrajectory, hx_init, hv_init⟩
  have hC := energy_velocity_bound P hbelow (x 3) (v 3) (a 3) x0 x1
    (by norm_num : 3 ≤ (3 : ℝ)) htrajectory hx_init hv_init
  have huniform : ∀ T, t0 < T → ∃ Lr : ℝ, 0 ≤ Lr ∧
      (∀ u w : H,
        ‖u‖ ≤ ‖x0‖ + T * Real.sqrt
          (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2) →
        ‖w‖ ≤ ‖x0‖ + T * Real.sqrt
          (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2) →
        ‖P.grad u - P.grad w‖ ≤ Lr * ‖u - w‖) ∧
      ∀ α, 3 ≤ α → ∀ t ∈ Set.Icc t0 T,
        ‖x α t - x0‖ ≤
          (t0 * ‖x1‖ + T ^ 2 *
            (‖P.grad x0‖ + Lr * T * Real.sqrt
              (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2))) / (α - 1) := by
    intro T hT
    rcases hgrad_lipschitz (‖x0‖ + T * Real.sqrt
        (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2)) (by
          rcases htrajectory with ⟨_, ht0, _, _, _⟩
          have hTpos : 0 < T := lt_trans ht0 hT
          exact add_nonneg (norm_nonneg _) (mul_nonneg hTpos.le (Real.sqrt_nonneg _)))
        with ⟨Lr, hLr0, hLr⟩
    refine ⟨Lr, hLr0, hLr, ?_⟩
    intro alpha halpha t ht
    rcases hsol alpha halpha with ⟨htraj, hx0, hv0⟩
    rcases htraj with ⟨⟨hdiff, hgrad⟩, ht0pos, hxderiv, hvderiv, hode⟩
    let C := Real.sqrt (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2)
    have hC0 : 0 ≤ C := Real.sqrt_nonneg _
    have hvel : ∀ s, t0 ≤ s → ‖v alpha s‖ ≤ C := by
      simpa [C] using energy_velocity_bound P hbelow (x alpha) (v alpha) (a alpha)
        x0 x1 halpha ⟨⟨hdiff, hgrad⟩, ht0pos, hxderiv, hvderiv, hode⟩ hx0 hv0
    have hposition : ∀ s ∈ Set.Icc t0 T, ‖x alpha s - x0‖ ≤ T * C := by
      intro s hs
      have hbase : ‖x alpha s - x alpha t0‖ ≤ (s - t0) * C :=
        position_bound_of_velocity_bound (x alpha) (v alpha) hxderiv
          (fun q hq => (hvderiv q hq).differentiableAt) hs.1
          (fun q hq => hvel q hq.1)
      rw [hx0] at hbase
      have hsub : s - t0 ≤ T := by linarith [hs.2, ht0pos]
      exact hbase.trans (mul_le_mul_of_nonneg_right hsub hC0)
    have hball : ∀ s ∈ Set.Icc t0 T, ‖x alpha s‖ ≤ ‖x0‖ + T * C := by
      intro s hs
      calc
        ‖x alpha s‖ = ‖x0 + (x alpha s - x0)‖ := by congr 1 <;> module
        _ ≤ ‖x0‖ + ‖x alpha s - x0‖ := norm_add_le _ _
        _ ≤ ‖x0‖ + T * C := by linarith [hposition s hs]
    have hxcont : ContinuousOn (x alpha) (Set.Icc t0 T) := by
      intro s hs
      exact (hxderiv s hs.1).continuousAt.continuousWithinAt
    have hgradcont : ContinuousOn (fun s => P.grad (x alpha s)) (Set.Icc t0 T) :=
      continuousOn_grad_comp_of_lipschitz P.grad (x alpha) (‖x0‖ + T * C) Lr
        (Set.Icc t0 T) hLr0 hLr hxcont hball
    let G := ‖P.grad x0‖ + Lr * T * C
    have hG0 : 0 ≤ G := by
      have hT0 : 0 ≤ T := le_trans ht0pos.le hT.le
      dsimp [G]
      positivity
    have hG : ∀ s ∈ Set.Icc t0 T, ‖P.grad (x alpha s)‖ ≤ G := by
      intro s hs
      have hdiffbound : ‖P.grad (x alpha s) - P.grad x0‖ ≤
          Lr * ‖x alpha s - x0‖ := hLr _ _ (hball s hs) (by
            simpa [C] using (show ‖x0‖ ≤ ‖x0‖ + T * C by
              have hT0 : 0 ≤ T := le_trans ht0pos.le hT.le
              exact le_add_of_nonneg_right (mul_nonneg hT0 hC0)))
      calc
        ‖P.grad (x alpha s)‖ = ‖P.grad x0 + (P.grad (x alpha s) - P.grad x0)‖ := by
          congr 1 <;> module
        _ ≤ ‖P.grad x0‖ + ‖P.grad (x alpha s) - P.grad x0‖ := norm_add_le _ _
        _ ≤ ‖P.grad x0‖ + Lr * ‖x alpha s - x0‖ := by linarith
        _ ≤ G := by
          dsimp [G]
          simpa [mul_assoc] using add_le_add_left
            (mul_le_mul_of_nonneg_left (hposition s hs) hLr0) ‖P.grad x0‖
    have hvel_fine := avd_velocity_bound_on_interval P alpha t0 T (x alpha)
      (v alpha) (a alpha) x1 halpha ht0pos hvderiv hode hv0 hgradcont G hG0 hG
    have hvcont : ContinuousOn (v alpha) (Set.Icc t0 t) := by
      intro s hs
      exact (hvderiv s hs.1).continuousAt.continuousWithinAt
    have hftc : ∫ s in t0..t, v alpha s = x alpha t - x alpha t0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        exact hxderiv s hs.1
      · exact hvcont.intervalIntegrable_of_Icc ht.1
    rw [← hx0, ← hftc]
    have hmajor_cont : ContinuousOn (fun s : ℝ =>
        (t0 / s) ^ alpha * ‖x1‖ + G * s / (alpha + 1)) (Set.Icc t0 t) := by
      have hquot : ContinuousOn (fun s : ℝ => t0 / s) (Set.Icc t0 t) := by
        apply continuousOn_const.div continuousOn_id
        intro s hs
        exact ne_of_gt (ht0pos.trans_le hs.1)
      have hdencont : ContinuousOn (fun _ : ℝ => alpha + 1) (Set.Icc t0 t) := continuousOn_const
      have hlin : ContinuousOn (fun s : ℝ => G * s / (alpha + 1)) (Set.Icc t0 t) := by
        exact (continuousOn_const.mul continuousOn_id).div hdencont (by
          intro s hs hzero
          linarith [halpha])
      exact ((hquot.rpow_const fun _ _ => Or.inr (le_trans (by norm_num) halpha)).mul continuousOn_const).add hlin
    have hmajor_int : IntervalIntegrable (fun s : ℝ =>
        (t0 / s) ^ alpha * ‖x1‖ + G * s / (alpha + 1)) MeasureTheory.volume t0 t :=
      hmajor_cont.intervalIntegrable_of_Icc ht.1
    have hnorm : ‖∫ s in t0..t, v alpha s‖ ≤
        ∫ s in t0..t, (t0 / s) ^ alpha * ‖x1‖ + G * s / (alpha + 1) := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht.1
      · filter_upwards with s hs
        exact hvel_fine s ⟨hs.1.le, le_trans hs.2 ht.2⟩
      · exact hmajor_int
    calc
      ‖∫ s in t0..t, v alpha s‖ ≤
          ∫ s in t0..t, (t0 / s) ^ alpha * ‖x1‖ + G * s / (alpha + 1) := hnorm
      _ ≤ (t0 * ‖x1‖ + T ^ 2 * G) / (alpha - 1) := by
        have hq_cont : ContinuousOn (fun s : ℝ => (t0 / s) ^ alpha * ‖x1‖)
            (Set.Icc t0 t) := by
          have hquot : ContinuousOn (fun s : ℝ => t0 / s) (Set.Icc t0 t) := by
            apply continuousOn_const.div continuousOn_id
            intro s hs
            exact ne_of_gt (ht0pos.trans_le hs.1)
          exact hquot.rpow_const (fun _ _ => Or.inr (le_trans (by norm_num) halpha)) |>.mul continuousOn_const
        have hq_int : IntervalIntegrable (fun s : ℝ => (t0 / s) ^ alpha * ‖x1‖)
            MeasureTheory.volume t0 t := hq_cont.intervalIntegrable_of_Icc ht.1
        have hlin : ContinuousOn (fun s : ℝ => G * s / (alpha + 1))
            (Set.Icc t0 t) := by
          exact (continuousOn_const.mul continuousOn_id).div continuousOn_const (by
            intro s _ hzero
            linarith [halpha])
        have hlin_int : IntervalIntegrable (fun s : ℝ => G * s / (alpha + 1))
            MeasureTheory.volume t0 t := hlin.intervalIntegrable_of_Icc ht.1
        rw [intervalIntegral.integral_add hq_int hlin_int]
        have hnegexp : -alpha < -1 := by linarith
        have htail0 : MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-alpha)) (Set.Ioi t0) :=
          integrableOn_Ioi_rpow_of_lt hnegexp ht0pos
        have htailt_nonneg : 0 ≤ ∫ s in Set.Ioi t, s ^ (-alpha) := by
          apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
          intro s hs
          exact Real.rpow_nonneg (le_trans ht0pos.le (lt_of_le_of_lt ht.1 hs).le) _
        have htail_split := intervalIntegral.integral_Ioi_sub_Ioi htail0 ht.1
        have hpow_le_tail : (∫ s in t0..t, s ^ (-alpha)) ≤ ∫ s in Set.Ioi t0, s ^ (-alpha) := by
          rw [← htail_split]
          linarith
        have htail_eval : (∫ s in Set.Ioi t0, s ^ (-alpha)) =
            -t0 ^ ((-alpha) + 1) / ((-alpha) + 1) :=
          integral_Ioi_rpow_of_lt hnegexp ht0pos
        have ht0pow : 0 ≤ t0 ^ alpha := Real.rpow_nonneg ht0pos.le _
        have hnormx1 : 0 ≤ ‖x1‖ := norm_nonneg _
        have hden : 0 < alpha - 1 := by linarith
        have hq_eq : (∫ s in t0..t, (t0 / s) ^ alpha * ‖x1‖) =
            (t0 ^ alpha * ‖x1‖) * ∫ s in t0..t, s ^ (-alpha) := by
          calc
            (∫ s in t0..t, (t0 / s) ^ alpha * ‖x1‖) =
                ∫ s in t0..t, (t0 ^ alpha * ‖x1‖) * s ^ (-alpha) := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards with s hs
              rw [Set.uIoc_of_le ht.1] at hs
              have hs' : s ∈ Set.Icc t0 t := ⟨hs.1.le, hs.2⟩
              have hspos : 0 < s := ht0pos.trans_le hs'.1
              rw [Real.div_rpow ht0pos.le hspos.le, Real.rpow_neg hspos.le, div_eq_mul_inv]
              ring
            _ = (t0 ^ alpha * ‖x1‖) * ∫ s in t0..t, s ^ (-alpha) := by
              rw [intervalIntegral.integral_const_mul]
        have hcombine : t0 ^ alpha * t0 ^ ((-alpha) + 1) = t0 := by
          rw [← Real.rpow_add ht0pos]
          convert Real.rpow_one t0 using 1 <;> ring
        have hq_bound : (∫ s in t0..t, (t0 / s) ^ alpha * ‖x1‖) ≤
            t0 * ‖x1‖ / (alpha - 1) := by
          rw [hq_eq]
          calc
            (t0 ^ alpha * ‖x1‖) * ∫ s in t0..t, s ^ (-alpha) ≤
                (t0 ^ alpha * ‖x1‖) * ∫ s in Set.Ioi t0, s ^ (-alpha) :=
              mul_le_mul_of_nonneg_left hpow_le_tail (mul_nonneg ht0pow hnormx1)
            _ = t0 * ‖x1‖ / (alpha - 1) := by
              rw [htail_eval]
              have hnegden : -alpha + 1 = -(alpha - 1) := by ring
              have hcombine' : t0 ^ alpha * t0 ^ (-(alpha - 1)) = t0 := by
                convert hcombine using 1 <;> ring
              rw [hnegden]
              field_simp [hden.ne']
              calc
                t0 ^ alpha * ‖x1‖ * t0 ^ (-(alpha - 1)) =
                    (t0 ^ alpha * t0 ^ (-(alpha - 1))) * ‖x1‖ := by ring
                _ = ‖x1‖ * t0 := by rw [hcombine']; ring
        have hdenplus : 0 < alpha + 1 := by linarith
        have hTnonneg : 0 ≤ T := le_trans ht0pos.le hT.le
        have htnonneg : 0 ≤ t := le_trans ht0pos.le ht.1
        have hsq : t ^ 2 - t0 ^ 2 ≤ T ^ 2 := by
          have htT : t ≤ T := ht.2
          have hsq' : t ^ 2 ≤ T ^ 2 := by nlinarith
          nlinarith [sq_nonneg t0]
        have hlin_eq : (∫ s in t0..t, G * s / (alpha + 1)) =
            (G / (alpha + 1)) * ((t ^ 2 - t0 ^ 2) / 2) := by
          have heq : (fun s : ℝ => G * s / (alpha + 1)) = fun s => (G / (alpha + 1)) * s := by
            funext s
            ring
          rw [heq, intervalIntegral.integral_const_mul, integral_id]
        have hcoef : G / (2 * (alpha + 1)) ≤ G / (alpha - 1) := by
          field_simp [hden.ne', hdenplus.ne']
          nlinarith [hG0]
        have hell_bound : (∫ s in t0..t, G * s / (alpha + 1)) ≤
            T ^ 2 * G / (alpha - 1) := by
          rw [hlin_eq]
          have hsq0 : 0 ≤ T ^ 2 := sq_nonneg _
          calc
            (G / (alpha + 1)) * ((t ^ 2 - t0 ^ 2) / 2) =
                (G / (2 * (alpha + 1))) * (t ^ 2 - t0 ^ 2) := by
              field_simp [hdenplus.ne']
            _ ≤ (G / (2 * (alpha + 1))) * T ^ 2 := by
              apply mul_le_mul_of_nonneg_left hsq
              exact div_nonneg hG0 (by positivity)
            _ ≤ (G / (alpha - 1)) * T ^ 2 := by
              exact mul_le_mul_of_nonneg_right hcoef hsq0
            _ = T ^ 2 * G / (alpha - 1) := by ring
        calc
          (∫ s in t0..t, (t0 / s) ^ alpha * ‖x1‖) +
              ∫ s in t0..t, G * s / (alpha + 1) ≤
              t0 * ‖x1‖ / (alpha - 1) + T ^ 2 * G / (alpha - 1) :=
            add_le_add hq_bound hell_bound
          _ = (t0 * ‖x1‖ + T ^ 2 * G) / (alpha - 1) := by ring
      _ = _ := by simp only [G, C, hx0]
  constructor
  · intro t ht
    rcases htrajectory with ⟨_, ht0pos, _, _, _⟩
    rcases huniform (t + 1) (by linarith) with ⟨Lr, hLr0, hLr, hbound⟩
    let M : ℝ := t0 * ‖x1‖ + (t + 1) ^ 2 *
      (‖P.grad x0‖ + Lr * (t + 1) *
        Real.sqrt (2 * (P.f x0 - sInf (Set.range P.f)) + ‖x1‖ ^ 2))
    have hM0 : 0 ≤ M := by
      dsimp [M]
      have ht1 : 0 ≤ t + 1 := by linarith
      positivity
    apply Metric.tendsto_atTop.2
    intro eps heps
    refine ⟨max 3 (M / eps + 2), ?_⟩
    intro alpha halpha
    have halpha3 : 3 ≤ alpha := le_trans (le_max_left _ _) halpha
    have halpha1 : 0 < alpha - 1 := by linarith
    have htime : t ∈ Set.Icc t0 (t + 1) := ⟨ht, by linarith⟩
    have hest := hbound alpha halpha3 t htime
    have hsmall : M / (alpha - 1) < eps := by
      have halphaM : M / eps + 2 ≤ alpha := le_trans (le_max_right _ _) halpha
      have hratio : M / eps < alpha - 1 := by linarith
      have hproduct : M < (alpha - 1) * eps := (div_lt_iff₀ heps).mp hratio
      apply (div_lt_iff₀ halpha1).mpr
      nlinarith
    simpa only [dist_eq_norm] using hest.trans_lt (by simpa [M] using hsmall)
  · exact huniform

end AttouchComplexity
