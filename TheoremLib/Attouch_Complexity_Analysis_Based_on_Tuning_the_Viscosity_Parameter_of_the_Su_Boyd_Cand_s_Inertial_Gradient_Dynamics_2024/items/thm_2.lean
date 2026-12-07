import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.thm_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_thm_2

namespace AttouchComplexity

set_option maxHeartbeats 1500000

/-- The explicit right-hand side in the comparison estimate (25). -/
noncomputable def rescaledComparisonBound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (P : AVDProblem H) (x0 x1 : H) (t0 α s : ℝ) : ℝ :=
  let C := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
  4 * Real.sqrt (2 * C * s) / (α + 1) +
    4 * Real.sqrt (3 * C * s / (α + 1)) +
    t0 / Real.sqrt (α + 1) * Real.sqrt
      (P.f x0 - sInf (Set.range P.f) +
        2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) *
          Real.sqrt (P.f x0 - sInf (Set.range P.f)))

/-- Differential identity behind the energy estimate used in Theorem 3. -/
private theorem thm2_rescaled_energy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ) (Y W Q : ℝ → H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hY : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → HasDerivAt Y (W s) s)
    (hW : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → HasDerivAt W (Q s) s)
    (hode : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s →
      (2 * s / (α + 1)) • Q s + W s + P.grad (Y s) = 0)
    (hα : α + 1 ≠ 0) {s : ℝ} (hs : t0 ^ 2 / (2 * (α + 1)) ≤ s) :
    HasDerivAt (fun u => u / (α + 1) * ‖W u‖ ^ 2 + P.f (Y u))
      (-(α / (α + 1)) * ‖W s‖ ^ 2) s := by
  have hpot : HasDerivAt (fun u => P.f (Y u))
      (inner ℝ (P.grad (Y s)) (W s)) s := by
    simpa only [innerSL_apply_apply] using (hgrad (Y s)).comp_hasDerivAt s (hY s hs)
  have hkin := ((hasDerivAt_id s).div_const (α + 1)).mul ((hW s hs).norm_sq)
  have hacc : (2 * s / (α + 1)) • Q s = -W s - P.grad (Y s) := by
    calc
      (2 * s / (α + 1)) • Q s = -(W s + P.grad (Y s)) := by
        apply eq_neg_of_add_eq_zero_left
        calc
          (2 * s / (α + 1)) • Q s + (W s + P.grad (Y s)) =
              (2 * s / (α + 1)) • Q s + W s + P.grad (Y s) := by abel
          _ = 0 := hode s hs
      _ = -W s - P.grad (Y s) := by module
  have hkin' : HasDerivAt (fun u => u / (α + 1) * ‖W u‖ ^ 2)
      (1 / (α + 1) * ‖W s‖ ^ 2 + s / (α + 1) * (2 * inner ℝ (W s) (Q s))) s := by
    convert hkin using 1 <;> ring
  have hinner : 2 * s / (α + 1) * inner ℝ (W s) (Q s) =
      -‖W s‖ ^ 2 - inner ℝ (W s) (P.grad (Y s)) := by
    rw [← inner_smul_right, hacc]
    simp only [inner_neg_right, inner_sub_right, real_inner_self_eq_norm_sq]
  convert hkin'.add hpot using 1
  rw [show s / (α + 1) * (2 * inner ℝ (W s) (Q s)) =
      2 * s / (α + 1) * inner ℝ (W s) (Q s) by ring, hinner]
  rw [real_inner_comm (P.grad (Y s)) (W s)]
  field_simp [hα]
  ring

/-- The finite-interval energy identity for a rescaled AVD trajectory. -/
private theorem thm2_rescaled_energy_interval_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ) (Y W Q : ℝ → H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hY : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hW : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt W (Q u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u →
      (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hα : α + 1 ≠ 0) {s : ℝ} (hs : t0 ^ 2 / (2 * (α + 1)) ≤ s) :
    s / (α + 1) * ‖W s‖ ^ 2 + P.f (Y s) +
        (α / (α + 1)) * ∫ u in t0 ^ 2 / (2 * (α + 1))..s, ‖W u‖ ^ 2 =
      (t0 ^ 2 / (2 * (α + 1))) / (α + 1) *
          ‖W (t0 ^ 2 / (2 * (α + 1)))‖ ^ 2 +
        P.f (Y (t0 ^ 2 / (2 * (α + 1)))) := by
  let s0 : ℝ := t0 ^ 2 / (2 * (α + 1))
  let E : ℝ → ℝ := fun u => u / (α + 1) * ‖W u‖ ^ 2 + P.f (Y u)
  have hE : ∀ u, s0 ≤ u → HasDerivAt E (-(α / (α + 1)) * ‖W u‖ ^ 2) u := by
    intro u hu
    exact thm2_rescaled_energy_hasDerivAt P α t0 Y W Q hgrad hY hW hode hα hu
  have hWcont : ContinuousOn W (Set.Icc s0 s) := by
    intro u hu
    exact (hW u hu.1).continuousAt.continuousWithinAt
  have hWint : IntervalIntegrable (fun u : ℝ => ‖W u‖ ^ 2)
      MeasureTheory.volume s0 s :=
    (hWcont.norm.pow 2).intervalIntegrable_of_Icc hs
  have hftc : ∫ u in s0..s, -(α / (α + 1)) * ‖W u‖ ^ 2 = E s - E s0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hs] at hu
        exact hE u hu.1) (by simpa only [neg_mul] using hWint.const_mul (-(α / (α + 1))))
  rw [show (fun u : ℝ => -(α / (α + 1)) * ‖W u‖ ^ 2) =
      fun u => -(α / (α + 1) * ‖W u‖ ^ 2) by funext u; ring,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  dsimp [E, s0] at hftc ⊢
  linarith

/-- The rescaled AVD energy bound needed by the comparison argument. -/
private theorem thm2_rescaled_energy_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ)
    (Y W Q : ℝ → H) (x0 x1 : H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hY : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hW : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt W (Q u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u →
      (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hbelow : BddBelow (Set.range P.f)) (ht0 : 0 < t0) (hα : 1 < α)
    (hY0 : Y (t0 ^ 2 / (2 * (α + 1))) = x0)
    (hW0 : W (t0 ^ 2 / (2 * (α + 1))) = ((α + 1) / t0) • x1)
    {s : ℝ} (hs : t0 ^ 2 / (2 * (α + 1)) ≤ s) :
    s / (α + 1) * ‖W s‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ u in t0 ^ 2 / (2 * (α + 1))..s, ‖W u‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f) := by
  let s0 : ℝ := t0 ^ 2 / (2 * (α + 1))
  have hαpos : 0 < α + 1 := by linarith
  have hαne : α + 1 ≠ 0 := ne_of_gt hαpos
  have hs0pos : 0 < s0 := by dsimp [s0]; positivity
  have hspos : 0 < s := hs0pos.trans_le hs
  have hidentity := thm2_rescaled_energy_interval_identity P α t0 Y W Q hgrad hY hW hode hαne hs
  have hfloor : sInf (Set.range P.f) ≤ P.f (Y s) := csInf_le hbelow ⟨Y s, rfl⟩
  have hintegral : 0 ≤ ∫ u in s0..s, ‖W u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hs (fun u _ => sq_nonneg ‖W u‖)
  have hcoef : (1 / 2 : ℝ) ≤ α / (α + 1) := by
    apply (le_div_iff₀ hαpos).mpr
    nlinarith
  have hweighted : (1 / 2 : ℝ) * ∫ u in s0..s, ‖W u‖ ^ 2 ≤
      (α / (α + 1)) * ∫ u in s0..s, ‖W u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoef hintegral
  have hinitial : s0 / (α + 1) * ‖((α + 1) / t0) • x1‖ ^ 2 =
      (1 / 2 : ℝ) * ‖x1‖ ^ 2 := by
    rw [norm_smul]
    have ht0ne : t0 ≠ 0 := ne_of_gt ht0
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hαpos.le ht0.le)]
    dsimp [s0]
    field_simp [ht0ne, hαne]
  rw [hY0, hW0, hinitial] at hidentity
  dsimp only [s0] at hintegral hweighted ⊢
  have hkin : 0 ≤ s / (α + 1) * ‖W s‖ ^ 2 := by positivity
  linarith

/-- Finite-interval form of the rescaled equation with trajectory-local gradient continuity. -/
private theorem thm2_rescaled_integral_residual_on {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (α t0 : ℝ) (Y W Q : ℝ → H) {r s : ℝ}
    (hgradY : ContinuousOn (fun u => P.grad (Y u)) (Set.Icc r s))
    (hY : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hW : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt W (Q u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u →
      (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hα : α + 1 ≠ 0) (hr : t0 ^ 2 / (2 * (α + 1)) ≤ r) (hrs : r ≤ s) :
    Y s - Y r + ∫ u in r..s, P.grad (Y u) =
      (2 / (α + 1)) • ((∫ u in r..s, W u) - s • W s + r • W r) := by
  have hWcont : ContinuousOn W (Set.Icc r s) := by
    intro u hu
    exact (hW u (le_trans hr hu.1)).continuousAt.continuousWithinAt
  have hYint : IntervalIntegrable W MeasureTheory.volume r s :=
    hWcont.intervalIntegrable_of_Icc hrs
  have hGint : IntervalIntegrable (fun u => P.grad (Y u)) MeasureTheory.volume r s :=
    hgradY.intervalIntegrable_of_Icc hrs
  have hscaled : ∀ u, r ≤ u → HasDerivAt
      (fun z : ℝ => (2 * z / (α + 1)) • W z)
      ((2 / (α + 1)) • W u + (2 * u / (α + 1)) • Q u) u := by
    intro u hu
    have hc : HasDerivAt (fun z : ℝ => 2 * z / (α + 1)) (2 / (α + 1)) u := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (hasDerivAt_id u).const_mul (2 / (α + 1))
    simpa only [add_comm] using hc.smul (hW u (le_trans hr hu))
  have hscaled' : ∀ u, r ≤ u → HasDerivAt
      (fun z : ℝ => (2 * z / (α + 1)) • W z)
      ((2 / (α + 1)) • W u - W u - P.grad (Y u)) u := by
    intro u hu
    have huode := hode u (le_trans hr hu)
    convert hscaled u hu using 1
    have hacc : (2 * u / (α + 1)) • Q u = -W u - P.grad (Y u) := by
      calc
        (2 * u / (α + 1)) • Q u = -(W u + P.grad (Y u)) :=
          eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using huode)
        _ = -W u - P.grad (Y u) := by module
    rw [hacc]
    module
  have hScont : ContinuousOn
      (fun z : ℝ => (2 / (α + 1)) • W z - W z - P.grad (Y z)) (Set.Icc r s) :=
    ((hWcont.const_smul (2 / (α + 1))).sub hWcont).sub hgradY
  have hSint : IntervalIntegrable
      (fun z : ℝ => (2 / (α + 1)) • W z - W z - P.grad (Y z))
      MeasureTheory.volume r s := hScont.intervalIntegrable_of_Icc hrs
  have hYftc : ∫ u in r..s, W u = Y s - Y r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        have humem : u ∈ Set.Icc r s := by simpa [Set.uIcc_of_le hrs] using hu
        exact hY u (le_trans hr humem.1)) hYint
  have hSftc : ∫ u in r..s,
      ((2 / (α + 1)) • W u - W u - P.grad (Y u)) =
      (2 * s / (α + 1)) • W s - (2 * r / (α + 1)) • W r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        have humem : u ∈ Set.Icc r s := by simpa [Set.uIcc_of_le hrs] using hu
        exact hscaled' u humem.1) hSint
  have hCWint : IntervalIntegrable (fun u => (2 / (α + 1)) • W u)
      MeasureTheory.volume r s :=
    (hWcont.const_smul (2 / (α + 1))).intervalIntegrable_of_Icc hrs
  have hCWsub : IntervalIntegrable (fun u => (2 / (α + 1)) • W u - W u)
      MeasureTheory.volume r s := hCWint.sub hYint
  rw [intervalIntegral.integral_sub hCWsub hGint,
    intervalIntegral.integral_sub hCWint hYint,
    intervalIntegral.integral_smul, hYftc] at hSftc
  have hSftc' : (2 / (α + 1)) • (Y s - Y r) - (Y s - Y r) -
      ∫ u in r..s, P.grad (Y u) =
      (2 / (α + 1)) • (s • W s) - (2 / (α + 1)) • (r • W r) := by
    convert hSftc using 1 <;> simp only [div_eq_mul_inv] <;> module
  calc
    Y s - Y r + ∫ u in r..s, P.grad (Y u) =
        (2 / (α + 1)) • (Y s - Y r) -
          ((2 / (α + 1)) • (Y s - Y r) - (Y s - Y r) -
            ∫ u in r..s, P.grad (Y u)) := by module
    _ = (2 / (α + 1)) • (Y s - Y r) -
          ((2 / (α + 1)) • (s • W s) - (2 / (α + 1)) • (r • W r)) := by rw [hSftc']
    _ = (2 / (α + 1)) • (Y s - Y r - s • W s + r • W r) := by module
    _ = (2 / (α + 1)) • ((∫ u in r..s, W u) - s • W s + r • W r) := by rw [← hYftc]

private theorem thm2_flow_energy_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (x0 : H)
    (y vy : ℝ → H) (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hy0 : y 0 = x0) (hy : ∀ u, 0 ≤ u → HasDerivAt y (vy u) u)
    (hyode : ∀ u, 0 ≤ u → vy u + P.grad (y u) = 0)
    (hvy_cont : ContinuousOn vy (Set.Ici 0)) {q : ℝ} (hq : 0 ≤ q) :
    ∫ u in 0..q, ‖vy u‖ ^ 2 = P.f x0 - P.f (y q) := by
  have hderiv : ∀ u, 0 ≤ u → HasDerivAt (P.f ∘ y) (-‖vy u‖ ^ 2) u := by
    intro u hu
    have hchain : HasDerivAt (P.f ∘ y) (inner ℝ (P.grad (y u)) (vy u)) u := by
      simpa only [innerSL_apply_apply] using (hgrad (y u)).comp_hasDerivAt u (hy u hu)
    have hvel : vy u = -P.grad (y u) := eq_neg_of_add_eq_zero_left (hyode u hu)
    rw [hvel] at hchain
    rw [hvel]
    simpa only [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] using hchain
  have hint : IntervalIntegrable (fun u : ℝ => ‖vy u‖ ^ 2) MeasureTheory.volume 0 q :=
    ((hvy_cont.mono Set.Icc_subset_Ici_self).norm.pow 2).intervalIntegrable_of_Icc hq
  have hftc : ∫ u in 0..q, -‖vy u‖ ^ 2 = (P.f ∘ y) q - (P.f ∘ y) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        have humem : u ∈ Set.Icc 0 q := by simpa [Set.uIcc_of_le hq] using hu
        exact hderiv u humem.1) (by simpa using hint.neg)
  simp only [intervalIntegral.integral_neg, Function.comp_apply, hy0] at hftc
  linarith

private theorem thm2_convex_gradient_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (hconv : ConvexOn ℝ Set.univ P.f)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z) (u v : H) :
    0 ≤ inner ℝ (u - v) (P.grad u - P.grad v) := by
  have hsupport : ∀ a b : H, P.f a - P.f b ≤ inner ℝ (P.grad a) (a - b) := by
    intro a b
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap b a
    have hl : HasDerivAt l (a - b) 1 := by
      convert ((hasDerivAt_id (𝕜 := ℝ) 1).smul_const (a - b)).add_const b using 1 <;> simp
    have hc : ConvexOn ℝ Set.univ (P.f ∘ l) := by simpa [l] using hconv.comp_affineMap (AffineMap.lineMap b a)
    have hd : HasDerivAt (P.f ∘ l) (inner ℝ (P.grad a) (a - b)) 1 := by
      have ha : HasFDerivAt P.f (innerSL ℝ (P.grad a)) (l 1) := by simpa [l] using hgrad a
      simpa [innerSL_apply_apply] using ha.comp_hasDerivAt 1 hl
    have hs := hc.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
      (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hd
    simpa [slope_def_field, l, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hs
  have huv := hsupport u v
  have hvu := hsupport v u
  rw [show v - u = -(u - v) by abel, inner_neg_right] at hvu
  have hsum : 0 ≤ inner ℝ (P.grad u) (u - v) - inner ℝ (P.grad v) (u - v) := by linarith
  calc
    0 ≤ inner ℝ (P.grad u) (u - v) - inner ℝ (P.grad v) (u - v) := hsum
    _ = inner ℝ (P.grad u - P.grad v) (u - v) := by rw [inner_sub_left]
    _ = inner ℝ (u - v) (P.grad u - P.grad v) := by rw [real_inner_comm]

private theorem thm2_interval_integral_norm_le_sqrt_mul_sqrt {H : Type*}
    [NormedAddCommGroup H] {W : ℝ → H} {r s C : ℝ} (hrs : r ≤ s)
    (hC : 0 ≤ C) (hW : ContinuousOn W (Set.Icc r s))
    (hL2 : ∫ u in r..s, ‖W u‖ ^ 2 ≤ C) :
    ∫ u in r..s, ‖W u‖ ≤ Real.sqrt (s - r) * Real.sqrt C := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc r s)
  haveI hμfin : MeasureTheory.IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hWae : MeasureTheory.AEStronglyMeasurable (fun u : ℝ => ‖W u‖) μ := by
    simpa [μ] using (hW.norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hsqInt : MeasureTheory.Integrable (fun u : ℝ => ‖W u‖ ^ 2) μ := by
    simpa [μ, intervalIntegral.integral_of_le hrs] using
      ((hW.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hWlp : MeasureTheory.MemLp (fun u : ℝ => ‖W u‖) (ENNReal.ofReal 2) μ := by
    simpa using (MeasureTheory.memLp_two_iff_integrable_sq hWae).2 hsqInt
  have hone : MeasureTheory.MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ :=
    MeasureTheory.memLp_const 1
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun u : ℝ => ‖W u‖)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun u => norm_nonneg (W u)) hone hWlp
  have hholder' : ∫ u in r..s, ‖W u‖ ≤
      (∫ u in r..s, ‖W u‖ ^ 2) ^ (1 / (2 : ℝ)) * (s - r) ^ (1 / (2 : ℝ)) := by
    simpa [μ, intervalIntegral.integral_of_le hrs, MeasureTheory.integral_const,
      Real.volume_real_Ioc_of_le hrs, mul_comm] using hholder
  have henergy : (∫ u in r..s, ‖W u‖ ^ (2 : ℕ)) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hL2
  have hlength : (s - r) ^ (1 / (2 : ℝ)) = Real.sqrt (s - r) :=
    (Real.sqrt_eq_rpow _).symm
  rw [hlength] at hholder'
  exact hholder'.trans ((mul_le_mul_of_nonneg_right henergy (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

/-- A finite-time displacement estimate for the comparison flow. -/
private theorem thm2_flow_displacement_le_sqrt_energy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (x0 : H)
    (y vy : ℝ → H) (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hbelow : BddBelow (Set.range P.f)) (hy0 : y 0 = x0)
    (hy : ∀ u, 0 ≤ u → HasDerivAt y (vy u) u)
    (hyode : ∀ u, 0 ≤ u → vy u + P.grad (y u) = 0)
    (hvy : ContinuousOn vy (Set.Ici 0)) {q : ℝ} (hq : 0 ≤ q) :
    ‖y q - x0‖ ≤ Real.sqrt q * Real.sqrt (P.f x0 - sInf (Set.range P.f)) := by
  let D : ℝ := P.f x0 - sInf (Set.range P.f)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact sub_nonneg.mpr (csInf_le hbelow ⟨x0, rfl⟩)
  have henergy := thm2_flow_energy_interval P x0 y vy hgrad hy0 hy hyode hvy hq
  have hL2 : ∫ u in 0..q, ‖vy u‖ ^ 2 ≤ D := by
    rw [henergy]
    dsimp [D]
    exact sub_le_sub_left (csInf_le hbelow ⟨y q, rfl⟩) _
  have hcont : ContinuousOn vy (Set.Icc 0 q) := hvy.mono Set.Icc_subset_Ici_self
  have hFTC : ∫ u in 0..q, vy u = y q - x0 := by
    rw [← hy0]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [Set.uIcc_of_le hq] at hu
        exact hy u hu.1) (hcont.intervalIntegrable_of_Icc hq)
  rw [← hFTC]
  simpa [D] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume) hq
      (f := vy)).trans (thm2_interval_integral_norm_le_sqrt_mul_sqrt hq hD hcont hL2)

/-- Differentiating the scalar energy which performs the comparison integration by parts. -/
private theorem thm2_modulated_energy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (α : ℝ) (Y W y vy Q : ℝ → H) {u : ℝ}
    (hY : HasDerivAt Y (W u) u) (hW : HasDerivAt W (Q u) u)
    (hy : HasDerivAt y (vy u) u) (hα : α + 1 ≠ 0) :
    HasDerivAt
      (fun z => (1 / 2 : ℝ) * ‖Y z - y z‖ ^ 2 +
        (2 / (α + 1)) * inner ℝ (z • W z) (Y z - y z))
      (inner ℝ (Y u - y u) (W u - vy u) +
        (2 / (α + 1)) *
          (inner ℝ (W u + u • Q u) (Y u - y u) +
            inner ℝ (u • W u) (W u - vy u))) u := by
  have hD : HasDerivAt (fun z => Y z - y z) (W u - vy u) u := hY.sub hy
  have hUW : HasDerivAt (fun z => z • W z) (W u + u • Q u) u := by
    convert (hasDerivAt_id u).smul hW using 1 <;> simp [id] <;> module
  have hsq : HasDerivAt (fun z => (1 / 2 : ℝ) * ‖Y z - y z‖ ^ 2)
      (inner ℝ (Y u - y u) (W u - vy u)) u := by
    convert (hD.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have hinner : HasDerivAt
      (fun z => inner ℝ (z • W z) (Y z - y z))
      (inner ℝ (u • W u) (W u - vy u) +
        inner ℝ (W u + u • Q u) (Y u - y u)) u :=
    hUW.inner ℝ hD
  convert hsq.add (hinner.const_mul (2 / (α + 1))) using 1 <;> ring

/-- Convexity removes the acceleration contribution from the modulated-energy derivative. -/
private theorem thm2_modulated_energy_deriv_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α : ℝ) (Y W Q y vy : ℝ → H)
    (hconv : ConvexOn ℝ Set.univ P.f)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    {u : ℝ} (hY : HasDerivAt Y (W u) u) (hW : HasDerivAt W (Q u) u)
    (hy : HasDerivAt y (vy u) u)
    (hode : (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hyode : vy u + P.grad (y u) = 0) (hα : α + 1 ≠ 0) :
    let Φ : ℝ → ℝ := fun z => (1 / 2 : ℝ) * ‖Y z - y z‖ ^ 2 +
      (2 / (α + 1)) * inner ℝ (z • W z) (Y z - y z)
    let dΦ := inner ℝ (Y u - y u) (W u - vy u) +
      (2 / (α + 1)) *
        (inner ℝ (W u + u • Q u) (Y u - y u) +
          inner ℝ (u • W u) (W u - vy u))
    HasDerivAt Φ dΦ u ∧
      dΦ ≤ (2 / (α + 1)) *
        (inner ℝ (W u) (Y u - y u) + inner ℝ (u • W u) (W u - vy u)) := by
  dsimp
  have hderiv := thm2_modulated_energy_hasDerivAt α Y W y vy Q hY hW hy hα
  refine ⟨hderiv, ?_⟩
  have hgradY : P.grad (Y u) = -W u - (2 * u / (α + 1)) • Q u := by
    calc
      P.grad (Y u) = -((2 * u / (α + 1)) • Q u + W u) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hode)
      _ = -W u - (2 * u / (α + 1)) • Q u := by module
  have hgrady : P.grad (y u) = -vy u :=
    eq_neg_of_add_eq_zero_right hyode
  have hmono := thm2_convex_gradient_monotone P hconv hgrad (Y u) (y u)
  rw [hgradY, hgrady] at hmono
  simp only [inner_sub_right, inner_neg_right, inner_smul_right] at hmono
  have hbad : inner ℝ (W u) (Y u - y u) - inner ℝ (vy u) (Y u - y u) +
      (2 / (α + 1)) * inner ℝ (u • Q u) (Y u - y u) ≤ 0 := by
    rw [← real_inner_comm (Y u - y u) (Q u)] at hmono
    rw [← real_inner_comm (Y u - y u) (W u),
      ← real_inner_comm (Y u - y u) (vy u)] at hmono
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring_nf at hmono ⊢
    linarith
  rw [inner_sub_right, inner_add_left, inner_smul_left,
    ← real_inner_comm (Y u - y u) (W u), ← real_inner_comm (Y u - y u) (vy u)]
  simp only [starRingEnd_apply, star_trivial]
  rw [inner_smul_left] at hbad
  simp only [starRingEnd_apply, star_trivial] at hbad
  ring_nf at hbad ⊢
  linarith

/-- One-sided FTC form of the modulated-energy estimate. -/
private theorem thm2_modulated_energy_sub_le_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ) (Y W Q y vy : ℝ → H)
    (hconv : ConvexOn ℝ Set.univ P.f)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hY : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hW : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt W (Q u) u)
    (hy : ∀ u, 0 ≤ u → HasDerivAt y (vy u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u →
      (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hyode : ∀ u, 0 ≤ u → vy u + P.grad (y u) = 0)
    (hα : α + 1 ≠ 0) (hs0pos : 0 < t0 ^ 2 / (2 * (α + 1)))
    (hvy : ContinuousOn vy (Set.Ici 0)) {q : ℝ}
    (hq : t0 ^ 2 / (2 * (α + 1)) ≤ q) :
    ((1 / 2 : ℝ) * ‖Y q - y q‖ ^ 2 +
        (2 / (α + 1)) * inner ℝ (q • W q) (Y q - y q)) -
      ((1 / 2 : ℝ) * ‖Y (t0 ^ 2 / (2 * (α + 1)))- y (t0 ^ 2 / (2 * (α + 1)))‖ ^ 2 +
        (2 / (α + 1)) * inner ℝ
          ((t0 ^ 2 / (2 * (α + 1))) • W (t0 ^ 2 / (2 * (α + 1))))
          (Y (t0 ^ 2 / (2 * (α + 1))) - y (t0 ^ 2 / (2 * (α + 1))))) ≤
      ∫ u in t0 ^ 2 / (2 * (α + 1))..q,
        (2 / (α + 1)) *
          (inner ℝ (W u) (Y u - y u) + inner ℝ (u • W u) (W u - vy u)) := by
  let s0 : ℝ := t0 ^ 2 / (2 * (α + 1))
  let Phi : ℝ → ℝ := fun z => (1 / 2 : ℝ) * ‖Y z - y z‖ ^ 2 +
    (2 / (α + 1)) * inner ℝ (z • W z) (Y z - y z)
  let rhs : ℝ → ℝ := fun u => (2 / (α + 1)) *
    (inner ℝ (W u) (Y u - y u) + inner ℝ (u • W u) (W u - vy u))
  have hYcont : ContinuousOn Y (Set.Icc s0 q) := by
    intro u hu
    exact (hY u hu.1).continuousAt.continuousWithinAt
  have hWcont : ContinuousOn W (Set.Icc s0 q) := by
    intro u hu
    exact (hW u hu.1).continuousAt.continuousWithinAt
  have hycont : ContinuousOn y (Set.Icc s0 q) := by
    intro u hu
    exact (hy u (hs0pos.trans_le hu.1).le).continuousAt.continuousWithinAt
  have hvcont : ContinuousOn vy (Set.Icc s0 q) :=
    hvy.mono (fun u hu => hs0pos.trans_le hu.1 |>.le)
  have hPhiCont : ContinuousOn Phi (Set.Icc s0 q) := by
    exact ((hYcont.sub hycont).norm.pow 2).const_mul (1 / 2 : ℝ) |>.add
      (((continuousOn_id.smul hWcont).inner (hYcont.sub hycont)).const_mul (2 / (α + 1)))
  have hrhsCont : ContinuousOn rhs (Set.Icc s0 q) := by
    exact ((hWcont.inner (hYcont.sub hycont)).add
      ((continuousOn_id.smul hWcont).inner (hWcont.sub hvcont))).const_mul (2 / (α + 1))
  have hrhsInt : MeasureTheory.IntegrableOn rhs (Set.Icc s0 q) :=
    hrhsCont.integrableOn_Icc
  have hderiv : ∀ u ∈ Set.Ioo s0 q,
      HasDerivWithinAt Phi
        (inner ℝ (Y u - y u) (W u - vy u) +
          (2 / (α + 1)) *
            (inner ℝ (W u + u • Q u) (Y u - y u) +
              inner ℝ (u • W u) (W u - vy u))) (Set.Ioi u) u := by
    intro u hu
    have hsu : t0 ^ 2 / (2 * (α + 1)) ≤ u := by simpa only [s0] using hu.1.le
    have hu0 : 0 ≤ u := hs0pos.trans_le hu.1.le |>.le
    exact (thm2_modulated_energy_deriv_le P α Y W Q y vy hconv hgrad
      (hY u hsu) (hW u hsu) (hy u hu0)
      (hode u hsu) (hyode u hu0) hα).1.hasDerivWithinAt
  have hle : ∀ u ∈ Set.Ioo s0 q,
      inner ℝ (Y u - y u) (W u - vy u) +
          (2 / (α + 1)) *
            (inner ℝ (W u + u • Q u) (Y u - y u) +
              inner ℝ (u • W u) (W u - vy u)) ≤ rhs u := by
    intro u hu
    have hsu : t0 ^ 2 / (2 * (α + 1)) ≤ u := by simpa only [s0] using hu.1.le
    have hu0 : 0 ≤ u := hs0pos.trans_le hu.1.le |>.le
    exact (thm2_modulated_energy_deriv_le P α Y W Q y vy hconv hgrad
      (hY u hsu) (hW u hsu) (hy u hu0)
      (hode u hsu) (hyode u hu0) hα).2
  have hftc := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hq hPhiCont hderiv hrhsInt hle
  simpa only [s0, Phi, rhs] using hftc

/-- The rescaled initial velocity gives the endpoint term in Theorem 3. -/
private theorem thm2_initial_velocity_time_smul {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {t0 α : ℝ} {x1 w0 : H}
    (ht0 : 0 < t0) (hα : α + 1 ≠ 0)
    (hw0 : w0 = ((α + 1) / t0) • x1) :
    (t0 ^ 2 / (2 * (α + 1))) • w0 = (t0 / 2) • x1 := by
  rw [hw0, smul_smul]
  congr 1
  have ht0ne : t0 ≠ 0 := ne_of_gt ht0
  field_simp [ht0ne, hα]

/-- Theorem 3: quantitative convergence of rescaled AVD to gradient flow. -/
theorem quantitative_rescaled_avd_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : AVDProblem H)
    (t0 α s : ℝ) (x0 x1 : H) (yα vyα ayα y vy : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ P.f) (hbelow : BddBelow (Set.range P.f))
    (hα : 1 < α) (hs : 0 < s)
    (hrescaled : IsRescaledAVDTrajectory P α t0 yα vyα ayα)
    (hdata : yα (t0 ^ 2 / (2 * (α + 1))) = x0 ∧
      vyα (t0 ^ 2 / (2 * (α + 1))) = ((α + 1) / t0) • x1)
    (hflow : IsSteepestDescentTrajectory P x0 y vy)
    (hrescaled_grad_cont : ContinuousOn (fun u => P.grad (yα u))
      (Set.Ici (t0 ^ 2 / (2 * (α + 1)))))
    (hflow_v_cont : ContinuousOn vy (Set.Ici 0)) :
    ‖extendedRescaledTrajectory x0 α t0 yα s - y s‖ ≤
      rescaledComparisonBound P x0 x1 t0 α s ∧
    ∀ T, 0 < T → ∀ r ∈ Set.Icc (0 : ℝ) T,
      ‖extendedRescaledTrajectory x0 α t0 yα r - y r‖ ≤
        rescaledComparisonBound P x0 x1 t0 α T := by
  rcases hrescaled with ⟨hgrad, ht0, hα0, hY, hW, hode⟩
  rcases hflow with ⟨hgradFlow, hy0, hy, hyode⟩
  have hgrad' : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z := by
    intro z
    convert (hgrad.1 z).hasFDerivAt using 1
    ext w
    exact (hgrad.2 z w).symm
  have hαpos : 0 < α + 1 := by linarith
  have hαne : α + 1 ≠ 0 := ne_of_gt hαpos
  let s0 : ℝ := t0 ^ 2 / (2 * (α + 1))
  let C : ℝ := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
  have hs0pos : 0 < s0 := by
    dsimp [s0]
    positivity
  have henergy : ∀ q, s0 ≤ q →
      q / (α + 1) * ‖vyα q‖ ^ 2 +
        (1 / 2 : ℝ) * ∫ u in s0..q, ‖vyα u‖ ^ 2 ≤ C := by
    intro q hq
    simpa only [s0, C] using
      thm2_rescaled_energy_bound P α t0 yα vyα ayα x0 x1 hgrad' hY hW hode
        hbelow ht0 hα hdata.1 hdata.2 hq
  have hC : 0 ≤ C := by
    have he := henergy s0 le_rfl
    have hkin : 0 ≤ s0 / (α + 1) * ‖vyα s0‖ ^ 2 := by positivity
    have hint : 0 ≤ ∫ u in s0..s0, ‖vyα u‖ ^ 2 := by simp
    linarith
  have hL2 : ∀ q, s0 ≤ q → ∫ u in s0..q, ‖vyα u‖ ^ 2 ≤ 2 * C := by
    intro q hq
    have he := henergy q hq
    have hqpos : 0 ≤ q := hs0pos.le.trans hq
    have hkin : 0 ≤ q / (α + 1) * ‖vyα q‖ ^ 2 := by positivity
    linarith
  have hflow_energy : ∀ q, 0 ≤ q →
      ∫ u in 0..q, ‖vy u‖ ^ 2 = P.f x0 - P.f (y q) := by
    intro q hq
    exact thm2_flow_energy_interval P x0 y vy hgrad' hy0 hy hyode hflow_v_cont hq
  have hflow_displacement : ∀ q, 0 ≤ q →
      ‖y q - x0‖ ≤ Real.sqrt q *
        Real.sqrt (P.f x0 - sInf (Set.range P.f)) := by
    intro q hq
    exact thm2_flow_displacement_le_sqrt_energy P x0 y vy hgrad' hbelow hy0 hy hyode
      hflow_v_cont hq
  have hPhi : ∀ q, s0 ≤ q →
      ((1 / 2 : ℝ) * ‖yα q - y q‖ ^ 2 +
          (2 / (α + 1)) * inner ℝ (q • vyα q) (yα q - y q)) -
        ((1 / 2 : ℝ) * ‖yα s0 - y s0‖ ^ 2 +
          (2 / (α + 1)) * inner ℝ (s0 • vyα s0) (yα s0 - y s0)) ≤
        ∫ u in s0..q, (2 / (α + 1)) *
          (inner ℝ (vyα u) (yα u - y u) +
            inner ℝ (u • vyα u) (vyα u - vy u)) := by
    intro q hq
    simpa only [s0] using
      thm2_modulated_energy_sub_le_integral P α t0 yα vyα ayα y vy hconvex hgrad'
        hY hW hy hode hyode hαne hs0pos hflow_v_cont hq
  have hsmall : ∀ r, 0 ≤ r → r ≤ s0 →
      ‖extendedRescaledTrajectory x0 α t0 yα r - y r‖ ≤
        rescaledComparisonBound P x0 x1 t0 α r := by
    intro r hr0 hrs0
    let D : ℝ := P.f x0 - sInf (Set.range P.f)
    have hD : 0 ≤ D := by
      dsimp [D]
      exact sub_nonneg.mpr (csInf_le hbelow ⟨x0, rfl⟩)
    have hsqrta : 0 < Real.sqrt (α + 1) := Real.sqrt_pos.2 hαpos
    have hsqrtr : Real.sqrt r ≤ t0 / Real.sqrt (α + 1) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hrs0' : r ≤ t0 ^ 2 / (2 * (α + 1)) := by simpa only [s0] using hrs0
        rw [div_pow, Real.sq_sqrt hαpos.le]
        apply le_trans hrs0'
        field_simp [hsqrta.ne']
        nlinarith
    have hflow : ‖y r - x0‖ ≤
        (t0 / Real.sqrt (α + 1)) * Real.sqrt D := by
      calc
        ‖y r - x0‖ ≤ Real.sqrt r * Real.sqrt D := by
          simpa only [D] using hflow_displacement r hr0
        _ ≤ (t0 / Real.sqrt (α + 1)) * Real.sqrt D :=
          mul_le_mul_of_nonneg_right hsqrtr (Real.sqrt_nonneg _)
    have hinsidenonneg : 0 ≤ D +
        2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) * Real.sqrt D := by positivity
    have hsecond : (t0 / Real.sqrt (α + 1)) * Real.sqrt D ≤
        t0 / Real.sqrt (α + 1) * Real.sqrt
          (D + 2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) * Real.sqrt D) := by
      apply mul_le_mul_of_nonneg_left
      · apply Real.sqrt_le_sqrt
        have hterm : 0 ≤ 2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) * Real.sqrt D := by
          positivity
        linarith
      · positivity
    rw [extendedRescaledTrajectory, if_pos (by simpa only [s0] using hrs0)]
    rw [norm_sub_rev]
    calc
      ‖y r - x0‖ ≤ (t0 / Real.sqrt (α + 1)) * Real.sqrt D := hflow
      _ ≤ t0 / Real.sqrt (α + 1) * Real.sqrt
          (D + 2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) * Real.sqrt D) := hsecond
      _ ≤ rescaledComparisonBound P x0 x1 t0 α r := by
        dsimp [rescaledComparisonBound]
        apply le_add_of_nonneg_left
        positivity
  have hbound_mono : ∀ {r T : ℝ}, 0 ≤ r → r ≤ T →
      rescaledComparisonBound P x0 x1 t0 α r ≤
        rescaledComparisonBound P x0 x1 t0 α T := by
    intro r T hr hrt
    dsimp [rescaledComparisonBound]
    apply add_le_add _ le_rfl
    apply add_le_add
    · apply div_le_div_of_nonneg_right _ hαpos.le
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hrt (by positivity)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrt (by positivity)) hαpos.le
  have hsmall_interval : ∀ T, 0 < T → ∀ r ∈ Set.Icc (0 : ℝ) T,
      r ≤ s0 → ‖extendedRescaledTrajectory x0 α t0 yα r - y r‖ ≤
        rescaledComparisonBound P x0 x1 t0 α T := by
    intro T hT r hr hrs0
    exact (hsmall r hr.1 hrs0).trans (hbound_mono hr.1 hr.2)
  have hpre : s ≤ s0 →
      ‖extendedRescaledTrajectory x0 α t0 yα s - y s‖ ≤
        rescaledComparisonBound P x0 x1 t0 α s := by
    intro hsle
    exact hsmall s (le_of_lt hs) hsle
  have hsmall_horizon : ∀ T, 0 < T → T ≤ s0 → ∀ r ∈ Set.Icc (0 : ℝ) T,
      ‖extendedRescaledTrajectory x0 α t0 yα r - y r‖ ≤
        rescaledComparisonBound P x0 x1 t0 α T := by
    intro T hT hTs0 r hr
    exact hsmall_interval T hT r hr (hr.2.trans hTs0)
  have hD : 0 ≤ P.f x0 - sInf (Set.range P.f) :=
    sub_nonneg.mpr (csInf_le hbelow ⟨x0, rfl⟩)
  let D := P.f x0 - sInf (Set.range P.f)
  have hD' : 0 ≤ D := hD
  let H0 := (1 / 2 : ℝ) * s0 * D +
    (t0 / (α + 1)) * ‖x1‖ * (Real.sqrt s0 * Real.sqrt D)
  have hH0 : 0 ≤ H0 := by dsimp [H0, D]; positivity
  have hCgeD : D ≤ C := by dsimp [D, C]; nlinarith [sq_nonneg ‖x1‖]
  have hinitial :
      (1 / 2 : ℝ) * ‖yα s0 - y s0‖ ^ 2 +
        (2 / (α + 1)) * inner ℝ (s0 • vyα s0) (yα s0 - y s0) ≤ H0 := by
    have hnorm : ‖yα s0 - y s0‖ ≤ Real.sqrt s0 * Real.sqrt D := by
      rw [hdata.1, norm_sub_rev]
      exact hflow_displacement s0 hs0pos.le
    have hsq : ‖yα s0 - y s0‖ ^ 2 ≤ s0 * D := by
      have he := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      simpa only [mul_pow, Real.sq_sqrt hs0pos.le, Real.sq_sqrt hD'] using he
    have hi : inner ℝ (s0 • vyα s0) (yα s0 - y s0) ≤
        (t0 / 2) * ‖x1‖ * (Real.sqrt s0 * Real.sqrt D) := by
      have hv0 : s0 • vyα s0 = (t0 / 2) • x1 :=
        thm2_initial_velocity_time_smul ht0 hαne hdata.2
      calc
        _ ≤ ‖s0 • vyα s0‖ * ‖yα s0 - y s0‖ := real_inner_le_norm _ _
        _ = (t0 / 2) * ‖x1‖ * ‖yα s0 - y s0‖ := by
          rw [hv0, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
    have hscale := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 / (α + 1) by positivity)
    dsimp [H0]
    convert add_le_add (mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)) hscale using 1 <;> ring
  have hlarge : ∀ q, s0 ≤ q →
      ‖yα q - y q‖ ≤ rescaledComparisonBound P x0 x1 t0 α q := by
    intro q hq
    have hq0 : 0 ≤ q := hs0pos.le.trans hq
    let u : ℝ → ℝ := fun z => ‖yα z - y z‖
    let m : ℝ → ℝ := fun z => (4 / (α + 1)) * ‖vyα z‖
    let b2 : ℝ := 48 * C * q / (α + 1) + 4 * H0
    have hb2 : 0 ≤ b2 := by dsimp [b2]; positivity
    have hYcont : ContinuousOn yα (Set.Icc s0 q) :=
      fun z hz => (hY z hz.1).continuousAt.continuousWithinAt
    have hWcont : ContinuousOn vyα (Set.Icc s0 q) :=
      fun z hz => (hW z hz.1).continuousAt.continuousWithinAt
    have hycont : ContinuousOn y (Set.Icc s0 q) :=
      fun z hz => (hy z (hs0pos.le.trans hz.1)).continuousAt.continuousWithinAt
    have hvcont : ContinuousOn vy (Set.Icc s0 q) :=
      hflow_v_cont.mono (fun z hz => hs0pos.le.trans hz.1)
    have hucont : ContinuousOn u (Set.Icc s0 q) := (hYcont.sub hycont).norm
    have hmcont : ContinuousOn m (Set.Icc s0 q) := hWcont.norm.const_mul _
    have hquadratic : ∀ z ∈ Set.Icc s0 q,
        u z ^ 2 / 2 ≤ (Real.sqrt b2) ^ 2 / 2 + ∫ τ in s0..z, m τ * u τ := by
      intro z hz
      have hz0 : 0 ≤ z := hs0pos.le.trans hz.1
      have hsub : Set.Icc s0 z ⊆ Set.Icc s0 q := fun τ hτ => ⟨hτ.1, hτ.2.trans hz.2⟩
      have hWz := hWcont.mono hsub
      have hvz := hvcont.mono hsub
      have huz := hucont.mono hsub
      have hsqW : IntervalIntegrable (fun τ => ‖vyα τ‖ ^ 2) MeasureTheory.volume s0 z := (hWz.norm.pow 2).intervalIntegrable_of_Icc hz.1
      have hsqv : IntervalIntegrable (fun τ => ‖vy τ‖ ^ 2) MeasureTheory.volume s0 z := (hvz.norm.pow 2).intervalIntegrable_of_Icc hz.1
      have hprod : IntervalIntegrable (fun τ => ‖vyα τ‖ * u τ) MeasureTheory.volume s0 z := (hWz.norm.mul huz).intervalIntegrable_of_Icc hz.1
      have hrightcont : ContinuousOn (fun τ => (2 / (α + 1)) *
          (inner ℝ (vyα τ) (yα τ - y τ) +
            inner ℝ (τ • vyα τ) (vyα τ - vy τ))) (Set.Icc s0 z) :=
        ((hWz.inner ((hYcont.sub hycont).mono hsub)).add
          ((continuousOn_id.smul hWz).inner (hWz.sub hvz))).const_mul _
      have hright : (∫ τ in s0..z, (2 / (α + 1)) *
          (inner ℝ (vyα τ) (yα τ - y τ) +
            inner ℝ (τ • vyα τ) (vyα τ - vy τ))) ≤
          (2 / (α + 1)) * (∫ τ in s0..z, ‖vyα τ‖ * u τ) +
            8 * C * z / (α + 1) := by
        have hpoint : ∀ τ ∈ Set.Icc s0 z,
            (2 / (α + 1)) * (inner ℝ (vyα τ) (yα τ - y τ) +
              inner ℝ (τ • vyα τ) (vyα τ - vy τ)) ≤
            (2 / (α + 1)) * (‖vyα τ‖ * u τ +
              z * ((3 / 2 : ℝ) * ‖vyα τ‖ ^ 2 + (1 / 2 : ℝ) * ‖vy τ‖ ^ 2)) := by
          intro τ hτ
          have hτ0 : 0 ≤ τ := hs0pos.le.trans hτ.1
          have hi := real_inner_le_norm (vyα τ) (yα τ - y τ)
          have hj : inner ℝ (τ • vyα τ) (vyα τ - vy τ) ≤
              z * ((3 / 2 : ℝ) * ‖vyα τ‖ ^ 2 + (1 / 2 : ℝ) * ‖vy τ‖ ^ 2) := by
            have hnorm := real_inner_le_norm (vyα τ) (-vy τ)
            rw [inner_neg_right, norm_neg] at hnorm
            have hyoung : -inner ℝ (vyα τ) (vy τ) ≤
                (‖vyα τ‖ ^ 2 + ‖vy τ‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖vyα τ‖ - ‖vy τ‖)]
            rw [inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
            simp only [starRingEnd_apply, star_trivial]
            have hh := mul_le_mul_of_nonneg_left hyoung hτ0
            have hm := mul_le_mul_of_nonneg_right hτ.2
              (show 0 ≤ (3 / 2 : ℝ) * ‖vyα τ‖ ^ 2 + (1 / 2 : ℝ) * ‖vy τ‖ ^ 2 by positivity)
            nlinarith
          exact mul_le_mul_of_nonneg_left (add_le_add hi hj) (by positivity)
        have hmajor : IntervalIntegrable (fun τ => (2 / (α + 1)) *
            (‖vyα τ‖ * u τ + z * ((3 / 2 : ℝ) * ‖vyα τ‖ ^ 2 +
              (1 / 2 : ℝ) * ‖vy τ‖ ^ 2))) MeasureTheory.volume s0 z :=
          ((hprod.add ((hsqW.const_mul (3 / 2 : ℝ)).add
            (hsqv.const_mul (1 / 2 : ℝ)) |>.const_mul z)).const_mul (2 / (α + 1)))
        have hInt := intervalIntegral.integral_mono_on hz.1
          (hrightcont.intervalIntegrable_of_Icc hz.1) hmajor hpoint
        simp only [intervalIntegral.integral_const_mul] at hInt
        rw [intervalIntegral.integral_add hprod
          ((hsqW.const_mul (3 / 2 : ℝ)).add (hsqv.const_mul (1 / 2 : ℝ)) |>.const_mul z),
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hsqW.const_mul (3 / 2 : ℝ)) (hsqv.const_mul (1 / 2 : ℝ)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hInt
        have hWbound := hL2 z hz.1
        have hvbound : ∫ τ in s0..z, ‖vy τ‖ ^ 2 ≤ D := by
          have hall := hflow_energy z hz0
          have hleft := (hflow_v_cont.mono (show Set.Icc 0 s0 ⊆ Set.Ici 0 from fun τ hτ => hτ.1)).norm.pow 2
          have hsum := intervalIntegral.integral_add_adjacent_intervals
            (hleft.intervalIntegrable_of_Icc hs0pos.le) hsqv
          have hpos := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hs0pos.le
            (fun τ _ => sq_nonneg ‖vy τ‖)
          have hfloor := csInf_le hbelow ⟨y z, rfl⟩
          dsimp [D]
          linarith
        have hcombo : (3 / 2 : ℝ) * (∫ τ in s0..z, ‖vyα τ‖ ^ 2) +
            (1 / 2 : ℝ) * (∫ τ in s0..z, ‖vy τ‖ ^ 2) ≤ 4 * C := by linarith
        have hscale := mul_le_mul_of_nonneg_left hcombo
          (show 0 ≤ (2 / (α + 1)) * z by positivity)
        rw [intervalIntegral.integral_const_mul]
        ring_nf at hInt hscale ⊢
        linarith only [hInt, hscale]
      have he := henergy z hz.1
      have hintpos : 0 ≤ ∫ τ in s0..z, ‖vyα τ‖ ^ 2 :=
        intervalIntegral.integral_nonneg hz.1 (fun τ _ => sq_nonneg _)
      have hkin : z / (α + 1) * ‖vyα z‖ ^ 2 ≤ C := by linarith
      have hsq : (2 * z / (α + 1) * ‖vyα z‖) ^ 2 ≤ 4 * C * z / (α + 1) := by
        have hm := mul_le_mul_of_nonneg_left hkin (show 0 ≤ 4 * z / (α + 1) by positivity)
        convert hm using 1 <;> ring
      have hboundary : -(2 / (α + 1)) * inner ℝ (z • vyα z) (yα z - y z) ≤
          u z ^ 2 / 4 + 4 * C * z / (α + 1) := by
        have hi := real_inner_le_norm (z • vyα z) (-(yα z - y z))
        rw [inner_neg_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0] at hi
        have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 / (α + 1) by positivity)
        have hyoung := sq_nonneg (u z / 2 - 2 * z / (α + 1) * ‖vyα z‖)
        dsimp [u] at hyoung ⊢
        ring_nf at hm hyoung hsq ⊢
        nlinarith only [hm, hyoung, hsq]
      have hPhi' := hPhi z hz.1
      rw [intervalIntegral.integral_const_mul] at hPhi'
      have hbmono : 48 * C * z / (α + 1) ≤ 48 * C * q / (α + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz.2 (by positivity)) hαpos.le
      have hmint : (∫ τ in s0..z, m τ * u τ) =
          (4 / (α + 1)) * ∫ τ in s0..z, ‖vyα τ‖ * u τ := by
        simp only [m, mul_assoc, intervalIntegral.integral_const_mul]
      rw [Real.sq_sqrt hb2, hmint]
      dsimp [b2]
      dsimp only [u] at hboundary hPhi' hright ⊢
      rw [intervalIntegral.integral_const_mul] at hright
      ring_nf at hinitial hboundary hPhi' hright hbmono ⊢
      linarith only [hinitial, hboundary, hPhi', hright, hbmono]
    have hg := integral_gronwall_sqrt_inequality s0 q (Real.sqrt b2) m u
      (Real.sqrt_nonneg _) hmcont hucont (fun z hz => by dsimp [m]; positivity) hquadratic
      q ⟨hq, le_rfl⟩
    rw [abs_of_nonneg (norm_nonneg _)] at hg
    have hmInt : (∫ τ in s0..q, m τ) ≤
        4 * Real.sqrt (2 * C * q) / (α + 1) := by
      have hholder := thm2_interval_integral_norm_le_sqrt_mul_sqrt hq
        (show 0 ≤ 2 * C by positivity) hWcont (hL2 q hq)
      have hlen : Real.sqrt (q - s0) * Real.sqrt (2 * C) ≤ Real.sqrt (2 * C * q) := by
        rw [Real.sqrt_mul (show 0 ≤ 2 * C by positivity)]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (show q - s0 ≤ q by linarith)) (Real.sqrt_nonneg (2 * C))
      dsimp [m]
      rw [intervalIntegral.integral_const_mul]
      have hh := mul_le_mul_of_nonneg_left (hholder.trans hlen) (show 0 ≤ 4 / (α + 1) by positivity)
      convert hh using 1 <;> ring
    have hsplit : Real.sqrt b2 ≤ 4 * Real.sqrt (3 * C * q / (α + 1)) + Real.sqrt (4 * H0) := by
      have hh : Real.sqrt (48 * C * q / (α + 1) + 4 * H0) ≤
          Real.sqrt (48 * C * q / (α + 1)) + Real.sqrt (4 * H0) := by
        apply (Real.sqrt_le_iff).mpr
        constructor
        · positivity
        · nlinarith [Real.sq_sqrt (show 0 ≤ 48 * C * q / (α + 1) by positivity),
            Real.sq_sqrt (show 0 ≤ 4 * H0 by positivity),
            mul_nonneg (Real.sqrt_nonneg (48 * C * q / (α + 1))) (Real.sqrt_nonneg (4 * H0))]
      have hroot : Real.sqrt (48 * C * q / (α + 1)) = 4 * Real.sqrt (3 * C * q / (α + 1)) := by
        rw [show 48 * C * q / (α + 1) = 4 ^ 2 * (3 * C * q / (α + 1)) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2), Real.sqrt_sq (by norm_num)]
      simpa only [b2, hroot] using hh
    have hrem : Real.sqrt (4 * H0) = t0 / Real.sqrt (α + 1) *
        Real.sqrt (D + 2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) * Real.sqrt D) := by
      have hsqrta : 0 < Real.sqrt (α + 1) := Real.sqrt_pos.2 hαpos
      have hsqrttwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hs0root : Real.sqrt s0 = t0 / (Real.sqrt 2 * Real.sqrt (α + 1)) := by
        dsimp [s0]
        rw [Real.sqrt_div (sq_nonneg t0), Real.sqrt_sq ht0.le,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have heq : 4 * H0 = (t0 / Real.sqrt (α + 1)) ^ 2 *
          (D + 2 * Real.sqrt 2 * ‖x1‖ / Real.sqrt (α + 1) * Real.sqrt D) := by
        dsimp [H0]
        rw [hs0root]
        dsimp [s0]
        field_simp [hsqrta.ne', hsqrttwo.ne', hαne]
        rw [Real.sq_sqrt hαpos.le]
        ring_nf
        rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
        ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hrem] at hsplit
    dsimp [rescaledComparisonBound]
    dsimp [C, D] at hmInt hsplit
    linarith
  have hpoint : ∀ r, 0 ≤ r → ‖extendedRescaledTrajectory x0 α t0 yα r - y r‖ ≤
      rescaledComparisonBound P x0 x1 t0 α r := by
    intro r hr
    by_cases hrs : r ≤ s0
    · exact hsmall r hr hrs
    · rw [extendedRescaledTrajectory, if_neg hrs]
      exact hlarge r (lt_of_not_ge hrs).le
  exact ⟨hpoint s hs.le, fun T hT r hr => (hpoint r hr.1).trans (hbound_mono hr.1 hr.2)⟩

end AttouchComplexity
