import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.def_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_1
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_def_2
import TheoremLib.Attouch_Complexity_Analysis_Based_on_Tuning_the_Viscosity_Parameter_of_the_Su_Boyd_Cand_s_Inertial_Gradient_Dynamics_2024.items.ext_thm_4

namespace AttouchComplexity

open Filter
open scoped NNReal

/-- Derivative of the square-root clock used in the AVD time change. -/
private theorem avd_rescaled_clock_hasDeriv {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => Real.sqrt (2 * (α + 1) * u))
      ((α + 1) / Real.sqrt (2 * (α + 1) * s)) s := by
  have hA : 0 < α + 1 := by linarith
  have hinside : 2 * (α + 1) * s ≠ 0 := by positivity
  have hroot := Real.hasDerivAt_sqrt hinside
  have hlinear : HasDerivAt (fun u : ℝ => 2 * (α + 1) * u) (2 * (α + 1)) s := by
    convert (hasDerivAt_id s).const_mul (2 * (α + 1)) using 1 <;> ring
  have hcomp := hroot.comp s hlinear
  convert hcomp using 1 <;> field_simp [hinside]

/-- The elementary time change in part (i) of Theorem 2. -/
private theorem avd_rescaled_part_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ)
    (x v a : ℝ → H) (x0 x1 : H) (hα : 0 < α)
    (htraj : IsAVDTrajectory P α t0 x v a) (hx0 : x t0 = x0) (hv0 : v t0 = x1) :
    ∃ w q : ℝ → H,
      IsRescaledAVDTrajectory P α t0 (rescaledTrajectory x α) w q ∧
      rescaledTrajectory x α (t0 ^ 2 / (2 * (α + 1))) = x0 ∧
      w (t0 ^ 2 / (2 * (α + 1))) = ((α + 1) / t0) • x1 := by
  rcases htraj with ⟨hgrad, ht0, hx', hv', hode⟩
  let r : ℝ → ℝ := fun s => Real.sqrt (2 * (α + 1) * s)
  let w : ℝ → H := fun s => ((α + 1) / r s) • v (r s)
  let q : ℝ → H := fun s =>
    ((α + 1) ^ 2 / (r s) ^ 2) • a (r s) -
      ((α + 1) ^ 2 / (r s) ^ 3) • v (r s)
  have hA : 0 < α + 1 := by linarith
  have hs0 : 0 < t0 ^ 2 / (2 * (α + 1)) := by positivity
  have hr0 : r (t0 ^ 2 / (2 * (α + 1))) = t0 := by
    dsimp [r]
    have hinside : 2 * (α + 1) * (t0 ^ 2 / (2 * (α + 1))) = t0 ^ 2 := by
      field_simp [hA.ne']
    rw [hinside, Real.sqrt_sq_eq_abs, abs_of_pos ht0]
  have hrs : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → t0 ≤ r s := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hs0 hs
    have hsq : (r s) ^ 2 = 2 * (α + 1) * s := by
      dsimp [r]
      rw [Real.sq_sqrt]
      positivity
    have hrnonneg : 0 ≤ r s := by exact Real.sqrt_nonneg _
    have hden : 0 < 2 * (α + 1) := by positivity
    have ht0sq : t0 ^ 2 ≤ s * (2 * (α + 1)) := (div_le_iff₀ hden).mp hs
    nlinarith [hsq]
  refine ⟨w, q, ?_, ?_, ?_⟩
  · refine ⟨hgrad, ht0, by linarith, ?_, ?_, ?_⟩
    · intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hs0 hs
      have hr' : HasDerivAt r ((α + 1) / r s) s := by
        simpa [r] using avd_rescaled_clock_hasDeriv hα hspos
      have hcomp := (hx' (r s) (hrs s hs)).scomp s hr'
      simpa [rescaledTrajectory, w, r, Function.comp_def] using hcomp
    · intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hs0 hs
      have hr' : HasDerivAt r ((α + 1) / r s) s := by
        simpa [r] using avd_rescaled_clock_hasDeriv hα hspos
      have hrne : r s ≠ 0 := by
        dsimp [r]
        positivity
      have hcoef : HasDerivAt (fun u : ℝ => (α + 1) / r u)
          (-((α + 1) / (r s) ^ 2) * ((α + 1) / r s)) s := by
        have h := (hr'.inv hrne).const_mul (α + 1)
        convert h using 1 <;> simp [div_eq_mul_inv] <;> ring
      have hcomp := (hv' (r s) (hrs s hs)).scomp s hr'
      have hsmul := hcoef.smul hcomp
      have hacc : ((α + 1) / r s) * ((α + 1) / r s) =
          (α + 1) ^ 2 / (r s) ^ 2 := by
        field_simp [hrne]
      have hvelacc : -((α + 1) / (r s) ^ 2) * ((α + 1) / r s) =
          -((α + 1) ^ 2 / (r s) ^ 3) := by
        field_simp [hrne]
      rw [smul_smul, hacc, hvelacc] at hsmul
      change HasDerivAt ((fun u : ℝ => (α + 1) / r u) • (v ∘ r)) (q s) s
      dsimp [q]
      rw [sub_eq_add_neg, ← neg_smul]
      exact hsmul
    · intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hs0 hs
      have hrne : r s ≠ 0 := by
        dsimp [r]
        positivity
      have hsq : (r s) ^ 2 = 2 * (α + 1) * s := by
        dsimp [r]
        rw [Real.sq_sqrt]
        positivity
      change (2 * s / (α + 1)) • q s + w s + P.grad (x (r s)) = 0
      simp only [w, q]
      have hcoef : 2 * s / (α + 1) * ((α + 1) ^ 2 / (r s) ^ 2) = 1 := by
        field_simp [hA.ne', hrne]
        nlinarith [hsq]
      have hvel : -(2 * s / (α + 1) * ((α + 1) ^ 2 / (r s) ^ 3)) +
          ((α + 1) / r s) = α / r s := by
        field_simp [hA.ne', hrne]
        nlinarith [hsq]
      simp only [smul_sub, smul_smul]
      rw [hcoef, one_smul, sub_eq_add_neg, ← neg_smul]
      calc
        a (r s) + (-(2 * s / (α + 1) * ((α + 1) ^ 2 / (r s) ^ 3))) • v (r s) +
            ((α + 1) / r s) • v (r s) + P.grad (x (r s)) =
            a (r s) +
              (-(2 * s / (α + 1) * ((α + 1) ^ 2 / r s ^ 3)) +
                ((α + 1) / r s)) • v (r s) + P.grad (x (r s)) := by
              module
        _ = a (r s) + (α / r s) • v (r s) + P.grad (x (r s)) := by rw [hvel]
        _ = 0 := hode (r s) (hrs s hs)
  · change x (r (t0 ^ 2 / (2 * (α + 1)))) = x0
    rw [hr0, hx0]
  · change ((α + 1) / r (t0 ^ 2 / (2 * (α + 1)))) •
        v (r (t0 ^ 2 / (2 * (α + 1)))) = ((α + 1) / t0) • x1
    rw [hr0, hv0]

/-- Differential identity behind the rescaled AVD energy estimate. -/
private theorem rescaled_avd_energy_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ)
    (Y W Q : ℝ → H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hY : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → HasDerivAt Y (W s) s)
    (hW : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s → HasDerivAt W (Q s) s)
    (hode : ∀ s, t0 ^ 2 / (2 * (α + 1)) ≤ s →
      (2 * s / (α + 1)) • Q s + W s + P.grad (Y s) = 0)
    (hα : α + 1 ≠ 0)
    {s : ℝ} (hs : t0 ^ 2 / (2 * (α + 1)) ≤ s) :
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

/-- Finite-interval energy identity for a rescaled AVD trajectory. -/
private theorem rescaled_avd_energy_interval_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (α t0 : ℝ)
    (Y W Q : ℝ → H)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (hY : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hW : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt W (Q u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u →
      (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hα : α + 1 ≠ 0) {s : ℝ}
    (hs : t0 ^ 2 / (2 * (α + 1)) ≤ s) :
    s / (α + 1) * ‖W s‖ ^ 2 + P.f (Y s) +
        (α / (α + 1)) * ∫ u in t0 ^ 2 / (2 * (α + 1))..s, ‖W u‖ ^ 2 =
      (t0 ^ 2 / (2 * (α + 1))) / (α + 1) *
          ‖W (t0 ^ 2 / (2 * (α + 1)))‖ ^ 2 +
        P.f (Y (t0 ^ 2 / (2 * (α + 1)))) := by
  let s0 : ℝ := t0 ^ 2 / (2 * (α + 1))
  let E : ℝ → ℝ := fun u => u / (α + 1) * ‖W u‖ ^ 2 + P.f (Y u)
  have hE : ∀ u, s0 ≤ u → HasDerivAt E (-(α / (α + 1)) * ‖W u‖ ^ 2) u := by
    intro u hu
    exact rescaled_avd_energy_hasDerivAt P α t0 Y W Q hgrad hY hW hode hα hu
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
        have huIcc : u ∈ Set.Icc s0 s := hu
        exact hE u huIcc.1) (by
        simpa only [neg_mul] using hWint.const_mul (-(α / (α + 1))) )
  rw [show (fun u : ℝ => -(α / (α + 1)) * ‖W u‖ ^ 2) =
      fun u => -(α / (α + 1) * ‖W u‖ ^ 2) by
        funext u
        ring, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul] at hftc
  dsimp [E, s0] at hftc ⊢
  linarith

/-- The uniform energy estimate used for the rescaled AVD family. -/
private theorem rescaled_avd_energy_bound {H : Type*} [NormedAddCommGroup H]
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
  have hs0pos : 0 < s0 := by
    dsimp [s0]
    positivity
  have hspos : 0 < s := hs0pos.trans_le hs
  have hidentity := rescaled_avd_energy_interval_identity P α t0 Y W Q hgrad hY hW hode
    hαne hs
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

/-- Finite-interval form of the rescaled equation. -/
private theorem rescaled_avd_integral_residual {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (α t0 : ℝ) (Y W Q : ℝ → H)
    (hgrad_cont : Continuous P.grad)
    (hY : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hW : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u → HasDerivAt W (Q u) u)
    (hode : ∀ u, t0 ^ 2 / (2 * (α + 1)) ≤ u →
      (2 * u / (α + 1)) • Q u + W u + P.grad (Y u) = 0)
    (hα : α + 1 ≠ 0) {r s : ℝ}
    (hr : t0 ^ 2 / (2 * (α + 1)) ≤ r) (hrs : r ≤ s) :
    Y s - Y r + ∫ u in r..s, P.grad (Y u) =
      (2 / (α + 1)) • ((∫ u in r..s, W u) - s • W s + r • W r) := by
  have hYcont : ContinuousOn Y (Set.Icc r s) := by
    intro u hu
    exact (hY u (le_trans hr hu.1)).continuousAt.continuousWithinAt
  have hWcont : ContinuousOn W (Set.Icc r s) := by
    intro u hu
    exact (hW u (le_trans hr hu.1)).continuousAt.continuousWithinAt
  have hGcont : ContinuousOn (fun u => P.grad (Y u)) (Set.Icc r s) :=
    hgrad_cont.continuousOn.comp hYcont (fun _ _ => Set.mem_univ _)
  have hYint : IntervalIntegrable W MeasureTheory.volume r s :=
    hWcont.intervalIntegrable_of_Icc hrs
  have hGint : IntervalIntegrable (fun u => P.grad (Y u)) MeasureTheory.volume r s :=
    hGcont.intervalIntegrable_of_Icc hrs
  have hscaled : ∀ u, r ≤ u → HasDerivAt
      (fun z : ℝ => (2 * z / (α + 1)) • W z)
      ((2 / (α + 1)) • W u + (2 * u / (α + 1)) • Q u) u := by
    intro u hu
    have hc : HasDerivAt (fun z : ℝ => 2 * z / (α + 1))
        (2 / (α + 1)) u := by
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
    ((hWcont.const_smul (2 / (α + 1))).sub hWcont).sub hGcont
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
          ((2 / (α + 1)) • (s • W s) - (2 / (α + 1)) • (r • W r)) := by
      rw [hSftc']
    _ = (2 / (α + 1)) • (Y s - Y r - s • W s + r • W r) := by module
    _ = (2 / (α + 1)) • ((∫ u in r..s, W u) - s • W s + r • W r) := by
      rw [← hYftc]

/-- Convex differentiable potentials have monotone gradients. -/
private theorem convex_gradient_monotone_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H)
    (hconv : ConvexOn ℝ Set.univ P.f)
    (hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z)
    (u v : H) :
    0 ≤ inner ℝ (u - v) (P.grad u - P.grad v) := by
  have hsupport : ∀ a b : H, P.f a - P.f b ≤ inner ℝ (P.grad a) (a - b) := by
    intro a b
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap b a
    have hl : HasDerivAt l (a - b) 1 := by
      convert ((hasDerivAt_id (𝕜 := ℝ) 1).smul_const (a - b)).add_const b using 1 <;> simp
    have hc : ConvexOn ℝ Set.univ (P.f ∘ l) := by
      simpa [l] using hconv.comp_affineMap (AffineMap.lineMap b a)
    have hd : HasDerivAt (P.f ∘ l) (inner ℝ (P.grad a) (a - b)) 1 := by
      have ha : HasFDerivAt P.f (innerSL ℝ (P.grad a)) (l 1) := by
        simpa [l] using hgrad a
      simpa [innerSL_apply_apply] using ha.comp_hasDerivAt 1 hl
    have hs := hc.slope_le_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
      (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hd
    simpa [slope_def_field, l, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] using hs
  have huv := hsupport u v
  have hvu := hsupport v u
  rw [show v - u = -(u - v) by abel, inner_neg_right] at hvu
  have hsum : 0 ≤ inner ℝ (P.grad u) (u - v) - inner ℝ (P.grad v) (u - v) := by
    linarith
  calc
    0 ≤ inner ℝ (P.grad u) (u - v) - inner ℝ (P.grad v) (u - v) := hsum
    _ = inner ℝ (P.grad u - P.grad v) (u - v) := by rw [inner_sub_left]
    _ = inner ℝ (u - v) (P.grad u - P.grad v) := real_inner_comm _ _

/-- Cauchy--Schwarz on a finite interval, in the form needed for rescaled
trajectories. -/
private theorem interval_integral_norm_le_sqrt_mul_sqrt {H : Type*}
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
  have henergy : (∫ u in r..s, ‖W u‖ ^ 2) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C := by
    change (∫ u in r..s, ‖W u‖ ^ 2) ^ (1 / (2 : ℝ)) ≤ Real.sqrt C
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hL2
  have hlength : (s - r) ^ (1 / (2 : ℝ)) = Real.sqrt (s - r) := by
    exact (Real.sqrt_eq_rpow _).symm
  rw [hlength] at hholder'
  exact hholder'.trans ((mul_le_mul_of_nonneg_right henergy (Real.sqrt_nonneg _)).trans_eq
    (mul_comm _ _))

private theorem rescaled_extension_holder_of_L2 {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (x0 : H) (alpha t0 C : ℝ) (Y W : ℝ → H)
    (halpha : 1 < alpha) (ht0 : 0 < t0) (hC : 0 ≤ C)
    (hY0 : Y (t0 ^ 2 / (2 * (alpha + 1))) = x0)
    (hY : ∀ u, t0 ^ 2 / (2 * (alpha + 1)) ≤ u → HasDerivAt Y (W u) u)
    (hWcont : Continuous W)
    (htail : ∀ u, t0 ^ 2 / (2 * (alpha + 1)) ≤ u →
      (1 / 2 : ℝ) * ∫ v in t0 ^ 2 / (2 * (alpha + 1))..u, ‖W v‖ ^ 2 ≤ C) :
    ∀ {r s : ℝ}, 0 ≤ r → r ≤ s →
      ‖extendedRescaledTrajectory x0 alpha t0 Y s -
        extendedRescaledTrajectory x0 alpha t0 Y r‖ ≤
        Real.sqrt (2 * C) * Real.sqrt (s - r) := by
  let s0 : ℝ := t0 ^ 2 / (2 * (alpha + 1))
  have hs0 : 0 < s0 := by
    dsimp [s0]
    positivity
  have htail2 : ∀ u, s0 ≤ u → ∫ v in s0..u, ‖W v‖ ^ 2 ≤ 2 * C := by
    intro u hu
    have h := htail u hu
    linarith
  intro r s hr hrs
  by_cases hs0case : s ≤ s0
  · have hr0case : r ≤ s0 := hrs.trans hs0case
    simp [extendedRescaledTrajectory, s0, hs0case, hr0case]
    positivity
  by_cases hr0case : r ≤ s0
  · have hsr : s0 ≤ s := le_of_lt (lt_of_not_ge hs0case)
    have hWcont' : ContinuousOn W (Set.Icc s0 s) := hWcont.continuousOn
    have hWint : IntervalIntegrable W MeasureTheory.volume s0 s :=
      hWcont'.intervalIntegrable_of_Icc hsr
    have hFTC : ∫ u in s0..s, W u = Y s - Y s0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => by
          rw [Set.uIcc_of_le hsr] at hu
          exact hY u hu.1) hWint
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume) hsr (f := W)
    have hholder := interval_integral_norm_le_sqrt_mul_sqrt hsr (by linarith) hWcont'
      (htail2 s hsr)
    have hdiff : ‖Y s - x0‖ ≤ Real.sqrt (2 * C) * Real.sqrt (s - s0) := by
      rw [← hY0, ← hFTC]
      exact hnorm.trans (by simpa [mul_comm] using hholder)
    have hlen : s - s0 ≤ s - r := by linarith
    simpa [extendedRescaledTrajectory, s0, hs0case, hr0case] using
      hdiff.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlen)
        (Real.sqrt_nonneg _))
  · have hr0 : s0 ≤ r := le_of_lt (lt_of_not_ge hr0case)
    have hWcont' : ContinuousOn W (Set.Icc r s) := hWcont.continuousOn
    have hWint : IntervalIntegrable W MeasureTheory.volume r s :=
      hWcont'.intervalIntegrable_of_Icc hrs
    have hFTC : ∫ u in r..s, W u = Y s - Y r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => by
          rw [Set.uIcc_of_le hrs] at hu
          exact hY u (le_trans hr0 hu.1)) hWint
    have hsqintleft : IntervalIntegrable (fun u : ℝ => ‖W u‖ ^ 2)
        MeasureTheory.volume s0 r :=
      (hWcont.continuousOn.norm.pow 2).intervalIntegrable_of_Icc hr0
    have hsqintright : IntervalIntegrable (fun u : ℝ => ‖W u‖ ^ 2)
        MeasureTheory.volume r s :=
      (hWcont'.norm.pow 2).intervalIntegrable_of_Icc hrs
    have hadd := intervalIntegral.integral_add_adjacent_intervals hsqintleft hsqintright
    have hnonneg := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hr0
      (fun u _ => sq_nonneg ‖W u‖)
    have hL2 : ∫ u in r..s, ‖W u‖ ^ 2 ≤ 2 * C := by
      have htotal := htail2 s (le_of_lt (lt_of_not_ge hs0case))
      linarith [hadd, hnonneg]
    have hholder := interval_integral_norm_le_sqrt_mul_sqrt hrs (by linarith) hWcont' hL2
    have hbound : ‖∫ u in r..s, W u‖ ≤
        Real.sqrt (s - r) * Real.sqrt (2 * C) :=
      (intervalIntegral.norm_integral_le_integral_norm
        (μ := MeasureTheory.volume) hrs (f := W)).trans hholder
    rw [hFTC] at hbound
    change ‖(if s ≤ s0 then x0 else Y s) - (if r ≤ s0 then x0 else Y r)‖ ≤ _
    simp only [if_neg hs0case, if_neg hr0case]
    simpa [mul_comm] using hbound

/-- Corrected primitive for the small-inertia equation. Its derivative is exactly
minus the gradient, so no convexity is needed in the subsequent comparison. -/
private theorem corrected_primitive_hasDeriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : AVDProblem H) (A : ℝ) (x0 : H)
    (Y W Q : ℝ → H) {s : ℝ}
    (hY : HasDerivAt Y (W s) s) (hW : HasDerivAt W (Q s) s)
    (hode : (2 * s / A) • Q s + W s + P.grad (Y s) = 0) :
    HasDerivAt (fun u => Y u + (2 / A) • (u • W u - (Y u - x0)))
      (-P.grad (Y s)) s := by
  have hd := hY.add ((((hasDerivAt_id s).smul hW).sub (hY.sub_const x0)).const_smul (2 / A))
  convert hd using 1
  have he : (2 * s / A) • Q s + W s = -P.grad (Y s) :=
    eq_neg_of_add_eq_zero_left hode
  rw [← he]
  simp only [smul_add, smul_sub, smul_smul, one_smul, id_eq]
  module

private theorem rescaled_displacement_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (Y W : ℝ → H) (x0 : H) (s0 T C : ℝ) (hs0 : s0 ≤ T) (hC : 0 ≤ C)
    (hY0 : Y s0 = x0) (hY : ∀ u, s0 ≤ u → HasDerivAt Y (W u) u)
    (hW : ContinuousOn W (Set.Icc s0 T))
    (hL2 : ∫ u in s0..T, ‖W u‖ ^ 2 ≤ 2 * C) :
    ‖Y T - x0‖ ≤ Real.sqrt (T - s0) * Real.sqrt (2 * C) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hY u ((Set.uIcc_of_le hs0 ▸ hu).1))
    (hW.intervalIntegrable_of_Icc hs0)
  rw [hY0] at hftc
  rw [← hftc]
  exact (intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
    (f := W) hs0).trans
    (interval_integral_norm_le_sqrt_mul_sqrt hs0 (by positivity) hW hL2)

/-- Part (i) holds in arbitrary dimension and for every positive damping. -/
theorem rescaled_avd_time_change {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (t0 : ℝ) (x0 x1 : H) (x v a : ℝ → ℝ → H)
    (_hf : ContDiff ℝ 1 P.f)
    (_hgrad_lipschitz : ∀ s : Set H, Bornology.IsBounded s →
      ∃ K : ℝ≥0, LipschitzOnWith K P.grad s)
    (_hbelow : BddBelow (Set.range P.f))
    (_hmin : ∃ z : H, IsMinOn P.f Set.univ z)
    (hsol : ∀ α : ℝ, 0 < α →
      IsAVDTrajectory P α t0 (x α) (v α) (a α) ∧
      x α t0 = x0 ∧ v α t0 = x1) :
    ∀ α : ℝ, 0 < α → ∃ w q : ℝ → H,
      IsRescaledAVDTrajectory P α t0 (rescaledTrajectory (x α) α) w q ∧
      rescaledTrajectory (x α) α (t0 ^ 2 / (2 * (α + 1))) = x0 ∧
      w (t0 ^ 2 / (2 * (α + 1))) = ((α + 1) / t0) • x1 := by
  intro α hα
  rcases hsol α hα with ⟨htraj, hx, hv⟩
  exact avd_rescaled_part_one P α t0 (x α) (v α) (a α) x0 x1 hα htraj hx hv

/-- Nonconvex compact-time convergence. The statement retains the paper's
standing assumptions; bounded-set gradient Lipschitz continuity controls the
corrected primitive uniformly on each fixed time interval. -/
theorem rescaled_avd_converges_to_steepest_descent {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [CompleteSpace H]
    (P : AVDProblem H) (t0 : ℝ) (x0 x1 : H) (x v a : ℝ → ℝ → H)
    (hf : ContDiff ℝ 1 P.f)
    (hgrad_lipschitz : ∀ s : Set H, Bornology.IsBounded s →
      ∃ K : ℝ≥0, LipschitzOnWith K P.grad s)
    (hbelow : BddBelow (Set.range P.f))
    (hmin : ∃ z : H, IsMinOn P.f Set.univ z)
    (hsol : ∀ α : ℝ, 0 < α →
      IsAVDTrajectory P α t0 (x α) (v α) (a α) ∧
      x α t0 = x0 ∧ v α t0 = x1)
    (y vy : ℝ → H) (hflow : IsSteepestDescentTrajectory P x0 y vy) :
    ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∀ᶠ α : ℝ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T,
        ‖extendedRescaledTrajectory x0 α t0 (rescaledTrajectory (x α) α) s - y s‖ < ε := by
  -- All estimates below use the single canonical scalar action induced by the inner product.
  rename_i normedGroup normedSpace innerSpace finiteDim completeSpace
  have hspaces : ∀ n1 n2 : NormedSpace ℝ H, n1 = n2 := by
    intro n1 n2
    apply NormedSpace.ext
    funext c z
    exact @map_real_smul H _ n1.toModule _ (by infer_instance)
      H _ n2.toModule _ (by infer_instance) _ (H →+ H) _ _
      (AddMonoidHom.id H) continuous_id c z
  have hspace := hspaces normedSpace innerSpace.toNormedSpace
  cases hspace
  have ht0 : 0 < t0 := (hsol 1 (by norm_num)).1.2.1
  have hgrad : ∀ z : H, HasFDerivAt P.f (innerSL ℝ (P.grad z)) z := by
    intro z
    convert (hflow.1.1 z).hasFDerivAt using 1
    ext w
    exact (hflow.1.2 z w).symm
  have hy0 := hflow.2.1
  have hy := hflow.2.2.1
  have hyode := hflow.2.2.2
  have hgradcont : Continuous P.grad := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨K, hK⟩ := hgrad_lipschitz (Metric.closedBall z 1) Metric.isBounded_closedBall
    exact hK.continuousOn.continuousAt (Metric.closedBall_mem_nhds z (by norm_num))
  intro T hT ε hε
  have hycont : ContinuousOn y (Set.Icc (0 : ℝ) T) :=
    fun u hu => (hy u hu.1).continuousAt.continuousWithinAt
  have hvcont : ContinuousOn vy (Set.Icc (0 : ℝ) T) := by
    apply (hgradcont.comp_continuousOn hycont).neg.congr
    intro u hu
    exact eq_neg_of_add_eq_zero_left (hyode u hu.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hvcont
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hvbound : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖vy u‖ ≤ M' :=
    fun u hu => (hM u hu).trans (le_max_left _ _)
  have hydisp : ∀ u ∈ Set.Icc (0 : ℝ) T, ‖y u - x0‖ ≤ M' * u := by
    intro u hu
    have hucont := hvcont.mono (show Set.Icc 0 u ⊆ Set.Icc 0 T from
      fun q hq => ⟨hq.1, hq.2.trans hu.2⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q hq => hy q ((Set.uIcc_of_le hu.1 ▸ hq).1))
      (hucont.intervalIntegrable_of_Icc hu.1)
    rw [hy0] at hftc
    rw [← hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := vy)
      (a := (0 : ℝ)) (b := u) (C := M') (fun q hq => by
        rw [Set.uIoc_of_le hu.1] at hq
        exact hvbound q ⟨hq.1.le, hq.2.trans hu.2⟩)
    simpa [abs_of_nonneg hu.1, mul_comm] using hb
  let C := (1 / 2 : ℝ) * ‖x1‖ ^ 2 + P.f x0 - sInf (Set.range P.f)
  have hC : 0 ≤ C := by
    have hD := csInf_le hbelow (show P.f x0 ∈ Set.range P.f from ⟨x0, rfl⟩)
    dsimp [C]
    nlinarith [sq_nonneg ‖x1‖]
  let R := Real.sqrt T * Real.sqrt (2 * C)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨K, hK⟩ := hgrad_lipschitz (Metric.closedBall x0 (R + M' * T))
    Metric.isBounded_closedBall
  let L : ℝ := K + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let s0 : ℝ → ℝ := fun α => t0 ^ 2 / (2 * (α + 1))
  let eta : ℝ → ℝ := fun α => 2 * Real.sqrt (C * T / (α + 1)) + 2 * R / (α + 1)
  let I : ℝ → ℝ := fun α => |t0 / (α + 1)| * ‖x1‖ + M' * s0 α
  let B : ℝ → ℝ := fun α => (I α + eta α) * Real.exp (L * T) + eta α
  have hdiv : Tendsto (fun α : ℝ => (α + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hs0lim : Tendsto s0 atTop (nhds 0) := by
    convert hdiv.const_mul (t0 ^ 2 / 2) using 1 <;> simp [s0, div_eq_mul_inv]; ring
  have hetalim : Tendsto eta atTop (nhds 0) := by
    have hq := ((hdiv.const_mul (C * T)).sqrt).const_mul 2
    have hr := hdiv.const_mul (2 * R)
    convert hq.add hr using 1 <;> simp [eta, div_eq_mul_inv]
  have hIlim : Tendsto I atTop (nhds 0) := by
    have hi := ((hdiv.const_mul t0).abs).mul_const ‖x1‖
    have hj := hs0lim.const_mul M'
    convert hi.add hj using 1 <;> simp [I, div_eq_mul_inv]
  have hBlim : Tendsto B atTop (nhds 0) := by
    convert ((hIlim.add hetalim).mul_const (Real.exp (L * T))).add hetalim using 1 <;> simp [B]
  have hsmall := hBlim.eventually (Iio_mem_nhds hε)
  have hstart := hs0lim.eventually (Iio_mem_nhds hT)
  have hsmallinit := (hs0lim.const_mul M').eventually (Iio_mem_nhds (by simpa using hε))
  filter_upwards [hsmall, hstart, hsmallinit, eventually_gt_atTop (1 : ℝ)] with α hB hstart hinit hα
  have hA : 0 < α + 1 := by linarith
  have hs0 : 0 < s0 α := by dsimp [s0]; positivity
  obtain ⟨W, Q, htraj, hY0, hW0⟩ := rescaled_avd_time_change P t0 x0 x1 x v a
    hf hgrad_lipschitz hbelow hmin hsol α (by linarith)
  let Y := rescaledTrajectory (x α) α
  obtain ⟨_, _, _, hY, hW, hode⟩ := htraj
  have henergy : ∀ u, s0 α ≤ u →
      u / (α + 1) * ‖W u‖ ^ 2 + (1 / 2 : ℝ) * ∫ q in s0 α..u, ‖W q‖ ^ 2 ≤ C :=
    fun u hu => rescaled_avd_energy_bound P α t0 Y W Q x0 x1 hgrad hY hW hode
      hbelow ht0 hα hY0 hW0 hu
  have hWcont : ContinuousOn W (Set.Icc (s0 α) T) :=
    fun u hu => (hW u hu.1).continuousAt.continuousWithinAt
  have hYbound : ∀ u ∈ Set.Icc (s0 α) T, ‖Y u - x0‖ ≤ R := by
    intro u hu
    have hu0 : 0 ≤ u := hs0.le.trans hu.1
    have hkin : 0 ≤ u / (α + 1) * ‖W u‖ ^ 2 := by positivity
    have hL2 : ∫ q in s0 α..u, ‖W q‖ ^ 2 ≤ 2 * C := by linarith [henergy u hu.1]
    exact (rescaled_displacement_bound Y W x0 (s0 α) u C hu.1 hC hY0 hY
      (hWcont.mono (fun q hq => ⟨hq.1, hq.2.trans hu.2⟩)) hL2).trans
      (by
        dsimp [R]
        exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hs0, hu.2])) (Real.sqrt_nonneg _))
  let Z : ℝ → H := fun u => Y u + (2 / (α + 1)) • (u • W u - (Y u - x0))
  have hZ : ∀ u ∈ Set.Icc (s0 α) T, HasDerivAt Z (-P.grad (Y u)) u :=
    fun u hu => corrected_primitive_hasDeriv P (α + 1) x0 Y W Q
      (hY u hu.1) (hW u hu.1) (hode u hu.1)
  have hetapos : 0 ≤ eta α := by dsimp [eta]; positivity
  have hZclose : ∀ u ∈ Set.Icc (s0 α) T, ‖Z u - Y u‖ ≤ eta α := by
    intro u hu
    have hu0 : 0 ≤ u := hs0.le.trans hu.1
    have hi0 : 0 ≤ ∫ q in s0 α..u, ‖W q‖ ^ 2 :=
      intervalIntegral.integral_nonneg hu.1 (fun q _ => sq_nonneg _)
    have hkin : u / (α + 1) * ‖W u‖ ^ 2 ≤ C := by linarith [henergy u hu.1]
    have hmul := mul_le_mul_of_nonneg_left hkin (div_nonneg hu0 hA.le)
    have hCT : C * u / (α + 1) ≤ C * T / (α + 1) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 hC) hA.le
    have hroot : u / (α + 1) * ‖W u‖ ≤ Real.sqrt (C * T / (α + 1)) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      calc
        (u / (α + 1) * ‖W u‖) ^ 2 = u / (α + 1) * (u / (α + 1) * ‖W u‖ ^ 2) := by ring
        _ ≤ u / (α + 1) * C := hmul
        _ = C * u / (α + 1) := by ring
        _ ≤ C * T / (α + 1) := hCT
    calc
      ‖Z u - Y u‖ = (2 / (α + 1)) * ‖u • W u - (Y u - x0)‖ := by
        dsimp [Z]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      _ ≤ (2 / (α + 1)) * (u * ‖W u‖ + R) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hu0]) (hYbound u hu))
      _ ≤ eta α := by
        dsimp [eta]
        have hh := mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ 2 by norm_num)
        convert add_le_add hh (le_refl (2 * R / (α + 1))) using 1 <;> ring
  have hIpos : 0 ≤ I α := by dsimp [I]; positivity
  have hZinitial : ‖Z (s0 α) - y (s0 α)‖ ≤ I α := by
    have hz0 : Z (s0 α) = x0 + (t0 / (α + 1)) • x1 := by
      dsimp [Z]
      change Y (s0 α) + _ = _
      rw [show Y (s0 α) = x0 from hY0, show W (s0 α) = ((α + 1) / t0) • x1 from hW0, sub_self, sub_zero, smul_smul, smul_smul]
      congr 1
      dsimp [s0]
      field_simp [hA.ne', ht0.ne']
      <;> module
    rw [hz0]
    calc
      ‖x0 + (t0 / (α + 1)) • x1 - y (s0 α)‖ ≤
          ‖(t0 / (α + 1)) • x1‖ + ‖y (s0 α) - x0‖ := by
        convert (norm_sub_le ((t0 / (α + 1)) • x1) (y (s0 α) - x0)) using 1 <;> congr 1 <;> abel
      _ ≤ I α := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (hydisp _ ⟨hs0.le, hstart.le⟩)
  have herror : ∀ u ∈ Set.Icc (s0 α) T,
      ‖Z u - y u‖ ≤ (I α + eta α) * Real.exp (L * T) := by
    have hd : ∀ u ∈ Set.Icc (s0 α) T,
        HasDerivAt (fun q => Z q - y q) (-(P.grad (Y u) - P.grad (y u))) u := by
      intro u hu
      convert (hZ u hu).sub (hy u (hs0.le.trans hu.1)) using 1
      have hv := eq_neg_of_add_eq_zero_left (hyode u (hs0.le.trans hu.1))
      rw [hv]
      module
    have hG := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun q => Z q - y q) (f' := fun q => -(P.grad (Y q) - P.grad (y q)))
      (δ := I α) (K := L) (ε := L * eta α)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt) hZinitial (by
        intro u hu
        have hu' : u ∈ Set.Icc (s0 α) T := ⟨hu.1, hu.2.le⟩
        have hYmem : Y u ∈ Metric.closedBall x0 (R + M' * T) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (hYbound u hu').trans (by nlinarith [mul_nonneg hM' hT.le])
        have hymem : y u ∈ Metric.closedBall x0 (R + M' * T) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          exact (hydisp u ⟨hs0.le.trans hu.1, hu.2.le⟩).trans (by nlinarith [mul_le_mul_of_nonneg_left hu.2.le hM', hR])
        have hlip := hK.norm_sub_le hYmem hymem
        have hdist : ‖Y u - y u‖ ≤ ‖Z u - y u‖ + eta α := by
          calc
            ‖Y u - y u‖ ≤ ‖Y u - Z u‖ + ‖Z u - y u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ eta α + ‖Z u - y u‖ := add_le_add (by simpa [norm_sub_rev] using hZclose u hu') le_rfl
            _ = _ := add_comm _ _
        rw [norm_neg]
        have hKL : (K : ℝ) ≤ L := by dsimp [L]; linarith
        calc
          ‖P.grad (Y u) - P.grad (y u)‖ ≤ (K : ℝ) * ‖Y u - y u‖ := hlip
          _ ≤ L * (‖Z u - y u‖ + eta α) := mul_le_mul hKL hdist (norm_nonneg _) hL.le
          _ = _ := by ring)
    intro u hu
    have hg := hG u hu
    rw [gronwallBound_of_K_ne_0 hL.ne'] at hg
    have htime : Real.exp (L * (u - s0 α)) ≤ Real.exp (L * T) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hu.2]
    have hexp : 1 ≤ Real.exp (L * (u - s0 α)) := Real.one_le_exp (by nlinarith [hu.1])
    have hcancel : L * eta α / L = eta α := by field_simp
    rw [hcancel] at hg
    calc
      ‖Z u - y u‖ ≤ I α * Real.exp (L * (u - s0 α)) + eta α *
          (Real.exp (L * (u - s0 α)) - 1) := hg
      _ ≤ (I α + eta α) * Real.exp (L * T) := by nlinarith
  intro u hu
  by_cases hus : u ≤ s0 α
  · rw [extendedRescaledTrajectory, if_pos hus, norm_sub_rev]
    exact (hydisp u hu).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hus hM') hinit)
  · have hu' : u ∈ Set.Icc (s0 α) T := ⟨(lt_of_not_ge hus).le, hu.2⟩
    rw [extendedRescaledTrajectory, if_neg hus]
    calc
      ‖Y u - y u‖ ≤ ‖Y u - Z u‖ + ‖Z u - y u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ eta α + (I α + eta α) * Real.exp (L * T) :=
        add_le_add (by simpa [norm_sub_rev] using hZclose u hu') (herror u hu')
      _ = B α := by dsimp [B]; ring
      _ < ε := hB

end AttouchComplexity
