import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Foundation.SetValued.MaximalMonotone

/-! The zero-set ball lemmas are supplied canonically by Foundation. -/
recall monotone_ball_zero_lower_bound
recall exists_closedBall_subset_zeros_of_nonempty_interior

namespace AttouchSvaiter2011

open Filter
open Topology


/-- The derivative of the squared distance energy along a differentiable path. -/
private theorem radial_flow_energy_deriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (z dz : ℝ → H) (p : H) {t : ℝ} (ht : 0 ≤ t)
    (hderiv : ∀ t, 0 ≤ t → HasDerivAt z (dz t) t) :
    HasDerivAt (fun u => (1 / 2 : ℝ) * ‖z u - p‖ ^ 2)
      (inner ℝ (dz t) (z t - p)) t := by
  have hz : HasDerivAt (fun u => z u - p) (dz t) t :=
    (hderiv t ht).sub_const p
  convert hz.norm_sq.const_mul (1 / 2 : ℝ) using 1 <;>
    simp only [one_div, real_inner_comm] <;> ring

/-- An integrable residual admits times going to infinity at which it tends to zero. -/
private theorem integrable_residual_selector
    {H : Type*} [NormedAddCommGroup H] (dz : ℝ → H)
    (hInt : MeasureTheory.IntegrableOn dz (Set.Ioi (0 : ℝ)) MeasureTheory.volume) :
    ∃ τ : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) ≤ τ n) ∧ Tendsto τ atTop atTop ∧
      Tendsto (fun n => dz (τ n)) atTop (𝓝 0) := by
  have hchoice : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ‖dz t‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra! hbad
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have htailInt : MeasureTheory.Integrable dz
        (MeasureTheory.volume.restrict (Set.Ioi (n : ℝ))) := by
      apply hInt.integrable.mono_measure
      exact MeasureTheory.Measure.restrict_mono (by
        intro x hx
        exact lt_of_le_of_lt (Nat.cast_nonneg n) (show (n : ℝ) < x from hx)) le_rfl
    let residualIntegral : ENNReal := ∫⁻ u in Set.Ioi (n : ℝ), ENNReal.ofReal ‖dz u‖
    have hfinite : residualIntegral < ⊤ := by
      simpa only [residualIntegral] using
        ((MeasureTheory.hasFiniteIntegral_iff_norm dz).mp htailInt.hasFiniteIntegral)
    let constantIntegral : ENNReal := ∫⁻ _ in Set.Ioi (n : ℝ), ENNReal.ofReal ε
    have hmono : constantIntegral ≤ residualIntegral := by
      apply MeasureTheory.lintegral_mono_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hbad u (le_of_lt hu)))
    have htop : constantIntegral = ⊤ := by
      dsimp [constantIntegral]
      rw [MeasureTheory.lintegral_const,
        MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioi, ENNReal.mul_top]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hε)
    exact (not_le_of_gt hfinite) (by simpa [htop] using hmono)
  choose τ hτlower hτsmall using hchoice
  refine ⟨τ, hτlower, ?_, ?_⟩
  · apply Filter.tendsto_atTop.2
    intro b
    rcases exists_nat_ge b with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans ((Nat.cast_le.2 hn).trans (hτlower n))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hτsmall
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))

/-- A maximal-monotone flow converges strongly when its zero set has nonempty interior. -/
theorem strong_convergence_of_flow_with_interior_zero_set
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (z dz : ℝ → H)
    (hzeros : (interior A.zeros).Nonempty)
    (hflow : ∀ t, 0 ≤ t → HasDerivAt z (dz t) t ∧ -dz t ∈ A (z t))
    (hzFTC : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → z t - z s = ∫ u in s..t, dz u)
    (hlocalInt : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      IntervalIntegrable dz MeasureTheory.volume s t) :
    ∃ zbar, 0 ∈ A zbar ∧ Tendsto z atTop (𝓝 zbar) := by
  rcases exists_closedBall_subset_zeros_of_nonempty_interior A hzeros with ⟨p, r, hr, hball⟩
  have hradial : ∀ t : ℝ, 0 ≤ t → r * ‖-dz t‖ ≤ inner ℝ (-dz t) (z t - p) := by
    intro t ht
    exact monotone_ball_zero_lower_bound A hA hr hball (hflow t ht).2
  have hdescent : ∀ t : ℝ, 0 ≤ t → r * ‖dz t‖ ≤ -inner ℝ (dz t) (z t - p) := by
    intro t ht
    simpa [norm_neg, inner_neg_left] using hradial t ht
  let E : ℝ → ℝ := fun u => (1 / 2 : ℝ) * ‖z u - p‖ ^ 2
  have hEderiv : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt E (inner ℝ (dz u) (z u - p)) u := by
    intro u hu
    simpa only [E] using radial_flow_energy_deriv z dz p hu (fun v hv => (hflow v hv).1)
  have hEderiv_nonpos : ∀ u : ℝ, 0 ≤ u → deriv E u ≤ 0 := by
    intro u hu
    have hnonneg : 0 ≤ r * ‖dz u‖ := mul_nonneg hr.le (norm_nonneg _)
    have hle : inner ℝ (dz u) (z u - p) ≤ 0 := by
      linarith [hdescent u hu]
    simpa only [(hEderiv u hu).deriv] using hle
  have hEanti : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · intro u hu
      exact (hEderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      exact (hEderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      exact hEderiv_nonpos u (interior_subset hu)
  have hEnonneg : ∀ u : ℝ, 0 ≤ E u := by
    intro u
    dsimp [E]
    positivity
  have hEbound : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → E t ≤ E s := by
    intro s t hs hst
    exact hEanti hs (le_trans hs hst) hst
  have hznorm_bound : ∀ t : ℝ, 0 ≤ t → ‖z t - p‖ ≤ ‖z 0 - p‖ := by
    intro t ht
    have hE := hEbound (s := 0) (t := t) le_rfl ht
    dsimp [E] at hE
    have hleft : 0 ≤ ‖z t - p‖ := norm_nonneg _
    have hright : 0 ≤ ‖z 0 - p‖ := norm_nonneg _
    nlinarith
  have hscalarInt : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      IntervalIntegrable (fun u => inner ℝ (dz u) (z u - p)) MeasureTheory.volume s t := by
    intro s t hs hst
    have hcontz : ContinuousOn z (Set.uIoc s t) := by
      apply continuousOn_of_forall_continuousAt
      intro u hu
      have hsu : s ≤ u := le_of_lt (by simpa [Set.mem_uIoc, min_eq_left hst] using hu.1)
      exact ((hflow u (le_trans hs hsu)).1).continuousAt
    apply IntervalIntegrable.mono_fun' ((hlocalInt hs hst).norm.const_mul ‖z 0 - p‖)
    · exact ((hlocalInt hs hst).aestronglyMeasurable_restrict_uIoc).inner
        ((hcontz.sub continuousOn_const).aestronglyMeasurable measurableSet_uIoc)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with u hu
      calc
        ‖inner ℝ (dz u) (z u - p)‖ ≤ ‖dz u‖ * ‖z u - p‖ := norm_inner_le_norm _ _
        _ ≤ ‖dz u‖ * ‖z 0 - p‖ :=
          mul_le_mul_of_nonneg_left
            (hznorm_bound u (by
              have hsu : s ≤ u := le_of_lt (by
                simpa [Set.mem_uIoc, min_eq_left hst] using hu.1)
              exact le_trans hs hsu))
            (norm_nonneg _)
        _ = ‖z 0 - p‖ * ‖dz u‖ := mul_comm _ _
  have hlength : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      r * (∫ u in s..t, ‖dz u‖) ≤ E s - E t := by
    intro s t hs hst
    have hEcont : ContinuousOn E (Set.Icc s t) := by
      apply continuousOn_of_forall_continuousAt
      intro u hu
      exact (hEderiv u (le_trans hs hu.1)).continuousAt
    have hFTC : (∫ u in s..t, inner ℝ (dz u) (z u - p)) = E t - E s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hEcont
        (fun u hu => hEderiv u (le_trans hs hu.1.le)) (hscalarInt hs hst)
    have hmono : (∫ u in s..t, r * ‖dz u‖) ≤
        ∫ u in s..t, -inner ℝ (dz u) (z u - p) := by
      apply intervalIntegral.integral_mono_on hst
          ((hlocalInt hs hst).norm.const_mul r) (hscalarInt hs hst).neg
      intro u hu
      exact hdescent u (le_trans hs hu.1)
    calc
      r * (∫ u in s..t, ‖dz u‖) = ∫ u in s..t, r * ‖dz u‖ := by
        rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ u in s..t, -inner ℝ (dz u) (z u - p) := hmono
      _ = -(∫ u in s..t, inner ℝ (dz u) (z u - p)) := by
        rw [intervalIntegral.integral_neg]
      _ = E s - E t := by rw [hFTC]; ring
  have hlength_bound : ∀ ⦃t : ℝ⦄, 0 ≤ t →
      (∫ u in 0..t, ‖dz u‖) ≤ E 0 / r := by
    intro t ht
    have h := hlength (s := 0) (t := t) le_rfl ht
    have hEt : 0 ≤ E t := hEnonneg t
    have hE0 : E t ≤ E 0 := hEbound le_rfl ht
    apply (le_div_iff₀ hr).2
    nlinarith
  have hL1 : MeasureTheory.IntegrableOn dz (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (f := dz) (μ := MeasureTheory.volume) (b := fun t : ℝ => t) (l := atTop)
      (E 0 / r) 0
    · intro t
      by_cases ht : 0 ≤ t
      · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
        exact hlocalInt le_rfl ht
      · rw [show Set.Ioc (0 : ℝ) t = ∅ by
          ext x
          simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
          intro hx
          linarith [hx.1, hx.2]]
        exact MeasureTheory.integrableOn_empty
    · exact tendsto_id
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hlength_bound ht
  let zbar : H := z 0 + ∫ u in Set.Ioi (0 : ℝ), dz u
  have hintlim : Tendsto (fun t : ℝ => ∫ u in 0..t, dz u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), dz u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (f := dz)
      (μ := MeasureTheory.volume) 0 hL1 tendsto_id
  have hzlim : Tendsto z atTop (𝓝 zbar) := by
    have hsum : Tendsto (fun t : ℝ => z 0 + ∫ u in 0..t, dz u) atTop (𝓝 zbar) := by
      simpa only [zbar] using (tendsto_const_nhds.add hintlim)
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h := hzFTC (s := 0) (t := t) le_rfl ht
    rw [sub_eq_iff_eq_add] at h
    simpa [add_comm] using h.symm
  rcases integrable_residual_selector dz hL1 with ⟨τ, hτlower, hτtop, hdzτ⟩
  have hzτ : Tendsto (fun n => z (τ n)) atTop (𝓝 zbar) := hzlim.comp hτtop
  have hweak : Tendsto (fun n => toWeakSpace ℝ H (z (τ n))) atTop
      (𝓝 (toWeakSpace ℝ H zbar)) := by
    simpa [toWeakSpaceCLM_eq_toWeakSpace] using
      ((toWeakSpaceCLM ℝ H).continuous.tendsto zbar).comp hzτ
  have hneg : Tendsto (fun n => -dz (τ n)) atTop (𝓝 0) := by
    simpa using hdzτ.neg
  have hmem : ∀ n : ℕ, -dz (τ n) ∈ A (z (τ n)) := by
    intro n
    exact (hflow (τ n) (le_trans (Nat.cast_nonneg n) (hτlower n))).2
  have hzero : 0 ∈ A zbar :=
    maximal_monotone_graph_weak_strong_closed A hA (fun n => z (τ n))
      (fun n => -dz (τ n)) zbar 0 hweak hneg hmem
  exact ⟨zbar, hzero, hzlim⟩

end AttouchSvaiter2011
