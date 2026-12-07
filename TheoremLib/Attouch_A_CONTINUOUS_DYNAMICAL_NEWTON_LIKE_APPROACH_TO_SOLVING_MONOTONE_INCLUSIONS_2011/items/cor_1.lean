import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_2

namespace AttouchSvaiter2011

open MeasureTheory
open scoped RealInnerProductSpace

/-- A fixed real inner-product projection preserves absolute continuity. -/
private theorem ac_real_inner_const
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {a b : ℝ} (w : H)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun u => inner ℝ (f u) w) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero (fun E => ?_) (fun E => ?_)
    (by simpa using hf.const_mul ‖w‖)
  · exact Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Real.dist_eq]
    rw [← inner_sub_left]
    calc
      |inner ℝ (f (E.2 i).1 - f (E.2 i).2) w| ≤
          ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖w‖ * dist (f (E.2 i).1) (f (E.2 i).2) := by
          rw [dist_eq_norm_sub, mul_comm]

/-- The real inner product of two absolutely continuous Hilbert paths is absolutely continuous. -/
private theorem ac_real_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun u => inner ℝ (f u) (g u)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero' ?_ ?_
    (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Filter.eventually_inf_principal]
    filter_upwards with E hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq] at hE
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    have hleft := hE.left i hi
    have hright := hleft
    rw [Real.dist_eq]
    calc
      |inner ℝ (f (E.2 i).1) (g (E.2 i).1) -
          inner ℝ (f (E.2 i).2) (g (E.2 i).2)|
          = |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2) +
              inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| := by
              congr 1
              rw [inner_sub_right, inner_sub_left]
              ring
      _ ≤ |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)| +
            |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| := abs_add_le _ _
      _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) +
            D * dist (f (E.2 i).1) (f (E.2 i).2) := by
              gcongr
              · calc
                  |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2)| ≤
                      ‖f (E.2 i).1‖ * ‖g (E.2 i).1 - g (E.2 i).2‖ :=
                        abs_real_inner_le_norm _ _
                  _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) := by
                    rw [dist_eq_norm_sub]
                    exact mul_le_mul_of_nonneg_right (hC _ hleft.left) (norm_nonneg _)
              · calc
                  |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| ≤
                      ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ :=
                        abs_real_inner_le_norm _ _
                  _ ≤ D * dist (f (E.2 i).1) (f (E.2 i).2) := by
                    rw [dist_eq_norm_sub]
                    calc
                      ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ ≤
                          ‖f (E.2 i).1 - f (E.2 i).2‖ * D :=
                        mul_le_mul_of_nonneg_left (hD _ hright.right) (norm_nonneg _)
                      _ = D * ‖f (E.2 i).1 - f (E.2 i).2‖ := mul_comm _ _

private theorem ac_norm_sq_half
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun u => ‖f u‖ ^ 2 / 2) a b := by
  have hinner := (ac_real_inner hf hf).const_mul (1 / 2 : ℝ)
  convert hinner using 1
  all_goals ext u
  all_goals simp
  all_goals ring

/-- An absolutely continuous real function with nonpositive derivative a.e. is antitone. -/
private theorem ac_le_of_ae_deriv_nonpos
    {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hderiv : ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.Icc a b → deriv g u ≤ 0) :
    g b ≤ g a := by
  have hderiv' : deriv g ≤ᶠ[ae (MeasureTheory.volume.restrict (Set.Icc a b))]
      fun _ => (0 : ℝ) := by
    change ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b), deriv g u ≤ 0
    filter_upwards [MeasureTheory.ae_restrict_of_ae hderiv,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu huu
    exact hu huu
  have hint : ∫ u in a..b, deriv g u ≤ ∫ _u in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_ae_restrict hab hg.intervalIntegrable_deriv
      intervalIntegrable_const hderiv'
  rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_const] at hint
  simpa using hint

/-- An a.e. speed bound for an absolutely continuous Hilbert path gives an endpoint bound. -/
private theorem ac_norm_sub_le_of_ae_hasDerivAt_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f df : ℝ → H} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.Icc a b → HasDerivAt f (df u) u)
    (hbound : ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.Icc a b → ‖df u‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) := by
  let w : H := f b - f a
  let p : ℝ := ‖w‖
  by_cases hp0 : p = 0
  · have hw : w = 0 := norm_eq_zero.mp hp0
    rw [show f b - f a = w by rfl, hw]
    simpa using mul_nonneg hC (sub_nonneg.mpr hab)
  have hp : 0 < p := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hp0)
  let q : ℝ → ℝ := fun u => inner ℝ (f u) w
  have hq : AbsolutelyContinuousOnInterval q a b := ac_real_inner_const w hf
  have hqderiv : ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.Icc a b → deriv q u ≤ C * p := by
    filter_upwards [hderiv, hbound] with u hdu hbu hu
    have hqdu : HasDerivAt q (inner ℝ (df u) w) u := by
      simpa [q] using hdu hu |>.inner ℝ (hasDerivAt_const u w)
    rw [hqdu.deriv]
    calc
      inner ℝ (df u) w ≤ ‖df u‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (hbu hu) (norm_nonneg _)
      _ = C * p := rfl
  have hqint : ∫ u in a..b, deriv q u ≤ ∫ _u in a..b, C * p :=
    intervalIntegral.integral_mono_ae_restrict hab hq.intervalIntegrable_deriv
      intervalIntegrable_const (by
        change ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b),
          deriv q u ≤ C * p
        filter_upwards [MeasureTheory.ae_restrict_of_ae hqderiv,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu huu
        exact hu huu)
  have hqeq : q b - q a = p ^ 2 := by
    dsimp [q, w, p]
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hq.integral_deriv_eq_sub, intervalIntegral.integral_const] at hqint
  rw [hqeq] at hqint
  have hpp : p * p ≤ p * (C * (b - a)) := by
    convert hqint using 1 <;> ring
  have := le_of_mul_le_mul_left hpp hp
  change p ≤ C * (b - a)
  exact this

private theorem sInf_lambda_image_Icc_pos
    {lambda : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hcont : Continuous lambda)
    (hpos : ∀ t, 0 ≤ t → 0 < lambda t) :
    0 < sInf (lambda '' Set.Icc 0 b) ∧
      ∀ u ∈ Set.Icc 0 b, sInf (lambda '' Set.Icc 0 b) ≤ lambda u := by
  obtain ⟨z, hz, hmin, hle⟩ :=
    isCompact_Icc.exists_sInf_image_eq_and_le (Set.nonempty_Icc.mpr hb.le) hcont.continuousOn
  constructor
  · rw [hmin]
    exact hpos z hz.1
  · intro u hu
    rw [hmin]
    exact hle u hu

/-- Corollary 3.2: monotonicity of the velocity norm and local Lipschitz bounds. -/
theorem velocity_norm_and_lipschitz_bounds :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda : ℝ → ℝ) (x0 v0 : H),
      SetValuedOperator.IsMonotone T →
      Continuous lambda →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b →
        AbsolutelyContinuousOnInterval x 0 b ∧ AbsolutelyContinuousOnInterval v 0 b) →
      IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      (∀ s t, 0 ≤ s → s ≤ t → ‖v t‖ ≤ ‖v s‖) ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → ‖v t - v s‖ ≤ ‖v0‖ * |t - s|) ∧
      (∀ b, 0 < b → ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b →
        ‖x t - x s‖ ≤ (‖v0‖ / sInf (lambda '' Set.Icc 0 b)) * |t - s|) ∧
      ((∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ lambda t) →
        ∃ L, ∀ s t, 0 ≤ s → 0 ≤ t → ‖x t - x s‖ ≤ L * |t - s|) := by
  intro H _ _ T x v lambda x0 v0 hT hlambda_cont hlambda_pos hac hsol hderiv
  have hE := strong_solution_energy_inequalities T x v lambda x0 v0 hT hsol hlambda_pos
  rcases hsol with ⟨hxc, hvc, habs, hmem, hode, hx0, hv0⟩
  have henergy_deriv : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      HasDerivAt (fun r => ‖v r‖ ^ 2 / 2) (inner ℝ (v u) (deriv v u)) u := by
    filter_upwards [hderiv] with u hu hudef
    obtain ⟨_, hvd⟩ := hu hudef
    convert hvd.norm_sq.const_mul (1 / 2 : ℝ) using 1 <;> ring
  have henergy_nonpos : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      deriv (fun r => ‖v r‖ ^ 2 / 2) u ≤ 0 := by
    filter_upwards [henergy_deriv, hE] with u hder hineq hu
    rcases hineq hu with ⟨_, _, _, _, _, _, h55zero, _⟩
    exact (hder hu).deriv.symm ▸ h55zero
  have hvelocity_deriv_le : ∀ᵐ u ∂MeasureTheory.volume, 0 ≤ u →
      ‖deriv v u‖ ≤ ‖v u‖ := by
    filter_upwards [hE] with u hineq hu
    rcases hineq hu with ⟨_, _, _, _, _, _, _, h56⟩
    have hterm : 0 ≤ lambda u ^ 2 * ‖deriv x u‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hsq : ‖deriv v u‖ ^ 2 ≤ ‖v u‖ ^ 2 := by nlinarith
    exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  have hvmono : ∀ s t, 0 ≤ s → s ≤ t → ‖v t‖ ≤ ‖v s‖ := by
    intro s t hs hst
    rcases hst.eq_or_lt with rfl | hlt
    · rfl
    · have ht : 0 < t := lt_of_le_of_lt hs hlt
      have hvac : AbsolutelyContinuousOnInterval v s t :=
        (hac t ht).2.mono (by
          rw [Set.uIcc_of_le hst, Set.uIcc_of_le (by linarith)]
          exact Set.Icc_subset_Icc hs le_rfl)
      have hsq : ‖v t‖ ^ 2 / 2 ≤ ‖v s‖ ^ 2 / 2 :=
        ac_le_of_ae_deriv_nonpos hst (ac_norm_sq_half hvac) (by
          filter_upwards [henergy_nonpos] with u hu huu
          exact hu (le_trans hs huu.1))
      apply sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
      nlinarith
  have hvendpoint : ∀ s t, 0 ≤ s → s ≤ t →
      ‖v t - v s‖ ≤ ‖v0‖ * (t - s) := by
    intro s t hs hst
    have ht : 0 < t + 1 := by linarith
    have hvac : AbsolutelyContinuousOnInterval v s t :=
      (hac (t + 1) ht).2.mono (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc hs (by linarith))
    apply ac_norm_sub_le_of_ae_hasDerivAt_le hst (norm_nonneg _) hvac
    · filter_upwards [hderiv] with u hu huu
      exact (hu (le_trans hs huu.1)).2
    · filter_upwards [hvelocity_deriv_le] with u hu huu
      calc
        ‖deriv v u‖ ≤ ‖v u‖ := hu (le_trans hs huu.1)
        _ ≤ ‖v 0‖ := hvmono 0 u le_rfl (le_trans hs huu.1)
        _ = ‖v0‖ := by rw [hv0]
  have hxspeed_local : ∀ b c, 0 < c →
      (∀ u, u ∈ Set.Icc 0 b → c ≤ lambda u) →
      ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b → s ≤ t →
      ∀ᵐ u ∂MeasureTheory.volume, u ∈ Set.Icc s t → ‖deriv x u‖ ≤ ‖v0‖ / c := by
    intro b c hc hclower s t hs ht hst
    filter_upwards [hderiv, hE] with u hdu hineq hu
    have hu0b : u ∈ Set.Icc 0 b := ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
    rcases hineq hu0b.1 with ⟨_, _, _, _, _, _, _, h56⟩
    have hsq : (lambda u * ‖deriv x u‖) ^ 2 ≤ ‖v u‖ ^ 2 := by
      have hdv : 0 ≤ ‖deriv v u‖ ^ 2 := sq_nonneg _
      nlinarith [h56]
    have hprod : lambda u * ‖deriv x u‖ ≤ ‖v u‖ := by
      apply sq_le_sq₀ (mul_nonneg (le_of_lt (hlambda_pos u hu0b.1)) (norm_nonneg _))
        (norm_nonneg _) |>.mp
      exact hsq
    have hcv : c * ‖deriv x u‖ ≤ ‖v0‖ := by
      calc
        c * ‖deriv x u‖ ≤ lambda u * ‖deriv x u‖ :=
          mul_le_mul_of_nonneg_right (hclower u hu0b) (norm_nonneg _)
        _ ≤ ‖v u‖ := hprod
        _ ≤ ‖v 0‖ := hvmono 0 u le_rfl hu0b.1
        _ = ‖v0‖ := by rw [hv0]
    exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hcv)
  have hxendpoint_local : ∀ b c, 0 < b → 0 < c →
      (∀ u, u ∈ Set.Icc 0 b → c ≤ lambda u) →
      ∀ s t, s ∈ Set.Icc 0 b → t ∈ Set.Icc 0 b → s ≤ t →
      ‖x t - x s‖ ≤ (‖v0‖ / c) * (t - s) := by
    intro b c hb hc hclower s t hs ht hst
    have hxac : AbsolutelyContinuousOnInterval x s t :=
      (hac b hb).1.mono (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc hs.1 ht.2)
    apply ac_norm_sub_le_of_ae_hasDerivAt_le hst (div_nonneg (norm_nonneg _) hc.le) hxac
    · filter_upwards [hderiv] with u hu huu
      exact (hu (le_trans hs.1 huu.1)).1
    · exact hxspeed_local b c hc hclower s t hs ht hst
  refine ⟨hvmono, ?_, ?_, ?_⟩
  · intro s t hs ht
    rcases le_total s t with hst | hts
    · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hvendpoint s t hs hst
    · have h := hvendpoint t s ht hts
      simpa [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using h
  · intro b hb s t hs ht
    obtain ⟨hm, hmlower⟩ := sInf_lambda_image_Icc_pos hb hlambda_cont hlambda_pos
    rcases le_total s t with hst | hts
    · simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using
        hxendpoint_local b (sInf (lambda '' Set.Icc 0 b)) hb hm hmlower s t hs ht hst
    · have h := hxendpoint_local b (sInf (lambda '' Set.Icc 0 b)) hb hm hmlower
        t s ht hs hts
      simpa [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using h
  · rintro ⟨c, hc, hclower⟩
    refine ⟨‖v0‖ / c, ?_⟩
    intro s t hs ht
    rcases le_total s t with hst | hts
    · have h := hxendpoint_local (t + 1) c (by linarith) hc
        (fun u hu => hclower u hu.1) s t
        ⟨hs, by linarith⟩ ⟨ht, by linarith⟩ hst
      simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using h
    · have h := hxendpoint_local (s + 1) c (by linarith) hc
        (fun u hu => hclower u hu.1) t s
        ⟨ht, by linarith⟩ ⟨hs, by linarith⟩ hts
      simpa [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)] using h

end AttouchSvaiter2011
