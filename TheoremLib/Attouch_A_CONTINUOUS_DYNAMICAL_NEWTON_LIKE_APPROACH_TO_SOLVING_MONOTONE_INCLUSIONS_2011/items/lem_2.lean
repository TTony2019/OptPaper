import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_5
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_2

namespace AttouchSvaiter2011

private theorem ac_norm
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖f t‖) a b := by
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero'
  · exact Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => dist_nonneg
  · exact Filter.Eventually.of_forall fun E =>
      Finset.sum_le_sum fun i hi => dist_norm_norm_le _ _
  · simpa only [dist_eq_norm] using hf

private theorem ac_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} {f g : ℝ → H}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => inner ℝ (f t) (g t)) a b := by
  have hff := (ac_norm hf).fun_mul (ac_norm hf)
  have hgg := (ac_norm hg).fun_mul (ac_norm hg)
  have hsub := (ac_norm (hf.sub hg)).fun_mul (ac_norm (hf.sub hg))
  have h := ((hff.add hgg).sub hsub).const_mul (1 / 2 : ℝ)
  convert h using 1
  ext t
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem ac_inv_on_pos
    {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf : AbsolutelyContinuousOnInterval f 0 b)
    (hpos : ∀ s ∈ Set.Icc 0 b, 0 < f s) :
    AbsolutelyContinuousOnInterval (fun s => (f s)⁻¹) 0 b := by
  have hcont : ContinuousOn f (Set.Icc 0 b) := by
    simpa [Set.uIcc_of_le hb.le] using hf.continuousOn
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hb.le) hcont
  let m : ℝ := f c
  have hc' : c ∈ Set.Icc 0 b := by simpa [Set.uIcc_of_le hb.le] using hc
  have hmpos : 0 < m := hpos c hc'
  have hm : ∀ s ∈ Set.Icc 0 b, m ≤ f s := by
    intro s hs
    apply hmin
    simpa [Set.uIcc_of_le hb.le] using hs
  have hscaled := hf.const_mul (m⁻¹ * m⁻¹)
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  refine @squeeze_zero' (ℕ × (ℕ → ℝ × ℝ))
    (fun E => ∑ i ∈ Finset.range E.1,
      dist ((f (E.2 i).1)⁻¹) ((f (E.2 i).2)⁻¹))
    (fun E => (m⁻¹ * m⁻¹) * ∑ i ∈ Finset.range E.1,
      dist (f (E.2 i).1) (f (E.2 i).2))
    (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
      Filter.principal (AbsolutelyContinuousOnInterval.disjWithin 0 b)) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [Filter.eventually_inf_principal]
    filter_upwards with E hE
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rcases hE.left i hi with ⟨hleft, hright⟩
    have hleft' : (E.2 i).1 ∈ Set.Icc 0 b := by
      simpa [Set.uIcc_of_le hb.le] using hleft
    have hright' : (E.2 i).2 ∈ Set.Icc 0 b := by
      simpa [Set.uIcc_of_le hb.le] using hright
    have hp : 0 < f (E.2 i).1 := hpos _ hleft'
    have hq : 0 < f (E.2 i).2 := hpos _ hright'
    have hmp : m ≤ f (E.2 i).1 := hm _ hleft'
    have hmq : m ≤ f (E.2 i).2 := hm _ hright'
    rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hp.ne' hq.ne', abs_div]
    rw [abs_mul, abs_of_pos hp, abs_of_pos hq]
    have hprod : m * m ≤ f (E.2 i).1 * f (E.2 i).2 :=
      mul_le_mul hmp hmq (le_of_lt hmpos) (le_of_lt hp)
    have hinv : (f (E.2 i).1 * f (E.2 i).2)⁻¹ ≤ (m * m)⁻¹ :=
      inv_le_inv₀ (mul_pos hp hq) (mul_pos hmpos hmpos) |>.mpr hprod
    calc
      |f (E.2 i).2 - f (E.2 i).1| / (f (E.2 i).1 * f (E.2 i).2) ≤
          |f (E.2 i).2 - f (E.2 i).1| * (m * m)⁻¹ := by
            rw [div_eq_mul_inv]
            gcongr
      _ = (m⁻¹ * m⁻¹) * |f (E.2 i).1 - f (E.2 i).2| := by
            rw [abs_sub_comm]
            field_simp [hmpos.ne']
  · unfold AbsolutelyContinuousOnInterval at hscaled
    convert hscaled using 1
    ext E
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change m⁻¹ * m⁻¹ * |f (E.2 i).1 - f (E.2 i).2| =
      |m⁻¹ * m⁻¹ * f (E.2 i).1 - m⁻¹ * m⁻¹ * f (E.2 i).2|
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hmpos.le)
      (inv_nonneg.mpr hmpos.le))]

private theorem lyapunovU_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : SetValuedOperator H H) (xhat : H) (hxhat : 0 ∈ T xhat)
    (lambda : ℝ → ℝ) (x v : ℝ → H) {t : ℝ}
    (hlam : 0 < lambda t)
    (hinner : 0 ≤ inner ℝ (x t - xhat) (v t)) :
    (1 / 2 : ℝ) * ‖x t - xhat‖ ^ 2 ≤ lyapunovU T xhat hxhat lambda x v t := by
  unfold lyapunovU
  have hinv : 0 ≤ (lambda t)⁻¹ := inv_nonneg.mpr hlam.le
  have hterm : 0 ≤ (lambda t)⁻¹ * inner ℝ (x t - xhat) (v t) :=
    mul_nonneg hinv hinner
  linarith

private theorem lyapunovU_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : SetValuedOperator H H) (xhat : H) (hxhat : 0 ∈ T xhat)
    (lambda : ℝ → ℝ) (x v : ℝ → H) (dlambda : ℝ → ℝ) {t : ℝ}
    (hlam : 0 < lambda t) (hxd : HasDerivAt x (deriv x t) t)
    (hvd : HasDerivAt v (deriv v t) t) (hdl : HasDerivAt lambda (dlambda t) t)
    (hode : (lambda t) • deriv x t + deriv v t + v t = 0) :
    HasDerivAt (lyapunovU T xhat hxhat lambda x v)
      (-((lambda t + dlambda t) / lambda t ^ 2) * inner ℝ (x t - xhat) (v t) +
        (lambda t)⁻¹ * inner ℝ (deriv x t) (v t)) t := by
  have hsub : HasDerivAt (fun s => x s - xhat) (deriv x t) t := by
    simpa using hxd.sub_const xhat
  have hsq : HasDerivAt (fun s => ‖x s - xhat‖ ^ 2)
      (2 * inner ℝ (x t - xhat) (deriv x t)) t := by
    simpa using hsub.norm_sq
  have hfirst : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖x s - xhat‖ ^ 2)
      (inner ℝ (x t - xhat) (deriv x t)) t := by
    convert hsq.const_mul (1 / 2 : ℝ) using 1 <;> ring
  have hinv : HasDerivAt (fun s => (lambda s)⁻¹)
      (-(dlambda t) / lambda t ^ 2) t := by
    convert hdl.inv hlam.ne' using 1 <;> field_simp <;> ring
  have hinner : HasDerivAt (fun s => inner ℝ (x s - xhat) (v s))
      (inner ℝ (x t - xhat) (deriv v t) + inner ℝ (deriv x t) (v t)) t := by
    simpa using hsub.inner ℝ hvd
  have hsecond := hinv.mul hinner
  have hsum : HasDerivAt (lyapunovU T xhat hxhat lambda x v)
      (inner ℝ (x t - xhat) (deriv x t) +
        (-(dlambda t) / lambda t ^ 2) * inner ℝ (x t - xhat) (v t) +
        (lambda t)⁻¹ *
          (inner ℝ (x t - xhat) (deriv v t) + inner ℝ (deriv x t) (v t))) t := by
    change HasDerivAt
      ((fun s => (1 / 2 : ℝ) * ‖x s - xhat‖ ^ 2) +
        (fun s => (lambda s)⁻¹) * (fun s => inner ℝ (x s - xhat) (v s))) _ t
    convert hfirst.add hsecond using 1 <;> ring
  have hlin : (lambda t) • deriv x t + deriv v t = -v t :=
    eq_neg_of_add_eq_zero_left hode
  convert hsum using 1
  have hlin' : lambda t * inner ℝ (x t - xhat) (deriv x t) +
      inner ℝ (x t - xhat) (deriv v t) = -inner ℝ (x t - xhat) (v t) := by
    have hinner_eq := congrArg (fun z : H => inner ℝ (x t - xhat) z) hlin
    simpa [inner_add_right, real_inner_smul_right] using hinner_eq
  field_simp [hlam.ne']
  nlinarith

set_option maxHeartbeats 1600000 in
/-- Lemma 3.5: \(\lambda+\dot\lambda\ge0\) makes the position trajectory bounded. -/
theorem bounded_trajectory_of_lambda_derivative_condition :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda dlambda : ℝ → ℝ) (x0 v0 xhat : H),
      SetValuedOperator.IsMonotone T →
      (∀ t : ℝ, 0 ≤ t → 0 < lambda t) →
      (∀ b : ℝ, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      (∀ b : ℝ, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval v 0 b) →
      IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      0 ∈ T xhat →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt lambda (dlambda t) t ∧ 0 ≤ lambda t + dlambda t) →
      ∃ R : ℝ, ∀ t, 0 ≤ t → ‖x t‖ ≤ R := by
  intro H _ _ T x v lambda dlambda x0 v0 xhat hT hlambda_pos hacLambda hxvac hsol hderiv hxhat hsign
  have henergy := @strong_solution_energy_inequalities H _ _ T x v lambda x0 v0
    hT hsol hlambda_pos
  rcases hsol with ⟨hxc, hvc, habs, hmem, hode, hx0, hv0⟩
  have hinner_nonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ inner ℝ (x t - xhat) (v t) := by
    intro t ht
    have hmono := hT (v t) (hmem t ht) 0 hxhat
    simpa [sub_zero, real_inner_comm] using hmono
  have hu_deriv_nonpos : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      ∃ d : ℝ, HasDerivAt (lyapunovU T xhat hxhat lambda x v) d t ∧ d ≤ 0 := by
    filter_upwards [hderiv, hode, hsign, henergy] with t htder htode htsign htenergy
    intro ht
    rcases htder ht with ⟨hxd, hvd⟩
    rcases htsign ht with ⟨hdl, hsum⟩
    rcases htenergy ht with ⟨_, _, _, hdxv, _, _, _, _⟩
    let d := -((lambda t + dlambda t) / lambda t ^ 2) *
        inner ℝ (x t - xhat) (v t) + (lambda t)⁻¹ * inner ℝ (deriv x t) (v t)
    refine ⟨d, lyapunovU_hasDerivAt T xhat hxhat lambda x v dlambda
      (hlambda_pos t ht) hxd hvd hdl (htode ht), ?_⟩
    have hcross := hinner_nonneg t ht
    have hinv : 0 ≤ (lambda t)⁻¹ := inv_nonneg.mpr (hlambda_pos t ht).le
    have hcoeff : 0 ≤ (lambda t + dlambda t) / lambda t ^ 2 :=
      div_nonneg hsum (sq_nonneg _)
    have hterm1 : -((lambda t + dlambda t) / lambda t ^ 2) *
        inner ℝ (x t - xhat) (v t) ≤ 0 := by
      convert neg_nonpos.mpr (mul_nonneg hcoeff hcross) using 1 <;> ring
    have hterm2 : (lambda t)⁻¹ * inner ℝ (deriv x t) (v t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hinv hdxv
    dsimp [d]
    linarith
  have huac : ∀ b : ℝ, 0 < b →
      AbsolutelyContinuousOnInterval (lyapunovU T xhat hxhat lambda x v) 0 b := by
    intro b hb
    rcases hxvac b hb with ⟨hxac, hvac⟩
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => xhat) 0 b :=
      (LipschitzWith.const xhat).lipschitzOnWith.absolutelyContinuousOnInterval
    have hqac : AbsolutelyContinuousOnInterval (fun s => x s - xhat) 0 b := by
      simpa [Pi.sub_apply] using hxac.sub hconst
    have hrac : AbsolutelyContinuousOnInterval
        (fun s => inner ℝ (x s - xhat) (v s)) 0 b := ac_inner hqac hvac
    have hsqac : AbsolutelyContinuousOnInterval (fun s => ‖x s - xhat‖ ^ 2) 0 b := by
      have h := (ac_norm hqac).fun_mul (ac_norm hqac)
      simpa [pow_two] using h
    have hinvac : AbsolutelyContinuousOnInterval (fun s => (lambda s)⁻¹) 0 b := by
      apply ac_inv_on_pos hb (hacLambda b hb)
      intro s hs
      exact hlambda_pos s hs.1
    have hsecond := hinvac.fun_mul hrac
    have hfirst := hsqac.const_mul (1 / 2 : ℝ)
    simpa only [lyapunovU] using hfirst.add hsecond
  have hu_le : ∀ t : ℝ, 0 ≤ t →
      lyapunovU T xhat hxhat lambda x v t ≤ lyapunovU T xhat hxhat lambda x v 0 := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rfl
    have hac := huac t ht
    have hderiv_ae : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioc 0 t),
        deriv (lyapunovU T xhat hxhat lambda x v) s ≤ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hu_deriv_nonpos] with s hs hst
      rcases hs hst.1.le with ⟨d, hd, hdle⟩
      simpa [hd.deriv] using hdle
    have hint : ∫ s in 0..t, deriv (lyapunovU T xhat hxhat lambda x v) s ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht.le]
      exact MeasureTheory.integral_nonpos_of_ae hderiv_ae
    rw [hac.integral_deriv_eq_sub] at hint
    linarith
  refine ⟨Real.sqrt (2 * lyapunovU T xhat hxhat lambda x v 0) + ‖xhat‖, ?_⟩
  intro t ht
  have hlower_t := lyapunovU_lower_bound T xhat hxhat lambda x v
    (hlambda_pos t ht) (hinner_nonneg t ht)
  have hbound : ‖x t - xhat‖ ^ 2 ≤ 2 * lyapunovU T xhat hxhat lambda x v 0 := by
    nlinarith [hlower_t, hu_le t ht]
  have hnonneg : 0 ≤ 2 * lyapunovU T xhat hxhat lambda x v 0 := by
    have hzero := lyapunovU_lower_bound T xhat hxhat lambda x v
      (hlambda_pos 0 le_rfl) (hinner_nonneg 0 le_rfl)
    nlinarith
  have hdist : ‖x t - xhat‖ ≤ Real.sqrt (2 * lyapunovU T xhat hxhat lambda x v 0) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hnonneg]
    exact hbound
  calc
    ‖x t‖ = ‖(x t - xhat) + xhat‖ := by rw [sub_add_cancel]
    _ ≤ ‖x t - xhat‖ + ‖xhat‖ := norm_add_le _ _
    _ ≤ Real.sqrt (2 * lyapunovU T xhat hxhat lambda x v 0) + ‖xhat‖ := by gcongr

end AttouchSvaiter2011
