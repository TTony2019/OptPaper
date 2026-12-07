import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_5
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.cor_1

namespace AttouchSvaiter2011

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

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
    rw [Real.dist_eq, ← inner_sub_left]
    calc
      |inner ℝ (f (E.2 i).1 - f (E.2 i).2) w| ≤
          ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖w‖ * dist (f (E.2 i).1) (f (E.2 i).2) := by
        rw [dist_eq_norm_sub, mul_comm]

private theorem ac_real_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun u => inner ℝ (f u) (g u)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg ⊢
  apply squeeze_zero' ?_ ?_ (by simpa using (hg.const_mul C).add (hf.const_mul D))
  · exact Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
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
      |inner ℝ (f (E.2 i).1) (g (E.2 i).1) - inner ℝ (f (E.2 i).2) (g (E.2 i).2)|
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
                    ‖f (E.2 i).1‖ * ‖g (E.2 i).1 - g (E.2 i).2‖ := abs_real_inner_le_norm _ _
                _ ≤ C * dist (g (E.2 i).1) (g (E.2 i).2) := by
                  rw [dist_eq_norm_sub]
                  exact mul_le_mul_of_nonneg_right (hC _ hleft.left) (norm_nonneg _)
            · calc
                |inner ℝ (f (E.2 i).1 - f (E.2 i).2) (g (E.2 i).2)| ≤
                    ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ := abs_real_inner_le_norm _ _
                _ ≤ D * dist (f (E.2 i).1) (f (E.2 i).2) := by
                  rw [dist_eq_norm_sub]
                  calc
                    ‖f (E.2 i).1 - f (E.2 i).2‖ * ‖g (E.2 i).2‖ ≤
                        ‖f (E.2 i).1 - f (E.2 i).2‖ * D :=
                      mul_le_mul_of_nonneg_left (hD _ hright.right) (norm_nonneg _)
                    _ = D * ‖f (E.2 i).1 - f (E.2 i).2‖ := mul_comm _ _

private theorem lyapunovH_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : SetValuedOperator H H) (xhat : H) (hxhat : 0 ∈ T xhat)
    (lambda dlambda : ℝ → ℝ) (x v : ℝ → H) {t : ℝ}
    (hxd : HasDerivAt x (deriv x t) t) (hvd : HasDerivAt v (deriv v t) t)
    (hdl : HasDerivAt lambda (dlambda t) t)
    (hode : (lambda t) • deriv x t + deriv v t + v t = 0) :
    HasDerivAt (lyapunovH T xhat hxhat lambda x v)
      (-(lambda t * inner ℝ (x t - xhat) (v t) + ‖v t‖ ^ 2) +
        dlambda t * (lambda t * ‖x t - xhat‖ ^ 2 + inner ℝ (v t) (x t - xhat))) t := by
  have he : HasDerivAt (fun s => x s - xhat) (deriv x t) t := hxd.sub_const xhat
  have ha := (hdl.smul he).add hvd
  have hlin : (lambda t) • deriv x t + deriv v t = -v t := eq_neg_of_add_eq_zero_left hode
  have ha' : HasDerivAt (fun s => lambda s • (x s - xhat) + v s)
      (dlambda t • (x t - xhat) - v t) t := by
    convert ha using 1
    have hlin' : deriv v t + lambda t • deriv x t = -v t := by simpa [add_comm] using hlin
    calc
      dlambda t • (x t - xhat) - v t =
          dlambda t • (x t - xhat) + (deriv v t + lambda t • deriv x t) := by
            rw [hlin', sub_eq_add_neg]
      _ = lambda t • deriv x t + dlambda t • (x t - xhat) + deriv v t := by abel
  have hh := ha'.norm_sq.const_mul (1 / 2 : ℝ)
  convert hh using 1
  conv_rhs =>
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
  simp only [inner_sub_right]
  rw [real_inner_comm (v t) (x t - xhat)]
  have hcross : inner ℝ (v t) (x t) - inner ℝ (v t) xhat =
      inner ℝ (v t) (x t - xhat) := by rw [inner_sub_right]
  have hself : inner ℝ (x t - xhat) (x t) - inner ℝ (x t - xhat) xhat =
      ‖x t - xhat‖ ^ 2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq _
  simp
  linear_combination -(lambda t * dlambda t) * hself

/-- Lemma 3.4: a nonincreasing damping yields square-integrable velocity and decay to zero. -/
theorem velocity_tendsto_zero_of_lambda_nonincreasing :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (T : SetValuedOperator H H) (lambda : ℝ → ℝ) (x v : ℝ → H) (x0 v0 xhat : H),
      SetValuedOperator.IsMonotone T → Continuous lambda →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval v 0 b) →
      (∃ dlambda : ℝ → ℝ, ∀ᵐ t ∂volume, 0 ≤ t →
        HasDerivAt lambda (dlambda t) t ∧ dlambda t ≤ 0) →
      IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ᵐ t ∂volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      0 ∈ T xhat →
      (∀ s t, s ≤ t → lambda t ≤ lambda s) →
      Tendsto v atTop (𝓝 0) ∧ (∀ s t, 0 ≤ s → s ≤ t → ‖v t‖ ≤ ‖v s‖) ∧
      IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ici 0) := by
  intro H _ _ T lambda x v x0 v0 xhat hT hlambda_cont hlambda_pos hac_lambda hac_xv
    hdlambda_data hsol hderiv hxhat hlambda_anti
  rcases hdlambda_data with ⟨dlambda, hdlambda⟩
  have hnorm_decreasing :=
    (velocity_norm_and_lipschitz_bounds T x v lambda x0 v0 hT hlambda_cont hlambda_pos
      hac_xv hsol hderiv).1
  rcases hsol with ⟨hxc, hvc, habs, hmem, hode, hx0, hv0⟩
  let h : ℝ → ℝ := lyapunovH T xhat hxhat lambda x v
  have hdiss : ∀ᵐ t ∂volume, 0 ≤ t → deriv h t + ‖v t‖ ^ 2 ≤ 0 := by
    filter_upwards [hderiv, hode, hdlambda] with t htder htode htdl
    intro ht
    rcases htder ht with ⟨hxd, hvd⟩
    rcases htdl ht with ⟨hdl, hdl_nonpos⟩
    have hc : 0 ≤ inner ℝ (x t - xhat) (v t) := by
      have hm := hT (v t) (hmem t ht) 0 hxhat
      simpa [sub_zero, real_inner_comm] using hm
    have hl : 0 ≤ lambda t := (hlambda_pos t ht).le
    have hquad : 0 ≤ lambda t * ‖x t - xhat‖ ^ 2 :=
      mul_nonneg hl (sq_nonneg _)
    have hbracket : 0 ≤ lambda t * ‖x t - xhat‖ ^ 2 + inner ℝ (v t) (x t - xhat) := by
      rw [real_inner_comm]
      linarith
    have hcross : -(lambda t * inner ℝ (x t - xhat) (v t)) ≤ 0 := by
      exact neg_nonpos.mpr (mul_nonneg hl hc)
    have hdlpart : dlambda t *
        (lambda t * ‖x t - xhat‖ ^ 2 + inner ℝ (v t) (x t - xhat)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdl_nonpos hbracket
    have hder := lyapunovH_hasDerivAt T xhat hxhat lambda dlambda x v hxd hvd hdl (htode ht)
    dsimp [h]
    rw [hder.deriv]
    linarith
  have hfinite : ∀ R : ℝ, 0 < R → ∫ t in 0..R, ‖v t‖ ^ 2 ≤ h 0 - h R := by
    intro R hR
    have hxAC := (hac_xv R hR).1
    have hvAC := (hac_xv R hR).2
    have hlAC := hac_lambda R hR
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => xhat) 0 R := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      refine ⟨1, zero_lt_one, ?_⟩
      intro E hE hsum
      simpa using hε
    have heAC : AbsolutelyContinuousOnInterval (fun t => x t - xhat) 0 R :=
      hxAC.sub hconst
    have haAC : AbsolutelyContinuousOnInterval
        (fun t => lambda t • (x t - xhat) + v t) 0 R :=
      (hlAC.smul heAC).add hvAC
    have hhAC : AbsolutelyContinuousOnInterval h 0 R := by
      have ht := (ac_real_inner haAC haAC).const_mul (1 / 2 : ℝ)
      convert ht using 1 <;> ext t <;> simp [h, lyapunovH, real_inner_self_eq_norm_sq] <;> ring
    have hpoint : ∀ᵐ t ∂volume.restrict (Set.Icc 0 R), ‖v t‖ ^ 2 ≤ - deriv h t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hdiss] with t ht htd
      exact by linarith [ht.1, htd ht.1]
    have hqint : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 R :=
      (hvc.norm.pow 2).intervalIntegrable 0 R
    have hdint : IntervalIntegrable (fun t => - deriv h t) volume 0 R :=
      hhAC.intervalIntegrable_deriv.neg
    have hint := intervalIntegral.integral_mono_ae_restrict (le_of_lt hR) hqint hdint hpoint
    calc
      ∫ t in 0..R, ‖v t‖ ^ 2 ≤ ∫ t in 0..R, - deriv h t := hint
      _ = -(∫ t in 0..R, deriv h t) := by rw [intervalIntegral.integral_neg]
      _ = -(h R - h 0) := by rw [hhAC.integral_deriv_eq_sub]
      _ = h 0 - h R := by ring
  have hnonneg : ∀ t, 0 ≤ h t := by
    intro t
    dsimp [h, lyapunovH]
    positivity
  have hbound : ∀ R : ℝ, 0 ≤ R → ∫ t in 0..R, ‖v t‖ ^ 2 ≤ h 0 := by
    intro R hR
    rcases hR.eq_or_lt with rfl | hR
    · simp
      exact hnonneg 0
    · exact (hfinite R hR).trans (sub_le_self _ (hnonneg R))
  have hsqIoi : IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ioi 0) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (h 0) 0
      (fun R => (hvc.norm.pow 2).integrableOn_Ioc)
      tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa only [id] using (show (∫ x in 0..R, ‖‖v x‖ ^ 2‖) ≤ h 0 from by
      convert hbound R hR using 1
      apply intervalIntegral.integral_congr_ae
      filter_upwards with x hx
      exact Real.norm_of_nonneg (sq_nonneg _))
  have hsq : IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hsqIoi
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ‖v R‖ < ε := by
    intro ε hε
    let R : ℝ := max 0 (h 0 / (ε ^ 2) + 1)
    have hepssq : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hR0 : 0 ≤ R := le_max_left _ _
    have hRlarge : h 0 / (ε ^ 2) + 1 ≤ R := le_max_right _ _
    refine ⟨R, hR0, ?_⟩
    by_contra hnot
    have heps : ε ≤ ‖v R‖ := le_of_not_gt hnot
    have hlower : ∀ t ∈ Set.Icc 0 R, ε ^ 2 ≤ ‖v t‖ ^ 2 := by
      intro t ht
      have hdec := hnorm_decreasing t R ht.1 ht.2
      have hnt : 0 ≤ ‖v t‖ := norm_nonneg _
      have hnR : 0 ≤ ‖v R‖ := norm_nonneg _
      nlinarith
    have hconstint : IntervalIntegrable (fun _ : ℝ => ε ^ 2) volume 0 R :=
      intervalIntegrable_const
    have hqint : IntervalIntegrable (fun t => ‖v t‖ ^ 2) volume 0 R :=
      (hvc.norm.pow 2).intervalIntegrable 0 R
    have hle := intervalIntegral.integral_mono_on hR0 hconstint hqint hlower
    have hformula : (∫ _t in 0..R, ε ^ 2) = R * ε ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hupper := hbound R hR0
    rw [hformula] at hle
    have : R * ε ^ 2 ≤ h 0 := hle.trans hupper
    dsimp [R] at hRlarge
    have hdiv : (h 0 / (ε ^ 2)) * ε ^ 2 = h 0 :=
      div_mul_cancel₀ _ (ne_of_gt hepssq)
    have hmult := mul_le_mul_of_nonneg_right hRlarge (le_of_lt hepssq)
    nlinarith
  have hnorm_zero : Tendsto (fun t : ℝ => ‖v t‖) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    rcases hsmall ε hε with ⟨R, hR0, hRε⟩
    refine ⟨R, fun t ht => ?_⟩
    have hdec := hnorm_decreasing R t hR0 ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact lt_of_le_of_lt hdec hRε
  exact ⟨(tendsto_zero_iff_norm_tendsto_zero).2 hnorm_zero, hnorm_decreasing, hsq⟩

end AttouchSvaiter2011
