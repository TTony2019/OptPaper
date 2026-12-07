import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.cor_1

open scoped InnerProductSpace

namespace AttouchSvaiter2011

open MeasureTheory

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
      |inner ℝ (f (E.2 i).1) (g (E.2 i).1) - inner ℝ (f (E.2 i).2) (g (E.2 i).2)| =
          |inner ℝ (f (E.2 i).1) (g (E.2 i).1 - g (E.2 i).2) +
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

private theorem ac_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun u => ‖f u‖ ^ 2) a b := by
  have hinner := ac_real_inner hf hf
  convert hinner using 1
  all_goals ext u
  all_goals simp

private theorem ac_le_of_ae_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : ∀ᵐ u ∂volume, u ∈ Set.Icc a b → 0 ≤ deriv f u) : f a ≤ f b := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] deriv f :=
    (ae_restrict_iff' measurableSet_Icc).mpr hderiv
  have hint : 0 ≤ ∫ u in a..b, deriv f u :=
    intervalIntegral.integral_nonneg_of_ae_restrict hab hnonneg
  rw [hf.integral_deriv_eq_sub] at hint
  linarith

/-- Corollary 3.3: exponential lower decay bound and square integrability of \(\dot v\). -/
theorem velocity_energy_decay :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda : ℝ → ℝ) (x0 v0 : H),
      SetValuedOperator.IsMonotone T →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval v 0 b) →
      IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t → -‖v t‖ ^ 2 ≤ ⟪deriv v t, v t⟫_ℝ ∧
        ⟪deriv v t, v t⟫_ℝ ≤ -‖deriv v t‖ ^ 2) ∧
      (∀ t, 0 ≤ t → Real.exp (-t) * ‖v0‖ ≤ ‖v t‖ ∧ ‖v t‖ ≤ ‖v0‖) ∧
      IntegrableOn (fun t : ℝ => ‖deriv v t‖ ^ 2) (Set.Ici 0) := by
  intro H _ _ _ T x v lambda x0 v0 hT hlambda hvac hsol hderiv
  have hE := strong_solution_energy_inequalities T x v lambda x0 v0 hT hsol hlambda
  have henergy : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      -‖v t‖ ^ 2 ≤ ⟪deriv v t, v t⟫_ℝ ∧
        ⟪deriv v t, v t⟫_ℝ ≤ -‖deriv v t‖ ^ 2 := by
    filter_upwards [hE, hsol.2.2.2.2.1] with t hEt hode_t
    intro ht
    rcases hEt ht with ⟨hcross, h54eq, h54le, h54zero, h55eq, h55le, h55zero, hnorm⟩
    have hode := congrArg (fun z : H => inner ℝ z (v t)) (hode_t ht)
    have hlam : 0 ≤ lambda t := (hlambda t ht).le
    have hprod : lambda t * inner ℝ (deriv x t) (v t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam h54zero
    have hode' : lambda t * inner ℝ (deriv x t) (v t) + inner ℝ (deriv v t) (v t) +
        ‖v t‖ ^ 2 = 0 := by
      change inner ℝ ((lambda t) • deriv x t + deriv v t + v t) (v t) =
        inner ℝ 0 (v t) at hode
      rw [inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq] at hode
      simpa using hode
    constructor
    · nlinarith
    · rw [real_inner_comm]
      exact h55le
  let φ : ℝ → ℝ := fun t => ‖v t‖ ^ 2
  have hφderiv : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      HasDerivAt φ (2 * inner ℝ (v t) (deriv v t)) t := by
    filter_upwards [hderiv] with t hderiv
    intro ht
    rcases hderiv ht with ⟨hxd, hvd⟩
    simpa only [φ] using hvd.norm_sq
  have hφlower : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t → -2 * φ t ≤ deriv φ t := by
    filter_upwards [henergy, hφderiv] with t henergy_t hderiv_t
    intro ht
    have hderiv := (hderiv_t ht).deriv
    have hlower := (henergy_t ht).1
    rw [hderiv]
    simp only [φ]
    rw [real_inner_comm]
    nlinarith
  have hφupper : ∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
      deriv φ t ≤ -2 * ‖deriv v t‖ ^ 2 := by
    filter_upwards [henergy, hφderiv] with t henergy_t hderiv_t
    intro ht
    have hderiv := (hderiv_t ht).deriv
    have hupper := (henergy_t ht).2
    rw [hderiv]
    rw [real_inner_comm]
    nlinarith
  have hφac : ∀ b : ℝ, 0 < b → AbsolutelyContinuousOnInterval φ 0 b := by
    intro b hb
    exact ac_norm_sq (hvac b hb)
  refine ⟨henergy, ?_, ?_⟩
  · intro t ht
    constructor
    · by_cases hzero : t = 0
      · subst t
        simp [hsol.2.2.2.2.2.2]
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
        let ψ : ℝ → ℝ := fun s => Real.exp (2 * s) * φ s
        have hexpac : AbsolutelyContinuousOnInterval (fun s : ℝ => Real.exp (2 * s)) 0 t := by
          exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn).absolutelyContinuousOnInterval
        have hψac : AbsolutelyContinuousOnInterval ψ 0 t := hexpac.fun_mul (hφac t htpos)
        have hψnonneg : ∀ᵐ s ∂volume, s ∈ Set.Icc 0 t → 0 ≤ deriv ψ s := by
          filter_upwards [hφderiv, hφlower] with s hsder hslow
          intro hs
          have hd := hsder hs.1
          have hl := hslow hs.1
          have hψd := (((hasDerivAt_id s).const_mul 2).exp.mul hd).deriv
          change deriv ψ s = _ at hψd
          rw [hd.deriv] at hl
          simp only [id_eq] at hψd
          rw [hψd]
          have he : 0 < Real.exp (2 * s) := Real.exp_pos _
          nlinarith
        have hψle := ac_le_of_ae_deriv_nonneg (show (0 : ℝ) ≤ t from ht) hψac hψnonneg
        have hφlower' : Real.exp (-2 * t) * φ 0 ≤ φ t := by
          dsimp [ψ] at hψle
          norm_num at hψle
          calc
            Real.exp (-2 * t) * φ 0 ≤ Real.exp (-2 * t) * (Real.exp (2 * t) * φ t) :=
              mul_le_mul_of_nonneg_left hψle (Real.exp_pos _).le
            _ = φ t := by
              rw [← mul_assoc, ← Real.exp_add]
              ring_nf
              simp
        have hsquare : (Real.exp (-t) * ‖v0‖) ^ 2 ≤ ‖v t‖ ^ 2 := by
          rw [← hsol.2.2.2.2.2.2]
          change (Real.exp (-t) * ‖v 0‖) ^ 2 ≤ φ t
          calc
            (Real.exp (-t) * ‖v 0‖) ^ 2 = Real.exp (-2 * t) * φ 0 := by
              dsimp [φ]
              rw [mul_pow]
              congr 1
              rw [← Real.exp_nat_mul]
              congr 1
              ring
            _ ≤ φ t := hφlower'
            _ = ‖v t‖ ^ 2 := rfl
        exact (sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (norm_nonneg _)).mp hsquare
    · by_cases hzero : t = 0
      · subst t
        simp [hsol.2.2.2.2.2.2]
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
        have hnegac : AbsolutelyContinuousOnInterval (fun s => -φ s) 0 t := (hφac t htpos).neg
        have hnonneg : ∀ᵐ s ∂volume, s ∈ Set.Icc 0 t → 0 ≤ deriv (fun r => -φ r) s := by
          filter_upwards [hφupper, hφderiv] with s hs hsder
          intro hmem
          have hu := hs hmem.1
          rw [(hsder hmem.1).deriv] at hu
          have hnegd := (hsder hmem.1).neg.deriv
          change deriv (fun r => -φ r) s = _ at hnegd
          rw [hnegd]
          nlinarith [sq_nonneg (‖deriv v s‖)]
        have hle := ac_le_of_ae_deriv_nonneg (show (0 : ℝ) ≤ t from ht) hnegac hnonneg
        have hsquare : ‖v t‖ ^ 2 ≤ ‖v0‖ ^ 2 := by
          change φ t ≤ ‖v0‖ ^ 2
          rw [← hsol.2.2.2.2.2.2]
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
  · have hlocal : ∀ R : ℝ, 0 ≤ R →
        IntervalIntegrable (fun s : ℝ => ‖deriv v s‖ ^ 2) volume 0 R ∧
          (∫ s in 0..R, ‖deriv v s‖ ^ 2) ≤ ‖v0‖ ^ 2 / 2 := by
      intro R hR
      by_cases hzero : R = 0
      · subst R
        simp
        positivity
      · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
        let g : ℝ → ℝ := fun s => -deriv φ s / 2
        have hg : IntervalIntegrable g volume 0 R := by
          have h := ((hφac R hRpos).intervalIntegrable_deriv.neg).const_mul (1 / 2 : ℝ)
          convert h using 1
          all_goals ext s
          all_goals dsimp [g]
          all_goals ring
        have hdvrep : deriv v =ᵐ[volume.restrict (Set.Ioc 0 R)]
            fun s => derivWithin v (Set.Ici s) s := by
          filter_upwards [ae_restrict_of_ae hderiv,
            ae_restrict_mem measurableSet_Ioc] with s hs hmem
          rcases hs hmem.1.le with ⟨_, hvd⟩
          symm
          exact hvd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s)
        have hmeas : AEStronglyMeasurable (fun s : ℝ => ‖deriv v s‖ ^ 2)
            (volume.restrict (Set.Ioc 0 R)) := by
          exact ((aestronglyMeasurable_derivWithin_Ici v _).congr hdvrep.symm).norm.pow 2
        have hdom : (fun s : ℝ => ‖‖deriv v s‖ ^ 2‖) ≤ᶠ[ae (volume.restrict (Set.uIoc 0 R))] g := by
          rw [Set.uIoc_of_le hR]
          filter_upwards [ae_restrict_of_ae hφupper,
            ae_restrict_mem measurableSet_Ioc] with s hs hmem
          have hu := hs hmem.1.le
          dsimp [g]
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith
        have hdvint : IntervalIntegrable (fun s : ℝ => ‖deriv v s‖ ^ 2) volume 0 R :=
          hg.mono_fun' (by simpa only [Set.uIoc_of_le hR] using hmeas) hdom
        refine ⟨hdvint, ?_⟩
        have hcompare : (fun s : ℝ => ‖deriv v s‖ ^ 2) ≤ᵐ[volume.restrict (Set.Icc 0 R)] g := by
          filter_upwards [ae_restrict_of_ae hφupper,
            ae_restrict_mem measurableSet_Icc] with s hs hmem
          dsimp [g]
          have hu := hs hmem.1
          nlinarith
        calc
          (∫ s in 0..R, ‖deriv v s‖ ^ 2) ≤ ∫ s in 0..R, g s :=
            intervalIntegral.integral_mono_ae_restrict hR hdvint hg hcompare
          _ = -(1 / 2 : ℝ) * (∫ s in 0..R, deriv φ s) := by
            rw [show g = fun s => -(1 / 2 : ℝ) * deriv φ s by
              funext s
              dsimp [g]
              ring, intervalIntegral.integral_const_mul]
          _ = (φ 0 - φ R) / 2 := by
            rw [(hφac R hRpos).integral_deriv_eq_sub]
            ring
          _ ≤ ‖v0‖ ^ 2 / 2 := by
            rw [← hsol.2.2.2.2.2.2]
            dsimp [φ]
            nlinarith [sq_nonneg (‖v R‖)]
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (l := Filter.atTop) (b := fun R : ℝ => R) (‖v0‖ ^ 2 / 2) 0
      (fun R => by
        by_cases hR : 0 ≤ R
        · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hlocal R hR).1
        · have hRle : R ≤ 0 := le_of_not_ge hR
          rw [Set.Ioc_eq_empty_of_le hRle]
          exact integrableOn_empty)
    · exact Filter.tendsto_id
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      have h := (hlocal R hR).2
      have habs : (fun s : ℝ => ‖(‖deriv v s‖ ^ 2 : ℝ)‖) = fun s => ‖deriv v s‖ ^ 2 := by
        funext s
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [habs]
      exact h

end AttouchSvaiter2011
