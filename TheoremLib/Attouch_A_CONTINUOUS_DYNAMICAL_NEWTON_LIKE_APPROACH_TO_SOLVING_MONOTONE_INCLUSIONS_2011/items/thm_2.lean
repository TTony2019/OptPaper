import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Foundation.SetValued.Monotone
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_5
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.cor_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_lem_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.lem_1

namespace AttouchSvaiter2011

open Filter Topology

/-! A positive locally absolutely continuous damping has a locally absolutely
continuous reciprocal.  This is the compact-interval ingredient needed when
forming the Lyapunov function in Theorem 3.7. -/
private theorem ac_inv_on_pos
    {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf : AbsolutelyContinuousOnInterval f 0 b)
    (hpos : ∀ s ∈ Set.Icc 0 b, 0 < f s) :
    AbsolutelyContinuousOnInterval (fun s => (f s)⁻¹) 0 b := by
  have hcont : ContinuousOn f (Set.Icc 0 b) := by
    simpa [Set.uIcc_of_le hb.le] using hf.continuousOn
  obtain ⟨c, hc, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hb.le) hcont
  let m : ℝ := f c
  have hc' : c ∈ Set.Icc 0 b := by
    simpa [Set.uIcc_of_le hb.le] using hc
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

/-- The real inner product of two absolutely continuous Hilbert paths is
absolutely continuous.  This local version is used to package the scalar
Lyapunov functions before applying the interval fundamental theorem. -/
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
          inner ℝ (f (E.2 i).2) (g (E.2 i).2)| =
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

/-- Squared norm is absolutely continuous along an absolutely continuous
Hilbert path. -/
private theorem ac_norm_sq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℝ → H} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun u => ‖f u‖ ^ 2) a b := by
  have hinner := ac_real_inner hf hf
  convert hinner using 1 <;> ext u <;> simp [real_inner_self_eq_norm_sq]

/-! The strong-solution equation is deliberately normalized separately.  Keeping
this vector identity out of the scalar Lyapunov calculations avoids brittle
coercion and conjugation normal forms. -/
private theorem ode_normalized
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lambda : ℝ → ℝ} {x v : ℝ → H} {t : ℝ}
    (hlam : 0 < lambda t)
    (hode : lambda t • deriv x t + deriv v t + v t = 0) :
    deriv x t + (lambda t)⁻¹ • deriv v t = -(lambda t)⁻¹ • v t := by
  have hsum : lambda t • deriv x t + deriv v t = -v t :=
    eq_neg_of_add_eq_zero_left hode
  have hscaled := congrArg (fun u : H => (lambda t)⁻¹ • u) hsum
  change (lambda t)⁻¹ • (lambda t • deriv x t + deriv v t) =
    (lambda t)⁻¹ • (-v t) at hscaled
  simpa [smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hlam.ne'] using hscaled

/-! Pointwise derivative of the Lyapunov function used in Theorem 3.7. -/
private theorem lyapunov_g_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lambda dlambda : ℝ → ℝ} {x v : ℝ → H} {z : H} {t : ℝ}
    (hlam : 0 < lambda t)
    (hxd : HasDerivAt x (deriv x t) t) (hvd : HasDerivAt v (deriv v t) t)
    (hdl : HasDerivAt lambda (dlambda t) t)
    (hode : lambda t • deriv x t + deriv v t + v t = 0) :
    HasDerivAt (fun s => ‖x s - z + (lambda s)⁻¹ • v s‖ ^ 2 / 2)
      (-((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
        inner ℝ (v t) (x t - z + (lambda t)⁻¹ • v t)) t := by
  have hinv : HasDerivAt (fun s => (lambda s)⁻¹)
      (-(lambda t)⁻¹ ^ 2 * dlambda t) t := by
    simpa [div_eq_mul_inv, mul_comm] using hdl.inv hlam.ne'
  have hw : HasDerivAt (fun s => x s - z + (lambda s)⁻¹ • v s)
      (deriv x t + (-(lambda t)⁻¹ ^ 2 * dlambda t) • v t + (lambda t)⁻¹ • deriv v t) t := by
    convert (hxd.sub_const z).add (hinv.smul hvd) using 1 <;> abel
  have hnorm := hw.norm_sq.const_mul (1 / 2 : ℝ)
  have hnormal := ode_normalized hlam hode
  have hscalar :
      (1 / 2 : ℝ) *
          (2 * inner ℝ (x t - z + (lambda t)⁻¹ • v t)
            (deriv x t + (-(lambda t)⁻¹ ^ 2 * dlambda t) • v t +
              (lambda t)⁻¹ • deriv v t)) =
        -((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
          inner ℝ (v t) (x t - z + (lambda t)⁻¹ • v t) := by
    rw [show deriv x t + (-(lambda t)⁻¹ ^ 2 * dlambda t) • v t +
          (lambda t)⁻¹ • deriv v t =
        (-(lambda t)⁻¹ ^ 2 * dlambda t) • v t +
          (deriv x t + (lambda t)⁻¹ • deriv v t) by abel, hnormal]
    simp only [inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    field_simp [hlam.ne']
    rw [real_inner_comm (x t - z) (v t)]
    ring
  convert hnorm using 1
  · ext s
    ring
  · exact hscalar.symm

/-- The strict logarithmic liminf condition supplies a positive uniform tail
coefficient.  This is kept separate from the a.e. ODE calculation so it can
be reused by the tail Lyapunov estimates. -/
private theorem exists_tail_logarithmic_damping_bound
    {lambda dlambda : ℝ → ℝ}
    (hbounded : Filter.IsBoundedUnder (fun x y : ℝ => x ≥ y) atTop
      (fun t => dlambda t / lambda t))
    (hliminf : -1 < Filter.liminf (fun t => dlambda t / lambda t) atTop) :
    ∃ a eps : ℝ, 0 ≤ a ∧ 0 < eps ∧
      ∀ t, a ≤ t → eps ≤ 1 + dlambda t / lambda t := by
  obtain ⟨r, hr, hr'⟩ := exists_between hliminf
  have heventual : ∀ᶠ t in atTop, r < dlambda t / lambda t :=
    Filter.eventually_lt_of_lt_liminf hr' hbounded
  obtain ⟨a, ha⟩ := eventually_atTop.1 heventual
  refine ⟨max a 0, 1 + r, le_max_right _ _, by linarith, ?_⟩
  intro t ht
  have hat : a ≤ t := le_trans (le_max_left _ _) ht
  have := ha t hat
  linarith

/-- An absolutely continuous scalar function whose derivative is nonpositive
almost everywhere on an ordered compact interval decreases between the
endpoints. -/
private theorem ac_le_of_ae_deriv_nonpos
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hderiv : ∀ᵐ u ∂MeasureTheory.volume,
      u ∈ Set.Icc a b → deriv f u ≤ 0) :
    f b ≤ f a := by
  have hderiv' : deriv f ≤ᶠ[MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Icc a b))]
      fun _ => (0 : ℝ) := by
    change ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Icc a b), deriv f u ≤ 0
    filter_upwards [MeasureTheory.ae_restrict_of_ae hderiv,
      MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu huu
    exact hu huu
  have hint : ∫ u in a..b, deriv f u ≤ ∫ _u in a..b, (0 : ℝ) :=
    intervalIntegral.integral_mono_ae_restrict hab hf.intervalIntegrable_deriv
      intervalIntegrable_const hderiv'
  rw [hf.integral_deriv_eq_sub, intervalIntegral.integral_const] at hint
  simpa using hint

/-- Theorem 3.7: logarithmically controlled damping yields weak convergence to a zero. -/
theorem weak_convergence_of_variable_damping_flow :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda dlambda : ℝ → ℝ) (x0 v0 : H),
      SetValuedOperator.IsMaximalMonotone T → IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      Continuous lambda → (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval v 0 b) →
      Set.Nonempty T.zeros →
      (∃ M, ∀ t, 0 ≤ t → lambda t ≤ M) →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t → HasDerivAt lambda (dlambda t) t) →
      Filter.IsBoundedUnder (fun x y : ℝ => x ≥ y) atTop
        (fun t => dlambda t / lambda t) →
      (-1 < Filter.liminf (fun t => dlambda t / lambda t) atTop) →
      Tendsto v atTop (𝓝 0) ∧ ∃ xbar, 0 ∈ T xbar ∧ Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xbar)) := by
  intro H _ _ _ T x v lambda dlambda x0 v0 hT hsol hderiv hlambda_cont hlambda_pos
    hlambda_ac hxv_ac hzeros hupper hlambda_deriv hlog_bounded hliminf
  rcases exists_tail_logarithmic_damping_bound hlog_bounded hliminf with
    ⟨a, eps, ha, heps, htail⟩
  have henergy := strong_solution_energy_inequalities T x v lambda x0 v0
    hT.1 hsol hlambda_pos
  rcases hsol with ⟨hxc, hvc, hac, hmem, hode, hx0, hv0⟩
  rcases hzeros with ⟨z, hz⟩
  let g : ℝ → ℝ := fun s => ‖x s - z + (lambda s)⁻¹ • v s‖ ^ 2 / 2
  let psi : ℝ → ℝ := fun s => ‖(lambda s)⁻¹ • v s‖ ^ 2
  have hdiss : ∀ᵐ t ∂MeasureTheory.volume, a ≤ t →
      deriv g t + eps * psi t ≤ 0 := by
    filter_upwards [hderiv, hode, hlambda_deriv] with t htder htode hdl ht
    rcases htder (le_trans ha ht) with ⟨hxd, hvd⟩
    have ht0 : 0 ≤ t := le_trans ha ht
    have hlam : 0 < lambda t := hlambda_pos t ht0
    have hcoeff : eps ≤ 1 + dlambda t / lambda t := htail t ht
    have hmono : 0 ≤ inner ℝ (v t) (x t - z) := by
      simpa [sub_zero, real_inner_comm] using hT.1 (v t) (hmem t ht0) 0 hz
    have hgder := lyapunov_g_hasDerivAt (z := z) hlam hxd hvd (hdl ht0) (htode ht0)
    dsimp [g, psi]
    rw [hgder.deriv]
    have hinv : 0 < (lambda t)⁻¹ := inv_pos.mpr hlam
    have hnorm : ‖(lambda t)⁻¹ • v t‖ ^ 2 =
        (lambda t)⁻¹ ^ 2 * ‖v t‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hinv.le]
      ring
    have hB : (lambda t)⁻¹ * ‖v t‖ ^ 2 ≤
        inner ℝ (v t) (x t - z + (lambda t)⁻¹ • v t) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    have hcoefeq : (lambda t)⁻¹ + dlambda t / lambda t ^ 2 =
        (lambda t)⁻¹ * (1 + dlambda t / lambda t) := by
      field_simp [hlam.ne'] <;> ring
    have hcoef : eps * (lambda t)⁻¹ ≤
        (lambda t)⁻¹ + dlambda t / lambda t ^ 2 := by
      rw [hcoefeq]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hcoeff hinv.le
    have hcoefnonneg : 0 ≤ (lambda t)⁻¹ + dlambda t / lambda t ^ 2 :=
      le_trans (mul_nonneg heps.le hinv.le) hcoef
    have hscaled : eps * (lambda t)⁻¹ * ((lambda t)⁻¹ * ‖v t‖ ^ 2) ≤
        ((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
          inner ℝ (v t) (x t - z + (lambda t)⁻¹ • v t) := by
      calc
        eps * (lambda t)⁻¹ * ((lambda t)⁻¹ * ‖v t‖ ^ 2) ≤
            ((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
              ((lambda t)⁻¹ * ‖v t‖ ^ 2) := by
              exact mul_le_mul_of_nonneg_right hcoef
                (mul_nonneg hinv.le (sq_nonneg _))
        _ ≤ ((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
              inner ℝ (v t) (x t - z + (lambda t)⁻¹ • v t) :=
              mul_le_mul_of_nonneg_left hB hcoefnonneg
    rw [hnorm]
    nlinarith
  have hpsi_deriv : ∀ᵐ t ∂MeasureTheory.volume, a ≤ t → deriv psi t ≤ 2 * psi t := by
    filter_upwards [hderiv, hlambda_deriv, henergy] with t htder hdl hE ht
    rcases htder (le_trans ha ht) with ⟨_, hvd⟩
    have ht0 : 0 ≤ t := le_trans ha ht
    have hlam : 0 < lambda t := hlambda_pos t ht0
    have hinv : HasDerivAt (fun s => (lambda s)⁻¹)
        (-(lambda t)⁻¹ ^ 2 * dlambda t) t := by
      simpa [div_eq_mul_inv, mul_comm] using (hdl ht0).inv hlam.ne'
    have hpsider := (hinv.smul hvd).norm_sq
    have hpsideriv : deriv psi t = 2 * inner ℝ ((lambda t)⁻¹ • v t)
        ((lambda t)⁻¹ • deriv v t + (-(lambda t)⁻¹ ^ 2 * dlambda t) • v t) := by
      dsimp [psi]
      convert hpsider.deriv using 1
    rw [hpsideriv]
    rcases hE ht0 with ⟨_, _, _, _, _, _, hvdv, _⟩
    have hcoeff : eps ≤ 1 + dlambda t / lambda t := htail t ht
    have hratio : -1 ≤ dlambda t / lambda t := by
      linarith [hcoeff, heps]
    have hpsi_nonneg : 0 ≤ psi t := sq_nonneg _
    have hformula : 2 * inner ℝ ((lambda t)⁻¹ • v t)
        ((lambda t)⁻¹ • deriv v t + (-(lambda t)⁻¹ ^ 2 * dlambda t) • v t) =
        -2 * (dlambda t / lambda t) * psi t +
          (2 / lambda t ^ 2) * inner ℝ (v t) (deriv v t) := by
      dsimp [psi]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right]
      field_simp [hlam.ne']
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [hformula]
    have hfirst : -2 * (dlambda t / lambda t) * psi t ≤ 2 * psi t := by
      nlinarith
    have hsecond : (2 / lambda t ^ 2) * inner ℝ (v t) (deriv v t) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hvdv
    linarith
  have hpsi_nonneg : ∀ t : ℝ, 0 ≤ psi t := by
    intro t
    dsimp [psi]
    exact sq_nonneg _
  have htail_ac : ∀ R : ℝ, a ≤ R →
      AbsolutelyContinuousOnInterval g a R ∧
        AbsolutelyContinuousOnInterval psi a R := by
    intro R haR
    let B : ℝ := R + 1
    have hB : 0 < B := by linarith
    have hsub : Set.Icc a R ⊆ Set.Icc 0 B := by
      intro s hs
      exact ⟨le_trans ha hs.1, le_trans hs.2 (by dsimp [B]; linarith)⟩
    have huSub : Set.uIcc a R ⊆ Set.uIcc 0 B := by
      simpa [Set.uIcc_of_le haR, Set.uIcc_of_le hB.le] using hsub
    have hxAC := (hxv_ac B hB).1.mono huSub
    have hvAC := (hxv_ac B hB).2.mono huSub
    have hinvAC : AbsolutelyContinuousOnInterval (fun s => (lambda s)⁻¹) a R :=
      (ac_inv_on_pos hB (hlambda_ac B hB)
        (fun s hs => hlambda_pos s hs.1)).mono huSub
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => z) a R := by
      rw [absolutelyContinuousOnInterval_iff]
      intro δ hδ
      refine ⟨1, zero_lt_one, ?_⟩
      intro E hE hlen
      simpa using hδ
    have hwAC := hinvAC.smul hvAC
    have huAC : AbsolutelyContinuousOnInterval
        (fun s => x s - z + (lambda s)⁻¹ • v s) a R :=
      (hxAC.sub hconst).add hwAC
    constructor
    · have hh := (ac_norm_sq huAC).const_mul (1 / 2 : ℝ)
      convert hh using 1
      ext s
      simp [g]
      ring
    · have hh := ac_norm_sq hwAC
      convert hh using 1
  have hpsi_bound : ∀ R : ℝ, a ≤ R → ∫ t in a..R, psi t ≤ g a / eps := by
    intro R haR
    rcases htail_ac R haR with ⟨hgAC, hpsiAC⟩
    have hpoint : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a R),
        eps * psi t ≤ - deriv g t := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
        MeasureTheory.ae_restrict_of_ae hdiss] with t ht hdt
      linarith [hdt ht.1]
    have hint := intervalIntegral.integral_mono_ae_restrict haR
      (hpsiAC.continuousOn.intervalIntegrable.const_mul eps) hgAC.intervalIntegrable_deriv.neg hpoint
    have hg0 : 0 ≤ g R := by
      dsimp [g]
      positivity
    have hmul : eps * (∫ t in a..R, psi t) ≤ g a := by
      calc
        eps * (∫ t in a..R, psi t) = ∫ t in a..R, eps * psi t := by
          rw [intervalIntegral.integral_const_mul]
        _ ≤ ∫ t in a..R, - deriv g t := hint
        _ = -(∫ t in a..R, deriv g t) := by rw [intervalIntegral.integral_neg]
        _ = -(g R - g a) := by rw [hgAC.integral_deriv_eq_sub]
        _ ≤ g a := by linarith
    exact (le_div_iff₀ heps).2 (by simpa [mul_comm] using hmul)
  have hpsi_Ioi : MeasureTheory.IntegrableOn psi (Set.Ioi a) := by
    apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (f := psi) (b := fun R : ℝ => R) (l := atTop) (μ := MeasureTheory.volume) (g a / eps) a
    · intro R
      by_cases hR : R ≤ a
      · rw [Set.Ioc_eq_empty_of_le hR]
        exact MeasureTheory.integrableOn_empty
      · have haR : a ≤ R := by linarith
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le haR]
        exact (htail_ac R haR).2.continuousOn.intervalIntegrable
    · exact tendsto_id
    · filter_upwards [eventually_ge_atTop a] with R haR
      have hnorm : (∫ t in a..R, ‖psi t‖) = ∫ t in a..R, psi t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        exact Real.norm_of_nonneg (hpsi_nonneg t)
      rw [hnorm]
      exact hpsi_bound R haR
  have hg_tail_antitone : ∀ s t : ℝ, a ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst
    rcases htail_ac t (le_trans hs hst) with ⟨hgAC, _⟩
    have hgAC' : AbsolutelyContinuousOnInterval g s t := hgAC.mono (by
      rw [Set.uIcc_of_le hst, Set.uIcc_of_le (le_trans hs hst)]
      exact Set.Icc_subset_Icc hs le_rfl)
    apply ac_le_of_ae_deriv_nonpos hst hgAC'
    filter_upwards [hdiss] with u hu huu
    have hpsi0 : 0 ≤ psi u := hpsi_nonneg u
    nlinarith [hu (le_trans hs huu.1), mul_nonneg heps.le hpsi0]
  let G : ℝ → ℝ := fun t => g (max a t)
  have hGanti : Antitone G := by
    intro s t hst
    apply hg_tail_antitone
    · exact le_max_left _ _
    · exact max_le_max_left _ hst
  have hGbelow : BddBelow (Set.range G) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp [G, g]
    positivity
  have hGlim : Tendsto G atTop (𝓝 (⨅ t, G t)) :=
    tendsto_atTop_ciInf hGanti hGbelow
  have hglim : ∃ L, Tendsto g atTop (𝓝 L) := by
    refine ⟨⨅ t, G t, ?_⟩
    apply hGlim.congr'
    filter_upwards [eventually_ge_atTop a] with t ht
    dsimp [G]
    rw [max_eq_right ht]
  -- The paper's auxiliary function `psi - 2 ∫ psi` is decreasing on the
  -- tail.  Unlike the pointwise FTC argument, this only uses the a.e.
  -- derivative information available for the strong solution.
  let P : ℝ → ℝ := fun t => ∫ u in a..t, psi u
  let F : ℝ → ℝ := fun t => psi t - 2 * P t
  have hF_tail_antitone : ∀ s t : ℝ, a ≤ s → s ≤ t → F t ≤ F s := by
    intro s t hs hst
    rcases htail_ac t (le_trans hs hst) with ⟨_, hpsiAC⟩
    have hpsiAC' : AbsolutelyContinuousOnInterval psi s t := hpsiAC.mono (by
      rw [Set.uIcc_of_le hst, Set.uIcc_of_le (le_trans hs hst)]
      exact Set.Icc_subset_Icc hs le_rfl)
    have hPAC : AbsolutelyContinuousOnInterval P s t := by
      have hPAC' : AbsolutelyContinuousOnInterval P a t := by
        exact hpsiAC.continuousOn.intervalIntegrable
          |>.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
      exact hPAC'.mono (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le (le_trans hs hst)]
        exact Set.Icc_subset_Icc hs le_rfl)
    apply ac_le_of_ae_deriv_nonpos hst (hpsiAC'.sub (hPAC.const_mul 2))
    filter_upwards [hpsi_deriv, hpsiAC'.ae_differentiableAt,
      hpsiAC.continuousOn.intervalIntegrable.ae_hasDerivAt_integral] with u hu hpsiD hP huI
    have huI' : u ∈ Set.uIcc a t := by
      rw [Set.uIcc_of_le (le_trans hs hst)]
      exact ⟨le_trans hs huI.1, huI.2⟩
    have hPderiv := hP huI' a (by simp)
    have htwoderiv : HasDerivAt (fun r => 2 * P r) (2 * psi u) u :=
      hPderiv.const_mul 2
    rw [deriv_sub (hpsiD (by simpa [Set.uIcc_of_le hst] using huI)) htwoderiv.differentiableAt,
      htwoderiv.deriv]
    simpa [P, F] using hu (le_trans hs huI.1)
  let GF : ℝ → ℝ := fun t => F (max a t)
  have hGFanti : Antitone GF := by
    intro s t hst
    apply hF_tail_antitone
    · exact le_max_left _ _
    · exact max_le_max_left _ hst
  have hGFbelow : BddBelow (Set.range GF) := by
    refine ⟨-(2 * (g a / eps)), ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp [GF, F]
    have hma : a ≤ max a t := le_max_left _ _
    have hPnonneg : 0 ≤ P (max a t) := by
      dsimp [P]
      exact intervalIntegral.integral_nonneg_of_forall hma hpsi_nonneg
    have hPbound : P (max a t) ≤ g a / eps := by
      simpa [P] using hpsi_bound (max a t) hma
    have hps : 0 ≤ psi (max a t) := hpsi_nonneg _
    linarith
  have hGFlim : Tendsto GF atTop (𝓝 (⨅ t, GF t)) :=
    tendsto_atTop_ciInf hGFanti hGFbelow
  have hFlim : ∃ L, Tendsto F atTop (𝓝 L) := by
    refine ⟨⨅ t, GF t, ?_⟩
    apply hGFlim.congr'
    filter_upwards [eventually_ge_atTop a] with t ht
    dsimp [GF]
    rw [max_eq_right ht]
  rcases hFlim with ⟨L, hFlim⟩
  have hPlim : Tendsto P atTop (𝓝 (∫ u in Set.Ioi a, psi u)) := by
    simpa [P] using MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hpsi_Ioi tendsto_id
  have hpsi_lim : Tendsto psi atTop (𝓝 (L + 2 * ∫ u in Set.Ioi a, psi u)) := by
    have h2Plim : Tendsto (fun t => 2 * P t) atTop
        (𝓝 (2 * ∫ u in Set.Ioi a, psi u)) := hPlim.const_mul 2
    have h := hFlim.add h2Plim
    convert h using 1 <;> ext t <;> dsimp [F, P] <;> ring
  have hpsi_zero : Tendsto psi atTop (𝓝 0) := by
    have hint : MeasureTheory.IntegrableAtFilter psi atTop :=
      ⟨Set.Ioi a, Ioi_mem_atTop _, hpsi_Ioi⟩
    have hlim_zero : L + 2 * ∫ u in Set.Ioi a, psi u = 0 :=
      hint.eq_zero_of_tendsto (by
        intro s hs
        rcases mem_atTop_sets.1 hs with ⟨b, hb⟩
        rw [← top_le_iff, ← Real.volume_Ici (a := b)]
        exact MeasureTheory.measure_mono hb) hpsi_lim
    simpa [hlim_zero] using hpsi_lim
  have hsqrt : Tendsto (fun t => Real.sqrt (psi t)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).comp hpsi_zero
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).2
    rcases hupper with ⟨M, hM⟩
    have hMsqrt : Tendsto (fun t => M * Real.sqrt (psi t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsqrt
    have hnorm_zero : Tendsto (fun t : ℝ => ‖v t‖) atTop (𝓝 0) := by
      let U : ℝ → ℝ := fun t => if 0 ≤ t then M * Real.sqrt (psi t) else ‖v t‖
      have hUlim : Tendsto U atTop (𝓝 0) := by
        apply hMsqrt.congr'
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simp [U, ht]
      apply squeeze_zero (fun _ => norm_nonneg _)
      · intro t
        by_cases ht : 0 ≤ t
        · have hlam : 0 < lambda t := hlambda_pos t ht
          have hinv : 0 < (lambda t)⁻¹ := inv_pos.mpr hlam
          have hsqrt_eq : Real.sqrt (psi t) = ‖(lambda t)⁻¹ • v t‖ := by
            dsimp [psi]
            rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have hv : v t = lambda t • ((lambda t)⁻¹ • v t) := by
            calc
              v t = (1 : ℝ) • v t := (one_smul ℝ (v t)).symm
              _ = lambda t • ((lambda t)⁻¹ • v t) := by
                rw [smul_smul]
                congr 1
                field_simp [hlam.ne']
          have hnorm_eq : ‖v t‖ = lambda t * ‖(lambda t)⁻¹ • v t‖ := by
            calc
              ‖v t‖ = ‖lambda t • ((lambda t)⁻¹ • v t)‖ := congrArg norm hv
              _ = lambda t * ‖(lambda t)⁻¹ • v t‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
          change ‖v t‖ ≤ if 0 ≤ t then M * Real.sqrt (psi t) else ‖v t‖
          rw [if_pos ht]
          calc
            ‖v t‖ = lambda t * ‖(lambda t)⁻¹ • v t‖ := hnorm_eq
            _ ≤ M * ‖(lambda t)⁻¹ • v t‖ :=
              mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)
            _ = M * Real.sqrt (psi t) := by rw [hsqrt_eq]
        · change ‖v t‖ ≤ if 0 ≤ t then M * Real.sqrt (psi t) else ‖v t‖
          rw [if_neg ht]
      · exact hUlim
    exact hnorm_zero
  have hdist : ∀ q ∈ T.zeros, ∃ r, Tendsto (fun t => ‖x t - q‖) atTop (𝓝 r) := by
    intro q hq
    change 0 ∈ T q at hq
    let gq : ℝ → ℝ := fun s => ‖x s - q + (lambda s)⁻¹ • v s‖ ^ 2 / 2
    have hdissq : ∀ᵐ t ∂MeasureTheory.volume, a ≤ t →
        deriv gq t + eps * psi t ≤ 0 := by
      filter_upwards [hderiv, hode, hlambda_deriv] with t htder htode hdl ht
      rcases htder (le_trans ha ht) with ⟨hxd, hvd⟩
      have ht0 : 0 ≤ t := le_trans ha ht
      have hlam : 0 < lambda t := hlambda_pos t ht0
      have hcoeff : eps ≤ 1 + dlambda t / lambda t := htail t ht
      have hmono : 0 ≤ inner ℝ (v t) (x t - q) := by
        simpa [sub_zero, real_inner_comm] using hT.1 (v t) (hmem t ht0) 0 hq
      have hgder := lyapunov_g_hasDerivAt (z := q) hlam hxd hvd (hdl ht0) (htode ht0)
      dsimp [gq, psi]
      rw [hgder.deriv]
      have hinv : 0 < (lambda t)⁻¹ := inv_pos.mpr hlam
      have hnorm : ‖(lambda t)⁻¹ • v t‖ ^ 2 =
          (lambda t)⁻¹ ^ 2 * ‖v t‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hinv.le]
        ring
      have hB : (lambda t)⁻¹ * ‖v t‖ ^ 2 ≤
          inner ℝ (v t) (x t - q + (lambda t)⁻¹ • v t) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        linarith
      have hcoefeq : (lambda t)⁻¹ + dlambda t / lambda t ^ 2 =
          (lambda t)⁻¹ * (1 + dlambda t / lambda t) := by
        field_simp [hlam.ne'] <;> ring
      have hcoef : eps * (lambda t)⁻¹ ≤
          (lambda t)⁻¹ + dlambda t / lambda t ^ 2 := by
        rw [hcoefeq]
        simpa [mul_comm] using mul_le_mul_of_nonneg_left hcoeff hinv.le
      have hcoefnonneg : 0 ≤ (lambda t)⁻¹ + dlambda t / lambda t ^ 2 :=
        le_trans (mul_nonneg heps.le hinv.le) hcoef
      have hscaled : eps * (lambda t)⁻¹ * ((lambda t)⁻¹ * ‖v t‖ ^ 2) ≤
          ((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
            inner ℝ (v t) (x t - q + (lambda t)⁻¹ • v t) := by
        calc
          eps * (lambda t)⁻¹ * ((lambda t)⁻¹ * ‖v t‖ ^ 2) ≤
              ((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
                ((lambda t)⁻¹ * ‖v t‖ ^ 2) := by
                exact mul_le_mul_of_nonneg_right hcoef
                  (mul_nonneg hinv.le (sq_nonneg _))
          _ ≤ ((lambda t)⁻¹ + dlambda t / lambda t ^ 2) *
                inner ℝ (v t) (x t - q + (lambda t)⁻¹ • v t) :=
                mul_le_mul_of_nonneg_left hB hcoefnonneg
      rw [hnorm]
      nlinarith
    have htail_ac_q : ∀ R : ℝ, a ≤ R → AbsolutelyContinuousOnInterval gq a R := by
      intro R haR
      let B : ℝ := R + 1
      have hB : 0 < B := by linarith
      have hsub : Set.Icc a R ⊆ Set.Icc 0 B := by
        intro s hs
        exact ⟨le_trans ha hs.1, le_trans hs.2 (by dsimp [B]; linarith)⟩
      have huSub : Set.uIcc a R ⊆ Set.uIcc 0 B := by
        simpa [Set.uIcc_of_le haR, Set.uIcc_of_le hB.le] using hsub
      have hxAC := (hxv_ac B hB).1.mono huSub
      have hvAC := (hxv_ac B hB).2.mono huSub
      have hinvAC : AbsolutelyContinuousOnInterval (fun s => (lambda s)⁻¹) a R :=
        (ac_inv_on_pos hB (hlambda_ac B hB)
          (fun s hs => hlambda_pos s hs.1)).mono huSub
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => q) a R := by
        rw [absolutelyContinuousOnInterval_iff]
        intro δ hδ
        refine ⟨1, zero_lt_one, ?_⟩
        intro E hE hlen
        simpa using hδ
      have huAC : AbsolutelyContinuousOnInterval
          (fun s => x s - q + (lambda s)⁻¹ • v s) a R :=
        (hxAC.sub hconst).add (hinvAC.smul hvAC)
      have hh := (ac_norm_sq huAC).const_mul (1 / 2 : ℝ)
      convert hh using 1
      ext s
      simp [gq]
      ring
    have hgq_tail_antitone : ∀ s t : ℝ, a ≤ s → s ≤ t → gq t ≤ gq s := by
      intro s t hs hst
      have hgAC := htail_ac_q t (le_trans hs hst)
      have hgAC' : AbsolutelyContinuousOnInterval gq s t := hgAC.mono (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le (le_trans hs hst)]
        exact Set.Icc_subset_Icc hs le_rfl)
      apply ac_le_of_ae_deriv_nonpos hst hgAC'
      filter_upwards [hdissq] with u hu huu
      have hpsi0 : 0 ≤ psi u := hpsi_nonneg u
      nlinarith [hu (le_trans hs huu.1), mul_nonneg heps.le hpsi0]
    let Gq : ℝ → ℝ := fun t => gq (max a t)
    have hGqanti : Antitone Gq := by
      intro s t hst
      exact hgq_tail_antitone _ _ (le_max_left _ _) (max_le_max_left _ hst)
    have hGqbelow : BddBelow (Set.range Gq) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp [Gq, gq]
      positivity
    have hGqlim : Tendsto Gq atTop (𝓝 (⨅ t, Gq t)) :=
      tendsto_atTop_ciInf hGqanti hGqbelow
    let Lq : ℝ := ⨅ t, Gq t
    have hgqlim : Tendsto gq atTop (𝓝 Lq) := by
      apply hGqlim.congr'
      filter_upwards [eventually_ge_atTop a] with t ht
      dsimp [Gq, Lq]
      rw [max_eq_right ht]
    have hsqrtgq : Tendsto (fun t => Real.sqrt (2 * gq t)) atTop
        (𝓝 (Real.sqrt (2 * Lq))) := by
      convert (Real.continuous_sqrt.tendsto (2 * Lq)).comp
        (tendsto_const_nhds.mul hgqlim) using 1 <;> rfl
    refine ⟨Real.sqrt (2 * Lq), ?_⟩
    have hlower : ∀ t, Real.sqrt (2 * gq t) - Real.sqrt (psi t) ≤ ‖x t - q‖ := by
      intro t
      have hrev := norm_sub_norm_le (x t - q + (lambda t)⁻¹ • v t) (x t - q)
      have hdiff : ‖x t - q + (lambda t)⁻¹ • v t - (x t - q)‖ =
          ‖(lambda t)⁻¹ • v t‖ := by congr 1 <;> abel
      rw [hdiff] at hrev
      have hsq : Real.sqrt (2 * gq t) = ‖x t - q + (lambda t)⁻¹ • v t‖ := by
        dsimp [gq]
        rw [show 2 * (‖x t - q + (lambda t)⁻¹ • v t‖ ^ 2 / 2) =
          ‖x t - q + (lambda t)⁻¹ • v t‖ ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hpsq : Real.sqrt (psi t) = ‖(lambda t)⁻¹ • v t‖ := by
        dsimp [psi]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      rw [hsq, hpsq]
      linarith [hrev]
    have hupper : ∀ t, ‖x t - q‖ ≤ Real.sqrt (2 * gq t) + Real.sqrt (psi t) := by
      intro t
      have hrev := norm_sub_norm_le (x t - q) (x t - q + (lambda t)⁻¹ • v t)
      have hdiff : ‖x t - q - (x t - q + (lambda t)⁻¹ • v t)‖ =
          ‖(lambda t)⁻¹ • v t‖ := by
        calc
          ‖x t - q - (x t - q + (lambda t)⁻¹ • v t)‖ =
              ‖-((lambda t)⁻¹ • v t)‖ := by congr 1 <;> abel
          _ = ‖(lambda t)⁻¹ • v t‖ := norm_neg _
      rw [hdiff] at hrev
      have hsq : Real.sqrt (2 * gq t) = ‖x t - q + (lambda t)⁻¹ • v t‖ := by
        dsimp [gq]
        rw [show 2 * (‖x t - q + (lambda t)⁻¹ • v t‖ ^ 2 / 2) =
          ‖x t - q + (lambda t)⁻¹ • v t‖ ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hpsq : Real.sqrt (psi t) = ‖(lambda t)⁻¹ • v t‖ := by
        dsimp [psi]
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      rw [hsq, hpsq]
      linarith [hrev]
    have hlowerlim : Tendsto (fun t => Real.sqrt (2 * gq t) - Real.sqrt (psi t)) atTop
        (𝓝 (Real.sqrt (2 * Lq) - 0)) := hsqrtgq.sub hsqrt
    have hupperlim : Tendsto (fun t => Real.sqrt (2 * gq t) + Real.sqrt (psi t)) atTop
        (𝓝 (Real.sqrt (2 * Lq) + 0)) := hsqrtgq.add hsqrt
    have hupperlim' : Tendsto (fun t => Real.sqrt (2 * gq t) + Real.sqrt (psi t)) atTop
        (𝓝 (Real.sqrt (2 * Lq) - 0)) := by
      convert hupperlim using 1 <;> ring
    have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le
      hlowerlim hupperlim' hlower hupper
    convert hlim using 1 <;> ring
  have hcluster : ∀ z, (∃ tau : ℕ → ℝ, Tendsto tau atTop atTop ∧
      ∀ y, Tendsto (fun n => inner ℝ (x (tau n)) y) atTop (𝓝 (inner ℝ z y))) →
      z ∈ T.zeros := by
    intro z hz
    rcases hz with ⟨tau, htau, hinner⟩
    have hweak : Tendsto (fun n => toWeakSpace ℝ H (x (tau n))) atTop
        (𝓝 (toWeakSpace ℝ H z)) :=
      (weakConvergence_iff_forall_tendsto_inner_right (fun n => x (tau n)) z).2 hinner
    have hvseq : Tendsto (fun n => v (tau n)) atTop (𝓝 0) := hv_zero.comp htau
    have hnonneg : ∀ᶠ n in atTop, 0 ≤ tau n :=
      htau.eventually (eventually_ge_atTop 0)
    rcases eventually_atTop.1 hnonneg with ⟨N, hN⟩
    have hweak_shift := hweak.comp (tendsto_add_atTop_nat N)
    have hvseq_shift := hvseq.comp (tendsto_add_atTop_nat N)
    apply maximal_monotone_graph_weak_strong_closed T hT
      (fun n => x (tau (n + N))) (fun n => v (tau (n + N))) z 0
    · simpa [Function.comp] using hweak_shift
    · simpa [Function.comp] using hvseq_shift
    · intro n
      exact hmem _ (hN _ (Nat.le_add_left _ _))
  rcases opial_continuous_time x T.zeros ⟨z, hz⟩ hcluster hdist with ⟨xbar, hxbar, hweak⟩
  refine ⟨hv_zero, xbar, ?_, ?_⟩
  · exact hxbar
  · exact (weakConvergence_iff_forall_tendsto_inner_right x xbar).2 hweak

end AttouchSvaiter2011
