import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_4
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace AttouchContinuousNewton

/-!
Remark 4.4 concerns the coefficient assumptions of Section 1.1 and the
three-times continuous differentiability in Assumption 4. Only the relevant
conditions on `α` are used below; the smallness condition on `ε 0` is not a
hypothesis of the assertion intended to motivate that condition.

The source's sentence about positivity of `r` explains the purpose of
Assumption 4; the corresponding positivity conclusion is already stated in
`lemma_4_5_liouville_transformation` in the accepted dependency `items.lem_3`.
-/

/-- The half-line smoothness gives the endpoint continuity and interior
ambient derivatives required by the unprimed improper FTC. -/
private theorem remark_4_4_regularity_bridge
    (α : ℝ → ℝ)
    (hαsmooth : ContDiffOn ℝ 3 α (Set.Ici 0)) :
    ContinuousWithinAt α (Set.Ici 0) 0 ∧
      (∀ t : ℝ, 0 < t →
        HasDerivAt α (derivWithin α (Set.Ici 0) t) t) := by
  constructor
  · exact hαsmooth.continuousOn 0 (by simp : (0 : ℝ) ∈ Set.Ici 0)
  · intro t ht
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact ((hαsmooth.contDiffAt (Ici_mem_nhds ht)).differentiableAt
      (by norm_num)).hasDerivAt

/-- Nonnegative antitone coefficients have a finite nonnegative limit at
infinity, without requiring any bound on their derivatives. -/
private theorem remark_4_4_nonnegative_limit
    (α : ℝ → ℝ)
    (hαmono : AntitoneOn α (Set.Ici 0))
    (hαnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto α Filter.atTop (nhds L) := by
  let F : ℝ → ℝ := fun t => α (max t 0)
  have hFmono : Antitone F := by
    intro s t hst
    exact hαmono (le_max_right s 0) (le_max_right t 0)
      (max_le_max_right 0 hst)
  have hFnonneg : ∀ t : ℝ, 0 ≤ F t := by
    intro t
    exact hαnonneg (max t 0) (le_max_right t 0)
  have hFbdd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hFnonneg t
  refine ⟨⨅ t, F t, le_ciInf hFnonneg, ?_⟩
  have heq : F =ᶠ[Filter.atTop] α := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact congrArg α (max_eq_left ht)
  exact Filter.Tendsto.congr' heq (tendsto_atTop_ciInf hFmono hFbdd)

/-- The valid total-variation conclusion of Remark 4.4. This uses no
uniform derivative bound and makes no assertion of ambient differentiability
at the endpoint. -/
private theorem remark_4_4_integral_estimate
    (α : ℝ → ℝ)
    (hαmono : AntitoneOn α (Set.Ici 0))
    (hαnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ α t)
    (hαsmooth : ContDiffOn ℝ 3 α (Set.Ici 0)) :
    MeasureTheory.IntegrableOn
      (fun t => |derivWithin α (Set.Ici 0) t|) (Set.Ici 0) ∧
      (∫ t in Set.Ici (0 : ℝ),
        |derivWithin α (Set.Ici 0) t|) ≤ α 0 := by
  obtain ⟨hcont, hderiv⟩ := remark_4_4_regularity_bridge α hαsmooth
  obtain ⟨L, hL, hlim⟩ := remark_4_4_nonnegative_limit α hαmono hαnonneg
  have hsign : ∀ t : ℝ, derivWithin α (Set.Ici 0) t ≤ 0 := by
    intro t
    exact hαmono.derivWithin_nonpos
  have habs : (fun t => |derivWithin α (Set.Ici 0) t|) =
      (fun t => -derivWithin α (Set.Ici 0) t) := by
    funext t
    exact abs_of_nonpos (hsign t)
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonpos hcont
    (fun t ht => hderiv t ht) (fun t _ => hsign t) hlim
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos hcont
    (fun t ht => hderiv t ht) (fun t _ => hsign t) hlim
  constructor
  · rw [habs]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hint.neg
  · rw [MeasureTheory.integral_Ici_eq_integral_Ioi, habs,
      MeasureTheory.integral_neg, heq]
    linarith

/-- A nonnegative antitone coefficient has a finite nonnegative limit. -/
theorem coefficient_limit_of_antitone_nonnegative
    (α : ℝ → ℝ) (hmono : AntitoneOn α (Set.Ici 0))
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ α t) :
    ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto α Filter.atTop (nhds L) :=
  remark_4_4_nonnegative_limit α hmono hnonneg

/-- Corrected Remark 4.4: monotonicity and nonnegativity imply finite total
variation. They do not by themselves imply a uniform derivative bound. -/
theorem remark_4_4_total_variation
    (α : ℝ → ℝ) (hmono : AntitoneOn α (Set.Ici 0))
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ α t)
    (hsmooth : ContDiffOn ℝ 3 α (Set.Ici 0)) :
    MeasureTheory.IntegrableOn (fun t => |derivWithin α (Set.Ici 0) t|) (Set.Ici 0) ∧
      (∫ t in Set.Ici (0 : ℝ), |derivWithin α (Set.Ici 0) t|) ≤ α 0 :=
  remark_4_4_integral_estimate α hmono hnonneg hsmooth

/-- A uniform derivative bound follows from Assumption 4's explicit smallness
condition, rather than from monotonicity alone. This distinguishes the two
claims made in the source's Remark 4.4. -/
theorem remark_4_4_derivative_bound_and_integral
    (α ε : ℝ → ℝ) (β lam : ℝ)
    (h4 : Assumption4 α ε β lam) (he0 : 0 < ε 0) (hlam : 0 < lam)
    (hmono : AntitoneOn α (Set.Ici 0))
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ α t) :
    (∃ C : ℝ, ∀ t, 0 ≤ t → |deriv α t| ≤ C) ∧
      MeasureTheory.IntegrableOn (fun t => |derivWithin α (Set.Ici 0) t|) (Set.Ici 0) ∧
      (∫ t in Set.Ici (0 : ℝ), |derivWithin α (Set.Ici 0) t|) ≤ α 0 := by
  refine ⟨⟨(β * lam)^2 / (2 * ε 0), ?_⟩,
    remark_4_4_total_variation α hmono hnonneg
      h4.alpha_three_times_continuously_differentiable.contDiffOn⟩
  intro t ht
  have hb := (lt_div_iff₀ (by positivity : 0 < 2 * |deriv α t| + 4 * lam)).1
    (h4.epsilon_zero_bound t ht)
  apply (le_div_iff₀ (by positivity : 0 < 2 * ε 0)).2
  nlinarith

end AttouchContinuousNewton
