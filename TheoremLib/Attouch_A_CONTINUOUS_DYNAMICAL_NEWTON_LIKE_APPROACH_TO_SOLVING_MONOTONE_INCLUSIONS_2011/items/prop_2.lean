import Mathlib.Tactic
import Foundation.SetValued.Monotone
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_2

open scoped InnerProductSpace

namespace AttouchSvaiter2011

open MeasureTheory
open scoped RealInnerProductSpace

private theorem inner_deriv_nonneg_of_monotone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : SetValuedOperator H H} {x v : ℝ → H}
    (hT : T.IsMonotone) (hmem : ∀ s : ℝ, 0 ≤ s → v s ∈ T (x s))
    {t : ℝ} (ht : 0 < t) : 0 ≤ inner ℝ (deriv x t) (deriv v t) := by
  by_cases hxd : DifferentiableAt ℝ x t
  · by_cases hvd : DifferentiableAt ℝ v t
    · let qx : ℝ → H := fun h => h⁻¹ • (x (t + h) - x t)
      let qv : ℝ → H := fun h => h⁻¹ • (v (t + h) - v t)
      have hqx : Filter.Tendsto qx (nhdsWithin 0 {0}ᶜ) (nhds (deriv x t)) := by
        simpa [qx, add_comm] using hxd.hasDerivAt.tendsto_slope_zero
      have hqv : Filter.Tendsto qv (nhdsWithin 0 {0}ᶜ) (nhds (deriv v t)) := by
        simpa [qv, add_comm] using hvd.hasDerivAt.tendsto_slope_zero
      have hlim : Filter.Tendsto (fun h => inner ℝ (qx h) (qv h))
          (nhdsWithin 0 {0}ᶜ) (nhds (inner ℝ (deriv x t) (deriv v t))) := hqx.inner hqv
      rw [← neg_nonpos]
      apply le_of_tendsto hlim.neg
      rw [eventually_nhdsWithin_iff]
      refine Metric.eventually_nhds_iff.2 ⟨t, ht, ?_⟩
      intro h hh hne
      have hth : 0 ≤ t + h := by
        rw [Real.dist_eq] at hh
        nlinarith [abs_lt.mp hh]
      have hmono := hT (v (t + h)) (hmem (t + h) hth) (v t) (hmem t ht.le)
      have hscale : 0 ≤ (h⁻¹ * h⁻¹) := mul_self_nonneg _
      dsimp only [qx, qv]
      rw [real_inner_smul_left, inner_smul_right]
      have hrewrite : h⁻¹ * (h⁻¹ * inner ℝ (x (t + h) - x t) (v (t + h) - v t)) =
          (h⁻¹ * h⁻¹) * inner ℝ (v (t + h) - v t) (x (t + h) - x t) := by
        rw [real_inner_comm]
        ring
      rw [hrewrite]
      exact neg_nonpos.mpr (mul_nonneg hscale hmono)
    · rw [deriv_zero_of_not_differentiableAt hvd]
      simp
  · rw [deriv_zero_of_not_differentiableAt hxd]
    simp

/-- Proposition 3.1: the four a.e. energy inequalities for a strong solution. -/
theorem strong_solution_energy_inequalities :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda : ℝ → ℝ) (x0 v0 : H),
      SetValuedOperator.IsMonotone T → IsStrongGlobalSolution T lambda x v x0 v0 →
      (∀ t : ℝ, 0 ≤ t → 0 < lambda t) →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        0 ≤ ⟪deriv x t, deriv v t⟫_ℝ ∧
        ⟪deriv x t, v t⟫_ℝ = -(lambda t * ‖deriv x t‖ ^ 2 + ⟪deriv x t, deriv v t⟫_ℝ) ∧
          ⟪deriv x t, v t⟫_ℝ ≤ -lambda t * ‖deriv x t‖ ^ 2 ∧ ⟪deriv x t, v t⟫_ℝ ≤ 0 ∧
        ⟪v t, deriv v t⟫_ℝ = -(‖deriv v t‖ ^ 2 + lambda t * ⟪deriv x t, deriv v t⟫_ℝ) ∧
          ⟪v t, deriv v t⟫_ℝ ≤ -‖deriv v t‖ ^ 2 ∧ ⟪v t, deriv v t⟫_ℝ ≤ 0 ∧
        lambda t ^ 2 * ‖deriv x t‖ ^ 2 + ‖deriv v t‖ ^ 2 ≤ ‖v t‖ ^ 2) := by
  intro H _ _ T x v lambda x0 v0 hT hsol hlambda
  rcases hsol with ⟨hxc, hvc, habs, hmem, hode, hx0, hv0⟩
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.NoAtoms.measure_singleton (μ := MeasureTheory.volume) (0 : ℝ)]
  filter_upwards [hode, hne0] with t hteq htne
  intro ht0
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htne)
  have heq := hteq ht0
  have hcross : 0 ≤ inner ℝ (deriv x t) (deriv v t) :=
    inner_deriv_nonneg_of_monotone hT hmem htpos
  have hlam : 0 ≤ lambda t := (hlambda t ht0).le
  have hdxsq : 0 ≤ ‖deriv x t‖ ^ 2 := sq_nonneg _
  have hdvsq : 0 ≤ ‖deriv v t‖ ^ 2 := sq_nonneg _
  have h54raw := congrArg (fun z : H => inner ℝ (deriv x t) z) heq
  have h54eq : inner ℝ (deriv x t) (v t) =
      -(lambda t * ‖deriv x t‖ ^ 2 + inner ℝ (deriv x t) (deriv v t)) := by
    change inner ℝ (deriv x t) ((lambda t) • deriv x t + deriv v t + v t) =
      inner ℝ (deriv x t) 0 at h54raw
    rw [inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h54raw
    simp only [inner_zero_right] at h54raw
    nlinarith
  have h54prod : 0 ≤ lambda t * ‖deriv x t‖ ^ 2 := mul_nonneg hlam hdxsq
  have h54le : inner ℝ (deriv x t) (v t) ≤ -lambda t * ‖deriv x t‖ ^ 2 := by
    nlinarith [h54eq]
  have h54zero : inner ℝ (deriv x t) (v t) ≤ 0 := by
    nlinarith [h54eq]
  have h55raw := congrArg (fun z : H => inner ℝ (deriv v t) z) heq
  have h55eq : inner ℝ (v t) (deriv v t) =
      -(‖deriv v t‖ ^ 2 + lambda t * inner ℝ (deriv x t) (deriv v t)) := by
    change inner ℝ (deriv v t) ((lambda t) • deriv x t + deriv v t + v t) =
      inner ℝ (deriv v t) 0 at h55raw
    rw [inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h55raw
    have hswap1 : inner ℝ (deriv v t) (deriv x t) =
        inner ℝ (deriv x t) (deriv v t) := real_inner_comm _ _
    have hswap2 : inner ℝ (deriv v t) (v t) = inner ℝ (v t) (deriv v t) :=
      real_inner_comm _ _
    rw [hswap1, hswap2] at h55raw
    simp only [inner_zero_right] at h55raw
    nlinarith
  have hlamcross : 0 ≤ lambda t * inner ℝ (deriv x t) (deriv v t) := mul_nonneg hlam hcross
  have h55le : inner ℝ (v t) (deriv v t) ≤ -‖deriv v t‖ ^ 2 := by
    nlinarith [h55eq]
  have h55zero : inner ℝ (v t) (deriv v t) ≤ 0 := by
    nlinarith [h55eq]
  have hlin : (lambda t) • deriv x t + deriv v t = -v t := eq_neg_of_add_eq_zero_left heq
  have hnormraw := congrArg (fun z : H => ‖z‖ ^ 2) hlin
  have hnorm : lambda t ^ 2 * ‖deriv x t‖ ^ 2 + ‖deriv v t‖ ^ 2 ≤ ‖v t‖ ^ 2 := by
    change ‖(lambda t) • deriv x t + deriv v t‖ ^ 2 = ‖-v t‖ ^ 2 at hnormraw
    rw [norm_neg, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hlam, real_inner_smul_left] at hnormraw
    have htwocross : 0 ≤ 2 * lambda t * inner ℝ (deriv x t) (deriv v t) := by positivity
    nlinarith [hnormraw, htwocross]
  exact ⟨hcross, h54eq, h54le, h54zero, h55eq, h55le, h55zero, hnorm⟩

end AttouchSvaiter2011
