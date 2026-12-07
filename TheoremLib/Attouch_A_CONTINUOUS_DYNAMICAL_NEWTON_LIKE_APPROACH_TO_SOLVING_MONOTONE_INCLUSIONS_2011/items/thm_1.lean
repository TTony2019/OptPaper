import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Foundation.SetValued.Minty
import Foundation.SetValued.Resolvent
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_3
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_4
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.prop_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_1

/-! Resolvent existence and canonical selection are supplied canonically by
Foundation. -/
recall SetValuedOperator.positive_scaled_maximal_monotone
recall SetValuedOperator.resolvent_exists_of_maximal_monotone
recall SetValuedOperator.maximal_monotone_resolvent_choice
recall SetValuedOperator.maximal_monotone_resolvent_choice_mem

namespace AttouchSvaiter2011

open scoped Pointwise

/-! The resolvent existence fact is kept here because Theorem 2.4 needs an
actual single-valued resolvent representative, while Proposition 2.3 only
accepts one as an argument. -/

/-- The source theorem is a theorem on the half-line.  This integrated
resolvent interface records the representation on physical time; values at
negative times are deliberately irrelevant. -/
def IntegratedResolvedStrongSolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : SetValuedOperator H H) (hT : T.IsMaximalMonotone)
    (lambda : ℝ → ℝ) (x0 v0 : H)
    (hlambda : ∀ t, 0 ≤ t → 0 < lambda t) (p : (ℝ → H) × (ℝ → H)) : Prop :=
  ∃ z : ℝ → H,
    (∀ b, 0 < b → AbsolutelyContinuousOnInterval z 0 b) ∧
    (∀ t, 0 ≤ t → z t = x0 + (lambda 0)⁻¹ • v0) ∧
    (∀ t, 0 ≤ t →
      p.1 t = SetValuedOperator.maximal_monotone_resolvent_choice T
        hT (lambda t)⁻¹ (z t)) ∧
    (∀ t, 0 ≤ t →
      p.2 t = ((lambda t)⁻¹)⁻¹ • (z t - p.1 t)) ∧
    p.1 0 = x0 ∧ p.2 0 = v0

/-- Theorem 2.4: global well-posedness and resolvent representation of the flow. -/
theorem global_solution_and_resolvent_representation :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (lambda : ℝ → ℝ) (x0 v0 : H),
      ∀ (hT : SetValuedOperator.IsMaximalMonotone T),
      ∀ (hlambda : ∀ t, 0 ≤ t → 0 < lambda t), ∀ (hcont : Continuous lambda),
      ∀ (habs : ∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b), ∀ (hv0 : v0 ∈ T x0),
      ∃ p : (ℝ → H) × (ℝ → H),
        IntegratedResolvedStrongSolution T hT lambda x0 v0 hlambda p ∧
        ∀ p', IntegratedResolvedStrongSolution T hT lambda x0 v0 hlambda p' →
          ∀ t, 0 ≤ t → p'.1 t = p.1 t ∧ p'.2 t = p.2 t := by
  intro H _ _ _ T lambda x0 v0 hT hlambda hcont habs hv0
  let z0 : H := x0 + (lambda 0)⁻¹ • v0
  let x : ℝ → H := fun t =>
    SetValuedOperator.maximal_monotone_resolvent_choice T hT (lambda t)⁻¹ z0
  let v : ℝ → H := fun t => ((lambda t)⁻¹)⁻¹ • (z0 - x t)
  have hmu0 : 0 < (lambda 0)⁻¹ := inv_pos.mpr (hlambda 0 le_rfl)
  have hx0_mem : x0 ∈ ((lambda 0)⁻¹ • T).resolvent z0 := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    dsimp [SetValuedOperator.identityAddScaled, z0]
    exact ⟨v0, hv0, rfl⟩
  have hchoice0_mem : x 0 ∈ ((lambda 0)⁻¹ • T).resolvent z0 := by
    exact SetValuedOperator.maximal_monotone_resolvent_choice_mem T hT _ hmu0 _
  have hx0 : x 0 = x0 := by
    rw [SetValuedOperator.mem_resolvent_smul_iff] at hx0_mem hchoice0_mem
    dsimp [SetValuedOperator.identityAddScaled] at hx0_mem hchoice0_mem
    rcases hx0_mem with ⟨a, ha, hza⟩
    rcases hchoice0_mem with ⟨b, hb, hzb⟩
    have hdiff : x 0 - x0 = (lambda 0)⁻¹ • (a - b) := by
      calc
        x 0 - x0 = (x 0 + (lambda 0)⁻¹ • b) -
            (x0 + (lambda 0)⁻¹ • a) + (lambda 0)⁻¹ • (a - b) := by
              rw [smul_sub]
              module
        _ = (lambda 0)⁻¹ • (a - b) := by rw [hzb, hza]; abel
    have hm : 0 ≤ inner ℝ (a - b) (x0 - x 0) := hT.1 a ha b hb
    have hm' : 0 ≤ -(lambda 0)⁻¹ * ‖a - b‖ ^ 2 := by
      calc
        0 ≤ inner ℝ (a - b) (x0 - x 0) := hm
        _ = inner ℝ (a - b) (-((lambda 0)⁻¹ • (a - b))) := by
          congr 1
          rw [← hdiff]
          abel
        _ = -(lambda 0)⁻¹ * ‖a - b‖ ^ 2 := by
          rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          ring
    have hab : a = b := by
      have hs : ‖a - b‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖a - b‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
    rw [hab] at hdiff
    simp only [sub_self, smul_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have hv0 : v 0 = v0 := by
    dsimp [v, z0]
    rw [hx0]
    rw [show x0 + (lambda 0)⁻¹ • v0 - x0 = (lambda 0)⁻¹ • v0 by abel,
      smul_smul]
    rw [inv_inv, mul_inv_cancel₀ (hlambda 0 le_rfl).ne']
    exact one_smul ℝ v0
  refine ⟨(x, v), ?_, ?_⟩
  · refine ⟨fun _ => z0, ?_, ?_, ?_, ?_, hx0, hv0⟩
    · intro b hb
      exact (LipschitzWith.const z0).lipschitzOnWith.absolutelyContinuousOnInterval
    · intro t ht
      rfl
    · intro t ht
      rfl
    · intro t ht
      rfl
  · intro p' hp' t ht
    rcases hp' with ⟨z, hzAC, hz, hpx, hpv, hp0x, hp0v⟩
    have hz' : z t = z0 := by simpa [z0] using hz t ht
    have hxp : p'.1 t = x t := by
      calc
        p'.1 t = SetValuedOperator.maximal_monotone_resolvent_choice T hT (lambda t)⁻¹ (z t) := hpx t ht
        _ = SetValuedOperator.maximal_monotone_resolvent_choice T hT (lambda t)⁻¹ z0 := by rw [hz']
        _ = x t := rfl
    have hvp : p'.2 t = v t := by
      calc
        p'.2 t = ((lambda t)⁻¹)⁻¹ • (z t - p'.1 t) := hpv t ht
        _ = ((lambda t)⁻¹)⁻¹ • (z0 - x t) := by rw [hz', hxp]
        _ = v t := rfl
    exact ⟨hxp, hvp⟩

end AttouchSvaiter2011
