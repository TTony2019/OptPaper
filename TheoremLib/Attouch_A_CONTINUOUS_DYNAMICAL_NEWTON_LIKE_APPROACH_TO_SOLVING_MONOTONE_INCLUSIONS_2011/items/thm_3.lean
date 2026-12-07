import Mathlib.Tactic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.lem_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.thm_2
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_3
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_prop_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_prop_2

namespace AttouchSvaiter2011

open Filter Topology MeasureTheory

private theorem constant_absolutelyContinuousOnInterval {c a b : ℝ} :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, ?_⟩
  intro E hE hlength
  simpa using hε

/-- Theorem 3.9: the constant-damping system converges weakly to a zero. -/
theorem constant_damping_flow_converges :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda : ℝ) (x0 v0 : H),
      T.IsMaximalMonotone → 0 < lambda →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval v 0 b) →
      IsStrongGlobalSolution T (fun _ => lambda) x v x0 v0 →
      (∀ᵐ t ∂volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      Set.Nonempty T.zeros →
      Tendsto v atTop (𝓝 0) ∧ IntegrableOn (fun t => ‖v t‖ ^ 2) (Set.Ici 0) ∧
      (∀ s t, 0 ≤ s → s ≤ t → ‖v t‖ ≤ ‖v s‖) ∧
      ∃ xbar, 0 ∈ T xbar ∧ Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xbar)) := by
  intro H _ _ _ T x v lambda x0 v0 hT hlambda hxvAC hsol hderiv hzeros
  rcases hzeros with ⟨xhat, hxhat⟩
  have hweakResult := weak_convergence_of_variable_damping_flow T x v
    (fun _ : ℝ => lambda) (fun _ : ℝ => 0) x0 v0 hT hsol hderiv continuous_const
    (by
      intro t ht
      simpa using hlambda)
    (by
      intro b hb
      exact constant_absolutelyContinuousOnInterval)
    hxvAC
    ⟨xhat, hxhat⟩
    (by
      refine ⟨lambda, ?_⟩
      intro t ht
      exact le_rfl)
    (Filter.Eventually.of_forall (by
      intro t ht
      simpa using (hasDerivAt_const t lambda)))
    (by
      rw [show (fun t : ℝ => ((fun _ : ℝ => (0 : ℝ)) t) /
          (fun _ : ℝ => lambda) t) = fun _ => (0 : ℝ) by
        funext t
        simp [hlambda.ne']]
      exact Filter.isBoundedUnder_const)
    (by
      rw [show (fun t : ℝ => ((fun _ : ℝ => (0 : ℝ)) t) /
          (fun _ : ℝ => lambda) t) = fun _ => (0 : ℝ) by
        funext t
        simp [hlambda.ne']]
      rw [Filter.liminf_const]
      norm_num)
  have hderiv_nonpos : ∃ dlambda : ℝ → ℝ, ∀ᵐ t ∂volume, 0 ≤ t →
      HasDerivAt (fun _ : ℝ => lambda) (dlambda t) t ∧ dlambda t ≤ 0 := by
    refine ⟨fun _ => 0, Filter.Eventually.of_forall ?_⟩
    intro t ht
    constructor
    · simpa using (hasDerivAt_const t lambda)
    · exact le_rfl
  have hvelocity := velocity_tendsto_zero_of_lambda_nonincreasing T
    (fun _ : ℝ => lambda) x v x0 v0 xhat hT.1 continuous_const
    (by
      intro t ht
      simpa using hlambda)
    (by
      intro b hb
      exact constant_absolutelyContinuousOnInterval)
    hxvAC hderiv_nonpos hsol hderiv hxhat
    (by
      intro s t hst
      exact le_rfl)
  exact ⟨hvelocity.1, hvelocity.2.2, hvelocity.2.1, hweakResult.2⟩

end AttouchSvaiter2011
