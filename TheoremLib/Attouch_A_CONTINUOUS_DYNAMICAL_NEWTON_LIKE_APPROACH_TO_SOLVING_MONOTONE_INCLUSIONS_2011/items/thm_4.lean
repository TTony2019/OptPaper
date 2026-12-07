import Mathlib.Tactic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.thm_3
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_7
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_prop_1
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_4

namespace AttouchSvaiter2011

open Filter Topology

theorem tendsto_of_demiregular_constant_flow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : SetValuedOperator H H) (x v : ℝ → H) (xbar : H)
    (hdemi : IsDemiregular T) (hgraph : ∀ t, 0 ≤ t → v t ∈ T (x t))
    (hxweak : Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop
      (𝓝 (toWeakSpace ℝ H xbar))) (hv0 : Tendsto v atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 xbar) := by
  by_contra hnot
  rw [NormedAddCommGroup.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose τ hτ_ge hτ_far using fun n : ℕ => hbad (n : ℝ)
  have hτ_top : Tendsto τ atTop atTop := by
    refine Filter.tendsto_atTop.2 fun R => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    exact le_trans hN (le_trans (by exact_mod_cast hn) (hτ_ge n))
  have hweakτ : Tendsto (fun n => toWeakSpace ℝ H (x (τ n))) atTop
      (𝓝 (toWeakSpace ℝ H xbar)) := hxweak.comp hτ_top
  have hvτ : Tendsto (fun n => v (τ n)) atTop (𝓝 0) := hv0.comp hτ_top
  have hmemτ : ∀ n : ℕ, v (τ n) ∈ T (x (τ n)) := by
    intro n
    apply hgraph
    exact le_trans (Nat.cast_nonneg n) (hτ_ge n)
  have hxτ := hdemi (fun n => x (τ n)) (fun n => v (τ n)) xbar 0 hmemτ hweakτ hvτ
  obtain ⟨N, hN⟩ := (NormedAddCommGroup.tendsto_atTop.1 hxτ) ε hε
  exact (not_lt_of_ge (hτ_far N)) (hN N le_rfl)

/-- Theorem 3.14: demiregularity or an interior zero set upgrades convergence to strong. -/
theorem strong_convergence_under_regularization :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H) (x v : ℝ → H) (lambda : ℝ) (x0 v0 : H),
      T.IsMaximalMonotone → 0 < lambda →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧
        AbsolutelyContinuousOnInterval v 0 b) →
      IsStrongGlobalSolution T (fun _ => lambda) x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      Set.Nonempty T.zeros →
      ((interior T.zeros).Nonempty →
        ∃ (A : SetValuedOperator H H) (z dz : ℝ → H) (J : H → H),
          A.IsMaximalMonotone ∧ (interior A.zeros).Nonempty ∧
          (∀ t, 0 ≤ t → HasDerivAt z (dz t) t ∧ -dz t ∈ A (z t)) ∧
          (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → z t - z s = ∫ u in s..t, dz u) ∧
          (∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
            IntervalIntegrable dz MeasureTheory.volume s t) ∧
          Continuous J ∧ (∀ t, 0 ≤ t → x t = J (z t)) ∧
          (∀ q, 0 ∈ A q → 0 ∈ T (J q))) →
      (IsDemiregular T ∨ (interior T.zeros).Nonempty) →
      ∃ xbar, 0 ∈ T xbar ∧ Tendsto x atTop (𝓝 xbar) ∧ Tendsto v atTop (𝓝 0) := by
  intro H _ _ _ T x v lambda x0 v0 hT hlambda hxvAC hsol hderiv hzeros hregularized hcase
  obtain ⟨hv0, -, -, xbar, hxbar, hxweak⟩ :=
    constant_damping_flow_converges T x v lambda x0 v0 hT hlambda hxvAC hsol hderiv hzeros
  rcases hcase with hdemi | hint
  · refine ⟨xbar, hxbar, tendsto_of_demiregular_constant_flow T x v xbar hdemi ?_ hxweak hv0, hv0⟩
    intro t ht
    exact hsol.2.2.2.1 t ht
  · rcases hregularized hint with
      ⟨A, z, dz, J, hA, hAint, hzflow, hzFTC, hlocalInt, hJcont, hxJ, hzeroJ⟩
    obtain ⟨zbar, hzbar0, hzstrong⟩ :=
      strong_convergence_of_flow_with_interior_zero_set A hA z dz hAint hzflow hzFTC hlocalInt
    have hJz : Tendsto (fun t => J (z t)) atTop (𝓝 (J zbar)) :=
      (hJcont.tendsto zbar).comp hzstrong
    have hxeq : x =ᶠ[atTop] fun t => J (z t) :=
      Filter.eventually_atTop.2 ⟨0, fun t ht => hxJ t ht⟩
    exact ⟨J zbar, hzeroJ zbar hzbar0, hJz.congr' hxeq.symm, hv0⟩

end AttouchSvaiter2011
