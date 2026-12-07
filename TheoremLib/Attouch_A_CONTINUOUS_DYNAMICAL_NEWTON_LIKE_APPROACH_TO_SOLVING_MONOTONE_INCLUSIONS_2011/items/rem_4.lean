import Mathlib.Tactic
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.thm_5
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_def_1
import TheoremLib.Attouch_Redont_A_New_Class_of_Alternating_Proximal_Minimization_Algorithms_with_Costs_to_Move_2007.items.ext_prop_2

namespace AttouchSvaiter2011

open Filter Topology ERealFunction

private theorem not_explosion_has_bounded_escaping_sequence
    {H : Type*} [NormedAddCommGroup H] (x : ℝ → H)
    (h : ¬ Tendsto (fun t : ℝ => ‖x t‖) atTop atTop) :
    ∃ M : ℝ, ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
      (∀ n, 0 ≤ t n) ∧ (∀ n, ‖x (t n)‖ ≤ M) := by
  classical
  rw [Filter.tendsto_atTop_atTop] at h
  push_neg at h
  rcases h with ⟨M, hM⟩
  let t : ℕ → ℝ := fun n => Nat.rec (Classical.choose (hM 0))
    (fun n tn => Classical.choose (hM (max (tn + 1) (n + 1)))) n
  have ht0 : 0 ≤ t 0 ∧ ‖x (t 0)‖ ≤ M := by
    exact ⟨(by simpa [t] using (Classical.choose_spec (hM 0)).1),
      le_of_lt (by simpa [t] using (Classical.choose_spec (hM 0)).2)⟩
  have ht_succ (n : ℕ) : max (t n + 1) (n + 1) ≤ t (n + 1) ∧
      ‖x (t (n + 1))‖ ≤ M := by
    refine ⟨?_, le_of_lt ?_⟩
    · simpa [t] using (Classical.choose_spec (hM (max (t n + 1) (n + 1)))).1
    · simpa [t] using (Classical.choose_spec (hM (max (t n + 1) (n + 1)))).2
  have ht_nonneg : ∀ n, 0 ≤ t n := by
    intro n
    induction n with
    | zero => exact ht0.1
    | succ n ih => exact le_trans (by linarith [ih]) (le_trans (le_max_left _ _) (ht_succ n).1)
  have ht_nat : ∀ n : ℕ, (n : ℝ) ≤ t n := by
    intro n
    induction n with
    | zero => simpa using ht_nonneg 0
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      rw [hcast]
      exact le_trans (le_max_right _ _) (ht_succ n).1
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    exact lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (ht_succ n).1)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => ht_nat n) tendsto_natCast_atTop_atTop
  refine ⟨M, t, ht_strict, ht_top, ht_nonneg, ?_⟩
  intro n
  cases n with
  | zero => exact ht0.2
  | succ n => simpa using (ht_succ n).2

/-- Remark 4.3: an unbounded trajectory follows when the zero set is empty. -/
theorem explosion_of_empty_subdifferential_zero_set :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → EReal) (hf : ERealFunction.IsProper f) (x v : ℝ → H) (lambda : ℝ → ℝ) (x0 v0 : H),
      ConvexOn ℝ Set.univ (fun y => (f y).toReal) → LowerSemicontinuous f →
      (∀ x y : H, ∀ a b : NNReal, a + b = 1 →
        f ((a : ℝ) • x + (b : ℝ) • y) ≤ (a : EReal) * f x + (b : EReal) * f y) →
      Continuous lambda →
      (∀ t, 0 ≤ t → 0 < lambda t) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval lambda 0 b) →
      (∀ b, 0 < b → AbsolutelyContinuousOnInterval x 0 b ∧ AbsolutelyContinuousOnInterval v 0 b) →
      IsStrongGlobalSolution (subdifferential f) lambda x v x0 v0 →
      (∀ᵐ t ∂MeasureTheory.volume, 0 ≤ t →
        HasDerivAt x (deriv x t) t ∧ HasDerivAt v (deriv v t) t) →
      (∀ s t, 0 ≤ s → s ≤ t → lambda t ≤ lambda s) →
      (∃ m : ℝ, ∀ y, (m : EReal) ≤ f y) →
      SetValuedOperator.zeros (subdifferential f) = ∅ →
      Tendsto (fun t => ‖x t‖) atTop atTop := by
  intro H _ _ _ f hf x v lambda x0 v0 hconv hlsc hEconv hcont hpos hlambda_ac hxv_ac
    hsol hderiv hanti hlower hempty
  have hv0 : Tendsto v atTop (𝓝 0) :=
    ((subdifferential_flow_energy_dissipation f hf x v lambda x0 v0 hconv hlsc hcont hpos
      hxv_ac hlambda_ac hsol hderiv).2.2.2 hanti).2 hlower |>.2
  by_contra hexplosion
  rcases not_explosion_has_bounded_escaping_sequence x hexplosion with
    ⟨M, t, htstrict, httop, htnonneg, htbound⟩
  have hbounded : Bornology.IsBounded (Set.range fun n => x (t n)) := by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨M, fun z hz => by rcases hz with ⟨n, rfl⟩; exact htbound n⟩
  rcases bounded_sequence_has_weakly_convergent_subsequence (fun n => x (t n)) hbounded with
    ⟨xbar, phi, hphi, hxweak⟩
  have hvsub : Tendsto (fun n => v (t (phi n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hv0.comp (httop.comp hphi.tendsto_atTop)
  have hgraph : ∀ n, v (t (phi n)) ∈ subdifferential f (x (t (phi n))) := by
    intro n
    exact hsol.2.2.2.1 _ (htnonneg _)
  have hproper : (∀ z, f z ≠ ⊥) ∧ ∃ z, f z ≠ ⊤ := by
    refine ⟨hf.1, ?_⟩
    rcases hf.2 with ⟨z, hz⟩
    exact ⟨z, ne_of_lt hz⟩
  have hclosed := AttouchRedont2007.convexSubdifferential_weak_strong_closed f hproper hlsc hEconv
    (fun n => x (t (phi n))) (fun n => v (t (phi n))) xbar 0 hxweak hvsub (fun n => hgraph n)
  have hzero : (0 : H) ∈ subdifferential f xbar := hclosed
  have hxzero : xbar ∈ SetValuedOperator.zeros (subdifferential f) := by
    rw [SetValuedOperator.mem_zeros_iff]
    exact hzero
  simpa [hempty] using hxzero

end AttouchSvaiter2011
