import Foundation.SetValued.Resolvent
import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.algo_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_8
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5

namespace Guler1991

open scoped Pointwise

/-- The resolvent product `∏_{i=n(s)+1}^{n(t)} J_{λ_i}`. -/
def proximalProduct {H : Type*} (J : ℕ → H → H) (a b : ℕ) (x : H) : H :=
  (List.range (b + 1)).foldl (fun z i ↦ if a ≤ i then J i z else z) x

private noncomputable def proximalTimeIndex (ρ : ℕ → ℝ)
    (hdiv : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop)
    (t : NNReal) : ℕ :=
  Nat.find (hdiv.eventually_ge_atTop (t : ℝ)).exists

private theorem proximalTimeIndex_zero (ρ : ℕ → ℝ)
    (hdiv : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop) :
    proximalTimeIndex ρ hdiv 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  unfold proximalTimeIndex
  apply Nat.find_min'
  simp [proximalTime]

private theorem proximalTimeIndex_monotone (ρ : ℕ → ℝ)
    (hdiv : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop) :
    Monotone (proximalTimeIndex ρ hdiv) := by
  intro s t hst
  let hex : ∃ j, (t : ℝ) ≤ proximalTime ρ j :=
    (hdiv.eventually_ge_atTop (t : ℝ)).exists
  have ht : (t : ℝ) ≤ proximalTime ρ (Nat.find hex) := Nat.find_spec hex
  unfold proximalTimeIndex
  exact Nat.find_min' _ ((NNReal.coe_le_coe.mpr hst).trans ht)

private theorem proximalTimeIndex_eq_iff (ρ : ℕ → ℝ)
    (hpositive : ∀ j, 0 < ρ (j + 1))
    (hdiv : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop)
    (t : NNReal) (ht : 0 < t) (m : ℕ) :
    proximalTimeIndex ρ hdiv t = m ↔
      proximalTime ρ (m - 1) < (t : ℝ) ∧ (t : ℝ) ≤ proximalTime ρ m := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  have hzero : proximalTime ρ 0 = 0 := by simp [proximalTime]
  have hstrict : StrictMono (proximalTime ρ) := by
    apply strictMono_nat_of_lt_succ
    intro j
    simp only [proximalTime, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hpositive j)
  unfold proximalTimeIndex
  let hex : ∃ j, (t : ℝ) ≤ proximalTime ρ j :=
    (hdiv.eventually_ge_atTop (t : ℝ)).exists
  change Nat.find hex = m ↔ _
  constructor
  · intro heq
    have hm : (t : ℝ) ≤ proximalTime ρ m := heq ▸ Nat.find_spec hex
    have hmpos : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, hzero] at hm
      exact ht'.not_ge hm
    refine ⟨lt_of_not_ge (Nat.find_min hex ?_), hm⟩
    rw [heq]
    omega
  · rintro ⟨hprev, hm⟩
    apply le_antisymm (Nat.find_min' hex hm)
    by_contra! h
    have hle : Nat.find hex ≤ m - 1 := by omega
    exact hprev.not_ge ((Nat.find_spec hex).trans (hstrict.monotone hle))

private theorem proximalProduct_succ {H : Type*} (J : ℕ → H → H)
    (a b : ℕ) (x : H) :
    proximalProduct J a (b + 1) x =
      if a ≤ b + 1 then J (b + 1) (proximalProduct J a b x)
      else proximalProduct J a b x := by
  unfold proximalProduct
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem proximalProduct_eq_self_of_le {H : Type*} (J : ℕ → H → H)
    {a b : ℕ} (hab : b ≤ a) (x : H) :
    proximalProduct J (a + 1) b x = x := by
  induction b with
  | zero => simp [proximalProduct]
  | succ b ih =>
      rw [proximalProduct_succ, if_neg (by omega)]
      exact ih (by omega)

private theorem proximalProduct_split {H : Type*} (J : ℕ → H → H)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : H) :
    proximalProduct J (b + 1) c (proximalProduct J (a + 1) b x) =
      proximalProduct J (a + 1) c x := by
  induction c, hbc using Nat.le_induction with
  | base => exact proximalProduct_eq_self_of_le J le_rfl _
  | succ c hbc ih =>
      rw [proximalProduct_succ, if_pos (by omega), ih,
        proximalProduct_succ, if_pos (by omega)]

private theorem proximalProduct_nonexpansive {H : Type*} [NormedAddCommGroup H]
    (J : ℕ → H → H) (a b : ℕ)
    (hJ : ∀ i, a < i → i ≤ b → ∀ x y, ‖J i x - J i y‖ ≤ ‖x - y‖)
    (x y : H) :
    ‖proximalProduct J (a + 1) b x - proximalProduct J (a + 1) b y‖ ≤ ‖x - y‖ := by
  induction b with
  | zero => simp [proximalProduct]
  | succ b ih =>
      have hprev := ih (fun i hai hib => hJ i hai (by omega))
      by_cases h : a + 1 ≤ b + 1
      · simp only [proximalProduct_succ, if_pos h]
        exact (hJ (b + 1) (by omega) le_rfl _ _).trans hprev
      · simpa only [proximalProduct_succ, if_neg h] using hprev

/-- The ordered product of the positive-index proximal maps of one objective. -/
noncomputable def proximalEvolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) (hlsc : LowerSemicontinuous f)
    (ρ : ℕ → ℝ) (hpositive : ∀ j, 0 < ρ (j + 1))
    (hdiv : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop) :
    ContractiveEvolutionSystem (Set.univ : Set H) :=
  let A := subdifferential f hproper hconvex
  let hA := subdifferential_isMaximalMonotone hproper hconvex hlsc
  let J : ℕ → H → H
    | 0 => id
    | j + 1 => A.resolventMap hA (ρ (j + 1)) (hpositive j)
  let n := proximalTimeIndex ρ hdiv
  { convex := convex_univ
    toFun := fun t s x => ⟨proximalProduct J (n s + 1) (n t) x, Set.mem_univ _⟩
    identity := by
      intro t x
      apply Subtype.ext
      exact proximalProduct_eq_self_of_le J le_rfl (x : H)
    composition := by
      intro r s t x hrs hst
      apply Subtype.ext
      exact proximalProduct_split J (proximalTimeIndex_monotone ρ hdiv hrs)
        (proximalTimeIndex_monotone ρ hdiv hst) (x : H)
    contractive := by
      intro s t x y _
      exact proximalProduct_nonexpansive J (n s) (n t) (by
        intro i hi _ u v
        cases i with
        | zero => exact (Nat.not_lt_zero _ hi).elim
        | succ j =>
            exact A.resolvent_selection_nonexpansive_single hA.1 (hpositive j)
              (A.resolventMap hA (ρ (j + 1)) (hpositive j))
              (A.resolventMap_mem hA (ρ (j + 1)) (hpositive j)) u v) (x : H) (y : H) }
end Guler1991
