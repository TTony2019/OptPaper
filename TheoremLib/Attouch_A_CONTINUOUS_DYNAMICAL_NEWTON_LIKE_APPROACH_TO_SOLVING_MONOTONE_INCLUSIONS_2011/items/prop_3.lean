import Mathlib.Tactic
import Foundation.SetValued.Resolvent
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_7
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_def_1
import Foundation.SetValued.Basic
import Mathlib.Tactic.Ring
import TheoremLib.Baji_Cabot_An_Inertial_Proximal_Algorithm_with_Dry_Friction_2006.items.prop_1

/- Inlined from `TheoremLib.Attouch_Inertial_Proximal_Method_2000.items.ext_def_1`. -/
section
/-!
# Graph of a set-valued operator

For a set-valued mapping `T : H → 𝒫(H)`, the graph of `T` is defined as:
`gra T := {(x, y) ∈ H × H : y ∈ T(x)}`.
-/

/-- The graph of a set-valued operator. -/
recall SetValuedOperator.graph
end

/- Inlined from `TheoremLib.Attouch_Inertial_Proximal_Method_2000.items.ext_thm_3`. -/
section
/-!
# Demiclosedness of maximal monotone graphs

Let `A : H → 𝒫(H)` be a maximal monotone operator. Then the graph of `A` is closed in
`H × H` for the topology `w-H × s-H` (weak × strong). That is, if `x_n ⇀ x` weakly in `H`,
`y_n → y` strongly in `H`, and `y_n ∈ A(x_n)` for all `n`, then `y ∈ A(x)`.

Reference: H. Brezis, Opérateurs maximaux monotones, Math. Stud. 5, North-Holland, Amsterdam, 1973.
-/

open SetValuedOperator
open scoped InnerProductSpace Topology
open Filter

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Demiclosedness of the graph of a maximal monotone operator (Brezis, 1973).
If `x_n ⇀ x` weakly in `H`, `y_n → y` strongly in `H`, and `y_n ∈ A(x_n)` for all `n`,
then `y ∈ A(x)`. -/
theorem demiclosedness_of_maximal_monotone_graph {A : SetValuedOperator H H}
    (hA_max : IsMaximalMonotone A) {x : ℕ → H} {y : ℕ → H} {x0 y0 : H}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H x0)))
    (hy : Tendsto y atTop (𝓝 y0))
    (h : ∀ n, y n ∈ A (x n)) : y0 ∈ A x0 := by
  classical
  -- Cited from: H. Brezis, Opérateurs maximaux monotones,
  -- Math. Stud. 5, North-Holland, Amsterdam, 1973.
  rcases hA_max with ⟨hA_mono, hA_max⟩
  -- Weak convergence implies boundedness of (x n)
  have hx_bdd : Bornology.IsBounded (Set.range x) :=
    bounded_range_of_tendsto_weakly hx
  rcases (isBounded_iff_forall_norm_le (s := Set.range x)).mp hx_bdd with ⟨C, hC⟩
  have hx_norm_le (n : ℕ) : ‖x n‖ ≤ C := hC (x n) ⟨n, rfl⟩
  -- Get a nonnegative bound for norms
  let M := max C 0
  have hx_norm_le' (n : ℕ) : ‖x n‖ ≤ M :=
    le_trans (hx_norm_le n) (le_max_left _ _)
  -- Weak convergence characterizes inner product limits
  have hx_inner : ∀ u : H, Tendsto (fun n ↦ ⟪x n, u⟫_ℝ) atTop (𝓝 ⟪x0, u⟫_ℝ) :=
    ((weakConvergence_iff_forall_tendsto_inner_right (𝓗 := H) x x0).mp hx)
  -- Strong convergence gives norm convergence
  have hy_norm_sub_zero : Tendsto (fun n ↦ ‖y n - y0‖) atTop (𝓝 0) := by
    simpa [sub_self] using (hy.sub (tendsto_const_nhds (x := y0))).norm
  -- For each (ξ, η) in the graph of A, the monotone inequality holds in the limit
  have h_inner_nonneg : ∀ (ξ η : H), η ∈ A ξ → 0 ≤ ⟪y0 - η, x0 - ξ⟫_ℝ := by
    intro ξ η hηAξ
    -- Monotonicity gives the inequality pointwise
    have h_mono_n : ∀ n, 0 ≤ ⟪y n - η, x n - ξ⟫_ℝ := by
      intro n; exact hA_mono (y n) (h n) η hηAξ
    -- Cross term ⟨y_n - y0, x_n⟩ → 0 via Cauchy-Schwarz and boundedness of x_n
    have h_cross_inner_tendsto : Tendsto (fun n ↦ ⟪y n - y0, x n⟫_ℝ) atTop (𝓝 0) := by
      -- Cauchy-Schwarz: |inner| ≤ ‖y_n - y0‖ * ‖x_n‖ ≤ ‖y_n - y0‖ * M
      have h_bound (n : ℕ) : |⟪y n - y0, x n⟫_ℝ| ≤ ‖y n - y0‖ * M := by
        calc
          |⟪y n - y0, x n⟫_ℝ| ≤ ‖y n - y0‖ * ‖x n‖ := by
            simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (y n - y0) (x n)
          _ ≤ ‖y n - y0‖ * M :=
            mul_le_mul_of_nonneg_left (hx_norm_le' n) (norm_nonneg _)
      -- Product ‖y_n - y0‖ * M → 0 since ‖y_n - y0‖ → 0
      have h_prod_zero : Tendsto (fun n ↦ ‖y n - y0‖ * M) atTop (𝓝 0) := by
        simpa [zero_mul] using Filter.Tendsto.mul hy_norm_sub_zero tendsto_const_nhds
      -- Squeeze: |inner| → 0, then inner → 0 via -|inner| ≤ inner ≤ |inner|
      have h_abs_tendsto : Tendsto (fun n ↦ |⟪y n - y0, x n⟫_ℝ|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) h_bound h_prod_zero
      have h_neg_tendsto : Tendsto (fun n ↦ -|⟪y n - y0, x n⟫_ℝ|) atTop (𝓝 0) := by
        simpa using h_abs_tendsto.neg
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le h_neg_tendsto h_abs_tendsto
      · intro n; exact neg_abs_le _
      · intro n; exact le_abs_self _
    -- Decompose ⟨y_n, x_n⟩ = ⟨y_n - y0, x_n⟩ + ⟨y0, x_n⟩ to get its limit
    have hyx_tendsto : Tendsto (fun n ↦ ⟪y n, x n⟫_ℝ) atTop (𝓝 ⟪y0, x0⟫_ℝ) := by
      have h_weak_part : Tendsto (fun n ↦ ⟪y0, x n⟫_ℝ) atTop (𝓝 ⟪y0, x0⟫_ℝ) := by
        simpa [real_inner_comm] using hx_inner y0
      have h_sum : Tendsto (fun n ↦ ⟪y n - y0, x n⟫_ℝ + ⟪y0, x n⟫_ℝ) atTop
          (𝓝 (0 + ⟪y0, x0⟫_ℝ)) :=
        Filter.Tendsto.add h_cross_inner_tendsto h_weak_part
      simpa [← inner_add_left, sub_add_cancel] using h_sum
    -- Limit of ⟪y_n, ξ⟫ (strong convergence in first argument)
    have hyξ_tendsto : Tendsto (fun n ↦ ⟪y n, ξ⟫_ℝ) atTop (𝓝 ⟪y0, ξ⟫_ℝ) :=
      hy.inner tendsto_const_nhds
    -- Limit of ⟪η, x_n⟫ (weak convergence → inner product)
    have hηx_tendsto : Tendsto (fun n ↦ ⟪η, x n⟫_ℝ) atTop (𝓝 ⟪η, x0⟫_ℝ) := by
      simpa [real_inner_comm] using hx_inner η
    -- Constant term
    have h_const : Tendsto (fun _ : ℕ ↦ ⟪η, ξ⟫_ℝ) atTop (𝓝 ⟪η, ξ⟫_ℝ) := tendsto_const_nhds
    -- Assemble the four-term limit: ⟨y_n - η, x_n - ξ⟩ → ⟨y0 - η, x0 - ξ⟩
    have h_total : Tendsto (fun n ↦ ⟪y n - η, x n - ξ⟫_ℝ) atTop (𝓝 ⟪y0 - η, x0 - ξ⟫_ℝ) := by
      have h := ((hyx_tendsto.sub hyξ_tendsto).sub hηx_tendsto).add h_const
      convert h using 1
      · ext n; simp [inner_sub_left, inner_sub_right]; ring
      · simp [inner_sub_left, inner_sub_right]; ring
    -- The inequality survives in the limit
    exact ge_of_tendsto h_total (Filter.Eventually.of_forall h_mono_n)
  -- Use maximality: if y0 ∉ A x0, extend A by (x0, y0), get a monotone extension, contradiction
  by_cases hy0_notin : y0 ∈ A x0
  · exact hy0_notin
  · let B : SetValuedOperator H H := fun z ↦
      if h : z = x0 then insert y0 (A z) else A z
    have hB_mono : IsMonotone B := by
      intro p q u hu v hv
      -- Classify membership in B: only at x0 is y0 additionally inserted
      have hu_cases : (u = y0 ∧ p = x0) ∨ u ∈ A p := by
        dsimp [B] at hu
        by_cases hp_eq : p = x0
        · subst hp_eq; simp at hu
          rcases hu with (rfl | huA)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr huA
        · simp [hp_eq] at hu; exact Or.inr hu
      have hv_cases : (v = y0 ∧ q = x0) ∨ v ∈ A q := by
        dsimp [B] at hv
        by_cases hq_eq : q = x0
        · subst hq_eq; simp at hv
          rcases hv with (rfl | hvA)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr hvA
        · simp [hq_eq] at hv; exact Or.inr hv
      rcases hu_cases with (⟨hu_eq, hp_eq⟩ | huA)
      · -- u = y0, p = x0
        rw [hu_eq, hp_eq]
        rcases hv_cases with (⟨hv_eq, hq_eq⟩ | hvA)
        · -- v = y0, q = x0
          rw [hv_eq, hq_eq]; simp
        · -- v ∈ A q
          simpa using h_inner_nonneg q v hvA
      · -- u ∈ A p
        rcases hv_cases with (⟨hv_eq, hq_eq⟩ | hvA)
        · -- v = y0, q = x0
          rw [hv_eq, hq_eq]
          have h_eq : ⟪u - y0, p - x0⟫_ℝ = ⟪y0 - u, x0 - p⟫_ℝ := by
            simp [inner_sub_left, inner_sub_right]; ring
          simpa [h_eq] using h_inner_nonneg p u huA
        · -- u ∈ A p, v ∈ A q
          exact hA_mono u huA v hvA
    have h_sub : A.graph ⊆ B.graph := by
      rintro ⟨ξ, η⟩ hp
      rw [mem_graph_iff] at hp ⊢
      by_cases hξ : ξ = x0
      · subst hξ; simp [B, hp]
      · simp [B, hξ, hp]
    have hB_mem : (x0, y0) ∈ B.graph := by
      rw [mem_graph_iff]; simp [B]
    have hB_sub_A : B.graph ⊆ A.graph := hA_max B hB_mono h_sub
    have hA_mem : (x0, y0) ∈ A.graph := hB_sub_A hB_mem
    rw [mem_graph_iff] at hA_mem
    exfalso
    exact hy0_notin hA_mem
end

open scoped InnerProductSpace

namespace AttouchSvaiter2011

open Filter Topology
open scoped Pointwise
open ERealFunction

private theorem inner_tendsto_zero_of_strong_left_of_bounded_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℕ → H} (ha : Tendsto a atTop (nhds 0))
    (hb : Bornology.IsBounded (Set.range b)) :
    Tendsto (fun n => inner ℝ (a n) (b n)) atTop (nhds 0) := by
  rcases (isBounded_iff_forall_norm_le (s := Set.range b)).mp hb with ⟨C, hC⟩
  let M : ℝ := max C 0
  have hM (n : ℕ) : ‖b n‖ ≤ M :=
    (hC (b n) ⟨n, rfl⟩).trans (le_max_left _ _)
  have hbound (n : ℕ) : |inner ℝ (a n) (b n)| ≤ ‖a n‖ * M := by
    calc
      |inner ℝ (a n) (b n)| ≤ ‖a n‖ * ‖b n‖ := by
        simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (a n) (b n)
      _ ≤ ‖a n‖ * M := mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)
  have hanorm : Tendsto (fun n => ‖a n‖) atTop (nhds 0) := by
    simpa using ha.norm
  have hprod : Tendsto (fun n => ‖a n‖ * M) atTop (nhds 0) := by
    simpa using hanorm.mul tendsto_const_nhds
  have habs : Tendsto (fun n => |inner ℝ (a n) (b n)|) atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hprod
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using habs.neg) habs
    (fun n => neg_abs_le _) (fun n => le_abs_self _)

private theorem strong_tendsto_of_weak_tendsto_of_eventually_mem_isCompact
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℕ → H} {xbar : H} {K : Set H}
    (hx : Tendsto (fun n => toWeakSpace ℝ H (x n)) atTop (nhds (toWeakSpace ℝ H xbar)))
    (hK : IsCompact K) (hmem : ∀ᶠ n in atTop, x n ∈ K) :
    Tendsto x atTop (nhds xbar) := by
  refine tendsto_of_subseq_tendsto ?_
  intro ns hns
  have hmem_ns : ∀ᶠ n in atTop, x (ns n) ∈ K := hns.eventually hmem
  rcases eventually_atTop.mp hmem_ns with ⟨N, hN⟩
  let y : ℕ → H := fun n => x (ns (n + N))
  have hy_mem : ∀ n, y n ∈ K := fun n => hN (n + N) (Nat.le_add_left N n)
  rcases hK.tendsto_subseq hy_mem with ⟨q, hq, phi, hphi, hlim⟩
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have hweak_q : Tendsto (fun n => toWeakSpace ℝ H (y (phi n))) atTop
      (nhds (toWeakSpace ℝ H q)) := by
    simpa [toWeakSpaceCLM_eq_toWeakSpace, Function.comp_def] using
      ((toWeakSpaceCLM ℝ H).continuous.tendsto q).comp hlim
  have hweak_xbar : Tendsto (fun n => toWeakSpace ℝ H (y (phi n))) atTop
      (nhds (toWeakSpace ℝ H xbar)) := by
    simpa [y, Function.comp_def] using hx.comp ((hns.comp hshift).comp hphi.tendsto_atTop)
  have hq : q = xbar := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hweak_q hweak_xbar)
  refine ⟨fun n => phi n + N, ?_⟩
  simpa [y, hq, Function.comp_def] using hlim

/-- Proposition 3.13: each listed regularity condition entails demiregularity. -/
theorem demiregular_of_standard_conditions :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : SetValuedOperator H H),
      SetValuedOperator.IsMaximalMonotone T →
      (∃ alpha : ℝ, 0 < alpha ∧ ∀ x y u v, u ∈ T x → v ∈ T y →
        alpha * ‖x - y‖ ^ 2 ≤ ⟪u - v, x - y⟫_ℝ) ∨
      (∃ f : H → EReal, ERealFunction.IsProper f ∧ ConvexOn ℝ Set.univ (fun y => (f y).toReal) ∧ LowerSemicontinuous f ∧
        T = subdifferential f ∧ ∀ r : ℝ, IsCompact {x | f x ≤ r}) ∨
      (∃ mu : ℝ, 0 < mu ∧ ∀ C : Set H, Bornology.IsBounded C →
        IsCompact (closure (SetValuedOperator.image ((mu • T).resolvent) C))) ∨
      ((∀ x, ∃! y, y ∈ T x) ∧ (∀ y, ∃! x, y ∈ T x) ∧
        ∃ inv : H → H, Continuous inv ∧ ∀ y, inv y ∈ SetValuedOperator.inverse T y) →
      IsDemiregular T := by
  intro H _ _ _ T hT hcases
  rw [IsDemiregular]
  intro x z xbar zbar hzmem hxweak hzstrong
  have hzbar : zbar ∈ T xbar :=
    demiclosedness_of_maximal_monotone_graph hT hxweak hzstrong hzmem
  have hxbounded : Bornology.IsBounded (Set.range x) :=
    bounded_range_of_tendsto_weakly hxweak
  rcases hcases with hstrong | hsubdiff | hcompact | hinv
  · rcases hstrong with ⟨alpha, halpha, hstrong⟩
    have hz0 : Tendsto (fun n => z n - zbar) atTop (nhds 0) := by
      simpa using hzstrong.sub (tendsto_const_nhds (x := zbar))
    have hcross : Tendsto (fun n => inner ℝ (z n - zbar) (x n - xbar)) atTop (nhds 0) := by
      have hxb : Bornology.IsBounded (Set.range fun n => x n - xbar) := by
        have hs : Bornology.IsBounded ({xbar} : Set H) := Bornology.isBounded_singleton
        apply (hxbounded.sub hs).subset
        rintro q ⟨n, rfl⟩
        exact Set.sub_mem_sub ⟨n, rfl⟩ (by simp)
      exact inner_tendsto_zero_of_strong_left_of_bounded_right hz0 hxb
    have hsq : Tendsto (fun n => ‖x n - xbar‖ ^ 2) atTop (nhds 0) := by
      have hupper (n : ℕ) : ‖x n - xbar‖ ^ 2 ≤ alpha⁻¹ * inner ℝ (z n - zbar) (x n - xbar) := by
        have h := hstrong (x n) xbar (z n) zbar (hzmem n) hzbar
        calc
          ‖x n - xbar‖ ^ 2 = alpha⁻¹ * (alpha * ‖x n - xbar‖ ^ 2) := by
            field_simp
          _ ≤ alpha⁻¹ * inner ℝ (z n - zbar) (x n - xbar) :=
            mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr halpha))
      have hright : Tendsto (fun n => alpha⁻¹ * inner ℝ (z n - zbar) (x n - xbar)) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hcross
      exact squeeze_zero (fun n => sq_nonneg _) hupper hright
    have hnorm : Tendsto (fun n => ‖x n - xbar‖) atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt
    have hdiff : Tendsto (fun n => x n - xbar) atTop (nhds 0) :=
      (tendsto_zero_iff_norm_tendsto_zero).2 hnorm
    simpa using hdiff.add (tendsto_const_nhds (x := xbar))
  · rcases hsubdiff with ⟨f, hf, _hconvex, _hlsc, hT_eq, hlevels⟩
    have hzmem' := hzmem
    have hzbar' := hzbar
    rw [hT_eq] at hzmem' hzbar'
    change (∀ n, ∀ y, ((inner ℝ (y - x n) (z n) : ℝ) : EReal) + f (x n) ≤ f y) at hzmem'
    change (∀ y, ((inner ℝ (y - xbar) zbar : ℝ) : EReal) + f xbar ≤ f y) at hzbar'
    have hxbar_dom : xbar ∈ ERealFunction.dom f := by
      rw [ERealFunction.mem_dom_iff]
      by_contra hxbar_top
      have hxbar_top' : f xbar = ⊤ := top_unique (not_lt.mp hxbar_top)
      rcases hf.2 with ⟨w, hw⟩
      have hbad : f xbar + (inner ℝ zbar (w - xbar) : EReal) ≤ f w := by
        simpa [real_inner_comm, add_comm] using hzbar' w
      rw [hxbar_top', EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hbad
      exact (not_le_of_gt ((ERealFunction.mem_dom_iff f w).mp hw)) hbad
    have hxbar_eff : xbar ∈ ERealFunction.effectiveDom f := by
      rw [ERealFunction.mem_effectiveDom_iff]
      exact ⟨ne_of_lt hxbar_dom, hf.1 xbar⟩
    rcases (ERealFunction.mem_effectiveDom_iff_exists_real f xbar).mp hxbar_eff with ⟨r0, hr0⟩
    have hxsubbounded : Bornology.IsBounded (Set.range fun n => xbar - x n) := by
      have hs : Bornology.IsBounded ({xbar} : Set H) := Bornology.isBounded_singleton
      apply (hs.sub hxbounded).subset
      rintro q ⟨n, rfl⟩
      exact Set.sub_mem_sub (by simp) ⟨n, rfl⟩
    have hz0 : Tendsto (fun n => z n - zbar) atTop (nhds 0) := by
      simpa using hzstrong.sub (tendsto_const_nhds (x := zbar))
    have hcross : Tendsto (fun n => inner ℝ (z n - zbar) (xbar - x n)) atTop (nhds 0) :=
      inner_tendsto_zero_of_strong_left_of_bounded_right hz0 hxsubbounded
    have hfixed : Tendsto (fun n => inner ℝ zbar (xbar - x n)) atTop (nhds 0) := by
      have hcoord : Tendsto (fun n => inner ℝ zbar (x n)) atTop (nhds (inner ℝ zbar xbar)) := by
        simpa [real_inner_comm] using
          (weakConvergence_iff_forall_tendsto_inner_right x xbar).mp hxweak zbar
      simpa [inner_sub_right] using
        (tendsto_const_nhds (x := inner ℝ zbar xbar)).sub hcoord
    have hinter : Tendsto (fun n => inner ℝ (z n) (xbar - x n)) atTop (nhds 0) := by
      simpa [← inner_add_left, sub_add_cancel] using hcross.add hfixed
    have hlow : ∀ᶠ n in atTop, (-1 : ℝ) ≤ inner ℝ (z n) (xbar - x n) := by
      rcases Metric.tendsto_atTop.1 hinter 1 zero_lt_one with ⟨N, hN⟩
      refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_lt] at hNn
      linarith
    let r : ℝ := r0 + 1
    have htail : ∀ᶠ n in atTop, x n ∈ {q | f q ≤ r} := by
      filter_upwards [hlow] with n hn
      have hsub : f (x n) + (inner ℝ (z n) (xbar - x n) : EReal) ≤ f xbar := by
        simpa [real_inner_comm, add_comm] using hzmem' n xbar
      have hnonneg : (0 : EReal) ≤ ((inner ℝ (z n) (xbar - x n) : ℝ) : EReal) + 1 := by
        have hreal : (0 : ℝ) ≤ inner ℝ (z n) (xbar - x n) + 1 := by linarith
        exact_mod_cast hreal
      have hstep : f (x n) ≤ f (x n) + ((inner ℝ (z n) (xbar - x n) : ℝ) : EReal) + 1 := by
        calc
          f (x n) ≤ f (x n) + (((inner ℝ (z n) (xbar - x n) : ℝ) : EReal) + 1) :=
            le_add_of_nonneg_right hnonneg
          _ = f (x n) + ((inner ℝ (z n) (xbar - x n) : ℝ) : EReal) + 1 := by
            rw [add_assoc]
      change f (x n) ≤ (r : EReal)
      calc
        f (x n) ≤ f (x n) + ((inner ℝ (z n) (xbar - x n) : ℝ) : EReal) + 1 := hstep
        _ ≤ f xbar + 1 := by simpa [add_comm] using add_le_add_right hsub (1 : EReal)
        _ = (r : EReal) := by simp [r, hr0]
    exact strong_tendsto_of_weak_tendsto_of_eventually_mem_isCompact hxweak (hlevels r) htail
  · rcases hcompact with ⟨mu, hmu, hcompact⟩
    have hzbounded : Bornology.IsBounded (Set.range z) :=
      Metric.isBounded_range_of_tendsto z hzstrong
    let y : ℕ → H := fun n => x n + mu • z n
    have hybounded : Bornology.IsBounded (Set.range y) := by
      rcases (isBounded_iff_forall_norm_le (s := Set.range x)).mp hxbounded with ⟨Cx, hCx⟩
      rcases (isBounded_iff_forall_norm_le (s := Set.range z)).mp hzbounded with ⟨Cz, hCz⟩
      let Mx : ℝ := max Cx 0
      let Mz : ℝ := max Cz 0
      refine (isBounded_iff_forall_norm_le (s := Set.range y)).mpr ⟨Mx + |mu| * Mz, ?_⟩
      rintro q ⟨n, rfl⟩
      have hxle : ‖x n‖ ≤ Mx := (hCx (x n) ⟨n, rfl⟩).trans (le_max_left _ _)
      have hzle : ‖z n‖ ≤ Mz := (hCz (z n) ⟨n, rfl⟩).trans (le_max_left _ _)
      calc
        ‖x n + mu • z n‖ ≤ ‖x n‖ + ‖mu • z n‖ := norm_add_le _ _
        _ = ‖x n‖ + |mu| * ‖z n‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Mx + |mu| * Mz := by
          gcongr
    let K : Set H := closure (SetValuedOperator.image ((mu • T).resolvent)
      (Set.range y))
    have hK : IsCompact K := hcompact (Set.range y) hybounded
    have hmem (n : ℕ) : x n ∈ K := by
      apply subset_closure
      rw [SetValuedOperator.mem_image]
      refine ⟨y n, ⟨n, rfl⟩, ?_⟩
      rw [SetValuedOperator.mem_resolvent_smul_iff]
      change y n ∈ {x n + mu • a | a ∈ T (x n)}
      exact ⟨z n, hzmem n, rfl⟩
    exact strong_tendsto_of_weak_tendsto_of_eventually_mem_isCompact hxweak hK
      (Eventually.of_forall hmem)
  · rcases hinv with ⟨_, hunique, inv, hinvcont, hinvmem⟩
    have hxinv (n : ℕ) : x n = inv (z n) := by
      exact (hunique (z n)).unique (hzmem n)
        ((SetValuedOperator.mem_inverse_iff T (z n) (inv (z n))).mp (hinvmem (z n)))
    have hxbarinv : xbar = inv zbar := by
      exact (hunique zbar).unique hzbar
        ((SetValuedOperator.mem_inverse_iff T zbar (inv zbar)).mp (hinvmem zbar))
    have hinvt := (hinvcont.tendsto zbar).comp hzstrong
    convert hinvt using 1
    · ext n
      exact hxinv n
    · rw [hxbarinv]

end AttouchSvaiter2011
