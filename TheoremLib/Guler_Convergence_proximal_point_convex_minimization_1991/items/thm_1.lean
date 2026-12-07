import Mathlib.Tactic
import Foundation.Projection.BestApproximation
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_thm_1

recall isChebyshev_of_nonempty_isClosed_convex

namespace Guler1991

private theorem proximalTime_pos_of_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) {n : ℕ} (hn : 0 < n) :
    0 < proximalTime ρ n := by
  unfold proximalTime
  apply Finset.sum_pos
  · intro k hk
    exact P.positive k
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)

/-- A proximal successor has finite upper value: test its minimization property
against a point in the effective domain of a proper function. -/
private theorem proximal_successor_value_ne_top_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f) (i : ℕ) :
    f (P.x (i + 1)) ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hproper.2
  have hvtop : f v < ⊤ := (ERealFunction.mem_dom_iff f v).mp hv
  intro htop
  have hs := (P.step i).2.2 v
  have hrhs : f v + ((‖v - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top (ne_of_lt hvtop) (EReal.coe_ne_top _)
  rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
  exact hrhs (top_unique hs)

/-- Proximal minimization makes the objective values nonincreasing. -/
theorem proximal_objective_antitone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) : Antitone (fun n ↦ f (P.x n)) := by
  apply antitone_nat_of_succ_le
  intro i
  have hs := (P.step i).2.2 (P.x i)
  have hq : (0 : EReal) ≤
      ((‖P.x (i + 1) - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) := by
    exact_mod_cast div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (P.positive i).le)
  calc
    f (P.x (i + 1)) ≤ f (P.x (i + 1)) + _ := le_add_of_nonneg_right hq
    _ ≤ _ := hs
    _ = f (P.x i) := by simp

/-- The global estimate (2.7) holds at every positive iteration. -/
theorem proximal_global_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (ρ : ℕ → ℝ)
    (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hσdef : ∀ k, σ k = proximalTime ρ k) :
    ∀ n, 1 ≤ n → ∀ u, f (P.x n) - f u ≤
      (‖u - P.x 0‖ ^ 2 / (2 * σ n) : ℝ) := by
  intro n hn u
  have hn0 : 0 < n := by omega
  have hσpos : 0 < σ n := by
    rw [hσdef]
    exact proximalTime_pos_of_trajectory P hn0
  have hdenpos : 0 < 2 * σ n := mul_pos (by norm_num) hσpos
  let y : ℕ → H := fun _ => proximalResidual P ⟨n, hn0⟩
  have hfund := fundamental_proximal_estimate (f := f) (ρ := ρ) (P := P) (σ := σ)
    (hproper := hproper) (hclosed := hclosed) (hconvex := hconvex)
    (hσ := hσdef) (n := n) (u := u) (hn := hn0) (y := y) (hy := rfl)
  have hfirst : 0 ≤ ‖u - P.x n‖ ^ 2 / (2 * σ n) :=
    div_nonneg (sq_nonneg _) (le_of_lt hdenpos)
  have hsecond : 0 ≤ σ n * ‖y n‖ ^ 2 / 2 := by
    positivity
  have hreal :
      ‖u - P.x 0‖ ^ 2 / (2 * σ n) - ‖u - P.x n‖ ^ 2 / (2 * σ n) -
          σ n * ‖y n‖ ^ 2 / 2 ≤ ‖u - P.x 0‖ ^ 2 / (2 * σ n) := by
    linarith
  exact hfund.trans (EReal.coe_le_coe hreal)

private theorem proximal_objective_tendsto_sInf_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (ρ : ℕ → ℝ)
    (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f)
    (hσdef : ∀ n, σ n = proximalTime ρ n)
    (hglobal : ∀ n, 1 ≤ n → ∀ u, f (P.x n) - f u ≤
      (‖u - P.x 0‖ ^ 2 / (2 * σ n) : ℝ))
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ f (P.x n)) Filter.atTop (nhds (sInf (Set.range f))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [] with n
    exact lt_of_lt_of_le ha (sInf_le ⟨P.x n, rfl⟩)
  · intro b hb
    obtain ⟨fu, ⟨u, rfl⟩, hu_lt_b⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hb
    by_cases hb_top : b = ⊤
    · subst b
      refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      have hnpos : 0 < n := by omega
      have hn_eq : n - 1 + 1 = n := by omega
      rw [← hn_eq]
      exact lt_top_iff_ne_top.mpr (proximal_successor_value_ne_top_local P hproper (n - 1))
    have hfu_top : f u ≠ ⊤ := ne_top_of_le_ne_top hb_top (le_of_lt hu_lt_b)
    have hfu_bot : f u ≠ ⊥ := hproper.1 u
    have hb_bot : b ≠ ⊥ := by
      intro hb_bot
      rw [hb_bot] at hu_lt_b
      exact (not_lt_of_ge bot_le) hu_lt_b
    have hgap : 0 < b.toReal - (f u).toReal := by
      have hrewrite : ((f u).toReal : EReal) < (b.toReal : EReal) := by
        rw [EReal.coe_toReal hfu_top hfu_bot, EReal.coe_toReal hb_top hb_bot]
        exact hu_lt_b
      have hreal := EReal.coe_lt_coe_iff.mp hrewrite
      linarith
    have hinv : Filter.Tendsto (fun n ↦ (σ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hσ
    have hq : Filter.Tendsto (fun n ↦ ‖u - P.x 0‖ ^ 2 / (2 * σ n))
        Filter.atTop (nhds 0) := by
      convert hinv.const_mul (‖u - P.x 0‖ ^ 2 / 2) using 1
      ext n
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
      simp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hq) (b.toReal - (f u).toReal) hgap
    refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : 0 < n := by omega
    have hq_lt : ‖u - P.x 0‖ ^ 2 / (2 * σ n) < b.toReal - (f u).toReal := by
      have hσpos : 0 < σ n := by
        rw [hσdef]
        calc
          0 < ρ (0 + 1) := P.positive 0
          _ ≤ ∑ k ∈ Finset.range n, ρ (k + 1) :=
            Finset.single_le_sum (fun k _ => le_of_lt (P.positive k))
              (Finset.mem_range.mpr hnpos)
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hh
      · exact hh
      · positivity
    have hrate := hglobal n (by omega) u
    have hle : f (P.x n) ≤
        (‖u - P.x 0‖ ^ 2 / (2 * σ n) : EReal) + f u :=
      (EReal.sub_le_iff_le_add (Or.inl hfu_bot) (Or.inl hfu_top)).mp hrate
    apply lt_of_le_of_lt hle
    have hreal : ‖u - P.x 0‖ ^ 2 / (2 * σ n) + (f u).toReal < b.toReal := by
      linarith
    have hcast : ((‖u - P.x 0‖ ^ 2 / (2 * σ n) + (f u).toReal : ℝ) : EReal) <
        (b.toReal : EReal) := EReal.coe_lt_coe hreal
    convert hcast using 1
    · rw [← EReal.coe_toReal hfu_top hfu_bot]
      norm_cast
    · exact (EReal.coe_toReal hb_top hb_bot).symm

private theorem convexFunction_lowerLevelSet_convex_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hconvex : ConvexFunction ℝ f) (r : ℝ) :
    Convex ℝ (ERealFunction.lowerLevelSet f r) := by
  intro x hx y hy a b ha hb hab
  rw [ERealFunction.mem_lowerLevelSet_iff] at hx hy ⊢
  calc
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
      hconvex x y a b ha hb hab
    _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (r : EReal) := by gcongr
    _ = (r : EReal) := by
      norm_cast
      calc
        a * r + b * r = (a + b) * r := by ring
        _ = 1 * r := by rw [hab]
        _ = r := one_mul _

private theorem minimizer_projection_distance_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hmin : (minimizers f).Nonempty) (x0 : H) :
    ∃ xstar ∈ minimizers f, ‖xstar - x0‖ = (distanceTo x0 (minimizers f)).toReal := by
  obtain ⟨p, hp⟩ := hmin
  have hpbot : f p ≠ ⊥ := hproper.1 p
  obtain ⟨v, hv⟩ := hproper.2
  have hvtop : f v < ⊤ := (ERealFunction.mem_dom_iff f v).mp hv
  have hptop : f p ≠ ⊤ := by
    rw [hp]
    exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨v, rfl⟩) hvtop)
  let r : ℝ := (f p).toReal
  have hpr : f p = (r : EReal) := by
    dsimp [r]
    exact (EReal.coe_toReal hptop hpbot).symm
  have hset : minimizers f = ERealFunction.lowerLevelSet f r := by
    ext x
    rw [ERealFunction.mem_lowerLevelSet_iff]
    constructor
    · intro hx
      rw [show f x = sInf (Set.range f) from hx, ← hp, hpr]
    · intro hx
      apply le_antisymm
      · calc
          f x ≤ (r : EReal) := hx
          _ = f p := hpr.symm
          _ = sInf (Set.range f) := hp
      · exact sInf_le ⟨x, rfl⟩
  have hclosedC : IsClosed (minimizers f) := by
    rw [hset]
    exact (ERealFunction.lowerSemicontinuous_iff_isClosed_lowerLevelSet f).mp hclosed r
  have hconvexC : Convex ℝ (minimizers f) := by
    rw [hset]
    exact convexFunction_lowerLevelSet_convex_local f hconvex r
  let hCheb : IsChebyshev (minimizers f) :=
    isChebyshev_of_nonempty_isClosed_convex ⟨p, hp⟩ hclosedC hconvexC
  let xstar : H := projectionPoint (minimizers f) hCheb x0
  refine ⟨xstar, ?_, ?_⟩
  · exact projectionPoint_mem _ hCheb _
  · have hbest := (projectionPoint_isBestApproximation (minimizers f) hCheb x0).2
    dsimp [xstar] at hbest ⊢
    simpa [distanceTo, Metric.infDist, dist_eq_norm, norm_sub_rev] using hbest

/-- The distance estimate (2.8) holds whenever the minimum is attained. -/
theorem proximal_point_minimizer_distance_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hσdef : ∀ k, σ k = proximalTime ρ k)
    (hmin : (minimizers f).Nonempty) (n : ℕ) (hn : 1 ≤ n) :
    f (P.x n) - sInf (Set.range f) ≤
      ((distanceTo (P.x 0) (minimizers f)).toReal ^ 2 / (2 * σ n) : ℝ) := by
  obtain ⟨xstar, hxstar, hdist⟩ :=
    minimizer_projection_distance_local f hproper hclosed hconvex hmin (P.x 0)
  have h := proximal_global_estimate f ρ P σ hproper hclosed hconvex hσdef n hn xstar
  rw [show f xstar = _ from hxstar, hdist] at h
  exact h

theorem proximal_point_global_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hσdef : ∀ k, σ k = proximalTime ρ k)
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    (∀ n, 1 ≤ n → ∀ u, f (P.x n) - f u ≤ (‖u - P.x 0‖ ^ 2 / (2 * σ n) : ℝ)) ∧
      Filter.Tendsto (fun n ↦ f (P.x n)) Filter.atTop (nhds (sInf (Set.range f))) ∧
      ((minimizers f).Nonempty →
        (∃ xstar ∈ minimizers f,
          Filter.Tendsto (fun i ↦ toWeakSpace ℝ H (P.x i)) Filter.atTop (nhds (toWeakSpace ℝ H xstar))) ∧
        ∀ n, 1 ≤ n → f (P.x n) - sInf (Set.range f) ≤
          ((distanceTo (P.x 0) (minimizers f)).toReal ^ 2 / (2 * σ n) : ℝ)) := by
  have hglobal := proximal_global_estimate f ρ P σ hproper hclosed hconvex hσdef
  refine ⟨hglobal, ?_, ?_⟩
  · exact proximal_objective_tendsto_sInf_local f ρ P σ hproper hσdef hglobal hσ
  · intro hmin
    constructor
    · have hproxTimeTop : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop := by
        convert hσ using 1
        ext k
        exact (hσdef k).symm
      exact brezis_lions_weak_convergence f ρ P hproper hclosed hconvex hproxTimeTop hmin
    · exact proximal_point_minimizer_distance_estimate f ρ P σ hproper hclosed hconvex hσdef hmin
end Guler1991
