import Mathlib.Tactic
import Foundation.Hilbert.Basic
import Foundation.Projection.BestApproximation
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_thm_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_thm_3
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_thm_4

recall parallelogram_identity
recall isChebyshev_of_nonempty_isClosed_convex

namespace Guler1991

private theorem proximal_displacement_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (y : ℕ → H)
    (hy : ∀ k, y (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩) :
    ∀ n, P.x 0 - P.x n = ∑ i ∈ Finset.range n, ρ (i + 1) • y (i + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hρ : ρ (n + 1) ≠ 0 := ne_of_gt (P.positive n)
      calc
        P.x 0 - P.x (n + 1) = (P.x 0 - P.x n) + (P.x n - P.x (n + 1)) := by abel
        _ = (∑ i ∈ Finset.range n, ρ (i + 1) • y (i + 1)) + ρ (n + 1) • y (n + 1) := by
          rw [ih, hy n]
          simp [proximalResidual, smul_smul, hρ]
        _ = ∑ i ∈ Finset.range (n + 1), ρ (i + 1) • y (i + 1) := by
          rw [Finset.sum_range_succ]

theorem asymptotic_minimal_displacement_vector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (A : SetValuedOperator H H) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (x y : ℕ → H) (σ : ℕ → ℝ) (v : H)
    (hx : x = P.x) (hy : ∀ k, y (k+1) = proximalResidual P ⟨k+1, Nat.succ_pos _⟩)
    (hv : v ∈ closure A.range ∧ ∀ w ∈ closure A.range, ‖v‖ ≤ ‖w‖)
    (hσdef : ∀ n, σ n = proximalTime ρ n) (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop) :
    Filter.Tendsto y Filter.atTop (nhds v) ∧
      Filter.Tendsto (fun n ↦ (σ n)⁻¹ • x n) Filter.atTop (nhds (-v)) ∧
      (Bornology.IsBounded (Set.range x) ↔ ∃ xstar, f xstar = sInf (Set.range f)) ∧
      ((∀ R : ℝ, ∃ N, ∀ n ≥ N, R ≤ ‖x n‖) ↔ ¬ ∃ xstar, f xstar = sInf (Set.range f)) := by
  subst x
  have hres (n : ℕ) (hn : 0 < n) : proximalResidual P ⟨n, hn⟩ ∈ A (P.x n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hA]
    simpa [proximalResidual] using
      (proximalPoint_subdifferential_resolvent hproper hconvex (P.step k)).1
  have htime : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop := by
    have hσeq : σ = proximalTime ρ := funext hσdef
    rw [← hσeq]
    exact hσ
  have hmax : A.IsMaximalMonotone := by
    rw [hA]
    exact subdifferential_isMaximalMonotone hproper hconvex hclosed
  have happrox (ε : ℝ) (hε : 0 < ε) : ∃ u a0u,
      u ∈ A.dom ∧ IsLeastNormElement A u a0u ∧ ‖a0u‖ ≤ ‖v‖ + ε := by
    obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.mp hv.1 ε hε
    obtain ⟨u, hu⟩ := (SetValuedOperator.mem_range_iff A b).mp hb
    have hudom : u ∈ A.dom := ⟨b, hu⟩
    obtain ⟨a0u, ha0u, _⟩ := existsUnique_leastNormElement A hmax hudom
    refine ⟨u, a0u, hudom, ha0u, (ha0u.2 b hu).trans ?_⟩
    have hdist' : ‖b - v‖ < ε := by simpa only [dist_comm v b, dist_eq_norm] using hdist
    calc
      ‖b‖ = ‖(b - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖b - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ε := by linarith
  have hnorm_lower : ∀ n, 0 < n → ‖v‖ ≤ ‖y n‖ := by
    intro n hn
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    subst n
    apply hv.2
    apply subset_closure
    rw [hy k]
    exact (SetValuedOperator.mem_range_iff A _).2 ⟨P.x (k + 1), hres (k + 1) (Nat.succ_pos k)⟩
  have hnorm : Filter.Tendsto (fun n ↦ ‖y n‖) Filter.atTop (nhds ‖v‖) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨u, a0u, hu, ha0u, ha0u_bound⟩ := happrox (ε / 2) (half_pos hε)
    have hinv : Filter.Tendsto (fun n ↦ (σ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hσ
    have hquot : Filter.Tendsto (fun n ↦ ‖u - P.x 0‖ / σ n) Filter.atTop (nhds 0) := by
      convert hinv.const_mul ‖u - P.x 0‖ using 1 <;> simp [div_eq_mul_inv, mul_comm]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hquot) (ε / 2) (half_pos hε)
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : 0 < n := by omega
    have hq : ‖u - P.x 0‖ / σ n < ε / 2 := by
      have hσpos : 0 < σ n := by
        rw [hσdef]
        calc
          0 < ρ (0 + 1) := P.positive 0
          _ ≤ ∑ k ∈ Finset.range n, ρ (k + 1) :=
            Finset.single_le_sum (fun k _ => le_of_lt (P.positive k))
              (Finset.mem_range.mpr hnpos)
      have := hN n hnN
      simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_pos hσpos] using this
    have hresSub : ∀ k : ℕ+, proximalResidual P k ∈
        subdifferential f hproper hconvex (P.x k) := by
      intro k
      rw [← hA]
      exact hres k k.pos
    have hupper := (proximal_residual_estimate f A hproper hclosed hconvex hA ρ P.x y σ P rfl hy hσdef
      hresSub u a0u hu ha0u n hnpos).2
    rw [dist_eq_norm_sub, Real.norm_eq_abs]
    have hlower := hnorm_lower n hnpos
    rw [abs_lt]
    constructor <;> linarith
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds v) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    let δ : ℝ := min 1 (ε ^ 2 / (2 * (2 * ‖v‖ + 1)))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hnorm) δ hδ
    refine ⟨max N 1, ?_⟩
    intro n hn
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : 0 < n := by omega
    have hdist : |‖y n‖ - ‖v‖| < δ := by
      have := hN n hnN
      simpa [dist_eq_norm, Real.norm_eq_abs] using this
    have hlow : ‖v‖ ≤ ‖y n‖ := hnorm_lower n hnpos
    have hupper : ‖y n‖ < ‖v‖ + δ := by
      rw [abs_lt] at hdist
      linarith
    have hyC : y n ∈ closure A.range := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
      rw [hy k]
      exact subset_closure ((SetValuedOperator.mem_range_iff A _).2
        ⟨P.x (k + 1), hres (k + 1) (Nat.succ_pos k)⟩)
    have hmidC : (2 : ℝ)⁻¹ • (y n + v) ∈ closure A.range := by
      have hconv := (subdifferential_range_closure_closed_convex f A hproper hclosed hconvex hA).2
      have hm := hconv hyC hv.1 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      convert hm using 1 <;> module
    have hmid : ‖v‖ ≤ ‖(2 : ℝ)⁻¹ • (y n + v)‖ := hv.2 _ hmidC
    have hpar := parallelogram_identity (y n) v
    have hmid_sq : 4 * ‖(2 : ℝ)⁻¹ • (y n + v)‖ ^ 2 = ‖y n + v‖ ^ 2 := by
      rw [norm_smul]
      norm_num [Real.norm_eq_abs]
      ring
    have hsq : ‖y n - v‖ ^ 2 ≤ 2 * (‖y n‖ ^ 2 - ‖v‖ ^ 2) := by
      have hmid_sq_le : ‖v‖ ^ 2 ≤ ‖(2 : ℝ)⁻¹ • (y n + v)‖ ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hmid
      nlinarith [hmid_sq_le]
    have hδle1 : δ ≤ 1 := min_le_left _ _
    have hδbound : δ ≤ ε ^ 2 / (2 * (2 * ‖v‖ + 1)) := min_le_right _ _
    have hsquare : ‖y n - v‖ ^ 2 < ε ^ 2 := by
      have hsum : ‖y n‖ + ‖v‖ < 2 * ‖v‖ + 1 := by linarith
      have hdiff : 0 ≤ ‖y n‖ - ‖v‖ := by linarith
      calc
        ‖y n - v‖ ^ 2 ≤ 2 * (‖y n‖ ^ 2 - ‖v‖ ^ 2) := hsq
        _ = 2 * (‖y n‖ - ‖v‖) * (‖y n‖ + ‖v‖) := by ring
        _ < 2 * δ * (2 * ‖v‖ + 1) := by
          gcongr <;> linarith
        _ ≤ ε ^ 2 := by
          have hden : 0 < 2 * (2 * ‖v‖ + 1) := by positivity
          calc
            2 * δ * (2 * ‖v‖ + 1) = δ * (2 * (2 * ‖v‖ + 1)) := by ring
            _ ≤ (ε ^ 2 / (2 * (2 * ‖v‖ + 1))) * (2 * (2 * ‖v‖ + 1)) :=
              mul_le_mul_of_nonneg_right hδbound (le_of_lt hden)
            _ = ε ^ 2 := by field_simp [hden.ne']
    rw [dist_eq_norm_sub]
    nlinarith [norm_nonneg (y n - v)]
  have hsum := proximal_displacement_sum P y hy
  have hweighted : Filter.Tendsto
      (fun n ↦ (σ n)⁻¹ • ∑ i ∈ Finset.range n, ρ (i + 1) • y (i + 1))
      Filter.atTop (nhds v) :=
    weighted_silverman_toeplitz y ρ σ v hy_tend P.positive hσdef hσ
  have hinv0 : Filter.Tendsto (fun n ↦ (σ n)⁻¹ • P.x 0) Filter.atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp hσ).smul
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ P.x 0) Filter.atTop (nhds (P.x 0)))
    simpa using h
  have hx_tend : Filter.Tendsto (fun n ↦ (σ n)⁻¹ • P.x n) Filter.atTop (nhds (-v)) := by
    have hsub := hinv0.sub hweighted
    have heq : (fun n ↦ (σ n)⁻¹ • P.x n) =ᶠ[Filter.atTop]
        (fun n ↦ (σ n)⁻¹ • P.x 0 - (σ n)⁻¹ • ∑ i ∈ Finset.range n, ρ (i + 1) • y (i + 1)) :=
      Filter.Eventually.of_forall fun n => by
        change (σ n)⁻¹ • P.x n =
          (σ n)⁻¹ • P.x 0 - (σ n)⁻¹ • ∑ i ∈ Finset.range n, ρ (i + 1) • y (i + 1)
        rw [← hsum n]
        rw [← smul_sub]
        abel
    simpa only [zero_sub] using hsub.congr' heq.symm
  refine ⟨hy_tend, hx_tend, ?_, ?_⟩
  · exact reich_bounded_trajectory_criterion f ρ P A hproper hclosed hconvex hA htime
  · simpa only [Filter.tendsto_atTop, Filter.eventually_atTop] using
      (reich_trajectory_norm_tendsto_atTop_iff P hproper hclosed hconvex htime)
end Guler1991
