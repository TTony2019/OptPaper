import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_3
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5

namespace Guler1991

private theorem finite_proximal_value_of_residual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k)) :
    ∀ k : ℕ+, f (P.x k) ≠ ⊤ := by
  obtain ⟨u, hu⟩ := hproper.2
  have hu_top : f u < ⊤ := (ERealFunction.mem_dom_iff f u).mp hu
  intro k hk_top
  have hk := hres k u
  change f u ≥ f (P.x k) + (inner ℝ (proximalResidual P k) (u - P.x k) : ℝ) at hk
  rw [hk_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hk
  exact (not_le_of_gt hu_top) hk

private theorem proximal_time_pos_cor3 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) {n : ℕ} (hn : 0 < n) : 0 < proximalTime ρ n := by
  unfold proximalTime
  apply Finset.sum_pos
  · intro k hk
    exact P.positive k
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)

private theorem residual_scaled_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ) (y : ℕ → H)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hfin : sInf (Set.range f) > ⊥)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k))
    (hy : ∀ k, y (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩)
    {u : H} (hu_top : f u ≠ ⊤) {n : ℕ} (hn : 0 < n) :
    proximalTime ρ n * ‖y n‖ ^ 2 ≤ ‖u - P.x 0‖ ^ 2 / proximalTime ρ n +
      2 * ((f u).toReal - (sInf (Set.range f)).toReal) := by
  have hσpos : 0 < proximalTime ρ n := proximal_time_pos_cor3 P hn
  have hPx_top := finite_proximal_value_of_residual P hproper hconvex hres
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hy_n : y n = proximalResidual P ⟨n, hn⟩ := by
    subst n
    simpa [Nat.succ_eq_add_one] using hy k
  have hfund := fundamental_proximal_estimate (f := f) (ρ := ρ) (P := P)
    (σ := proximalTime ρ) hproper hclosed hconvex (fun _ => rfl) n u hn y hy_n
  have hfund_real : (f (P.x n)).toReal - (f u).toReal ≤
      ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) -
        ‖u - P.x n‖ ^ 2 / (2 * proximalTime ρ n) -
          proximalTime ρ n * ‖y n‖ ^ 2 / 2 := by
    have hleft_bot : f (P.x n) - f u ≠ ⊥ := by
      intro hbot
      rw [sub_eq_add_neg, EReal.add_eq_bot_iff] at hbot
      rcases hbot with hbot | htop
      · exact (hproper.1 _) hbot
      · exact hu_top (EReal.neg_eq_bot_iff.mp htop)
    have ht := EReal.toReal_le_toReal hfund hleft_bot (EReal.coe_ne_top _)
    norm_num at ht
    have hP_top : f (P.x n) ≠ ⊤ := by simpa using hPx_top ⟨n, hn⟩
    rw [EReal.toReal_sub hP_top (hproper.1 _) hu_top (hproper.1 _)] at ht
    exact ht
  have hmin : sInf (Set.range f) ≤ f (P.x n) := sInf_le ⟨P.x n, rfl⟩
  have hmin_real : (sInf (Set.range f)).toReal ≤ (f (P.x n)).toReal := by
    exact EReal.toReal_le_toReal hmin hfin.ne' (hPx_top ⟨n, hn⟩)
  have hbase : (sInf (Set.range f)).toReal - (f u).toReal ≤
      ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) -
        ‖u - P.x n‖ ^ 2 / (2 * proximalTime ρ n) -
          proximalTime ρ n * ‖y n‖ ^ 2 / 2 := by
    linarith
  field_simp [hσpos.ne'] at hbase ⊢
  nlinarith [sq_nonneg ‖u - P.x n‖]

theorem finite_infimum_implies_subgradients_tend_to_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (A : SetValuedOperator H H) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (y : ℕ → H)
    (hσ : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop)
    (hfin : sInf (Set.range f) > ⊥)
    (hy : ∀ k, y (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k)) :
    Filter.Tendsto y Filter.atTop (nhds 0) ∧ 0 ∈ closure A.range := by
  obtain ⟨u, hu⟩ := hproper.2
  have hu_top : f u ≠ ⊤ := ne_of_lt ((ERealFunction.mem_dom_iff f u).mp hu)
  have hmin_u : sInf (Set.range f) ≤ f u := sInf_le ⟨u, rfl⟩
  have hmin_u_real : (sInf (Set.range f)).toReal ≤ (f u).toReal :=
    EReal.toReal_le_toReal hmin_u hfin.ne' hu_top
  let D : ℝ := ‖u - P.x 0‖ ^ 2 + 2 * ((f u).toReal - (sInf (Set.range f)).toReal) + 1
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) := by
    apply Metric.tendsto_atTop.2
    intro ε hε
    have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hσ 1)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
      (Filter.tendsto_atTop.1 hσ (D / ε ^ 2 + 1))
    refine ⟨max (max N₁ N₂) 1, fun n hn => ?_⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn₂ : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.zero_lt_succ 0) (le_trans (le_max_right _ _) hn)
    have hσone : 1 ≤ proximalTime ρ n := hN₁ n hn₁
    have hσlarge : D / ε ^ 2 < proximalTime ρ n := lt_of_lt_of_le (lt_add_one _) (hN₂ n hn₂)
    have hσpos : 0 < proximalTime ρ n := proximal_time_pos_cor3 P hn_pos
    have hs := residual_scaled_sq_le P y hproper hclosed hconvex hfin hres hy hu_top hn_pos
    have hdiv : ‖u - P.x 0‖ ^ 2 / proximalTime ρ n ≤ ‖u - P.x 0‖ ^ 2 := by
      apply (div_le_iff₀ hσpos).2
      nlinarith [sq_nonneg ‖u - P.x 0‖]
    have hs_lt : proximalTime ρ n * ‖y n‖ ^ 2 < D := by
      dsimp [D]
      nlinarith
    have hD_lt : D < proximalTime ρ n * ε ^ 2 := (div_lt_iff₀ hεsq).mp hσlarge
    have hnorm_sq : ‖y n‖ ^ 2 < ε ^ 2 := by
      nlinarith
    rw [dist_zero_right]
    nlinarith [norm_nonneg (y n)]
  have hresA : ∀ k : ℕ+, proximalResidual P k ∈ A (P.x k) := by
    intro k
    rw [hA]
    exact hres k
  have hy_range : ∀ᶠ n in Filter.atTop, y n ∈ A.range := by
    apply Filter.eventually_atTop.2
    refine ⟨1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    apply (SetValuedOperator.mem_range_iff A _).2
    refine ⟨P.x (k + 1), ?_⟩
    simpa [hy k] using hresA ⟨k + 1, Nat.succ_pos k⟩
  exact ⟨hy0, mem_closure_of_tendsto hy0 hy_range⟩
end Guler1991
