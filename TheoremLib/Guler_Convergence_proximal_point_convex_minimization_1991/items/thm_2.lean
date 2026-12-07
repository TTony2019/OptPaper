import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

namespace Guler1991

private theorem proximal_time_pos_local {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ) {n : ℕ} (hn : 0 < n) :
    0 < proximalTime ρ n := by
  unfold proximalTime
  apply Finset.sum_pos
  · intro k hk
    exact P.positive k
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)

private theorem subgradient_value_ne_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    {x : H} (hx : ∃ v, v ∈ subdifferential f hproper hconvex x) : f x ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hproper.2
  have hztop : f z < ⊤ := (ERealFunction.mem_dom_iff f z).mp hz
  intro hxtop
  obtain ⟨v, hv⟩ := hx
  have hs := hv z
  change f z ≥ f x + (inner ℝ v (z - x) : ℝ) at hs
  rw [hxtop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
  exact (not_le_of_gt hztop) hs

private theorem fundamental_proximal_estimate_toReal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k))
    (hσ : ∀ n, σ n = proximalTime ρ n) (n : ℕ) (v : H) (hn : 0 < n) (y : ℕ → H)
    (hy : y n = proximalResidual P ⟨n, hn⟩) (hvtop : f v ≠ ⊤) :
    (f (P.x n)).toReal - (f v).toReal ≤
      ‖v - P.x 0‖ ^ 2 / (2 * σ n) - ‖v - P.x n‖ ^ 2 / (2 * σ n) - σ n * ‖y n‖ ^ 2 / 2 := by
  have h := fundamental_proximal_estimate (f := f) (ρ := ρ) (P := P) (σ := σ)
    (hproper := hproper) (hclosed := hclosed) (hconvex := hconvex)
    (hσ := hσ) (n := n) (u := v) (hn := hn) (y := y) (hy := hy)
  have hxtop : f (P.x n) ≠ ⊤ :=
    subgradient_value_ne_top hproper hconvex ⟨proximalResidual P ⟨n, hn⟩, hres ⟨n, hn⟩⟩
  have hPbot : f (P.x n) ≠ ⊥ := hproper.1 _
  have hleftbot : f (P.x n) - f v ≠ ⊥ := by
    intro hbot
    cases hpx : f (P.x n) <;> cases hv : f v <;> try simp_all
    rw [← EReal.coe_sub] at hbot
    exact EReal.coe_ne_bot _ hbot
  have hr := EReal.toReal_le_toReal h hleftbot (EReal.coe_ne_top _)
  rw [EReal.toReal_sub hxtop hPbot hvtop (hproper.1 v)] at hr
  norm_num at hr
  simpa using hr

theorem proximal_residual_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (A : SetValuedOperator H H) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (ρ : ℕ → ℝ) (x y : ℕ → H) (σ : ℕ → ℝ)
    (P : ProximalPointTrajectory f ρ) (hx : x = P.x)
    (hy : ∀ k, y (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩) (hσ : ∀ k, σ k = proximalTime ρ k)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k))
    (u a0u : H) (_hu : u ∈ A.dom) (ha0u : IsLeastNormElement A u a0u) (n : ℕ) (hn : 0 < n) :
    ‖y n‖ ≤ ‖x n - x 0‖ / σ n ∧
      ‖y n‖ ≤ ‖a0u‖ + ‖u - x 0‖ / σ n := by
  have hσpos : 0 < σ n := by
    rw [hσ]
    exact proximal_time_pos_local P hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hy_n : y n = proximalResidual P ⟨n, hn⟩ := by
    subst n
    simpa [Nat.succ_eq_add_one] using hy m
  have hPtop : f (P.x n) ≠ ⊤ :=
    subgradient_value_ne_top hproper hconvex ⟨proximalResidual P ⟨n, hn⟩, hres ⟨n, hn⟩⟩
  have hfirst := fundamental_proximal_estimate_toReal f ρ P σ hproper hclosed hconvex hres hσ n (P.x n) hn y hy_n hPtop
  have hfirst' : (σ n * ‖y n‖) ^ 2 ≤ ‖P.x n - P.x 0‖ ^ 2 := by
    have : 0 ≤ ‖P.x n - P.x 0‖ ^ 2 / (2 * σ n) - σ n * ‖y n‖ ^ 2 / 2 := by
      simpa using hfirst
    field_simp [hσpos.ne'] at this
    nlinarith
  have hfirstlin : σ n * ‖y n‖ ≤ ‖P.x n - P.x 0‖ := by
    exact (sq_le_sq₀ (mul_nonneg hσpos.le (norm_nonneg _)) (norm_nonneg _)).mp hfirst'
  have hfirstfinal : ‖y n‖ ≤ ‖x n - x 0‖ / σ n := by
    apply (le_div_iff₀ hσpos).2
    simpa [hx, mul_comm] using hfirstlin
  have haSub : a0u ∈ subdifferential f hproper hconvex u := by
    rw [← hA]
    exact ha0u.1
  have hu_top : f u ≠ ⊤ := subgradient_value_ne_top hproper hconvex ⟨a0u, haSub⟩
  have hs := haSub (P.x n)
  change f (P.x n) ≥ f u + (inner ℝ a0u (P.x n - u) : ℝ) at hs
  have hsreal := EReal.toReal_le_toReal hs
    (EReal.add_ne_bot_iff.mpr ⟨hproper.1 u, EReal.coe_ne_bot _⟩) hPtop
  rw [EReal.toReal_add hu_top (hproper.1 u) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hsreal
  have hsupport : (f u).toReal - (f (P.x n)).toReal ≤ ‖a0u‖ * ‖u - P.x n‖ := by
    have hcs : -(inner ℝ a0u (P.x n - u)) ≤ ‖a0u‖ * ‖u - P.x n‖ := by
      rw [norm_sub_rev u (P.x n)]
      exact le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    norm_num at hsreal
    linarith
  have hsecond := fundamental_proximal_estimate_toReal f ρ P σ hproper hclosed hconvex hres hσ n u hn y hy_n hu_top
  have hbase : (σ n * ‖y n‖) ^ 2 ≤
      ‖u - P.x 0‖ ^ 2 - ‖u - P.x n‖ ^ 2 + 2 * σ n * ‖a0u‖ * ‖u - P.x n‖ := by
    field_simp [hσpos.ne'] at hsecond ⊢
    nlinarith
  have hsq : 2 * σ n * ‖a0u‖ * ‖u - P.x n‖ ≤
      (σ n * ‖a0u‖) ^ 2 + ‖u - P.x n‖ ^ 2 := by
    nlinarith [sq_nonneg (σ n * ‖a0u‖ - ‖u - P.x n‖)]
  have hsecond' : (σ n * ‖y n‖) ^ 2 ≤
      (‖u - P.x 0‖ + σ n * ‖a0u‖) ^ 2 := by
    have hcross : 0 ≤ 2 * ‖u - P.x 0‖ * (σ n * ‖a0u‖) := by positivity
    nlinarith
  have hsecondlin : σ n * ‖y n‖ ≤ ‖u - P.x 0‖ + σ n * ‖a0u‖ := by
    apply (sq_le_sq₀ (mul_nonneg hσpos.le (norm_nonneg _)) _).mp hsecond'
    exact add_nonneg (norm_nonneg _) (mul_nonneg hσpos.le (norm_nonneg _))
  have hsecondfinal : ‖y n‖ ≤ ‖a0u‖ + ‖u - x 0‖ / σ n := by
    calc
      ‖y n‖ ≤ (‖u - P.x 0‖ + σ n * ‖a0u‖) / σ n :=
        (le_div_iff₀ hσpos).2 (by simpa [mul_comm] using hsecondlin)
      _ = ‖a0u‖ + ‖u - x 0‖ / σ n := by
        rw [add_div, mul_div_cancel_left₀ _ hσpos.ne']
        simp [hx, add_comm]
  exact ⟨hfirstfinal, hsecondfinal⟩
end Guler1991
