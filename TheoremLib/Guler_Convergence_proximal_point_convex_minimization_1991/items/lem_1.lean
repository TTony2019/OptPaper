import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

namespace Guler1991

/-- Consecutive proximal residuals have nonincreasing norms. -/
theorem proximal_residual_adjacent_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    (P : ProximalPointTrajectory f ρ) (y : ℕ+ → H)
    (hy : ∀ k, y k = proximalResidual P k)
    (hmem : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k))
    (k : ℕ+) : ‖y (k + 1)‖ ≤ ‖y k‖ := by
  have hmono : SetValuedOperator.IsMonotone (subdifferential f hproper hconvex) := by
    have hsubdiff :
        subdifferential f hproper hconvex = ERealFunction.subdifferential f := by
      funext x
      ext a
      change (∀ z, f x + (inner ℝ a (z - x) : EReal) ≤ f z) ↔
        (∀ z, (inner ℝ (z - x) a : EReal) + f x ≤ f z)
      simp only [real_inner_comm a, add_comm (f x)]
    rw [hsubdiff]
    intro x y u hu v hv
    exact ERealFunction.isMonotone_subdifferential f hproper u hu v hv
  have hgraph := hmono (y k) (by simpa [hy k] using hmem k)
    (y (k + 1)) (by simpa [hy (k + 1)] using hmem (k + 1))
  have hρ : 0 < ρ (↑k + 1) := P.positive k
  have hstep : P.x (k + 1) - P.x k = -(ρ (↑k + 1)) • y (k + 1) := by
    rw [hy (k + 1)]
    simp [proximalResidual, smul_smul, hρ.ne']
  have hstep' : P.x k - P.x (k + 1) = ρ (↑k + 1) • y (k + 1) := by
    rw [← neg_sub, hstep]
    simp
  rw [hstep', real_inner_smul_right] at hgraph
  have hinner : 0 ≤ inner ℝ (y k - y (k + 1)) (y (k + 1)) := by
    nlinarith
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at hinner
  have hsq : ‖y (k + 1)‖ ^ 2 ≤ inner ℝ (y k) (y (k + 1)) := by
    linarith
  have hprod : ‖y (k + 1)‖ ^ 2 ≤ ‖y k‖ * ‖y (k + 1)‖ :=
    hsq.trans (real_inner_le_norm _ _)
  by_cases hz : ‖y (k + 1)‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · have hzpos : 0 < ‖y (k + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    refine le_of_mul_le_mul_right ?_ hzpos
    simpa [pow_two] using hprod

theorem proximal_subgradient_norm_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ρ : ℕ → ℝ} (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f) (P : ProximalPointTrajectory f ρ)
    (y : ℕ+ → H) (hy : ∀ k, y k = proximalResidual P k)
    (hmem : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k)) :
    Antitone (fun k : ℕ+ ↦ ‖y k‖) := by
  let g : ℕ → ℝ := fun n ↦ ‖y ⟨n + 1, Nat.succ_pos n⟩‖
  have hgstep : ∀ n : ℕ, g (n + 1) ≤ g n := by
    intro n
    dsimp [g]
    simpa using proximal_residual_adjacent_norm_le hproper hconvex P y hy hmem
      ⟨n + 1, Nat.succ_pos n⟩
  have hg : Antitone g := antitone_nat_of_succ_le hgstep
  intro a b hab
  have hab' : (↑a : ℕ) - 1 ≤ (↑b : ℕ) - 1 :=
    Nat.sub_le_sub_right (show (↑a : ℕ) ≤ ↑b from hab) 1
  calc
    ‖y b‖ = g ((↑b : ℕ) - 1) := by
      dsimp [g]
      congr 2
      apply Subtype.ext
      change (↑b : ℕ) = (↑b : ℕ) - 1 + 1
      exact (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b.ne_zero)).symm
    _ ≤ g ((↑a : ℕ) - 1) := hg hab'
    _ = ‖y a‖ := by
      dsimp [g]
      congr 2
      apply Subtype.ext
      change (↑a : ℕ) - 1 + 1 = ↑a
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr a.ne_zero)

/-- Lemma 2.1: the norms of the proximal point residuals are nonincreasing. -/
theorem proximal_subgradient_norm_antitone_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {ρ : ℕ → ℝ}
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (P : ProximalPointTrajectory f ρ)
    (y : ℕ+ → H) (hy : ∀ k, y k = proximalResidual P k) :
    Antitone (fun k : ℕ+ ↦ ‖y k‖) := by
  apply proximal_subgradient_norm_antitone hproper hclosed hconvex P y hy
  intro k
  have hk : (k : ℕ) - 1 + 1 = k :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k.ne_zero)
  have hstep := P.step ((k : ℕ) - 1)
  rw [hk] at hstep
  exact (proximalPoint_subdifferential_resolvent hproper hconvex hstep).1

end Guler1991
