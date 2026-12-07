import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_2

namespace Guler1991
theorem initial_point_proximal_estimate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k))
    (hσ : ∀ n, σ n = proximalTime ρ n) (n : ℕ) :
    f (P.x n) ≤ f (P.x 0) - (‖P.x 0 - P.x n‖ ^ 2 / (2 * σ n) : ℝ) := by
  rcases n with _ | n
  · simp [hσ, proximalTime]
  · let N : ℕ := n + 1
    have hN : 0 < N := by
      dsimp [N]
      exact Nat.succ_pos n
    let y : ℕ → H := fun m => if hm : 0 < m then proximalResidual P ⟨m, hm⟩ else 0
    have hy : y N = proximalResidual P ⟨N, hN⟩ := by simp [y, hN]
    have hfund := fundamental_proximal_estimate f ρ P σ hproper hclosed hconvex hσ N (P.x 0) hN y hy
    have hσpos : 0 < σ N := by
      rw [hσ N]
      unfold proximalTime
      apply Finset.sum_pos
      · intro k hk
        exact P.positive k
      · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hN)
    have hrnonneg : 0 ≤ σ N * ‖y N‖ ^ 2 / 2 := by positivity
    let q : ℝ := ‖P.x 0 - P.x N‖ ^ 2 / (2 * σ N)
    let r : ℝ := σ N * ‖y N‖ ^ 2 / 2
    have hr : 0 ≤ r := by simpa [r] using hrnonneg
    have hreal : (-q - r : ℝ) ≤ -q := by linarith
    have hcast : ((-q - r : ℝ) : EReal) ≤ ((-q : ℝ) : EReal) := EReal.coe_le_coe hreal
    have hsub : f (P.x N) - f (P.x 0) ≤ ((-q : ℝ) : EReal) := by
      apply (show f (P.x N) - f (P.x 0) ≤ ((-q - r : ℝ) : EReal) by
        simpa [q, r] using hfund).trans hcast
    change f (P.x (n + 1)) ≤ f (P.x 0) - (‖P.x 0 - P.x (n + 1)‖ ^ 2 / (2 * σ (n + 1)) : ℝ)
    change f (P.x N) ≤ f (P.x 0) - (q : EReal)
    by_cases htop : f (P.x 0) = ⊤
    · simp [htop]
    · have hle := (EReal.sub_le_iff_le_add (a := f (P.x N)) (b := f (P.x 0)) (c := ((-q : ℝ) : EReal))
        (Or.inl (hproper.1 _)) (Or.inl htop)).mp hsub
      simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using hle
end Guler1991
