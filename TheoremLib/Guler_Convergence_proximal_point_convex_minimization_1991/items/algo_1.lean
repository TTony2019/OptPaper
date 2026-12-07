import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_1

namespace Guler1991

/-- A trajectory satisfying the proximal point recursion. -/
structure ProximalPointTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (ρ : ℕ → ℝ) where
  x : ℕ → H
  positive : ∀ n, 0 < ρ (n + 1)
  step : ∀ n, IsProximalPoint f (ρ (n + 1)) (x n) (x (n + 1))
  step_unique : ∀ n z, IsProximalPoint f (ρ (n + 1)) (x n) z → z = x (n + 1)

private theorem proximalPointStep_iff_mapping {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (stepSize : ℝ) (x y : H) :
    (IsProximalPoint f stepSize x y ∧ ∀ z, IsProximalPoint f stepSize x z → z = y) ↔
      ∃ (hf : ∀ w, f w ≠ ⊥) (hx : ∃! z, IsProximalPoint f stepSize x z),
        y = proximalMapping f hf stepSize ⟨x, hx⟩ := by
  constructor
  · rintro ⟨hy, h_unique⟩
    have hf : ∀ w, f w ≠ ⊥ := hy.2.1
    have hx : ∃! z, IsProximalPoint f stepSize x z := ⟨y, hy, h_unique⟩
    exact ⟨hf, hx, eq_proximalMapping_of_isProximalPoint f hf stepSize ⟨x, hx⟩ hy⟩
  · rintro ⟨hf, hx, rfl⟩
    exact ⟨proximalMapping_isProximalPoint f hf stepSize ⟨x, hx⟩,
      fun _ hz => eq_proximalMapping_of_isProximalPoint f hf stepSize ⟨x, hx⟩ hz⟩

end Guler1991
