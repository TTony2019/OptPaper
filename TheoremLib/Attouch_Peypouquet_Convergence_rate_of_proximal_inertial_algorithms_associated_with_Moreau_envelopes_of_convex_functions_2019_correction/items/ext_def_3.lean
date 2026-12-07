import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

/-- The inertial proximal algorithm (IPA), the `ρ_k = 1` specialization. -/
structure IPA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α μ : ℕ → ℝ) (Φ : H → EReal)
    (M : ∀ k : ℕ, 0 < k → ExtendedMoreauData H Φ (μ k)) : Prop where
  y_eq : ∀ k : ℕ, 0 < k → y k = x k + α k • (x k - x (k - 1))
  x_eq : ∀ (k : ℕ) (hk : 0 < k), x (k + 1) = (M k hk).prox (y k)
