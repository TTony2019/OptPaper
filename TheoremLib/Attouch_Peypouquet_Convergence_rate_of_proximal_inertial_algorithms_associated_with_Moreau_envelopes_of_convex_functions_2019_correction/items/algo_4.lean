import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

/-- The recurrence equations of RIPGA-2. -/
structure RIPGA2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y ξ η : ℕ → H) (α s ell : ℝ) (Φ : H → ℝ) (Ψ : H → EReal)
    (M : ExtendedMoreauData H Ψ s) (gradient : H → H) : Prop where
  parameter_ne_zero : ell ≠ 0
  gradient_eq : ∀ u, HasGradientAt Φ (gradient u) u
  xi_eq : ∀ k : ℕ, 0 < k → ξ k = x k + (1 - α / k) • (x k - x (k - 1))
  eta_eq : ∀ k : ℕ, 0 < k → η k = y k + (1 - α / k) • (y k - y (k - 1))
  x_update : ∀ k : ℕ, 0 < k → x (k + 1) = ξ k - (s / ell) • (ξ k - η k)
  y_update : ∀ k : ℕ, 0 < k →
    y (k + 1) = M.prox (η k - s • gradient (η k) - (s / ell) • (η k - ξ k))
