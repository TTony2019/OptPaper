import Mathlib
import Foundation.Convex.ProximalOperator

open ERealFunction

/-- The four recurrence equations of RIPGA-1. -/
structure RIPGA1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y ξ η : ℕ → H) (α s ell : ℝ) (Φ : H → ℝ)
    (Ψ : H → Set.Ioi (⊥ : EReal)) (hΨ : Ψ ∈ Γ₀(H)) (gradient : H → H) : Prop where
  gamma_pos : 0 < s * (ell + s) / (ell + 2 * s)
  gradient_eq : ∀ u, HasGradientAt Φ (gradient u) u
  xi_eq : ∀ k : ℕ, 0 < k → ξ k = x k + (1 - α / k) • (x k - x (k - 1))
  eta_eq : ∀ k : ℕ, 0 < k → η k = y k + (1 - α / k) • (y k - y (k - 1))
  y_update : ∀ k : ℕ, 0 < k →
    let γ : PosReal := ⟨s * (ell + s) / (ell + 2 * s), gamma_pos⟩
    y (k + 1) = scaledProximityOperator Ψ hΨ γ
      ((s / (ell + 2 * s)) • ξ k +
        ((ell + s) / (ell + 2 * s)) • (η k - s • gradient (η k)))
  x_update : ∀ k : ℕ, 0 < k →
    x (k + 1) = (ell / (ell + s)) • ξ k + (s / (ell + s)) • y (k + 1)
