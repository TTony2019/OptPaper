import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2

open ERealFunction

/-- States satisfying the IPGDF scheme with a gradient evaluated at the extrapolate. -/
structure IPGDFNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi f : H → ℝ) (hphi : phi.toEReal ∈ Γ₀(H)) (h gamma : ℝ) where
  h_pos : 0 < h
  denom_pos : 0 < 1 + h * gamma
  x : ℕ → H
  x_zero : H
  x_one : H
  initial_zero : x 0 = x_zero
  initial_one : x 1 = x_one
  y : ℕ → H
  extrapolate : ∀ k ≥ 1, y k = x k + (1 / (1 + h * gamma)) • (x k - x (k - 1))
  differentiable_at_extrapolate : ∀ k ≥ 1, DifferentiableAt ℝ f (y k)
  update : ∀ k ≥ 1,
    x (k + 1) = x k + h • Prox[⟨h / (1 + h * gamma), div_pos h_pos denom_pos⟩,
      phi.toEReal, hphi]
      (h⁻¹ • (y k - x k) - (h / (1 + h * gamma)) • gradient f (y k))
