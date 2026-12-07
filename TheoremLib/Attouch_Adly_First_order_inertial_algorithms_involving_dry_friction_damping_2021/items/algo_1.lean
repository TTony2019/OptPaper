import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2

open ERealFunction

/-- States satisfying the IPGDF inertial proximal-gradient update. -/
structure IPGDF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi f : H → ℝ) (hphi : phi.toEReal ∈ Γ₀(H)) (h gamma : ℝ) where
  h_pos : 0 < h
  denom_pos : 0 < 1 + h * gamma
  x : ℕ → H
  initial : H × H
  init_zero : x 0 = initial.1
  init_one : x 1 = initial.2
  differentiable_at_iterate : ∀ k ≥ 1, DifferentiableAt ℝ f (x k)
  update : ∀ k ≥ 1,
    x (k + 1) = x k + h • Prox[⟨h / (1 + h * gamma), div_pos h_pos denom_pos⟩,
      phi.toEReal, hphi]
      ((h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
        (h / (1 + h * gamma)) • gradient f (x k))
