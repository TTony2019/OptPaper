import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_3

open ERealFunction

/-- States satisfying the inertial proximal-proximal dry-friction scheme. -/
structure IPPDF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi f : H → ℝ) (h gamma lam : ℝ) where
  h_pos : 0 < h
  denom_pos : 0 < 1 + h * gamma
  lam_pos : 0 < lam
  x : ℕ → H
  x_zero : H
  x_one : H
  initial_zero : x 0 = x_zero
  initial_one : x 1 = x_one
  y : ℕ → H
  auxiliary : ∀ k ≥ 1, ∃ p : H,
    IsProxPoint ((⟨lam, lam_pos⟩ : PosReal) • f.toEReal) (x k) p ∧
      y k = (h * (1 + h * gamma))⁻¹ • (x k - x (k - 1)) -
        (h / (lam * (1 + h * gamma))) • (x k - p)
  update : ∀ k ≥ 1, ∃ p : H,
    IsProxPoint ((⟨h / (1 + h * gamma), div_pos h_pos denom_pos⟩ : PosReal) • phi.toEReal)
      (y k) p ∧ x (k + 1) = x k + h • p
