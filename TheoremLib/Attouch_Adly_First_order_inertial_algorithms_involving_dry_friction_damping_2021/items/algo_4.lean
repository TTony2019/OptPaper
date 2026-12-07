import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2

open ERealFunction

/-- States satisfying the variable-inertia IPGDF scheme. -/
structure IPGDFNV {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi f : H → ℝ) (hphi : phi.toEReal ∈ Γ₀(H)) (h alpha : ℝ) where
  h_pos : 0 < h
  denom_pos : ∀ k : ℕ, 1 ≤ k → 0 < (k : ℝ) + alpha
  x : ℕ → H
  x_zero : H
  x_one : H
  initial_zero : x 0 = x_zero
  initial_one : x 1 = x_one
  y : ℕ → H
  extrapolate : ∀ k ≥ 1,
    y k = x k + ((k : ℝ) / (h * (k + alpha))) • (x k - x (k - 1))
  differentiable_at_extrapolate : ∀ k ≥ 1, DifferentiableAt ℝ f (y k)
  update : ∀ (k : ℕ) (hk : 1 ≤ k),
    let scale : PosReal :=
      ⟨(k : ℝ) * h / (k + alpha),
        div_pos (mul_pos (Nat.cast_pos.mpr hk) h_pos) (denom_pos k hk)⟩
    x (k + 1) = x k + h • Prox[scale, phi.toEReal, hphi]
      (y k - x k - (scale : ℝ) • gradient f (y k))
