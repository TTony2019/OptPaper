import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_4

open ERealFunction

/-- Trajectories satisfying the composite IPGDF update. Each step is defined when its
composite proximal objective attains its minimum. A trajectory supplies a minimizer
at every index starting at one. -/
structure IPGDFComposite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    (phi f : H → ℝ) (g : H → EReal)
    (hphi : phi.toEReal ∈ Γ₀(H)) (hg : IsProper g)
    (hg_convex : Convex ℝ (epigraph g)) (h gamma : ℝ) where
  h_pos : 0 < h
  denom_pos : 0 < 1 + gamma * h
  x : ℕ → H
  x_zero : H
  x_one : H
  initial_zero : x 0 = x_zero
  initial_one : x 1 = x_one
  differentiable_at_iterate : ∀ k ≥ 1, DifferentiableAt ℝ f (x k)
  update : ∀ k ≥ 1,
    let scale : ℝ := h / (1 + gamma * h)
    let z := (h * (1 + gamma * h))⁻¹ • (x k - x (k - 1)) - scale • gradient f (x k)
    ∃ p : H, p ∈ Argmin (fun v : H =>
      (scale : EReal) * ((phi v : EReal) + auxiliaryFunction g (x k) h v) +
        (((1 / 2 : ℝ) * ‖z - v‖ ^ 2 : ℝ) : EReal)) ∧ x (k + 1) = x k + h • p
