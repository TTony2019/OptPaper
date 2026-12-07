import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import Mathlib

/-- The potential gap above a genuinely attained global minimum is nonnegative. -/
lemma energyLike_minimum_gap_nonneg {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ w, ∀ y, Φ w ≤ Φ y) (y : H) :
    0 ≤ Φ y - minimumValue Φ hmin := by
  exact sub_nonneg.mpr (hmin.choose_spec y)

/-- Algebraic range assertion for the three terms in equation (5). -/
lemma energyLike_formula_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : H → ℝ) (hmin : ∃ w, ∀ y, Φ w ≤ Φ y)
    (u w z : H) (a b c ρ : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) :
    0 ≤ Real.rpow a (2 * ρ) * (Φ u - minimumValue Φ hmin) +
      (1 / 2 : ℝ) * ‖c • (u - z) + Real.rpow a ρ • w‖ ^ 2 +
      (b / 2) * ‖u - z‖ ^ 2 := by
  exact add_nonneg
    (add_nonneg
      (mul_nonneg (Real.rpow_nonneg _ha (2 * ρ))
        (energyLike_minimum_gap_nonneg Φ hmin u))
      (mul_nonneg (by norm_num) (sq_nonneg _)))
    (mul_nonneg (div_nonneg _hb (by norm_num)) (sq_nonneg _))

/-- The Lyapunov energy `ℰ_{r,λ,ξ}` on `[t₀, ∞)`, with the integrating factor
from `def_3` and velocity interpreted as the derivative within that interval.
Its nonnegative range is asserted by `energyLike_nonneg`. -/
noncomputable def energyLike {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (hmin : ∃ w, ∀ y, Φ w ≤ Φ y)
    (x v : ℝ → H)
    (_hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    (ell ξ : ℝ → ℝ) (z : H) (r : ℝ)
    (_hz : z ∈ argminSet Φ hmin) (_hr : 0 < r)
    (_hell : ∀ s, t₀ ≤ s → 0 < ell s) (_hξ : ∀ s, t₀ ≤ s → 0 < ξ s)
    (t : ℝ) (ht : t₀ ≤ t) : ℝ :=
  let p := dampingIntegratingFactor t₀ γ t ht
  Real.rpow p (2 * r) * (Φ (x t) - minimumValue Φ hmin) +
    (1 / 2 : ℝ) * ‖ell t • (x t - z) + Real.rpow p r • v t‖ ^ 2 +
    (ξ t / 2) * ‖x t - z‖ ^ 2

/-- The real-valued representation of the energy takes values in `ℝ₊` on its domain. -/
theorem energyLike_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (hmin : ∃ w, ∀ y, Φ w ≤ Φ y)
    (x v : ℝ → H)
    (hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    (ell ξ : ℝ → ℝ) (z : H) (r : ℝ)
    (hz : z ∈ argminSet Φ hmin) (hr : 0 < r)
    (hell : ∀ s, t₀ ≤ s → 0 < ell s) (hξ : ∀ s, t₀ ≤ s → 0 < ξ s)
    (t : ℝ) (ht : t₀ ≤ t) :
    0 ≤ energyLike t₀ γ Φ hmin x v hvel ell ξ z r hz hr hell hξ t ht := by
  unfold energyLike
  apply energyLike_formula_nonneg
  · exact (Real.exp_pos _).le
  · exact (hξ t ht).le
