import Mathlib
import Foundation.Optimization.Argmin

/- The minimizer set of a real-valued potential is supplied canonically by
`Optimization.argminSet` from `Foundation.Optimization.Argmin`. -/

/-- Shifted mechanical energy along a trajectory. -/
noncomputable def shiftedEnergy {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (Phi : H → ℝ)
    (minimum : ℝ) (hmin : (Optimization.argminSet Phi).Nonempty)
    (hminimum : ∀ z ∈ Optimization.argminSet Phi, Phi z = minimum) (x : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖deriv x t‖ ^ 2 + Phi (x t) - minimum

/-- Squared distance to a chosen minimizer. -/
noncomputable def squaredDistance {H : Type*} [NormedAddCommGroup H]
    (Phi : H → ℝ) (x : ℝ → H) (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖x t - xbar‖ ^ 2
