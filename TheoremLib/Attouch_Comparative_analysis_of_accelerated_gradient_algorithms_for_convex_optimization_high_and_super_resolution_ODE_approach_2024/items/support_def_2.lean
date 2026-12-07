import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_def_1

/-! Namespaced reuse of the verified def_2 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- The Section 5 Lyapunov energy. -/
noncomputable def ragEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α h : ℝ) (f : H → ℝ) (y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  h ^ 2 * ((k : ℝ) + 2 - α) * ((k : ℝ) + 1) * (f (y k) - f xStar) +
    (1 / 2) * ‖(α - 1) • (y (k + 1) - xStar) +
      (h * ((k : ℝ) + 2 - α)) •
        (discreteVelocity h y k + h • gradient f (y k))‖ ^ 2

end ComparativeSupport
