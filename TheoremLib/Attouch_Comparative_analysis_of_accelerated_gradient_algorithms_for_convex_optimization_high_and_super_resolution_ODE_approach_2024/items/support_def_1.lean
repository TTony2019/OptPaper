import Mathlib
import Foundation.Hilbert.WeakConvergence

/-! Namespaced reuse of the verified def_1 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


/-- The discrete velocity of a trajectory with time step `h`. -/
noncomputable def discreteVelocity {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : ℝ) (y : ℕ → H) (k : ℕ) : H := (h⁻¹) • (y (k + 1) - y k)

end ComparativeSupport
