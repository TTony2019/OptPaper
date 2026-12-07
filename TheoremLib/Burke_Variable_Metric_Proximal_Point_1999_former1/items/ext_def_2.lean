import Mathlib
import Foundation.SetValued.Monotone

namespace BurkeQian

/-- Strong monotonicity of a set-valued operator on `ℝ^N` with modulus `kappa`. -/
def IsStronglyMonotoneSetValued {N : ℕ}
    (T : EuclideanSpace ℝ (Fin N) → Set (EuclideanSpace ℝ (Fin N)))
    (kappa : ℝ) : Prop :=
  0 < kappa ∧ ∀ x y u v, u ∈ T x → v ∈ T y →
    kappa * ‖x - y‖ ^ 2 ≤ inner ℝ (x - y) (u - v)

end BurkeQian
