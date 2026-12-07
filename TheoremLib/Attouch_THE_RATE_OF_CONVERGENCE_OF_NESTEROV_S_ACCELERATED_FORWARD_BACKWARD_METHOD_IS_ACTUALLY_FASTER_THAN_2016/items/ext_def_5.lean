import Mathlib
import Foundation.Topology.Sequences
import Foundation.Hilbert.WeakConvergence

namespace AttouchRate

/-- Weak convergence, expressed through all real inner-product coordinates. -/
def WeaklyConverges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (z : H) : Prop :=
  ∀ v : H, Filter.Tendsto (fun k => inner ℝ (x k) v) Filter.atTop (nhds (inner ℝ z v))

/-- A weak cluster point is a subsequential weak limit. -/
def IsWeakClusterPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (z : H) : Prop :=
  ∃ e : ℕ → ℕ, StrictMono e ∧ WeaklyConverges (x ∘ e) z

end AttouchRate
