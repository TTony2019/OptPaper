import Mathlib
import Foundation.Hilbert.WeakConvergence

/-! Namespaced reuse of the verified ext_def_3 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


open Filter
open scoped Topology

/-- A sequence converges weakly precisely when all its inner products converge. -/
theorem weakConvergence_sequence_iff_forall_tendsto_inner_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : ℕ → H) (limit : H) :
    Tendsto (fun k => toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H limit)) ↔
      ∀ u : H, Tendsto (fun k => inner ℝ (x k) u) atTop (𝓝 (inner ℝ limit u)) :=
  weakConvergence_iff_forall_tendsto_inner_right x limit

end ComparativeSupport
