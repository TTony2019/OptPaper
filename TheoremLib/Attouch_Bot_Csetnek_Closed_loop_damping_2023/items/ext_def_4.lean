import Mathlib
import Foundation.Analysis.ExtendedRealFunctions

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- Mosco convergence of proper convex lower-semicontinuous functionals. -/
def MoscoConverges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : ℕ → H → EReal) (Φ : H → EReal) : Prop :=
  let admissible (f : H → EReal) :=
    Convex ℝ (ERealFunction.epigraph f) ∧ LowerSemicontinuous f ∧
      (∃ x, f x ≠ ⊤) ∧ (∀ x, f x ≠ ⊥)
  (∀ n, admissible (Ψ n)) ∧ admissible Φ ∧
    (∀ (xₙ : ℕ → H) x, (∀ y, Filter.Tendsto (fun n ↦ inner ℝ (xₙ n) y) Filter.atTop
        (nhds (inner ℝ x y))) →
      Φ x ≤ Filter.liminf (fun n ↦ Ψ n (xₙ n)) Filter.atTop) ∧
    ∀ x, ∃ xₙ : ℕ → H, Filter.Tendsto xₙ Filter.atTop (nhds x) ∧
      Filter.Tendsto (fun n ↦ Ψ n (xₙ n)) Filter.atTop (nhds (Φ x))

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
