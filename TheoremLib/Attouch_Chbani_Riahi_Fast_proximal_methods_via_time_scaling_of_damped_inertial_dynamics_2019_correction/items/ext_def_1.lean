import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Optimization.Argmin

/-! The minimizer set of a function is supplied canonically by Foundation. -/
recall Optimization.argminSet

/-! `minValue` / `extendedMinValue` / `extendedArgmin` are supplied canonically by Foundation:
`minValue Φ` ↦ `Optimization.minimumValue Φ` (more general: any
`ConditionallyCompleteLinearOrder`), `extendedMinValue Φ` ↦ `ERealFunction.minimumValue Φ`,
and `extendedArgmin Φ hfinite` ↦ the hypothesis-free global argmin set `Argmin Φ`
(`ERealFunction.argminOn Φ Set.univ`), whose membership is `mem_argmin_iff_eq_sInf`. -/
recall Optimization.minimumValue

recall ERealFunction.minimumValue

/-- The paper's extended-real argmin consists of the points with value equal to the infimum. -/
theorem attouch_mem_argmin_iff {H : Type*} {Φ : H → EReal} {z : H} :
    z ∈ ERealFunction.argminOn Φ Set.univ ↔ Φ z = ERealFunction.minimumValue Φ :=
  ERealFunction.mem_argmin_iff_eq_sInf

/-- In the paper's setting the infimum is finite and the argmin is nonempty,
so the finite infimum is attained as a global minimum. -/
theorem attouch_finite_minimum_attained {H : Type*} {Φ : H → EReal} {m : ℝ}
    (hm : ERealFunction.minimumValue Φ = (m : EReal))
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty) :
    ∃ z ∈ ERealFunction.argminOn Φ Set.univ, Φ z = (m : EReal) := by
  obtain ⟨z, hz⟩ := hargmin
  exact ⟨z, hz, (attouch_mem_argmin_iff.mp hz).trans hm⟩
