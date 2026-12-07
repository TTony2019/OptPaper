import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

/-- The minimum value of a real-valued function whose minimum is attained. -/
noncomputable def minimumValue {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ z, ∀ y, Φ z ≤ Φ y) : ℝ :=
  Φ hmin.choose

/-- For a function whose minimum is attained, its set of minimizers. -/
noncomputable def argminSet {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ z, ∀ y, Φ z ≤ Φ y) : Set H :=
  {z | Φ z = minimumValue Φ hmin}

/-- A global minimizer supplies a least element of the function's range. -/
lemma minimizer_isLeast_range {H : Type*} (Φ : H → ℝ) (z : H)
    (hz : ∀ y, Φ z ≤ Φ y) : IsLeast (Set.range Φ) (Φ z) := by
  refine ⟨⟨z, rfl⟩, ?_⟩
  rintro v ⟨y, rfl⟩
  exact hz y

/-- The chosen minimum agrees with the infimum convention in the paper.
Use `minimizer_isLeast_range` and the existing `IsLeast.csInf_eq` API. -/
lemma minimumValue_eq_sInf {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ z, ∀ y, Φ z ≤ Φ y) :
    minimumValue Φ hmin = sInf (Set.range Φ) := by
  exact (minimizer_isLeast_range Φ hmin.choose hmin.choose_spec).csInf_eq.symm

/-- The minimizer set agrees with the paper's infimum-based expression. -/
lemma argminSet_eq_sInf {H : Type*} (Φ : H → ℝ)
    (hmin : ∃ z, ∀ y, Φ z ≤ Φ y) :
    argminSet Φ hmin = {z | Φ z = sInf (Set.range Φ)} := by
  unfold argminSet
  rw [minimumValue_eq_sInf]
