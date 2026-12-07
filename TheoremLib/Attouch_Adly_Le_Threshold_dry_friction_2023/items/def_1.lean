import Foundation.Convex.Basic

/-- The dry-friction property `(DF)_r` from the paper. -/
def DryFriction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (φ : H → ℝ) : Prop :=
  ConvexOn ℝ (Set.univ : Set H) φ ∧ Continuous φ ∧ φ 0 = 0 ∧
    (∀ ξ : H, 0 ≤ φ ξ) ∧ ∀ ξ : H, r * ‖ξ‖ ≤ φ ξ

/-- Item `def_1`: the paper's dry-friction assumption. -/
theorem def_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (φ : H → ℝ) :
    DryFriction r φ ↔
      ConvexOn ℝ (Set.univ : Set H) φ ∧ Continuous φ ∧ φ 0 = 0 ∧
        (∀ ξ : H, 0 ≤ φ ξ) ∧ ∀ ξ : H, r * ‖ξ‖ ≤ φ ξ := Iff.rfl
