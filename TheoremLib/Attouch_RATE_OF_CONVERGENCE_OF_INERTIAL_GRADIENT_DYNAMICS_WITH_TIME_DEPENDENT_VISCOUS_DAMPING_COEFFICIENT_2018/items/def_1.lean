import Mathlib

open scoped Topology

/-- The inertial gradient system `(IGS)_γ` for the potential `Φ` on a real
Hilbert space. The velocity `v` and acceleration `a` are successive derivatives
within `[t₀, ∞)`, so derivatives at `t₀` are taken from the right. The force
`gradΦ` is required to be the gradient of `Φ` at every trajectory point. -/
def InertialGradientSystem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H)
    (x v a : ℝ → H) : Prop :=
  ContDiffOn ℝ 2 γ (Set.Ici t₀) ∧ (∀ t, t₀ ≤ t → 0 < γ t) ∧
    (∀ t, t₀ ≤ t → HasDerivWithinAt x (v t) (Set.Ici t₀) t) ∧
    (∀ t, t₀ ≤ t → HasDerivWithinAt v (a t) (Set.Ici t₀) t) ∧
    (∀ t, t₀ ≤ t → HasGradientAt Φ (gradΦ (x t)) (x t)) ∧
    ∀ t, t₀ ≤ t → a t + γ t • v t + gradΦ (x t) = 0
