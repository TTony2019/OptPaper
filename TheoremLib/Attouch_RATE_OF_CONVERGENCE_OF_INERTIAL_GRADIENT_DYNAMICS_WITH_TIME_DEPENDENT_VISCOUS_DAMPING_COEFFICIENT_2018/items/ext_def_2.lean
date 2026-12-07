import Mathlib

open Filter Topology

/-- Big-O at positive real infinity, with the paper's explicit constants. -/
def IsBigOAtTop (f g : ℝ → ℝ) : Prop :=
  (∃ T, 0 < T ∧ ∀ t, T ≤ t → 0 < g t) ∧
    ∃ C T, 0 < C ∧ 0 < T ∧ ∀ t, T ≤ t → |f t| ≤ C * g t

/-- Little-o at real infinity, for an eventually positive denominator. -/
def IsLittleOAtTop (f g : ℝ → ℝ) : Prop :=
  (∃ T, 0 < T ∧ ∀ t, T ≤ t → 0 < g t) ∧
    Tendsto (fun t => f t / g t) atTop (𝓝 0)

/-- Asymptotic equivalence at real infinity, for an eventually positive denominator. -/
def IsAsymptoticEquivalentAtTop (f g : ℝ → ℝ) : Prop :=
  (∃ T, 0 < T ∧ ∀ t, T ≤ t → 0 < g t) ∧
    Tendsto (fun t => f t / g t) atTop (𝓝 1)
