import Mathlib

def HasCompactSublevelSets {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Phi : H → ℝ) : Prop :=
  ∀ c : ℝ, IsCompact {x | Phi x ≤ c}
