import Mathlib

def HBFIsCoercive {H : Type*} [NormedAddCommGroup H] (Phi : H → ℝ) : Prop :=
  ∀ c : ℝ, Bornology.IsBounded {x | Phi x ≤ c}
