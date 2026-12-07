import Mathlib

def argmin {H : Type*} (Phi : H → ℝ) : Set H :=
  {z | ∀ x : H, Phi z ≤ Phi x}
