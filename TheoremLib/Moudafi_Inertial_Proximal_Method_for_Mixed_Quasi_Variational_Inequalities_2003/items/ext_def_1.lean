import Mathlib

/-!
# Pseudomonotone operator

An operator `T : H → H` on a real Hilbert space `H` is called pseudomonotone if
for all `x, y ∈ H`,

$$
\langle T x, y - x \rangle \geq 0 \implies \langle T y, y - x \rangle \geq 0.
$$
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An operator `T : H → H` is pseudomonotone if
`⟨T x, y - x⟩ ≥ 0` implies `⟨T y, y - x⟩ ≥ 0`. -/
def IsPseudomonotone (T : H → H) : Prop :=
  ∀ x y : H, 0 ≤ ⟪T x, y - x⟫_ℝ → 0 ≤ ⟪T y, y - x⟫_ℝ
