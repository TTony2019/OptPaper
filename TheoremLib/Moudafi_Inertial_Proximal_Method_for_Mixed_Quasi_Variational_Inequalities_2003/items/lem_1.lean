import Mathlib

/-!
# Lemma 2.1 — Polarization identity

For all `u, v ∈ H`,

$$
2\langle u, v \rangle = \|u + v\|^2 - \|u\|^2 - \|v\|^2. \tag{2.4}
$$

This is a standard Hilbert space identity following from the definition of the norm
induced by the inner product.
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lemma 2.1: `2⟨u, v⟩ = ‖u + v‖² - ‖u‖² - ‖v‖²`. -/
theorem lemma_2_1 (u v : H) : 2 * ⟪u, v⟫_ℝ = ‖u + v‖ ^ 2 - ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v]
