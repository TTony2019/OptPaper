import Mathlib

/-- The discrete velocity of a trajectory with time step `h`. -/
noncomputable def discreteVelocity {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : ℝ) (y : ℕ → H) (k : ℕ) : H := (h⁻¹) • (y (k + 1) - y k)
