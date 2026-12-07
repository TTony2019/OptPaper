import Mathlib

/-- The summability condition `(K₀)` for inertial coefficients. -/
def HasK0 (α : ℕ → ℝ) : Prop := ∀ k : ℕ, 1 ≤ k →
  Summable (fun l : ℕ => if k ≤ l then ∏ j ∈ Finset.Icc k l, α j else 0)

/-- The sequence from (1.4). -/
noncomputable def inertialT (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  1 + ∑' l : ℕ, if k ≤ l then ∏ j ∈ Finset.Icc k l, α j else 0

/-- Condition `(K₁)`. -/
def HasK1 (t : ℕ → ℝ) : Prop := ∀ k : ℕ, 1 ≤ k → t (k + 1)^2 - t k^2 ≤ t (k + 1)

/-- Condition `(K₁⁺)`. -/
def HasK1Plus (t : ℕ → ℝ) : Prop := ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ k : ℕ, 1 ≤ k →
  t (k + 1)^2 - t k^2 ≤ m * t (k + 1)

/-- The nonnegative defect in (1.6), under `(K₁)`. -/
def inertialDelta (t : ℕ → ℝ) (k : ℕ) : ℝ := t k^2 - t (k + 1)^2 + t (k + 1)
