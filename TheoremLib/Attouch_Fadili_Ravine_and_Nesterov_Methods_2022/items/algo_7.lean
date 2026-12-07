import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_2

/-- The strongly convex Nesterov recurrence. -/
def IsStronglyConvexNAG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β L : ℝ) (f : H → ℝ) (x y : ℕ → H) : Prop :=
  L ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k →
    DifferentiableAt ℝ f (y k) ∧
    y k = x k + β • (x k - x (k - 1)) ∧
    x (k + 1) = y k - L⁻¹ • gradient f (y k)
