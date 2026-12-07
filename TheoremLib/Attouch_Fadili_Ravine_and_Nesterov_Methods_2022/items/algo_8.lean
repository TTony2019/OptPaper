import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_2

/-- The strongly convex Ravine recurrence. -/
def IsStronglyConvexRAG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (β L : ℝ) (f : H → ℝ) (y w : ℕ → H) : Prop :=
  L ≠ 0 ∧ ∀ k : ℕ, 1 ≤ k →
    DifferentiableAt ℝ f (y k) ∧
    w k = y k - L⁻¹ • gradient f (y k) ∧
    y (k + 1) = w k + β • (w k - w (k - 1))
