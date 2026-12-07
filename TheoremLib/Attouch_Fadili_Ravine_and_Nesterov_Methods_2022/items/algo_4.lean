import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_3
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_1

/-- The generalized FISTA recurrence. -/
def IsGeneralizedFISTA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : CompositeAssumption H) (α s : ℝ) (x y : ℕ → H) (hs : 0 < s) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) ∧
    x (k + 1) ∈ proximalOperator A.g A.g_proper A.g_convex A.g_lowerSemicontinuous s hs
      (y k - s • A.grad (y k))
