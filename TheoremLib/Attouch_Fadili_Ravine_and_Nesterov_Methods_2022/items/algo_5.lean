import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.def_4
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_1

/-- The Ravine accelerated proximal-gradient recurrence. -/
def IsRAPG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : CompositeAssumption H) (α s : ℝ) (y w : ℕ → H)
    (hs : 0 < s) : Prop :=
  ∃ (prox : H → H) (hprox : ∀ u, prox u ∈ proximalOperator A.g A.g_proper
      A.g_convex A.g_lowerSemicontinuous s hs u),
    ∀ k : ℕ, 1 ≤ k →
      w k = y k - s • forwardBackwardResidual A s hs prox hprox (y k) ∧
      y (k + 1) = w k + (1 - α / ((k + 1 : ℕ) : ℝ)) • (w k - w (k - 1))
