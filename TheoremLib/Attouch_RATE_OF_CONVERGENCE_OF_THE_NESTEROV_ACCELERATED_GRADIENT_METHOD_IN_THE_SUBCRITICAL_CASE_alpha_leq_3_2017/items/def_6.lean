import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_4

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The unique point in the proximal minimizer set. -/
noncomputable def ifbProximalPoint (P : StructuredMinimizationProblem H)
    (s : ℝ) (hs : 0 < s) (v : H) : H :=
  Classical.choose (proximalMap_existsUnique P s hs v).exists

theorem ifbProximalPoint_mem (P : StructuredMinimizationProblem H)
    (s : ℝ) (hs : 0 < s) (v : H) :
    ifbProximalPoint P s hs v ∈ proximalMap H P s hs v :=
  Classical.choose_spec (proximalMap_existsUnique P s hs v).exists

/-- The forward-backward residual for a positive step. -/
noncomputable def forwardBackwardOperator (P : StructuredMinimizationProblem H)
    (s : ℝ) (hs : 0 < s) (y : H) : H :=
  s⁻¹ • (y - ifbProximalPoint P s hs (y - s • P.gradPhi y))

/-- The inertial coefficient at a positive natural stage. -/
noncomputable def ifbCoefficient (alpha : ℝ) (k : ℕ+) : ℝ := 1 - alpha / (k : ℕ)

/-- The inertial forward-backward recurrence in residual form. -/
def IsIFBRecurrence (P : StructuredMinimizationProblem H)
    (alpha s : ℝ) (hs : 0 < s) (x : ℕ → H) (y : ℕ+ → H) : Prop :=
  ∀ k : ℕ+, y k = x k + ifbCoefficient alpha k • (x k - x ((k : ℕ) - 1)) ∧
    x ((k : ℕ) + 1) = y k - s • forwardBackwardOperator P s hs (y k)

theorem ifbRecurrence_iff_proximal (P : StructuredMinimizationProblem H)
    (alpha s : ℝ) (hs : 0 < s) (x : ℕ → H) (y : ℕ+ → H) :
    IsIFBRecurrence P alpha s hs x y ↔
      ∀ k : ℕ+, y k = x k + ifbCoefficient alpha k • (x k - x ((k : ℕ) - 1)) ∧
        x ((k : ℕ) + 1) = ifbProximalPoint P s hs (y k - s • P.gradPhi (y k)) := by
  unfold IsIFBRecurrence forwardBackwardOperator
  simp [smul_smul, hs.ne', sub_sub_cancel]

end
