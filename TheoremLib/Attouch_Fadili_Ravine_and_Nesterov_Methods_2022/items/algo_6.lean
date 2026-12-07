import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_1
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.ext_def_2

/-- The inertial proximal recurrence for strongly convex objectives. -/
def IsInertialProximal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (μ s : ℝ) (f : H → ℝ)
    (hf : ERealFunction.IsProper (fun z => (f z : EReal)))
    (hfc : IsERealConvex (fun z => (f z : EReal)))
    (hlsc : LowerSemicontinuous (fun z => (f z : EReal))) (x y : ℕ → H)
    (hstep : 0 < s / (1 + Real.sqrt (μ * s))) : Prop :=
  IsStronglyConvex μ f ∧ ∀ k : ℕ, 1 ≤ k →
    y k = x k + ((1 - Real.sqrt (μ * s)) / (1 + Real.sqrt (μ * s))) • (x k - x (k - 1)) ∧
    x (k + 1) ∈ proximalOperator (fun z => (f z : EReal)) hf hfc hlsc
      (s / (1 + Real.sqrt (μ * s))) hstep (y k)
