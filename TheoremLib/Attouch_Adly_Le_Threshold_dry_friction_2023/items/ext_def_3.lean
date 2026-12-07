import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2

/-- First-order characterization of strong convexity for a differentiable function. -/
def IsStronglyConvexFirstOrder {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (f : H → ℝ) (grad : H → H) : Prop :=
  Differentiable ℝ f ∧ (∀ x v, fderiv ℝ f x v = inner ℝ (grad x) v) ∧ ∀ x y,
    f x + inner ℝ (grad x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y

/-- Item `ext_def_3`. -/
theorem ext_def_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : ℝ) (f : H → ℝ) (grad : H → H) :
    IsStronglyConvexFirstOrder μ f grad → Differentiable ℝ f := fun h => h.1
