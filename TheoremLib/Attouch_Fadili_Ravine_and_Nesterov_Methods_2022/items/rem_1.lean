import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.algo_3
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.thm_3
import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.thm_4

/-- The DIN-AVD dynamic with Hessian-driven damping. -/
def IsDINAVD {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β : ℝ) (f : H → ℝ) (x : ℝ → H) : Prop :=
  ∀ t : ℝ, 0 < t →
    DifferentiableAt ℝ x t ∧ DifferentiableAt ℝ (deriv x) t ∧
    (∀ᶠ z in nhds (x t), DifferentiableAt ℝ f z) ∧
    DifferentiableAt ℝ (gradient f) (x t) ∧
    deriv (deriv x) t + (α / t) • deriv x t +
      β • fderiv ℝ (gradient f) (x t) (deriv x t) +
      (1 + β / t) • gradient f (x t) = 0

/-- With temporal step β, the high-resolution residuals differ from (4.8)
only in the gradient coefficient. -/
theorem IsDINAVD.highResolutionResiduals {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α β : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hdin : IsDINAVD α β f x) {t : ℝ} (ht : 0 < t) :
    nagODEResidual α f x t β = (α * β / (2 * t) - β / t) • gradient f (x t) ∧
    ragODEResidual α f x t β = (α * β / (2 * t) - β / t) • gradient f (x t) := by
  have hode := (hdin t ht).2.2.2.2
  constructor
  · unfold nagODEResidual
    calc
      _ = (deriv (deriv x) t + (α / t) • deriv x t +
          β • fderiv ℝ (gradient f) (x t) (deriv x t) +
          (1 + β / t) • gradient f (x t)) +
          (α * β / (2 * t) - β / t) • gradient f (x t) := by module
      _ = _ := by rw [hode, zero_add]
  · unfold ragODEResidual
    calc
      _ = (deriv (deriv x) t + (α / t) • deriv x t +
          β • fderiv ℝ (gradient f) (x t) (deriv x t) +
          (1 + β / t) • gradient f (x t)) +
          (α * β / (2 * t) - β / t) • gradient f (x t) := by module
      _ = _ := by rw [hode, zero_add]
