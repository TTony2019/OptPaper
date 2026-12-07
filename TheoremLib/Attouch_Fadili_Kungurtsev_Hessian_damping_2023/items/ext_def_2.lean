import Mathlib

namespace AttouchFadiliKungurtsevHessianDamping2023

open MeasureTheory

/-- The perturbation combination evaluated with a supplied derivative curve,
as used by the existing convergence proofs. -/
def explicitPerturbation {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (β : ℝ) (e de : ℝ → H) : ℝ → H := fun t => e t + β • de t

/-- The auxiliary integral evaluated with a supplied integrand. -/
noncomputable def explicitAuxiliaryVariable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (β t₀ : ℝ) (x gradf : ℝ → H) : ℝ → H :=
  fun t => x t + β • ∫ s in t₀..t, gradf s

/-- The compatibility predicate used by existing proofs, with supplied derivative curves. -/
def IsExplicitPerturbedDynamics {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α β : ℝ) (gradf : H → H) (e x dx ddx dgradf de : ℝ → H) : Prop :=
  (∀ t, HasDerivAt x (dx t) t) ∧ (∀ t, HasDerivAt dx (ddx t) t) ∧
  (∀ t, HasDerivAt (fun s => gradf (x s)) (dgradf t) t) ∧
  (∀ t, HasDerivAt e (de t) t) ∧ ∀ t, 0 < t →
    ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The classical explicit perturbed equation on the positive-time ray starting at `t₀`.
`dforce` differentiates the sum of the gradient along the trajectory and the perturbation. -/
def IsExplicitPerturbedTrajectory (α β t₀ : ℝ) (f : H → ℝ)
    (e x dx ddx dforce de : ℝ → H) : Prop :=
  0 < t₀ ∧ ∀ t ∈ Set.Ici t₀,
    HasDerivWithinAt x (dx t) (Set.Ici t₀) t ∧
    HasDerivWithinAt dx (ddx t) (Set.Ici t₀) t ∧
    DifferentiableAt ℝ f (x t) ∧
    HasDerivWithinAt (fun s => gradient f (x s) + e s) (dforce t) (Set.Ici t₀) t ∧
    HasDerivWithinAt e (de t) (Set.Ici t₀) t ∧
    ddx t + (α / t) • dx t + β • dforce t + gradient f (x t) + e t = 0

/-- The paper's perturbation `g = e + β e'` on the trajectory's time domain. -/
noncomputable def explicitPerturbationOf (β t₀ : ℝ) (e : ℝ → H) : ℝ → H :=
  explicitPerturbation β e (derivWithin e (Set.Ici t₀))

/-- The paper's auxiliary variable `u = x + β ∫ ∇f(x)` with its actual objective. -/
noncomputable def explicitAuxiliaryVariableOf (β t₀ : ℝ) (x : ℝ → H) (f : H → ℝ) : ℝ → H :=
  explicitAuxiliaryVariable β t₀ x (fun s => gradient f (x s))

/-- The derivative of the auxiliary curve on the same time domain, including at `t₀`. -/
def HasExplicitAuxiliaryDerivative (β t₀ : ℝ) (f : H → ℝ) (x dx : ℝ → H) : Prop :=
  ∀ t ∈ Set.Ici t₀,
    HasDerivWithinAt (explicitAuxiliaryVariableOf β t₀ x f)
      (dx t + β • gradient f (x t)) (Set.Ici t₀) t

theorem IsExplicitPerturbedTrajectory.perturbation_eq
    {α β t₀ : ℝ} {f : H → ℝ} {e x dx ddx dforce de : ℝ → H}
    (h : IsExplicitPerturbedTrajectory α β t₀ f e x dx ddx dforce de)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    explicitPerturbationOf β t₀ e t = explicitPerturbation β e de t := by
  have he := (h.2 t ht).2.2.2.2.1
  simp only [explicitPerturbationOf, explicitPerturbation,
    he.derivWithin (uniqueDiffOn_Ici _ t ht)]

theorem IsExplicitPerturbedTrajectory.hasExplicitAuxiliaryDerivative
    {α β t₀ : ℝ} {f : H → ℝ} {e x dx ddx dforce de : ℝ → H}
    (h : IsExplicitPerturbedTrajectory α β t₀ f e x dx ddx dforce de) :
    HasExplicitAuxiliaryDerivative β t₀ f x dx := by
  let q : ℝ → H := fun s => gradient f (x s)
  have hq : ContinuousOn q (Set.Ici t₀) := by
    intro s hs
    obtain ⟨_, _, _, hforce, he, _⟩ := h.2 s hs
    simpa [q] using hforce.continuousWithinAt.sub he.continuousWithinAt
  -- Extend the integrand constantly to the left of the initial time for the FTC.
  let qExt : ℝ → H := fun s => q (max t₀ s)
  have hqExt : Continuous qExt :=
    hq.comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left t₀ s)
  intro t ht
  have hIntExt : HasDerivAt (fun τ => ∫ s in t₀..τ, qExt s) (qExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hqExt.intervalIntegrable t₀ t)
      hqExt.aestronglyMeasurable.stronglyMeasurableAtFilter hqExt.continuousAt
  have hInt : HasDerivWithinAt (fun τ => ∫ s in t₀..τ, q s) (q t) (Set.Ici t₀) t := by
    refine (hIntExt.hasDerivWithinAt.congr_deriv (congrArg q (max_eq_right ht))).congr_of_mem ?_ ht
    intro τ hτ
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hτ] at hs
    exact (congrArg q (max_eq_right hs.1)).symm
  simpa [explicitAuxiliaryVariableOf, explicitAuxiliaryVariable, q] using
    (h.2 t ht).1.add (hInt.const_smul β)

end AttouchFadiliKungurtsevHessianDamping2023
