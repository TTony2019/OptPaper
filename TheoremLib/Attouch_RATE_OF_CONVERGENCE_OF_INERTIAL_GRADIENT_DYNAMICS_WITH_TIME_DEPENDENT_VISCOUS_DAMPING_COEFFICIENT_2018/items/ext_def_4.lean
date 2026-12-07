import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import Mathlib

/-- A classical solution of the forced inertial gradient system `(IGS)_{γ,g}`
on a real Hilbert space. The witnesses `v` and `a` are successive derivatives
within `[t₀, ∞)`, including right derivatives at `t₀`. The force `gradΦ` is the
gradient of `Φ` along the trajectory. Values outside the time domain and values
of `gradΦ` off the trajectory are unrestricted. -/
def IsClassicalPerturbedIGSSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ : ℝ → ℝ) (g : ℝ → H) (Φ : H → ℝ) (gradΦ : H → H)
    (x : ℝ → H) : Prop :=
  ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
    ∃ v a : ℝ → H,
      ContDiffOn ℝ 2 γ (Set.Ici t₀) ∧ (∀ t, t₀ ≤ t → 0 < γ t) ∧
      (∀ t, t₀ ≤ t → HasDerivWithinAt x (v t) (Set.Ici t₀) t) ∧
      (∀ t, t₀ ≤ t → HasDerivWithinAt v (a t) (Set.Ici t₀) t) ∧
      (∀ t, t₀ ≤ t → HasGradientAt Φ (gradΦ (x t)) (x t)) ∧
      ∀ t, t₀ ≤ t → a t + γ t • v t + gradΦ (x t) = g t
