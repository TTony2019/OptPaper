import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.ext_def_2

/-!
# Subdifferential of a convex bifunction w.r.t. the first argument

For a bifunction `φ(·,·) : H × H → ℝ ∪ {+∞}` that is proper, convex, and lower semicontinuous
with respect to the first argument, the subdifferential with respect to the first argument
at `(x, u) ∈ H × H` is the set-valued operator

$$
\partial\varphi(\cdot, u)(x) = \{ x^* \in H : \varphi(y, u) - \varphi(x, u) \geq \langle x^*, y - x \rangle, \quad \forall y \in H \}.
$$

The operator `∂φ(·, u)` is maximal monotone for each fixed `u ∈ H`.
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subdifferential of an extended-real-valued bifunction `φ : H → H → EReal`
with respect to the first argument at `(x, u)` is the set of all `x* ∈ H` such that
`φ(y, u) - φ(x, u) ≥ ⟨x*, y - x⟩` for all `y ∈ H`.
Matches the paper's `ℝ ∪ {+∞}` codomain. -/
def subdiffFirstArg (φ : H → H → EReal) (x u : H) : Set H :=
  { xstar | ∀ y : H, (⟪xstar, y - x⟫_ℝ : EReal) ≤ φ y u - φ x u }

/-- The set-valued operator `∂φ(·, u)` for fixed `u`. -/
def subdiffFirstArgOp (φ : H → H → EReal) (u : H) : H → Set H :=
  fun x ↦ subdiffFirstArg φ x u
