import Foundation.SetValued.Resolvent
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.ext_def_3

/-!
# Resolvent operator

For a maximal monotone set-valued operator `A : H ⇉ H` and a parameter `ρ > 0`,
the resolvent operator `J_A` is defined by

$$
J_A = (I + \rho A)^{-1},
$$

where `I` is the identity operator on `H`. The resolvent is single-valued and
nonexpansive everywhere on `H`. For the bifunction `φ(·,·)`, the resolvent
associated with `∂φ(·, u)` is

$$
J_{\partial\varphi(\cdot, u)} = (I + \rho \partial\varphi(\cdot, u))^{-1}.
$$
-/

open scoped InnerProductSpace Pointwise
open SetValuedOperator

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The resolvent associated with the subdifferential `∂φ(·, u)`:
`J_{∂φ(·, u)}(z) = (I + ρ ∂φ(·, u))⁻¹(z)`, with `φ : H → H → EReal`
(extended-real valued, matching the paper's `ℝ ∪ {+∞}`).
Requires a proof that `∂φ(·, u)` is maximal monotone (which holds when `φ` is proper,
convex and lsc w.r.t. the first argument, by a classical result). -/
def resolventSubdiff (φ : H → H → EReal) (u : H) (_h_sub_mono : IsMaximalMonotone
    (subdiffFirstArgOp φ u)) (ρ : ℝ) (_hρpos : ρ > 0) (z : H) : Set H :=
  SetValuedOperator.resolvent (fun x : H ↦ ρ • subdiffFirstArgOp φ u x) z
