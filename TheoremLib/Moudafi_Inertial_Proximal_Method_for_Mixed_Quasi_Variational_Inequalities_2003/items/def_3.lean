import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_2

/-!
# Classical variational inequality

If `K` is a closed convex set in `H` and `φ(u) = I_K(u)` is the indicator function of `K`, i.e.

$$
I_K(u) = \begin{cases} 0, & \text{if } u \in K \\ +\infty, & \text{otherwise}, \end{cases}
$$

then problem (2.2) reduces to finding `u ∈ K` such that

$$
\langle T u, v - u \rangle \geq 0, \quad \forall v \in K. \tag{2.3}
$$
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `u ∈ K` is a solution of the classical variational inequality (2.3)
with operator `T` and closed convex set `K` if it satisfies
`⟨T u, v - u⟩ ≥ 0` for all `v ∈ K`. -/
def IsSolutionClassicalVarIneq (T : H → H) (K : Set H) (_hK_closed : IsClosed K)
    (_hK_convex : Convex ℝ K) (u : H) : Prop :=
  u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪T u, v - u⟫_ℝ
