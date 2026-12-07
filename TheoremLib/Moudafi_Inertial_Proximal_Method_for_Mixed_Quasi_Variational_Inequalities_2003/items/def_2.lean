import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_1

/-!
# Mixed variational inequality (variational inequality of the second kind)

If `φ(v, u) ≡ φ(v), ∀ u ∈ H`, then problem (2.1) reduces to finding `u ∈ H` such that

$$
\langle T u, v - u \rangle + \varphi(v) - \varphi(u) \geq 0, \quad \forall v \in H. \tag{2.2}
$$
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `u ∈ H` is a solution of the mixed variational inequality (2.2)
with operator `T` and function `φ : H → EReal` (extended-real valued,
matching the paper's `ℝ ∪ {+∞}`) if it satisfies
`⟨T u, v - u⟩ + φ(v) - φ(u) ≥ 0` for all `v ∈ H`. -/
def IsSolutionMixedVarIneq (T : H → H) (φ : H → EReal) (u : H) : Prop :=
  ∀ v : H, 0 ≤ (⟪T u, v - u⟫_ℝ : EReal) + φ v - φ u
