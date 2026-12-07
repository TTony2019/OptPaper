import Mathlib

/-!
# Mixed quasi variational inequality

Let `H` be a real Hilbert space with inner product `⟨·,·⟩` and norm `‖·‖`.
Let `φ(·,·) : H × H → ℝ ∪ {+∞}` be a continuous bifunction. For a given nonlinear operator
`T : H → H`, find `u ∈ H` such that

$$
\langle T u, v - u \rangle + \varphi(v, u) - \varphi(u, u) \geq 0, \quad \forall v \in H. \tag{2.1}
$$
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `u ∈ H` is a solution of the mixed quasi variational inequality (2.1)
with operator `T` and bifunction `φ : H → H → EReal` (extended-real valued,
matching the paper's `ℝ ∪ {+∞}`) if it satisfies
`⟨T u, v - u⟩ + φ(v, u) - φ(u, u) ≥ 0` for all `v ∈ H`.

The paper requires `φ` to be a **continuous** bifunction on `H × H`;
`hφ_cont` formalizes this as continuity of the uncurried `φ`. -/
def IsSolutionMixedQuasiVarIneq (T : H → H) (φ : H → H → EReal)
    (hφ_cont : Continuous (Function.uncurry φ)) (u : H) : Prop :=
  ∀ v : H, 0 ≤ (⟪T u, v - u⟫_ℝ : EReal) + φ v u - φ u u
