import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_1

/-!
# Auxiliary problem for the inertial proximal method

For a given `u ∈ H`, consider the auxiliary problem of finding a unique `w ∈ H` such that

$$
\langle \rho T w + w - u - \alpha(u - u), v - u \rangle + \rho \varphi(v, w) - \rho \varphi(w, w) \geq 0,
\quad \forall v \in H, \tag{3.1}
$$

where `ρ > 0` and `α > 0` are constants. Note that if `w = u`, then `w` is a solution
of the mixed quasi variational inequality (2.1).

*Remark:* In the paper, the term `α(u - u)` is stated literally and evaluates to `0`.
The inertial term becomes nontrivial in the iterative scheme of Algorithm 3.1 where
the second `u` is replaced by a previous iterate.
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `w ∈ H` is a solution of the auxiliary problem (3.1) with
operator `T`, bifunction `φ : H → H → EReal` (extended-real valued),
parameter `u ∈ H`, and constants `ρ > 0`, `α > 0`
if it satisfies
`⟨ρ T w + w - u - α(u - u), v - u⟩ + ρ φ(v, w) - ρ φ(w, w) ≥ 0` for all `v ∈ H`. -/
def IsSolutionAuxiliaryProblem (T : H → H) (φ : H → H → EReal) (u w : H) (ρ α : ℝ)
    (hρpos : ρ > 0) (hαpos : α > 0) : Prop :=
  ∀ v : H, 0 ≤ (⟪ρ • T w + w - u - α • (u - u), v - u⟫_ℝ : EReal)
    + (ρ : EReal) * φ v w - (ρ : EReal) * φ w w
