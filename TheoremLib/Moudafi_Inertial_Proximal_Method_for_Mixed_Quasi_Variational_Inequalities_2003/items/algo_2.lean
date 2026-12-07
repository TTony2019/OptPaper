import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_2

/-!
# Algorithm 3.2 — Inertial proximal method for φ(v,u) ≡ φ(v)

If `φ(v, u) = φ(v), ∀ u ∈ H`, then Algorithm 3.1 collapses to:

For a given `u₀ ∈ H`, compute the approximate solution `u_{n+1}` by the iterative scheme:

$$
\begin{aligned}
&\langle \rho T u_{n+1} + u_{n+1} - u_n - \alpha_n(u_n - u_{n-1}), v - u_{n+1} \rangle \\
&\qquad + \rho \varphi(v) - \rho \varphi(u_{n+1}) \geq 0, \quad \forall v \in H.
\end{aligned}
$$
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algorithm 3.2: the inertial proximal method when `φ(v,u) ≡ φ(v)` (mixed variational
inequality). The structure bundles the operator `T`, function `φ : H → EReal`, parameter
`ρ > 0`, positive inertial parameters `α_n > 0`, the sequence of iterates `u`,
and the implicit update condition. -/
structure Algo32 (T : H → H) (φ : H → EReal) (ρ : ℝ) (α : ℕ → ℝ) where
  u : ℕ → H
  u0 : H
  init : u 0 = u0
  hρpos : ρ > 0
  hαpos : ∀ n, α n > 0
  step (n : ℕ) : ∀ v : H,
    0 ≤ (⟪ρ • T (u (n+1)) + (u (n+1)) - (u n) - (α n) • ((u n) - (u (n-1))),
         v - (u (n+1))⟫_ℝ : EReal)
      + (ρ : EReal) * φ v - (ρ : EReal) * φ (u (n+1))
