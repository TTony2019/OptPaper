import Mathlib
import Foundation.Projection.BestApproximation
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_3
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.algo_2

/-!
# Algorithm 3.4 — Projection form for closed convex set

If `φ` is the indicator function of a closed convex set `K` in `H`, then
Algorithm 3.2 reduces to:

For a given `u₀ ∈ H`, compute the approximate solution `u_{n+1}` by the iterative scheme.

**Inequality form** (corrected from the paper's typographical error):

$$
\langle \rho T u_{n+1} + u_{n+1} - u_n - \alpha_n(u_n - u_{n-1}), v - u_{n+1} \rangle \geq 0,
\quad \forall v \in K.
$$

The paper writes `ρ⟨T u_{n+1} + u_{n+1} - u_n - α_n(u_n - u_{n-1}), v - u_{n+1}⟩ ≥ 0`
with `ρ` multiplying the entire inner product, but this is inconsistent with the
equivalent projection form below.  The projection form
`u_{n+1} = P_K[u_n - ρ T u_{n+1} + α_n(u_n - u_{n-1})]` yields, via
`⟨P_K(z) - z, v - P_K(z)⟩ ≥ 0`, the corrected inequality form with `ρ` only on
`T u_{n+1}` (as implemented here).

**Projection form** (equivalent):

$$
u_{n+1} = P_K[u_n - \rho T u_{n+1} + \alpha_n(u_n - u_{n-1})], \quad n = 0, 1, 2, \dots
$$

where `P_K` is the projection of `H` onto `K`.
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algorithm 3.4 (inequality form): the inertial proximal method for a closed convex set `K`.
The structure bundles the operator `T`, closed convex set `K`, parameter `ρ > 0`, positive
inertial parameters `α_n > 0`, the sequence of iterates `u`, and the implicit variational
inequality step. -/
structure Algo34 (T : H → H) (K : Set H) (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (ρ : ℝ) (α : ℕ → ℝ) where
  u : ℕ → H
  u0 : H
  init : u 0 = u0
  hρpos : ρ > 0
  hαpos : ∀ n, α n > 0
  step (n : ℕ) : u (n+1) ∈ K ∧ ∀ v ∈ K,
    0 ≤ ⟪ρ • T (u (n+1)) + (u (n+1)) - (u n) - (α n) • ((u n) - (u (n-1))),
         v - (u (n+1))⟫_ℝ

/-- Algorithm 3.4 (projection form): the inertial proximal method written using the metric
projection `P_K` onto the closed convex set `K`. The set `K` must be Chebyshev
(which in a Hilbert space implies closed and convex).
Parameter `ρ > 0`, inertial parameters `α_n > 0`. -/
structure Algo34Proj (T : H → H) (K : Set H) (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (ρ : ℝ) (α : ℕ → ℝ) where
  u : ℕ → H
  u0 : H
  init : u 0 = u0
  hρpos : ρ > 0
  hαpos : ∀ n, α n > 0
  hK : IsChebyshev K
  step (n : ℕ) :
    u (n+1) = projectionPoint K hK
      (u n - ρ • T (u (n+1)) + (α n) • ((u n) - (u (n-1))))
