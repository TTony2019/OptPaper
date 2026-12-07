import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.algo_1
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.ext_def_2
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.ext_def_3
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.ext_def_4

/-!
# Algorithm 3.3 — Resolvent form

If the bifunction `φ(·,·)` is proper, convex, and lower semicontinuous with respect to
the first variable, then Algorithm 3.1 reduces to:

For a given `u₀ ∈ H`, compute the approximate solution by the iterative scheme:

$$
u_{n+1} = J_{\partial\varphi(\cdot, u_{n+1})}[u_n - \rho T u_{n+1} + \alpha_n(u_n - u_{n-1})],
\quad n = 0, 1, 2, \dots
$$

where `J_{\partial\varphi(\cdot, u)} = (I + \rho \partial\varphi(\cdot, u))^{-1}` is the
resolvent operator associated with the maximal monotone operator `∂φ(·, u)`, the
subdifferential of a convex, proper, and lower semicontinuous bifunction with respect
to the first variable.
-/

open scoped InnerProductSpace
open SetValuedOperator

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algorithm 3.3: resolvent form of the inertial proximal method. The bifunction
`φ : H → H → EReal` (extended-real valued) must be proper, convex, and lsc w.r.t.
the first argument. The structure bundles the operator `T`, bifunction `φ`,
parameter `ρ > 0`, positive inertial parameters `α_n > 0`, the sequence
of iterates `u`, and the resolvent update equation at each step.
Requires a proof that `∂φ(·, u_{n+1})` is maximal monotone (a classical result
for proper, convex, lsc bifunctions). -/
structure Algo33 (T : H → H) (φ : H → H → EReal) (ρ : ℝ) (α : ℕ → ℝ) where
  u : ℕ → H
  u0 : H
  init : u 0 = u0
  hρpos : ρ > 0
  hαpos : ∀ n, α n > 0
  h_proper_convex_lsc : IsProperConvexLscInFirstArgEReal φ
  h_subdiff_max_mono (u_fixed : H) : IsMaximalMonotone (subdiffFirstArgOp φ u_fixed)
  step (n : ℕ) :
    u (n+1) ∈ resolventSubdiff φ (u (n+1)) (h_subdiff_max_mono (u (n+1))) ρ hρpos
      (u n - ρ • T (u (n+1)) + (α n) • ((u n) - (u (n-1))))
