import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_7

/-!
# PSC Hamilton--Jacobi problem for unit propagation speed

The two formulations specialize the graph and level-set equations of
`def_5`, `def_6`, and `def_7` to `F(K) = 1`. Functions use time first,
as do the graph functions in those dependencies.

For ambient dimension `n`, Formulation 1 uses `N = n - 1` spatial
coordinates and its unknown is the height of a front represented as a graph.
Formulation 2 uses `N = n` coordinates and its unknown is a level-set
function; the front is its level `1`, as in `higherDimensionalFront`.
The latter imposes no graph representation of the front. The comparison of
computational time is qualitative; no cost model is specified in the source.

The structure below records classical satisfaction of (3.1) at positive
times, together with its initial condition at time zero. The derivative
witnesses ensure that `gradient` and `deriv` have their classical meanings.
It does not assert existence or supply the weak/entropy solution notion
needed after singularities, which is not defined in this item.
-/

noncomputable section

open scoped BigOperators

namespace OsherSethian1988

/-- The graph (Formulation 1) and level-set (Formulation 2) choices. -/
inductive PSCFormulation where
  | graph
  | levelSet

/-- Number of spatial variables in ambient dimension `n`.
The graph formulation saves one spatial dimension. -/
def PSCFormulation.spaceDimension (formulation : PSCFormulation) (n : ℕ) : ℕ :=
  match formulation with
  | .graph => n - 1
  | .levelSet => n

/-- The Hamiltonians (3.2) and (3.3), respectively:
`-sqrt(1 + sum u_i^2)` and `-sqrt(sum u_i^2)`.
These are the unit-speed (`F(K) = 1`) Hamiltonians. -/
def PSCFormulation.hamiltonian (formulation : PSCFormulation) {N : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) : ℝ :=
  match formulation with
  | .graph => -Real.sqrt (1 + ∑ i : Fin N, (u i) ^ 2)
  | .levelSet => -Real.sqrt (∑ i : Fin N, (u i) ^ 2)

/-- The PSC initial-value problem (3.1), with either specified Hamiltonian.
`psi t x` is the paper's `psi(x,t)`, and `gradient (psi t) x` is
`D psi = (psi_x_1, ..., psi_x_N)`. For `.graph` the unknown represents
`Upsilon` on a graph chart; for `.levelSet` it represents `phi` in the
ambient space. This defines classical solutions, not an approximation
algorithm or a claim that every front has a graph chart. -/
structure PSCHamiltonJacobiProblem (formulation : PSCFormulation) (n : ℕ)
    (psi : ℝ → EuclideanSpace ℝ (Fin (formulation.spaceDimension n)) → ℝ)
    (psi0 : EuclideanSpace ℝ (Fin (formulation.spaceDimension n)) → ℝ) : Prop where
  spatial_derivative : ∀ t x, 0 < t →
    HasGradientAt (psi t) (gradient (psi t) x) x
  time_derivative : ∀ t x, 0 < t →
    HasDerivAt (fun tau => psi tau x) (deriv (fun tau => psi tau x) t) t
  equation : ∀ t x, 0 < t →
    deriv (fun tau => psi tau x) t +
      formulation.hamiltonian (gradient (psi t) x) = 0
  initial : ∀ x, psi 0 x = psi0 x

end OsherSethian1988
