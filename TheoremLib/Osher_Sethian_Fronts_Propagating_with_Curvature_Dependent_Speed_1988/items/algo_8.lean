import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_8
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_7

/-!
# Addition of prescribed passive advection

Equation (3.15) and its first-order coordinatewise advection stencil are
dimension independent. The velocity is prescribed as a function of time and
position, independently of the evolving potential. Its negative coefficient
is `min u 0` (signed), so the forward-difference contribution is added.
The continuous interface selects signed, unaveraged mean curvature, with
negative-divergence orientation, and uses classical regular level points in
the level-set branch. This is a restricted variant of the source's unspecified
higher-dimensional curvature law and treatment of singular fronts.

The complete step below extends the forward Euler option of `algo_7` on its
planar level-set mesh. It retains that algorithm's curvature, exceptional-point,
and boundary witnesses. The N-dimensional stencil does not invent a missing
N-dimensional curvature discretization. No stability or convergence assertion
is made. Boundary values for incoming passive characteristics are not specified
in this item; a full-grid state supplies all neighbors used by the stencil.
The source explicitly defers velocities depending on psi, and supplies no
nonlocal solver to formalize here.
-/

noncomputable section

open scoped BigOperators

namespace OsherSethian1988

/-- Signed, unaveraged mean curvature for the two PSC formulations.
For a graph this is `-div (grad f / sqrt (1 + |grad f|^2))`;
for a regular level set it is `-div (grad f / |grad f|)`.
The explicit Hessian expressions fix the orientation. The level-set branch
reuses the negative of `implicitMeanCurvature`; its geometric interpretation
requires the nonzero-gradient field of `PSCPassiveAdvectionEquationAt`.
No geometric meaning is assigned to totalized division at critical points. -/
def PSCFormulation.passiveCurvature (formulation : PSCFormulation) {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  match formulation with
  | .graph =>
    let g := gradient f x
    let A := fderiv ℝ (gradient f) x
    show ℝ from -((1 + ‖g‖ ^ 2) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) A.toLinearMap -
      inner ℝ g (A g)) / Real.rpow (1 + ‖g‖ ^ 2) (3 / 2 : ℝ)
  | .levelSet => -implicitMeanCurvature f x

/-- Classical equation (3.15), restricted to signed, unaveraged mean curvature
and regular level points. `curvature_eq` identifies `K` with the actual spatial
potential's curvature, with the negative-divergence orientation fixed above.
The residual specifies the advected PDE; it is not derived from the unadvected
PDE for the same potential. -/
structure PSCPassiveAdvectionEquationAt {N : ℕ}
    (formulation : PSCFormulation) (F : ℝ → ℝ)
    (psi : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (velocity : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) (K : ℝ) : Prop where
  spatial_smooth : ContDiffAt ℝ 2 (psi t) x
  time_differentiable : DifferentiableAt ℝ (fun tau => psi tau x) t
  regular_level : formulation = .levelSet → gradient (psi t) x ≠ 0
  curvature_eq : K = formulation.passiveCurvature (psi t) x
  equation : deriv (fun tau => psi tau x) t +
    F K * formulation.hamiltonian (gradient (psi t) x) +
      inner ℝ (velocity t x) (gradient (psi t) x) = 0

/-- The added approximation of a single term `u_i * partial_i psi`.
Here `backward` and `forward` are the two scaled one-sided slopes. -/
def pscPassiveAdvectionTerm (velocity backward forward : ℝ) : ℝ :=
  max velocity 0 * backward + min velocity 0 * forward

/-- Nonnegative transport selects the backward slope. -/
lemma pscPassiveAdvectionTerm_of_nonneg (u backward forward : ℝ) (hu : 0 ≤ u) :
    pscPassiveAdvectionTerm u backward forward = u * backward := by
  simp [pscPassiveAdvectionTerm, max_eq_left hu, min_eq_right hu]

/-- Nonpositive transport selects the forward slope, with signed coefficient. -/
lemma pscPassiveAdvectionTerm_of_nonpos (u backward forward : ℝ) (hu : u ≤ 0) :
    pscPassiveAdvectionTerm u backward forward = u * forward := by
  simp [pscPassiveAdvectionTerm, max_eq_right hu, min_eq_left hu]

/-- Zero velocity contributes zero for arbitrary slopes. -/
lemma pscPassiveAdvectionTerm_zero (backward forward : ℝ) :
    pscPassiveAdvectionTerm 0 backward forward = 0 := by
  simp [pscPassiveAdvectionTerm]

/-- Equal one-sided slopes recover the coordinate transport sum algebraically.
This is not a truncation-error or convergence assertion. -/
lemma pscPassiveAdvection_equal_slopes {N : ℕ} (u p : Fin N → ℝ) :
    (∑ i : Fin N, pscPassiveAdvectionTerm (u i) (p i) (p i)) =
      ∑ i : Fin N, u i * p i := by
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total 0 (u i) with hu | hu
  · exact pscPassiveAdvectionTerm_of_nonneg (u i) (p i) (p i) hu
  · exact pscPassiveAdvectionTerm_of_nonpos (u i) (p i) (p i) hu

/-- A rectangular N-dimensional grid in physical space. -/
structure PSCPassiveAdvectionMesh (N : ℕ) where
  spacing : Fin N → ℝ
  spacing_pos : ∀ i, 0 < spacing i
  origin : EuclideanSpace ℝ (Fin N)

def PSCPassiveAdvectionMesh.point {N : ℕ} (c : PSCPassiveAdvectionMesh N)
    (j : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => c.origin i + (j i : ℝ) * c.spacing i)

/-- The scaled backward difference in coordinate `i`. -/
def pscPassiveBackwardDiff {N : ℕ} (c : PSCPassiveAdvectionMesh N)
    (values : (Fin N → ℤ) → ℝ) (j : Fin N → ℤ) (i : Fin N) : ℝ :=
  (values j - values (Function.update j i (j i - 1))) / c.spacing i

/-- The scaled forward difference in coordinate `i`. -/
def pscPassiveForwardDiff {N : ℕ} (c : PSCPassiveAdvectionMesh N)
    (values : (Fin N → ℤ) → ℝ) (j : Fin N → ℤ) (i : Fin N) : ℝ :=
  (values (Function.update j i (j i + 1)) - values j) / c.spacing i

/-- Sum of the paper's first-order upwind approximations in all coordinates.
The prescribed velocity is sampled at the current time and grid point. -/
def pscPassiveAdvectionStencil {N : ℕ} (c : PSCPassiveAdvectionMesh N)
    (velocity : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (t : ℝ) (values : (Fin N → ℤ) → ℝ) (j : Fin N → ℤ) : ℝ :=
  ∑ i : Fin N, pscPassiveAdvectionTerm (velocity t (c.point j) i)
    (pscPassiveBackwardDiff c values j i) (pscPassiveForwardDiff c values j i)

/-- The existing planar PSC configuration together with a prescribed velocity.
States remain `TwoDimensionalUpwindState`, as in `algo_7`. -/
structure PSCPlanarPassiveAdvectionConfig extends PSCPlanarConfig where
  velocity : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)

/-- The added spatial operator on the existing planar mesh. The curvature
and convection choices do not change the first-order advection stencil. -/
def pscPlanarPassiveAdvection (c : PSCPlanarPassiveAdvectionConfig) (t : ℝ)
    (s : TwoDimensionalUpwindState) (j k : ℤ) : ℝ :=
  let velocity := c.velocity t (c.toPSCPlanarConfig.point j k)
  pscPassiveAdvectionTerm (velocity 0)
      (forwardDiffX c.dx s.values (j - 1) k) (forwardDiffX c.dx s.values j k) +
    pscPassiveAdvectionTerm (velocity 1)
      (forwardDiffY c.dy s.values j (k - 1)) (forwardDiffY c.dy s.values j k)

/-- Forward Euler applied to the split PSC equation plus passive advection.
The sign subtracts the advection term on the left of (3.15). -/
def pscPlanarPassiveAdvectionStep (c : PSCPlanarPassiveAdvectionConfig)
    (order : PSCSpatialOrder) (F0 : ℝ) (rhs : GridFunction) (t : ℝ)
    (s : TwoDimensionalUpwindState) : TwoDimensionalUpwindState where
  values j k :=
    (pscPlanarEulerStep c.toPSCPlanarConfig order F0 rhs s).values j k -
      c.dt * pscPlanarPassiveAdvection c t s j k

/-- An update with the same certified curvature treatment as the base PSC
algorithm. The full-grid state provides stencil data at domain edges. -/
structure PSCPlanarPassiveAdvectionUpdate (c : PSCPlanarPassiveAdvectionConfig)
    (order : PSCSpatialOrder) {F : ℝ → ℝ} (speed : PSCSpeedSplit F) (t : ℝ)
    (current next : TwoDimensionalUpwindState) where
  rhs : PSCPlanarRHSValues c.toPSCPlanarConfig speed current.values t
  equation : ∀ j k, c.toPSCPlanarConfig.inDomain j k → next.values j k =
    (pscPlanarPassiveAdvectionStep c order speed.constant rhs.values t current).values j k

/-- Iteration with the source's squared-distance initialization inherited
from `algo_7`, and the prescribed velocity sampled at each time level. -/
structure PSCPlanarPassiveAdvectionEvolution (c : PSCPlanarPassiveAdvectionConfig)
    (order : PSCSpatialOrder) {F : ℝ → ℝ} (speed : PSCSpeedSplit F)
    (inside surface : Set (EuclideanSpace ℝ (Fin 2))) (hsurface : surface.Nonempty) where
  inside_open : IsOpen inside
  surface_boundary : surface = frontier inside
  state : ℕ → TwoDimensionalUpwindState
  initial : ∀ j k, c.toPSCPlanarConfig.inDomain j k →
    (state 0).values j k =
      pscSquaredDistanceInitial inside surface hsurface (c.toPSCPlanarConfig.point j k)
  update : ∀ n : ℕ, Nonempty (PSCPlanarPassiveAdvectionUpdate c order speed
    ((n : ℝ) * c.dt) (state n) (state (n + 1)))

end OsherSethian1988
