import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_8
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_6

/-!
# General-speed PSC splitting and treatment of exceptional points

This is a partial algorithm interface, not a stability or existence theorem.
The speed split and initial datum are dimension independent. The concrete
spatial stencil below is for planar level sets, using the signed curvature
of `def_6`; it does not silently select a curvature in other dimensions.
The PDE interface accepts the selected curvature value, as does `def_7`.

Source gaps retained explicitly:
* No numerical parabolic CFL bound, linearization, or norm for the claimed
  linear stability is supplied. No stability claim is encoded here.
* An arbitrary F1 with F1(0)=0 need not have a finite critical-point limit.
  Exceptional values are supplied only with actual spherical-model limit
  witnesses. No zero-denominator convention is used for the numerical RHS.
  The source prints the vector F1(K) gradient psi, whereas (3.14) needs the
  scalar -F1(K) H(gradient psi). These are recorded as distinct limits;
  neither their existence nor an implication between them is asserted.
* The exact collapsing-sphere solution, its initial radius/profile, and
  the curvature choice in general dimension are not specified. The boundary
  interface records a supplied exact radial solution of the planar equation,
  rather than inventing a universal radius law for arbitrary F1.
* The far-field convection prescription presupposes outgoing characteristics.
  The one-sided ENO replacements are explicit below. There is no assertion
  that an arbitrary truncated domain or arbitrary sign of F0 has outflow.
* General-dimensional stencils, a quantitative spherical approximation at
  critical/boundary points, and their existence remain source obligations.
  The planar update relation below is conditional on the exceptional and
  boundary data; it does not claim these data always exist.
-/

noncomputable section

open scoped Topology

namespace OsherSethian1988

/-- The stipulated decomposition F(K) = F0 + F1(K). -/
structure PSCSpeedSplit (F : ℝ → ℝ) where
  constant : ℝ
  remainder : ℝ → ℝ
  decomposition : ∀ K, F K = constant + remainder K
  remainder_zero : remainder 0 = 0

/-- The split-product prerequisite: substitution of the speed decomposition
followed by distributivity, independent of any PDE regularity. -/
lemma psc_speed_split_product {F : ℝ → ℝ} (speed : PSCSpeedSplit F)
    (K b : ℝ) :
    F K * b = speed.constant * b + speed.remainder K * b := by
  rw [speed.decomposition K, add_mul]

/-- Classical (3.13), with the selected curvature supplied explicitly.
This does not identify an unrelated scalar field with geometric curvature. -/
structure PSCGeneralCurvatureEquationAt {N : ℕ}
    (formulation : PSCFormulation) (F : ℝ → ℝ)
    (psi : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) (K : ℝ) : Prop where
  spatial_smooth : ContDiffAt ℝ 2 (psi t) x
  time_differentiable : DifferentiableAt ℝ (fun tau => psi tau x) t
  equation : deriv (fun tau => psi tau x) t +
    F K * formulation.hamiltonian (gradient (psi t) x) = 0

/-- The scalar equation (3.14), with the same derivatives and curvature. -/
def PSCSplitEquationAt {N : ℕ} (formulation : PSCFormulation)
    {F : ℝ → ℝ} (speed : PSCSpeedSplit F)
    (psi : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) (K : ℝ) : Prop :=
  deriv (fun tau => psi tau x) t +
    speed.constant * formulation.hamiltonian (gradient (psi t) x) =
      -speed.remainder K * formulation.hamiltonian (gradient (psi t) x)

/-- Algebraic splitting of (3.13), without any stability assertion. -/
theorem psc_general_equation_split {N : ℕ} (formulation : PSCFormulation)
    {F : ℝ → ℝ} (speed : PSCSpeedSplit F)
    (psi : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin N)) (K : ℝ)
    (h : PSCGeneralCurvatureEquationAt formulation F psi t x K) :
    PSCSplitEquationAt formulation speed psi t x K := by
  have heq := h.equation
  rw [psc_speed_split_product speed K] at heq
  unfold PSCSplitEquationAt
  linarith only [heq]

/-- Squared distance to the initial surface, positive inside and negative
outside. The boundary has distance zero, so either branch gives level one.
`surface` is the initial surface, not the whole enclosed region. -/
def pscSquaredDistanceInitial {N : ℕ}
    (inside surface : Set (EuclideanSpace ℝ (Fin N)))
    (hsurface : surface.Nonempty) (x : EuclideanSpace ℝ (Fin N)) : ℝ := by
  classical
  exact if x ∈ inside then 1 + (distanceToSet x surface hsurface) ^ 2
    else 1 - (distanceToSet x surface hsurface) ^ 2

/-- Positive mesh and time increments, ENO choice, physical grid origin,
and a finite rectangular computational domain. -/
structure PSCPlanarConfig extends ENORungeKuttaConfig where
  originX : ℝ
  originY : ℝ
  left : ℤ
  right : ℤ
  bottom : ℤ
  top : ℤ
  horizontal_nontrivial : left < right
  vertical_nontrivial : bottom < top

def PSCPlanarConfig.point (c : PSCPlanarConfig) (j k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[c.originX + (j : ℝ) * c.dx, c.originY + (k : ℝ) * c.dy]

def PSCPlanarConfig.inDomain (c : PSCPlanarConfig) (j k : ℤ) : Prop :=
  c.left ≤ j ∧ j ≤ c.right ∧ c.bottom ≤ k ∧ k ≤ c.top

def PSCPlanarConfig.onBoundary (c : PSCPlanarConfig) (j k : ℤ) : Prop :=
  c.inDomain j k ∧ (j = c.left ∨ j = c.right ∨ k = c.bottom ∨ k = c.top)

def pscCentralX (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  (u (j + 1) k - u (j - 1) k) / (2 * c.dx)

def pscCentralY (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  (u j (k + 1) - u j (k - 1)) / (2 * c.dy)

def pscCentralXX (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  (u (j + 1) k - 2 * u j k + u (j - 1) k) / c.dx ^ 2

def pscCentralYY (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  (u j (k + 1) - 2 * u j k + u j (k - 1)) / c.dy ^ 2

def pscCentralXY (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  (u (j + 1) (k + 1) - u (j + 1) (k - 1) -
    u (j - 1) (k + 1) + u (j - 1) (k - 1)) / (4 * c.dx * c.dy)

/-- The single gradient stencil shared by curvature and the RHS Hamiltonian. -/
def pscCentralGradient (c : PSCPlanarConfig) (u : GridFunction)
    (j k : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[pscCentralX c u j k, pscCentralY c u j k]

/-- Central-difference substitution into the signed formula of `def_6`.
Only the nonzero-gradient branch of `PSCPlanarRHSValues` uses this quotient. -/
def pscCentralCurvature (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  let px := pscCentralX c u j k
  let py := pscCentralY c u j k
  show ℝ from -(pscCentralXX c u j k * py ^ 2 - 2 * pscCentralXY c u j k * px * py +
    pscCentralYY c u j k * px ^ 2) / Real.rpow (px ^ 2 + py ^ 2) (3 / 2 : ℝ)

def pscRegularCentralRHS (c : PSCPlanarConfig) (F1 : ℝ → ℝ)
    (u : GridFunction) (j k : ℤ) : ℝ :=
  -F1 (pscCentralCurvature c u j k) *
    PSCFormulation.levelSet.hamiltonian (pscCentralGradient c u j k)

/-- Continuous signed curvature reuses `levelSetCurvature` exactly. -/
def pscPlanarContinuousCurvature (phi : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  levelSetCurvature (fun q _ => phi !₂[q.1, q.2]) (x 0, x 1) 0

/-- A spherical local model matching the grid near a critical point, with
the limits needed for the paper's prescription. This is supplied data,
not a theorem that arbitrary initial data or arbitrary F1 admit such limits. -/
structure PSCPlanarCriticalModel (c : PSCPlanarConfig) (F1 : ℝ → ℝ)
    (u : GridFunction) (j k : ℤ) (value : ℝ) where
  phi : EuclideanSpace ℝ (Fin 2) → ℝ
  profile : ℝ → ℝ
  radius : ℝ
  radius_pos : 0 < radius
  radial : ∀ x, ‖x - c.point j k‖ < radius →
    phi x = profile ‖x - c.point j k‖
  sampled : ∀ a b, ‖c.point a b - c.point j k‖ < radius →
    phi (c.point a b) = u a b
  smooth : ContDiffOn ℝ 2 phi {x | ‖x - c.point j k‖ < radius}
  critical : gradient phi (c.point j k) = 0
  regular_near : ∀ x, 0 < ‖x - c.point j k‖ →
    ‖x - c.point j k‖ < radius → gradient phi x ≠ 0
  vectorValue : EuclideanSpace ℝ (Fin 2)
  vector_limit : Filter.Tendsto
    (fun x => F1 (pscPlanarContinuousCurvature phi x) • gradient phi x)
    (nhdsWithin (c.point j k) {x | x ≠ c.point j k}) (𝓝 vectorValue)
  scalar_limit : Filter.Tendsto
    (fun x => -F1 (pscPlanarContinuousCurvature phi x) *
      PSCFormulation.levelSet.hamiltonian (gradient phi x))
    (nhdsWithin (c.point j k) {x | x ≠ c.point j k}) (𝓝 value)

/-- Supplied exact radial level-set solution for the planar far field.
For decreasing radial profiles K=1/r. The equation is precisely the
curvature-only PDE away from the center, not an invented radius formula.
This interface is used at the boundary only when F0=0. -/
structure PSCPlanarSphereBoundary (c : PSCPlanarConfig) (F1 : ℝ → ℝ)
    (u : GridFunction) (t : ℝ) (rhs : GridFunction) where
  center : EuclideanSpace ℝ (Fin 2)
  profile : ℝ → ℝ → ℝ
  radial_differentiable : ∀ tau r, 0 < r → DifferentiableAt ℝ (profile tau) r
  time_differentiable : ∀ tau r, 0 < r →
    DifferentiableAt ℝ (fun s => profile s r) tau
  decreasing : ∀ tau r, 0 < r → deriv (profile tau) r < 0
  exact_equation : ∀ tau r, 0 < r →
    deriv (fun s => profile s r) tau = F1 (1 / r) * |deriv (profile tau) r|
  boundary_away : ∀ j k, c.onBoundary j k → 0 < ‖c.point j k - center‖
  boundary_values : ∀ j k, c.onBoundary j k →
    u j k = profile t ‖c.point j k - center‖
  boundary_rhs : ∀ j k, c.onBoundary j k →
    rhs j k = deriv (fun tau => profile tau ‖c.point j k - center‖) t

/-- Central curvature values, with certified critical-point substitution and
the exact spherical boundary prescription for pure curvature motion. -/
structure PSCPlanarRHSValues (c : PSCPlanarConfig) {F : ℝ → ℝ}
    (speed : PSCSpeedSplit F) (u : GridFunction) (t : ℝ) where
  values : GridFunction
  regular : ∀ j k, c.inDomain j k →
    (¬c.onBoundary j k ∨ speed.constant ≠ 0) → pscCentralGradient c u j k ≠ 0 →
    values j k = pscRegularCentralRHS c speed.remainder u j k
  critical : ∀ j k, c.inDomain j k →
    (¬c.onBoundary j k ∨ speed.constant ≠ 0) → pscCentralGradient c u j k = 0 →
    Nonempty (PSCPlanarCriticalModel c speed.remainder u j k (values j k))
  pure_curvature_boundary : speed.constant = 0 →
    Nonempty (PSCPlanarSphereBoundary c speed.remainder u t values)

/-- At the right far field use D_x^- D_x^- instead of m; the other three
faces use the corresponding inward second difference. This only specifies
the source's ENO replacement, conditional on outgoing convection. -/
def pscFarFieldXMinus (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  if j = c.right then forwardDiffX c.dx u (j - 1) k + (c.dx / 2) *
    forwardDiffX c.dx (fun a b => forwardDiffX c.dx u (a - 1) b) (j - 1) k
  else enoSecondOrderXMinus c.toENORungeKuttaConfig u j k

def pscFarFieldXPlus (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  if j = c.left then forwardDiffX c.dx u j k - (c.dx / 2) *
    forwardDiffX c.dx (forwardDiffX c.dx u) j k
  else enoSecondOrderXPlus c.toENORungeKuttaConfig u j k

def pscFarFieldYMinus (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  if k = c.top then forwardDiffY c.dy u j (k - 1) + (c.dy / 2) *
    forwardDiffY c.dy (fun a b => forwardDiffY c.dy u a (b - 1)) j (k - 1)
  else enoSecondOrderYMinus c.toENORungeKuttaConfig u j k

def pscFarFieldYPlus (c : PSCPlanarConfig) (u : GridFunction) (j k : ℤ) : ℝ :=
  if k = c.bottom then forwardDiffY c.dy u j k - (c.dy / 2) *
    forwardDiffY c.dy (forwardDiffY c.dy u) j k
  else enoSecondOrderYPlus c.toENORungeKuttaConfig u j k

inductive PSCSpatialOrder where
  | first
  | secondENO

/-- HJ upwind approximation of F0 H. Negative F0 reverses which pair of
slopes is upwind. F0=0 returns zero without consulting any convection stencil. -/
def pscPlanarConvection (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    (F0 : ℝ) (u : GridFunction) (j k : ℤ) : ℝ :=
  if F0 = 0 then 0 else
  let aL := match order with
    | .first => forwardDiffX c.dx u (j - 1) k
    | .secondENO => pscFarFieldXMinus c u j k
  let aR := match order with
    | .first => forwardDiffX c.dx u j k
    | .secondENO => pscFarFieldXPlus c u j k
  let bL := match order with
    | .first => forwardDiffY c.dy u j (k - 1)
    | .secondENO => pscFarFieldYMinus c u j k
  let bR := match order with
    | .first => forwardDiffY c.dy u j k
    | .secondENO => pscFarFieldYPlus c u j k
  let g := hjUpwindFlux2D (fun a b => -Real.sqrt (a + b))
  if 0 < F0 then F0 * g aL aR bL bR else F0 * g aR aL bR bL

/-- L=F0 H_upwind - RHS_central, with no central gradient reused on the left. -/
def pscPlanarOperator (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    (F0 : ℝ) (rhs : GridFunction) (s : TwoDimensionalUpwindState) : GridFunction :=
  fun j k => pscPlanarConvection c order F0 s.values j k - rhs j k

/-- Forward Euler implementation of the split spatial equation. -/
def pscPlanarEulerStep (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    (F0 : ℝ) (rhs : GridFunction) (s : TwoDimensionalUpwindState) :
    TwoDimensionalUpwindState :=
  enoRungeKuttaStage c.toENORungeKuttaConfig (pscPlanarOperator c order F0 rhs) s

/-- RK2, with the curvature RHS evaluated independently at each stage. -/
def pscPlanarRKStep (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    (F0 : ℝ) (rhs stageRhs : GridFunction) (s : TwoDimensionalUpwindState) :
    TwoDimensionalUpwindState :=
  let stage := pscPlanarEulerStep c order F0 rhs s
  { values := fun j k => (1 / 2 : ℝ) * s.values j k + (1 / 2 : ℝ) * stage.values j k -
      (c.dt / 2) * pscPlanarOperator c order F0 stageRhs stage j k }

/-- A forward Euler update with actual exceptional/boundary witnesses. -/
structure PSCPlanarEulerUpdate (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    {F : ℝ → ℝ} (speed : PSCSpeedSplit F) (t : ℝ)
    (current next : TwoDimensionalUpwindState) where
  rhs : PSCPlanarRHSValues c speed current.values t
  equation : ∀ j k, c.inDomain j k → next.values j k =
    (pscPlanarEulerStep c order speed.constant rhs.values current).values j k

/-- RK2 relation certifying both spatial evaluations, including the stage. -/
structure PSCPlanarRKUpdate (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    {F : ℝ → ℝ} (speed : PSCSpeedSplit F) (t : ℝ)
    (current stage next : TwoDimensionalUpwindState) where
  rhs : PSCPlanarRHSValues c speed current.values t
  stage_equation : stage = pscPlanarEulerStep c order speed.constant rhs.values current
  stageRhs : PSCPlanarRHSValues c speed stage.values (t + c.dt)
  next_equation : ∀ j k, c.inDomain j k → next.values j k =
    (pscPlanarRKStep c order speed.constant rhs.values stageRhs.values current).values j k

/-- Iteration and the source's level-surface initialization on the mesh. -/
structure PSCPlanarEvolution (c : PSCPlanarConfig) (order : PSCSpatialOrder)
    {F : ℝ → ℝ} (speed : PSCSpeedSplit F)
    (inside surface : Set (EuclideanSpace ℝ (Fin 2))) (hsurface : surface.Nonempty) where
  inside_open : IsOpen inside
  surface_boundary : surface = frontier inside
  state : ℕ → TwoDimensionalUpwindState
  initial : ∀ j k, c.inDomain j k →
    (state 0).values j k = pscSquaredDistanceInitial inside surface hsurface (c.point j k)
  update : ∀ n : ℕ, Nonempty (PSCPlanarEulerUpdate c order speed ((n : ℝ) * c.dt)
    (state n) (state (n + 1)))

/-- Symmetric extension at each endpoint for the one-dimensional graph case.
Initial data are differentiable at every point of the closed initial interval;
the endpoint derivative hypotheses from the source are also explicit. -/
structure PSCGraphSymmetricBoundary (psi0 : ℝ → ℝ) (x1 x2 : ℝ)
    (psi : ℝ → ℝ → ℝ) : Prop where
  ordered : x1 < x2
  initial_differentiable : ∀ x ∈ Set.Icc x1 x2, DifferentiableAt ℝ psi0 x
  initial : ∀ x ∈ Set.Icc x1 x2, psi 0 x = psi0 x
  stationary_left : HasDerivAt psi0 0 x1
  stationary_right : HasDerivAt psi0 0 x2
  reflect_left : ∀ t h, 0 ≤ t → psi t (x1 - h) = psi t (x1 + h)
  reflect_right : ∀ t h, 0 ≤ t → psi t (x2 + h) = psi t (x2 - h)

end OsherSethian1988
