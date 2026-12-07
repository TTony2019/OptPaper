import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_4
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_5

/-!
# Dimension-by-dimension ENO and second-order Runge--Kutta

The concrete spatial operator below is (3.12), using the scaled differences
already supplied by `algo_5`. Both printed choices of m are retained: the
smaller-magnitude argument, with the first argument chosen on a tie, and
its modification setting m to zero when the arguments have opposite signs.
The latter is the choice used in the paper's next section.

For higher spatial orders, coordinate slices reuse the actual adaptive
one-dimensional reconstruction from `algo_4`. The two-dimensional example
is the explicit instance supplied in the item; no additional N-dimensional
stencil or higher-order time integrator is invented. The RK formulas apply
to either the explicit second-order operator or the reconstructed operator.

State and positive mesh/time increments reuse the structures in `algo_5`.
The update relation records both the intermediate and final states.
The continuous-time equation is an interface for trajectories satisfying
it, not an existence assertion.

Source limitations: neither a numerical factor for the 'slightly reduced'
CFL restriction nor a quantified definition of 'desirable properties',
'smoother', or essential nonoscillation is supplied. No arbitrary predicate
or unsupported stability/accuracy theorem substitutes for those claims.
Dependency reconstruction/accuracy obligations are not certified here.
-/

noncomputable section

namespace OsherSethian1988

/-- The two limiter definitions explicitly allowed by the paper. -/
inductive ENOLimiterChoice where
  | smallerMagnitude
  | zeroOnOppositeSigns

/-- m[x,y], including the first-argument tie convention and optional xy<0 cutoff. -/
def enoLimiter (choice : ENOLimiterChoice) (x y : ℝ) : ℝ :=
  match choice with
  | .smallerMagnitude => if |x| ≤ |y| then x else y
  | .zeroOnOppositeSigns =>
      if x * y < 0 then 0 else if |x| ≤ |y| then x else y

/-- Spatial/time increments and the choice of limiter for (3.12). -/
structure ENORungeKuttaConfig extends TwoDimensionalUpwindConfig where
  limiter : ENOLimiterChoice

/-- Reconstructed backward x-slope in (3.12).
The mixed difference D_x^- D_x^+ is evaluated at j-1. -/
def enoSecondOrderXMinus (c : ENORungeKuttaConfig) (u : GridFunction)
    (j k : ℤ) : ℝ :=
  forwardDiffX c.dx u (j - 1) k + (c.dx / 2) * enoLimiter c.limiter
    (forwardDiffX c.dx (forwardDiffX c.dx u) (j - 1) k)
    (forwardDiffX c.dx (fun a b => forwardDiffX c.dx u (a - 1) b) (j - 1) k)

/-- Reconstructed forward x-slope in (3.12). -/
def enoSecondOrderXPlus (c : ENORungeKuttaConfig) (u : GridFunction)
    (j k : ℤ) : ℝ :=
  forwardDiffX c.dx u j k - (c.dx / 2) * enoLimiter c.limiter
    (forwardDiffX c.dx (forwardDiffX c.dx u) j k)
    (forwardDiffX c.dx (fun a b => forwardDiffX c.dx u (a - 1) b) j k)

/-- Reconstructed backward y-slope in (3.12). -/
def enoSecondOrderYMinus (c : ENORungeKuttaConfig) (u : GridFunction)
    (j k : ℤ) : ℝ :=
  forwardDiffY c.dy u j (k - 1) + (c.dy / 2) * enoLimiter c.limiter
    (forwardDiffY c.dy (forwardDiffY c.dy u) j (k - 1))
    (forwardDiffY c.dy (fun a b => forwardDiffY c.dy u a (b - 1)) j (k - 1))

/-- Reconstructed forward y-slope in (3.12). -/
def enoSecondOrderYPlus (c : ENORungeKuttaConfig) (u : GridFunction)
    (j k : ℤ) : ℝ :=
  forwardDiffY c.dy u j k - (c.dy / 2) * enoLimiter c.limiter
    (forwardDiffY c.dy (forwardDiffY c.dy u) j k)
    (forwardDiffY c.dy (fun a b => forwardDiffY c.dy u a (b - 1)) j k)

/-- L[Psi,j,k] from (3.12); the evolution has right side -L. -/
def enoSecondOrderOperator (c : ENORungeKuttaConfig)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (s : TwoDimensionalUpwindState) : GridFunction :=
  fun j k => g (enoSecondOrderXMinus c s.values j k)
    (enoSecondOrderXPlus c s.values j k)
    (enoSecondOrderYMinus c s.values j k)
    (enoSecondOrderYPlus c s.values j k)

/-- Data for applying the dependency's arbitrary-order ENO reconstruction
separately along each coordinate. -/
structure HigherOrderENO2DConfig extends ENORungeKuttaConfig where
  originX : ℝ
  originY : ℝ
  order : ℕ
  order_pos : 1 ≤ order
  leftOnTie : Bool

/-- The one-dimensional reconstruction configuration for an x-slice. -/
def HigherOrderENO2DConfig.xConfig (c : HigherOrderENO2DConfig) : ENOConfig where
  origin := c.originX
  dx := c.dx
  dt := c.dt
  order := c.order
  dx_pos := c.dx_pos
  dt_pos := c.dt_pos
  order_pos := c.order_pos
  leftOnTie := c.leftOnTie

/-- The one-dimensional reconstruction configuration for a y-slice. -/
def HigherOrderENO2DConfig.yConfig (c : HigherOrderENO2DConfig) : ENOConfig where
  origin := c.originY
  dx := c.dy
  dt := c.dt
  order := c.order
  dx_pos := c.dy_pos
  dt_pos := c.dt_pos
  order_pos := c.order_pos
  leftOnTie := c.leftOnTie

/-- Dimension-by-dimension higher-order ENO operator, using the actual
left/right polynomial derivatives of `algo_4` on each coordinate slice. -/
def enoReconstructedOperator2D (c : HigherOrderENO2DConfig)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (s : TwoDimensionalUpwindState) : GridFunction :=
  fun j k =>
    let xSlice : ConservationGridState := { values := fun a => s.values a k }
    let ySlice : ConservationGridState := { values := fun b => s.values j b }
    g (enoLeftSlope c.xConfig xSlice j) (enoRightSlope c.xConfig xSlice j)
      (enoLeftSlope c.yConfig ySlice k) (enoRightSlope c.yConfig ySlice k)

/-- A trajectory satisfying the spatially discrete, temporally continuous
system d_t Psi_jk = -L[Psi,j,k], with its prescribed initial data. -/
structure ENO2DSemidiscreteEvolution
    (L : TwoDimensionalUpwindState → GridFunction)
    (initial : TwoDimensionalUpwindState) where
  state : ℝ → TwoDimensionalUpwindState
  initial_value : state 0 = initial
  equation : ∀ t : ℝ, 0 < t → ∀ j k : ℤ,
    HasDerivAt (fun tau => (state tau).values j k) (-L (state t) j k) t

/-- First RK stage: PsiBar = Psi - dt L[Psi]. -/
def enoRungeKuttaStage (c : ENORungeKuttaConfig)
    (L : TwoDimensionalUpwindState → GridFunction)
    (s : TwoDimensionalUpwindState) : TwoDimensionalUpwindState where
  values j k := s.values j k - c.dt * L s j k

/-- Second-order RK step, evaluating L on the whole intermediate grid. -/
def enoRungeKuttaStep (c : ENORungeKuttaConfig)
    (L : TwoDimensionalUpwindState → GridFunction)
    (s : TwoDimensionalUpwindState) : TwoDimensionalUpwindState :=
  let stage := enoRungeKuttaStage c L s
  { values := fun j k => (1 / 2 : ℝ) * s.values j k +
      (1 / 2 : ℝ) * stage.values j k - (c.dt / 2) * L stage j k }

/-- Both equations of the displayed algorithm, with an explicit stored stage. -/
structure ENORungeKuttaUpdate (c : ENORungeKuttaConfig)
    (L : TwoDimensionalUpwindState → GridFunction)
    (current stage next : TwoDimensionalUpwindState) : Prop where
  stage_equation : stage = enoRungeKuttaStage c L current
  next_equation : ∀ j k, next.values j k =
    (1 / 2 : ℝ) * current.values j k + (1 / 2 : ℝ) * stage.values j k -
      (c.dt / 2) * L stage j k

/-- Iterates and stored intermediate states of the RK algorithm. -/
structure ENORungeKuttaEvolution (c : ENORungeKuttaConfig)
    (L : TwoDimensionalUpwindState → GridFunction)
    (initial : TwoDimensionalUpwindState) where
  state : ℕ → TwoDimensionalUpwindState
  stage : ℕ → TwoDimensionalUpwindState
  initial_value : state 0 = initial
  update : ∀ n, ENORungeKuttaUpdate c L (state n) (stage n) (state (n + 1))

/-- Fully discrete second-order-in-space RK scheme from (3.12). -/
def enoSecondOrderRungeKuttaStep (c : ENORungeKuttaConfig)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (s : TwoDimensionalUpwindState) :
    TwoDimensionalUpwindState :=
  enoRungeKuttaStep c (enoSecondOrderOperator c g) s

/-- The same RK time integrator with higher-order coordinate reconstructions. -/
def enoHigherOrderRungeKuttaStep (c : HigherOrderENO2DConfig)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ) (s : TwoDimensionalUpwindState) :
    TwoDimensionalUpwindState :=
  enoRungeKuttaStep c.toENORungeKuttaConfig (enoReconstructedOperator2D c g) s

end OsherSethian1988
