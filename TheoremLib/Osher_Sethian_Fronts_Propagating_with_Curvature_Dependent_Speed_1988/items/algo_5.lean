import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_8
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_3
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_prop_1
import Mathlib.Data.Real.Sign

/-!
# Two-dimensional first-order upwind schemes

This is a restricted statement of the two-dimensional HJ construction.
Equation (3.11) gives an explicit Hamiltonian and iteration. The scaled
differences of `ext_prop_1` implement the two-dimensional stencil; the one-dimensional flux of `algo_3` implements
each coordinate's squared upwind slope.

The literal (3.9)--(3.10) are recorded as evaluation relations using attained
extrema on the printed half-open intervals. No existence of those extrema,
diagonal convention, or total Godunov Hamiltonian is asserted. When the two
slopes coincide the interval is empty. Even with distinct slopes, a continuous
Hamiltonian need not attain the required extremum there.

There is also a sign conflict independent of half-open endpoints: if one
temporarily closes the intervals, `H(u,v) = -u-v`, x-slopes `0,1`, and y-slopes
`0,1` give the value `-1` under the printed inner minimum / outer maximum.
The asserted negative-partial-derivative upwind value is instead `-2`.
Consequently the four general Godunov upwind claims, operator-order
independence, and its monotonicity claim are unresolved source obligations,
not theorems asserted here. Changing the outer maximum to a minimum would
be a statement correction, and would not itself fix the empty intervals.

Both CFL expressions are retained pointwise below with genuine partial
derivative witnesses. The HJ expression is printed with `dx/dt` and `dy/dt`,
whereas `algo_3` uses `dt/dx`. The printed condition permits arbitrarily large
time steps for bounded partial derivatives, and cannot in general ensure
order preservation of this explicit update. Its monotonicity assertion needs
source clarification; it is not replaced by the reciprocal inequality.

The source supplies formulas in two dimensions. Its introductory statement
about arbitrary space dimension supplies no additional stencil here.
The explicit HJ formula, consistency, and four same-sign selection identities
are proved below. No convergence assertion is made here.
-/

noncomputable section

namespace OsherSethian1988

/-- Positive uniform space and time increments. -/
structure TwoDimensionalUpwindConfig where
  dx : ℝ
  dy : ℝ
  dt : ℝ
  dx_pos : 0 < dx
  dy_pos : 0 < dy
  dt_pos : 0 < dt

/-- A potential on the two-dimensional integer grid. -/
structure TwoDimensionalUpwindState where
  values : GridFunction

/-- First-order Hamilton--Jacobi iteration with four neighboring slopes.
Backward differences are forward differences evaluated one cell earlier. -/
def twoDimensionalUpwindStep (c : TwoDimensionalUpwindConfig)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (s : TwoDimensionalUpwindState) : TwoDimensionalUpwindState where
  values j k := s.values j k - c.dt *
    g (forwardDiffX c.dx s.values (j - 1) k)
      (forwardDiffX c.dx s.values j k)
      (forwardDiffY c.dy s.values j (k - 1))
      (forwardDiffY c.dy s.values j k)

/-- The x-sign in (3.10), computed from `D_x^+ D_x^- Psi`. -/
def godunovSignX (c : TwoDimensionalUpwindConfig)
    (s : TwoDimensionalUpwindState) (j k : ℤ) : ℝ :=
  Real.sign (forwardDiffX c.dx
    (fun a b => forwardDiffX c.dx s.values (a - 1) b) j k)

/-- The y-sign in (3.9), computed from `D_y^+ D_y^- Psi`. -/
def godunovSignY (c : TwoDimensionalUpwindConfig)
    (s : TwoDimensionalUpwindState) (j k : ℤ) : ℝ :=
  Real.sign (forwardDiffY c.dy
    (fun a b => forwardDiffY c.dy s.values a (b - 1)) j k)

/-- Literal evaluation of (3.9), when its minimum exists.
`chiY` is supplied by `godunovSignY` in the grid evaluation below. -/
def GodunovYValue (H : ℝ → ℝ → ℝ) (chiY bL bR u value : ℝ) : Prop :=
  ∃ m : ℝ,
    IsLeast ((fun v => chiY * H u v) '' Set.Ico (min bL bR) (max bL bR)) m ∧
      value = chiY * m

/-- Literal evaluation of the nested (3.9)--(3.10), as a partial relation.
Inner minima are required for every slope used by the outer maximum. -/
def GodunovXYValue (H : ℝ → ℝ → ℝ)
    (chiX chiY aL aR bL bR value : ℝ) : Prop :=
  ∃ inner : ℝ → ℝ,
    (∀ u ∈ Set.Ico (min aL aR) (max aL aR),
      GodunovYValue H chiY bL bR u (inner u)) ∧
    ∃ m : ℝ,
      IsGreatest ((fun u => chiX * inner u) ''
        Set.Ico (min aL aR) (max aL aR)) m ∧
      value = chiX * m

/-- The printed Godunov update, conditional on actual evaluations at each
grid point. The structure does not assume or assert that such states exist. -/
structure TwoDimensionalGodunovUpdate (H : ℝ → ℝ → ℝ)
    (c : TwoDimensionalUpwindConfig)
    (current next : TwoDimensionalUpwindState) : Prop where
  equation : ∀ j k, ∃ value : ℝ,
    GodunovXYValue H (godunovSignX c current j k) (godunovSignY c current j k)
      (forwardDiffX c.dx current.values (j - 1) k)
      (forwardDiffX c.dx current.values j k)
      (forwardDiffY c.dy current.values j (k - 1))
      (forwardDiffY c.dy current.values j k) value ∧
    next.values j k = current.values j k - c.dt * value

/-- Special-case data: `H(u,v) = f(u^2,v^2)` with `f` non-increasing
in each argument, as stipulated in the item. -/
structure SquaredHJConfig (f : ℝ → ℝ → ℝ) extends TwoDimensionalUpwindConfig where
  antitone_first : ∀ b, Antitone (fun a => f a b)
  antitone_second : ∀ a, Antitone (f a)

/-- Equation (3.11), reusing (3.7) once in each coordinate. -/
def hjUpwindFlux2D (f : ℝ → ℝ → ℝ) (aL aR bL bR : ℝ) : ℝ :=
  hjUpwindFlux (fun a => hjUpwindFlux (f a) bL bR) aL aR

/-- The explicit squared-slope formula (3.11) for the nested HJ flux.
This algebraic identity requires no monotonicity or mesh hypotheses. -/
lemma hjUpwindFlux2D_eq (f : ℝ → ℝ → ℝ) (aL aR bL bR : ℝ) :
    hjUpwindFlux2D f aL aR bL bR =
      f ((min aL 0) ^ 2 + (max aR 0) ^ 2)
        ((min bL 0) ^ 2 + (max bR 0) ^ 2) := by
  rfl

/-- The explicit potential step using (3.11). -/
def squaredHJStep {f : ℝ → ℝ → ℝ} (c : SquaredHJConfig f)
    (s : TwoDimensionalUpwindState) : TwoDimensionalUpwindState :=
  twoDimensionalUpwindStep c.toTwoDimensionalUpwindConfig (hjUpwindFlux2D f) s

/-- Successive states of the special HJ scheme. -/
structure SquaredHJUpdate {f : ℝ → ℝ → ℝ} (c : SquaredHJConfig f)
    (current next : TwoDimensionalUpwindState) : Prop where
  equation : ∀ j k, next.values j k = (squaredHJStep c current).values j k

/-- Repeated special HJ steps with prescribed initial data. -/
structure SquaredHJEvolution {f : ℝ → ℝ → ℝ} (c : SquaredHJConfig f)
    (initial : TwoDimensionalUpwindState) where
  state : ℕ → TwoDimensionalUpwindState
  initial_value : state 0 = initial
  update : ∀ n, SquaredHJUpdate c (state n) (state (n + 1))

/-- The printed Godunov CFL bound at a slope pair, with the partial
derivatives required to exist. No unspecified slope range is supplied. -/
structure GodunovCFLAt (c : TwoDimensionalUpwindConfig)
    (H : ℝ → ℝ → ℝ) (u v : ℝ) : Prop where
  partial_x : HasDerivAt (fun w => H w v) (deriv (fun w => H w v) u) u
  partial_y : HasDerivAt (H u) (deriv (H u) v) v
  bound : (c.dt / c.dx) * |deriv (fun w => H w v) u| +
    (c.dt / c.dy) * |deriv (H u) v| ≤ 1

/-- The literal HJ CFL expression in the item, including its reciprocal
mesh ratios. It is recorded separately from any monotonicity conclusion. -/
structure HJPrintedCFLAt (c : TwoDimensionalUpwindConfig)
    (f : ℝ → ℝ → ℝ) (u v : ℝ) : Prop where
  partial_x : HasDerivAt (fun w => f (w ^ 2) (v ^ 2))
    (deriv (fun w => f (w ^ 2) (v ^ 2)) u) u
  partial_y : HasDerivAt (fun w => f (u ^ 2) (w ^ 2))
    (deriv (fun w => f (u ^ 2) (w ^ 2)) v) v
  bound : 2 * ((c.dx / c.dt) * |deriv (fun w => f (w ^ 2) (v ^ 2)) u| +
    (c.dy / c.dt) * |deriv (fun w => f (u ^ 2) (w ^ 2)) v|) ≤ 1

/-- Consistency of the special numerical Hamiltonian with `H(u,v)`. -/
theorem hjUpwindFlux2D_consistent {f : ℝ → ℝ → ℝ}
    (_c : SquaredHJConfig f) (u v : ℝ) :
    hjUpwindFlux2D f u u v v = f (u ^ 2) (v ^ 2) := by
  rw [hjUpwindFlux2D, hjUpwindFlux_consistent, hjUpwindFlux_consistent]

/-- Both coordinate slope pairs nonpositive: use both backward slopes. -/
theorem hjUpwindFlux2D_of_nonpos_nonpos {f : ℝ → ℝ → ℝ}
    (_c : SquaredHJConfig f) (aL aR bL bR : ℝ)
    (haL : aL ≤ 0) (haR : aR ≤ 0) (hbL : bL ≤ 0) (hbR : bR ≤ 0) :
    hjUpwindFlux2D f aL aR bL bR = f (aL ^ 2) (bL ^ 2) := by
  rw [hjUpwindFlux2D, hjUpwindFlux_of_nonpos _ _ _ haL haR,
    hjUpwindFlux_of_nonpos _ _ _ hbL hbR]

/-- Negative x-slopes and positive y-slopes select backward x, forward y. -/
theorem hjUpwindFlux2D_of_nonpos_nonneg {f : ℝ → ℝ → ℝ}
    (_c : SquaredHJConfig f) (aL aR bL bR : ℝ)
    (haL : aL ≤ 0) (haR : aR ≤ 0) (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) :
    hjUpwindFlux2D f aL aR bL bR = f (aL ^ 2) (bR ^ 2) := by
  rw [hjUpwindFlux2D, hjUpwindFlux_of_nonpos _ _ _ haL haR,
    hjUpwindFlux_of_nonneg _ _ _ hbL hbR]

/-- Positive x-slopes and negative y-slopes select forward x, backward y. -/
theorem hjUpwindFlux2D_of_nonneg_nonpos {f : ℝ → ℝ → ℝ}
    (_c : SquaredHJConfig f) (aL aR bL bR : ℝ)
    (haL : 0 ≤ aL) (haR : 0 ≤ aR) (hbL : bL ≤ 0) (hbR : bR ≤ 0) :
    hjUpwindFlux2D f aL aR bL bR = f (aR ^ 2) (bL ^ 2) := by
  rw [hjUpwindFlux2D, hjUpwindFlux_of_nonneg _ _ _ haL haR,
    hjUpwindFlux_of_nonpos _ _ _ hbL hbR]

/-- Both coordinate slope pairs nonnegative: use both forward slopes. -/
theorem hjUpwindFlux2D_of_nonneg_nonneg {f : ℝ → ℝ → ℝ}
    (_c : SquaredHJConfig f) (aL aR bL bR : ℝ)
    (haL : 0 ≤ aL) (haR : 0 ≤ aR) (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) :
    hjUpwindFlux2D f aL aR bL bR = f (aR ^ 2) (bR ^ 2) := by
  rw [hjUpwindFlux2D, hjUpwindFlux_of_nonneg _ _ _ haL haR,
    hjUpwindFlux_of_nonneg _ _ _ hbL hbR]

end OsherSethian1988
