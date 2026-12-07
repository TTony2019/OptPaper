import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_2
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_3
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_thm_3
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-dimensional ENO Hamilton--Jacobi construction

The stored stencil starts with nodes j,j+1. Each extension compares the
highest derivatives of the two candidate interpolating polynomials. This
implements the supplied linear/parabolic/cubic construction and its stated
inductive rule. `leftOnTie` exposes the unspecified tie choice: either
candidate is allowed when the derivative magnitudes agree. Evaluating the
highest derivative at zero is sufficient because it is constant for a
polynomial of the candidate degree. No global minimization over unrelated
stencils, or simultaneous minimization of lower derivatives, is asserted.

Time precedes space, following `def_8`. The one-sided reconstruction slopes
are derivatives of the adjacent cell polynomials at their common endpoint,
not totalized derivatives of the possibly nondifferentiable assembled
function. The fluxes are the existing `godunovFlux` and `hjUpwindFlux`.

This is the restricted reconstruction/classical-evolution variant described
in the round-1 revision draft. Its scope excludes the following source claims.
* The supplied text refers to a limiter m "defined below", but supplies no
  definition. Thus the two printed second-order linear-equation schemes,
  their critical-point accuracy comparison, and their variation estimates
  cannot yet be assigned the intended limiter. An arbitrary limiter would
  not establish those claims. The unscaled difference convention in
  `algo_1` also conflicts with the derivative accuracy interpretation.
* "Only waves from adjacent cells interact" is not quantified. No arbitrary
  predicate is substituted for that CFL restriction. The classical slab
  interface below expresses the PDE and initial data, but neither constructs
  the general nonsmooth entropy/viscosity solver nor asserts its existence.
* The dependency `ext_thm_3` proves polynomial-data reproduction and estimates,
  not the general piecewise-smooth ENO estimates. No such general estimates
  or nonoscillation conclusion are assumed here.
  A precise meaning of "significant oscillations" is not supplied.
* No Runge--Kutta coefficients or higher time-derivative replacement rule
  are supplied. The semidiscrete equation is specified, without inventing a
  particular higher-order time integrator.

Compilation of this restricted interface does not certify the omitted claims
or a complete formalization of the original item.
-/

noncomputable section

namespace OsherSethian1988

/-- Uniform grid, positive time step, requested interpolation degree, and
an explicit permitted choice in ties. Grid values reuse ConservationGridState. -/
structure ENOConfig where
  origin : ℝ
  dx : ℝ
  dt : ℝ
  order : ℕ
  dx_pos : 0 < dx
  dt_pos : 0 < dt
  order_pos : 1 ≤ order
  leftOnTie : Bool

/-- The grid node x_j. -/
def enoNode (c : ENOConfig) (j : ℤ) : ℝ :=
  c.origin + (j : ℝ) * c.dx

/-- Positive spacing makes the integer grid nodes distinct. -/
lemma enoNode_injective (c : ENOConfig) : Function.Injective (enoNode c) := by
  intro p q hpq
  have hm : (p : ℝ) * c.dx = (q : ℝ) * c.dx := by
    simpa only [enoNode, add_right_inj] using hpq
  have hc := mul_right_cancel₀ (ne_of_gt c.dx_pos) hm
  exact_mod_cast hc

/-- Distinct bounded offsets give valid nodes for the Lagrange APIs. -/
lemma enoStencilNode_injective (c : ENOConfig) (left : ℤ) (d : ℕ) :
    Function.Injective (fun i : Fin (d + 1) => enoNode c (left + (i.val : ℤ))) := by
  intro i k hik
  have h := enoNode_injective c hik
  apply Fin.ext
  exact_mod_cast (add_left_cancel h)

/-- The unique degree-at-most-d interpolant on d+1 consecutive nodes.
The positive mesh size makes the nodes distinct. -/
def enoStencilPolynomial (c : ENOConfig) (s : ConservationGridState)
    (left : ℤ) (d : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.univ : Finset (Fin (d + 1)))
    (fun i => enoNode c (left + (i.val : ℤ)))
    (fun i => s.values (left + (i.val : ℤ)))

/-- Memory of the current consecutive stencil: its left endpoint and degree. -/
structure ENOStencilState where
  left : ℤ
  degree : ℕ

/-- The magnitude of the candidate polynomial's highest derivative.
For degree at most d this derivative is constant in x. -/
def enoDerivativeMagnitude (c : ENOConfig) (s : ConservationGridState)
    (left : ℤ) (d : ℕ) : ℝ :=
  |iteratedDeriv d (fun x => (enoStencilPolynomial c s left d).eval x) 0|

/-- The highest possible ordinary derivative of a polynomial is constant.
This validates evaluating the greedy comparison at zero. -/
lemma enoPolynomial_highest_derivative_const (P : Polynomial ℝ) (d : ℕ)
    (hP : P.natDegree ≤ d) (x : ℝ) :
    iteratedDeriv d (fun y => P.eval y) x =
      iteratedDeriv d (fun y => P.eval y) 0 := by
  induction d generalizing P with
  | zero =>
    have hp0 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]
    simp
  | succ d ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun y => P.eval y) = fun y => P.derivative.eval y := by
      funext y
      exact P.deriv
    rw [hd]
    apply ih
    have hb := P.natDegree_derivative_le
    omega

/-- Add exactly one adjacent node, selecting the smaller next derivative.
On a tie, either configured choice is a minimizer. -/
def enoExtendStencil (c : ENOConfig) (s : ConservationGridState)
    (a : ENOStencilState) : ENOStencilState :=
  let l := enoDerivativeMagnitude c s (a.left - 1) (a.degree + 1)
  let r := enoDerivativeMagnitude c s a.left (a.degree + 1)
  { left := if l < r ∨ (l = r ∧ c.leftOnTie = true) then a.left - 1 else a.left
    degree := a.degree + 1 }

/-- An extension adds the next node on precisely one of the two sides. -/
lemma enoExtendStencil_left_cases (c : ENOConfig) (s : ConservationGridState)
    (a : ENOStencilState) :
    (enoExtendStencil c s a).left = a.left - 1 ∨
      (enoExtendStencil c s a).left = a.left := by
  unfold enoExtendStencil
  dsimp only
  split_ifs <;> simp

/-- k extensions of the initial linear stencil j,j+1, storing each choice. -/
def enoStencil (c : ENOConfig) (s : ConservationGridState) (j : ℤ) :
    ℕ → ENOStencilState
  | 0 => { left := j, degree := 1 }
  | k + 1 => enoExtendStencil c s (enoStencil c s j k)

/-- The update relation for successive stored stencil states. -/
structure ENOStencilUpdate (c : ENOConfig) (s : ConservationGridState)
    (current next : ENOStencilState) : Prop where
  equation : next = enoExtendStencil c s current

/-- R^M on the cell [x_j,x_(j+1)], after M-1 adaptive extensions. -/
def enoCellPolynomial (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) : Polynomial ℝ :=
  enoStencilPolynomial c s (enoStencil c s j (c.order - 1)).left c.order

/-- Assembled reconstruction. At a grid node both adjacent interpolants
have the same prescribed value; floor only chooses a representative cell. -/
def enoReconstruction (c : ENOConfig) (s : ConservationGridState) (x : ℝ) : ℝ :=
  (enoCellPolynomial c s (Int.floor ((x - c.origin) / c.dx))).eval x

/-- The stored degree counts extensions from the initial linear stencil. -/
lemma enoStencil_degree (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) (k : ℕ) : (enoStencil c s j k).degree = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (enoStencil c s j k).degree + 1 = (k + 1) + 1
    rw [ih]

/-- At most one node is added on the left at each extension. -/
lemma enoStencil_left_lower (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) (k : ℕ) : j - (k : ℤ) ≤ (enoStencil c s j k).left := by
  induction k with
  | zero => simp [enoStencil]
  | succ k ih =>
    rcases enoExtendStencil_left_cases c s (enoStencil c s j k) with h | h
    · change j - ((k + 1 : ℕ) : ℤ) ≤ (enoExtendStencil c s (enoStencil c s j k)).left
      rw [h]
      push_cast
      omega
    · change j - ((k + 1 : ℕ) : ℤ) ≤ (enoExtendStencil c s (enoStencil c s j k)).left
      rw [h]
      push_cast
      omega

/-- The retained stencil always contains the two endpoints of its cell. -/
theorem enoStencil_contains_cell (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) (k : ℕ) :
    (enoStencil c s j k).left ≤ j ∧
      j + 1 ≤ (enoStencil c s j k).left + ((k + 1 : ℕ) : ℤ) := by
  have hl : (enoStencil c s j k).left ≤ j := by
    induction k with
    | zero => simp [enoStencil]
    | succ k ih =>
      change (enoExtendStencil c s (enoStencil c s j k)).left ≤ j
      rcases enoExtendStencil_left_cases c s (enoStencil c s j k) with h | h <;>
        rw [h] <;> omega
  have hr := enoStencil_left_lower c s j k
  constructor
  · exact hl
  · push_cast
    omega

/-- The interpolant agrees with all M+1 selected nodal data. -/
theorem enoCellPolynomial_interpolates (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) (i : Fin (c.order + 1)) :
    let left := (enoStencil c s j (c.order - 1)).left
    (enoCellPolynomial c s j).eval (enoNode c (left + (i.val : ℤ))) =
      s.values (left + (i.val : ℤ)) := by
  exact Lagrange.eval_interpolate_at_node _
    (enoStencilNode_injective c _ _).injOn (Finset.mem_univ i)

/-- The cell interpolant has the requested maximum degree. -/
theorem enoCellPolynomial_degree (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) : (enoCellPolynomial c s j).natDegree ≤ c.order := by
  by_cases hz : enoCellPolynomial c s j = 0
  · simp [hz]
  apply Nat.le_of_lt_succ
  apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
  have h := Lagrange.degree_interpolate_lt
    (s := (Finset.univ : Finset (Fin (c.order + 1))))
    (r := fun i => s.values ((enoStencil c s j (c.order - 1)).left + (i.val : ℤ)))
    (enoStencilNode_injective c (enoStencil c s j (c.order - 1)).left c.order).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Both cell endpoints are among the selected interpolation nodes. -/
lemma enoCellPolynomial_endpoint_values (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) :
    (enoCellPolynomial c s j).eval (enoNode c j) = s.values j ∧
      (enoCellPolynomial c s j).eval (enoNode c (j + 1)) = s.values (j + 1) := by
  have hc := enoStencil_contains_cell c s j (c.order - 1)
  have hM : c.order - 1 + 1 = c.order := by have := c.order_pos; omega
  rw [hM] at hc
  let l := (enoStencil c s j (c.order - 1)).left
  have nodes : ∀ n : ℤ, l ≤ n → n ≤ l + (c.order : ℤ) →
      (enoCellPolynomial c s j).eval (enoNode c n) = s.values n := by
    intro n hlo hhi
    let i : Fin (c.order + 1) := ⟨(n - l).toNat, by omega⟩
    have hi : l + (i.val : ℤ) = n := by dsimp [i]; omega
    have h := enoCellPolynomial_interpolates c s j i
    change (enoCellPolynomial c s j).eval (enoNode c (l + (i.val : ℤ))) =
      s.values (l + (i.val : ℤ)) at h
    rwa [hi] at h
  constructor
  · apply nodes j hc.1
    omega
  · apply nodes (j + 1) (by omega) hc.2

/-- Each greedy extension does at least as well as the left candidate. -/
theorem enoExtendStencil_le_left (c : ENOConfig) (s : ConservationGridState)
    (a : ENOStencilState) :
    enoDerivativeMagnitude c s (enoExtendStencil c s a).left (a.degree + 1) ≤
      enoDerivativeMagnitude c s (a.left - 1) (a.degree + 1) := by
  unfold enoExtendStencil
  dsimp only
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_gt (fun hh => h (Or.inl hh))

/-- Each greedy extension does at least as well as the right candidate. -/
theorem enoExtendStencil_le_right (c : ENOConfig) (s : ConservationGridState)
    (a : ENOStencilState) :
    enoDerivativeMagnitude c s (enoExtendStencil c s a).left (a.degree + 1) ≤
      enoDerivativeMagnitude c s a.left (a.degree + 1) := by
  unfold enoExtendStencil
  dsimp only
  split_ifs with h
  · rcases h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact le_of_eq h
  · exact le_rfl

/-- The floor representative selects the cell on its half-open interior. -/
lemma enoFloor_index (c : ENOConfig) (j : ℤ) (x : ℝ)
    (hx : x ∈ Set.Ico (enoNode c j) (enoNode c (j + 1))) :
    Int.floor ((x - c.origin) / c.dx) = j := by
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ c.dx_pos).mpr
    dsimp [enoNode] at hx
    linarith [hx.1]
  · apply (div_lt_iff₀ c.dx_pos).mpr
    dsimp [enoNode] at hx
    push_cast at hx
    linarith [hx.2]

/-- At a node the floor representative chooses the cell to its right. -/
lemma enoFloor_node (c : ENOConfig) (j : ℤ) :
    Int.floor ((enoNode c j - c.origin) / c.dx) = j := by
  have hd : c.dx ≠ 0 := ne_of_gt c.dx_pos
  simp [enoNode, hd]

/-- The assembled function restricts to the specified polynomial on each
closed cell, including the shared endpoints. -/
theorem enoReconstruction_on_cell (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) (x : ℝ) (hx : x ∈ Set.Icc (enoNode c j) (enoNode c (j + 1))) :
    enoReconstruction c s x = (enoCellPolynomial c s j).eval x := by
  by_cases he : x = enoNode c (j + 1)
  · subst x
    simp only [enoReconstruction, enoFloor_node]
    rw [(enoCellPolynomial_endpoint_values c s (j + 1)).1,
      (enoCellPolynomial_endpoint_values c s j).2]
  · unfold enoReconstruction
    rw [enoFloor_index c j x ⟨hx.1, lt_of_le_of_ne hx.2 he⟩]

/-- The two-node cell interpolant is the affine connecting polynomial,
evaluated anywhere on the real line. -/
lemma enoCellPolynomial_order_one_eval (c : ENOConfig) (s : ConservationGridState)
    (hM : c.order = 1) (j : ℤ) (x : ℝ) :
    (enoCellPolynomial c s j).eval x = s.values j +
      ((x - enoNode c j) / c.dx) * (s.values (j + 1) - s.values j) := by
  let P := enoCellPolynomial c s j
  have hd : P.natDegree ≤ 1 := by
    simpa only [hM] using enoCellPolynomial_degree c s j
  have hf : ∀ y : ℝ, P.eval y = P.coeff 1 * y + P.coeff 0 := by
    intro y
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd]
    simp
  have he := enoCellPolynomial_endpoint_values c s j
  change P.eval (enoNode c j) = _ ∧ P.eval (enoNode c (j + 1)) = _ at he
  rw [hf, hf] at he
  have hn : enoNode c (j + 1) = enoNode c j + c.dx := by
    simp only [enoNode, Int.cast_add, Int.cast_one]
    ring
  rw [hn] at he
  change P.eval x = _
  rw [hf]
  have hs : s.values (j + 1) - s.values j = P.coeff 1 * c.dx := by
    nlinarith [he.1, he.2]
  rw [hs, he.1.symm]
  field_simp [ne_of_gt c.dx_pos]
  <;> ring

/-- For M=1 the reconstruction is precisely the connecting straight line. -/
theorem enoReconstruction_order_one (c : ENOConfig) (s : ConservationGridState)
    (hM : c.order = 1) (j : ℤ) (x : ℝ)
    (hx : x ∈ Set.Icc (enoNode c j) (enoNode c (j + 1))) :
    enoReconstruction c s x = s.values j +
      ((x - enoNode c j) / c.dx) * (s.values (j + 1) - s.values j) := by
  rw [enoReconstruction_on_cell c s j x hx]
  exact enoCellPolynomial_order_one_eval c s hM j x

/-- Left derivative R_x(x_j^-), using the polynomial in cell j-1. -/
def enoLeftSlope (c : ENOConfig) (s : ConservationGridState) (j : ℤ) : ℝ :=
  deriv (fun x => (enoCellPolynomial c s (j - 1)).eval x) (enoNode c j)

/-- Right derivative R_x(x_j^+), using the polynomial in cell j. -/
def enoRightSlope (c : ENOConfig) (s : ConservationGridState) (j : ℤ) : ℝ :=
  deriv (fun x => (enoCellPolynomial c s j).eval x) (enoNode c j)

/-- Semidiscrete right side for a specified numerical Hamiltonian g. -/
def enoSemidiscreteRHS (c : ENOConfig) (g : ℝ → ℝ → ℝ)
    (s : ConservationGridState) (j : ℤ) : ℝ :=
  -g (enoLeftSlope c s j) (enoRightSlope c s j)

/-- The paper's g_GOD semidiscrete formulation. -/
def enoGodunovRHS {H : ℝ → ℝ} (c : ENOConfig) (g : GodunovConfig H)
    (s : ConservationGridState) (j : ℤ) : ℝ :=
  enoSemidiscreteRHS c (godunovFlux g) s j

/-- The stated simplification replacing g_GOD by the existing g_HJ. -/
def enoHJUpwindRHS (c : ENOConfig) (f : ℝ → ℝ)
    (s : ConservationGridState) (j : ℤ) : ℝ :=
  enoSemidiscreteRHS c (hjUpwindFlux f) s j

/-- A trajectory satisfying the semidiscrete equation, with actual
derivative witnesses. No time-discretization method is selected here. -/
structure ENOSemidiscreteEvolution (c : ENOConfig) (g : ℝ → ℝ → ℝ)
    (initial : ConservationGridState) where
  state : ℝ → ConservationGridState
  initial_value : state 0 = initial
  equation : ∀ t : ℝ, 0 < t → ∀ j : ℤ,
    HasDerivAt (fun tau => (state tau).values j)
      (enoSemidiscreteRHS c g (state t) j) t

/-- Classical solutions on a time slab, with the regularity needed for
the displayed integral identity. Endpoints need not be spatially smooth.
This is explicitly a classical interface, not a nonsmooth solver. -/
structure ClassicalHJTimeSlab (H : ℝ → ℝ) (t0 dt : ℝ)
    (psi : ℝ → ℝ → ℝ) : Prop where
  dt_pos : 0 < dt
  time_continuous : ∀ x, ContinuousOn (fun t => psi t x) (Set.Icc t0 (t0 + dt))
  spatial_derivative : ∀ t ∈ Set.Ioo t0 (t0 + dt), ∀ x,
    HasDerivAt (psi t) (deriv (psi t) x) x
  time_derivative : ∀ t ∈ Set.Ioo t0 (t0 + dt), ∀ x,
    HasDerivAt (fun tau => psi tau x) (deriv (fun tau => psi tau x) t) t
  equation : ∀ t ∈ Set.Ioo t0 (t0 + dt), ∀ x,
    deriv (fun tau => psi tau x) t + H (deriv (psi t) x) = 0
  flux_integrable : ∀ x,
    IntervalIntegrable (fun s => H (deriv (psi (t0 + s)) x))
      MeasureTheory.volume 0 dt

/-- Time translation preserves the slab's continuity up to both endpoints. -/
lemma classicalHJ_shifted_continuous (H : ℝ → ℝ) (t0 dt : ℝ)
    (psi : ℝ → ℝ → ℝ) (h : ClassicalHJTimeSlab H t0 dt psi) (x : ℝ) :
    ContinuousOn (fun s => psi (t0 + s) x) (Set.Icc 0 dt) := by
  apply (h.time_continuous x).comp (continuous_const.add continuous_id).continuousOn
  intro s hs
  constructor <;> dsimp <;> linarith [hs.1, hs.2]

/-- Interior time derivatives of the translated trace are the negative flux. -/
lemma classicalHJ_shifted_hasDerivAt (H : ℝ → ℝ) (t0 dt : ℝ)
    (psi : ℝ → ℝ → ℝ) (h : ClassicalHJTimeSlab H t0 dt psi)
    (x s : ℝ) (hs : s ∈ Set.Ioo 0 dt) :
    HasDerivAt (fun r => psi (t0 + r) x)
      (-H (deriv (psi (t0 + s)) x)) s := by
  have ht : t0 + s ∈ Set.Ioo t0 (t0 + dt) := by
    constructor <;> dsimp <;> linarith [hs.1, hs.2]
  have hp := h.equation (t0 + s) ht x
  have hd := (h.time_derivative (t0 + s) ht x).comp s
    ((hasDerivAt_id s).const_add t0)
  convert hd using 1 <;> simp only [mul_one] <;> linarith

/-- The PDE identifies the time derivative and negative flux almost
everywhere on the closed slab; endpoints are Lebesgue-null. -/
lemma classicalHJ_time_derivative_ae (H : ℝ → ℝ) (t0 dt : ℝ)
    (psi : ℝ → ℝ → ℝ) (h : ClassicalHJTimeSlab H t0 dt psi) (x : ℝ) :
    ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Icc t0 (t0 + dt) →
      deriv (fun r => psi r x) t = -H (deriv (psi t) x) := by
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume t0,
    MeasureTheory.Measure.ae_ne MeasureTheory.volume (t0 + dt)] with t ht0 ht1
  intro ht
  have hi : t ∈ Set.Ioo t0 (t0 + dt) :=
    ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  linarith [h.equation t hi x]

/-- The exact fixed-x time integral displayed at the start of the item. -/
theorem classicalHJ_time_integral (H : ℝ → ℝ) (t0 dt : ℝ)
    (psi : ℝ → ℝ → ℝ) (h : ClassicalHJTimeSlab H t0 dt psi) (x : ℝ) :
    psi (t0 + dt) x = psi t0 x -
      ∫ s in (0 : ℝ)..dt, H (deriv (psi (t0 + s)) x) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (le_of_lt h.dt_pos) (classicalHJ_shifted_continuous H t0 dt psi h x)
    (fun s hs => classicalHJ_shifted_hasDerivAt H t0 dt psi h x s hs)
    (h.flux_integrable x).neg
  rw [intervalIntegral.integral_neg] at hi
  simp only [add_zero] at hi
  linarith

/-- An exact classical evolution of the reconstructed initial data, when
such an evolution exists. No existence or wave-noninteraction claim is a field. -/
structure ENOClassicalSlab (c : ENOConfig) (H : ℝ → ℝ)
    (current : ConservationGridState) where
  solution : ℝ → ℝ → ℝ
  classical : ClassicalHJTimeSlab H 0 c.dt solution
  initial : ∀ x, solution 0 x = enoReconstruction c current x

/-- The physical-flux integral update using a supplied evolved profile. -/
def enoIntegratedStep (c : ENOConfig) (H : ℝ → ℝ)
    (current : ConservationGridState) (solution : ℝ → ℝ → ℝ) :
    ConservationGridState where
  values j := current.values j -
    ∫ s in (0 : ℝ)..c.dt, H (deriv (solution s) (enoNode c j))

/-- The alternative update written as the integral of Psi_t. -/
def enoTimeDerivativeStep (c : ENOConfig) (current : ConservationGridState)
    (solution : ℝ → ℝ → ℝ) : ConservationGridState where
  values j := current.values j +
    ∫ s in (0 : ℝ)..c.dt, deriv (fun t => solution t (enoNode c j)) s

/-- Sampling the evolved reconstruction agrees with the physical-flux update. -/
theorem enoIntegratedStep_eq_sample (c : ENOConfig) (H : ℝ → ℝ)
    (current : ConservationGridState) (e : ENOClassicalSlab c H current) (j : ℤ) :
    (enoIntegratedStep c H current e.solution).values j =
      e.solution c.dt (enoNode c j) := by
  have hi := classicalHJ_time_integral H 0 c.dt e.solution e.classical (enoNode c j)
  simp only [zero_add] at hi
  rw [e.initial] at hi
  simp only [enoReconstruction, enoFloor_node] at hi
  rw [(enoCellPolynomial_endpoint_values c current j).1] at hi
  exact hi.symm

/-- The two displayed integral update formulas agree for a classical slab. -/
theorem enoTimeDerivativeStep_eq_integrated (c : ENOConfig) (H : ℝ → ℝ)
    (current : ConservationGridState) (e : ENOClassicalSlab c H current) :
    enoTimeDerivativeStep c current e.solution =
      enoIntegratedStep c H current e.solution := by
  have heq : ∀ j : ℤ,
      (∫ s in (0 : ℝ)..c.dt, deriv (fun t => e.solution t (enoNode c j)) s) =
        -(∫ s in (0 : ℝ)..c.dt, H (deriv (e.solution s) (enoNode c j))) := by
    intro j
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [classicalHJ_time_derivative_ae H 0 c.dt e.solution e.classical
      (enoNode c j)] with t ht
    intro hi
    apply ht
    rw [Set.uIoc_of_le (le_of_lt c.dt_pos)] at hi
    exact ⟨le_of_lt hi.1, by simpa using hi.2⟩
  apply congrArg (fun f : ℤ → ℝ => (⟨f⟩ : ConservationGridState))
  funext j
  dsimp [enoTimeDerivativeStep, enoIntegratedStep]
  rw [heq]
  rfl

/-- Relation between successive grid states for the classical integral update. -/
structure ENOIntegralUpdate (c : ENOConfig) (H : ℝ → ℝ)
    (current next : ConservationGridState) where
  evolution : ENOClassicalSlab c H current
  equation : next = enoIntegratedStep c H current evolution.solution

/-- Successive reconstruct/evolve/update stages with the specified initial data. -/
structure ENOIntegralEvolution (c : ENOConfig) (H : ℝ → ℝ)
    (initial : ConservationGridState) where
  state : ℕ → ConservationGridState
  initial_value : state 0 = initial
  update : ∀ n, ENOIntegralUpdate c H (state n) (state (n + 1))

end OsherSethian1988
