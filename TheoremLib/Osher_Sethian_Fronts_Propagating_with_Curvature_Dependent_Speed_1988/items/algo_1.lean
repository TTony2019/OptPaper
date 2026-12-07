import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_8
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# One-dimensional conservative monotone Hamilton--Jacobi scheme

The scalar flux `H` is a parameter, as in (3.4)--(3.5). For the PSC
problems of `def_8`, use
`fun r => formulation.hamiltonian (WithLp.toLp 2 (fun _ : Fin 1 => r))`.
Time precedes space, following that dependency. A stencil has `p + q + 1`
entries: the flux at `j+1/2` uses `u (j-p+1), ..., u (j+q+1)`.

There are two source problems with the asserted cumulative-sum derivation.
For finitely supported `u`, the left limiting numerical flux is `H 0` by
consistency, so telescoping (3.5) gives
`Psi_new = Psi - dt * (g - H 0)`, not the printed `Psi - dt * g`.
For example, in Formulation 1, `H 0 = -1`; zero `u` stays zero, hence its
specified cumulative sum stays zero, whereas the printed potential update
adds `dt`. Also, the specified primitive has
`Psi (j+1/2) - Psi (j-1/2) = dx * u j`. Thus the paper's explicitly
unscaled `D_-` and `D_+` do not recover `u` unless divided by `dx`.
The printed potential algorithm is recorded independently below, using the
canonical unscaled `fwdDiff`. No equivalence to the cumulative-sum evolution
is asserted, and no normalization or boundary condition is silently imposed.

The maximum-principle and mass-conservation obligations below concern (3.5).
The source gives no definition of “wiggles”, entropy solution, limiting
topology, or the convergence theory to be transferred. Those claims cannot
be stated as a general transfer theorem from the supplied data. Similarly,
differentiating (3.1) requires regularity and commuting mixed derivatives;
the classical slope equation below records (3.4), not an unconditional
differentiation theorem.
-/

noncomputable section

namespace OsherSethian1988

/-- Classical satisfaction of (3.4) with `u = psi_x`, at positive times.
Derivative witnesses prevent totalized derivatives from accepting
nondifferentiable functions. This does not assert existence. -/
structure ClassicalHamiltonJacobiSlopeEquation (H : ℝ → ℝ)
    (psi u : ℝ → ℝ → ℝ) : Prop where
  slope : ∀ t x, 0 < t → HasDerivAt (psi t) (u t x) x
  time_derivative : ∀ t x, 0 < t →
    HasDerivAt (fun tau => u tau x) (deriv (fun tau => u tau x) t) t
  flux_derivative : ∀ t x, 0 < t →
    HasDerivAt (fun y => H (u t y)) (deriv (fun y => H (u t y)) x) x
  equation : ∀ t x, 0 < t →
    deriv (fun tau => u tau x) t + deriv (fun y => H (u t y)) x = 0

/-- Mesh, stencil, and consistent Lipschitz numerical flux in (3.5).
Monotonicity is a condition on the full update, not on the flux alone. -/
structure ConservationSchemeConfig (H : ℝ → ℝ) where
  p : ℕ
  q : ℕ
  dx : ℝ
  dt : ℝ
  dx_pos : 0 < dx
  dt_pos : 0 < dt
  flux : (Fin (p + q + 1) → ℝ) → ℝ
  lipschitz : ∃ K : NNReal, LipschitzWith K flux
  consistent : ∀ r : ℝ, flux (fun _ => r) = H r

/-- Values on the infinite one-dimensional integer grid at one time. -/
structure ConservationGridState where
  values : ℤ → ℝ

/-- Arguments of `g` at the interface labelled `j+1/2`. -/
def conservationFluxStencil {H : ℝ → ℝ} (c : ConservationSchemeConfig H)
    (s : ConservationGridState) (j : ℤ) : Fin (c.p + c.q + 1) → ℝ :=
  fun i => s.values (j - (c.p : ℤ) + 1 + (i.val : ℤ))

/-- The conservative iteration (3.5); the left flux is the same stencil
shifted by one cell. -/
def conservativeStep {H : ℝ → ℝ} (c : ConservationSchemeConfig H)
    (s : ConservationGridState) : ConservationGridState where
  values j := s.values j - (c.dt / c.dx) *
    (c.flux (conservationFluxStencil c s j) -
      c.flux (conservationFluxStencil c s (j - 1)))

/-- The defining update relation for two successive conservative states. -/
structure ConservationUpdate {H : ℝ → ℝ} (c : ConservationSchemeConfig H)
    (current next : ConservationGridState) : Prop where
  equation : ∀ j, next.values j = (conservativeStep c current).values j

/-- A trajectory of the conservative algorithm, with a specified initial state. -/
structure ConservationEvolution {H : ℝ → ℝ} (c : ConservationSchemeConfig H)
    (initial : ConservationGridState) where
  state : ℕ → ConservationGridState
  initial_value : state 0 = initial
  update : ∀ n, ConservationUpdate c (state n) (state (n + 1))

/-- The right side of (3.5) is nondecreasing in every grid argument.
The order on `ℤ → ℝ` is the canonical pointwise order. -/
structure IsMonotoneConservationScheme {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) : Prop where
  monotone_update : ∀ j : ℤ,
    Monotone (fun v : ℤ → ℝ =>
      (conservativeStep c { values := v }).values j)

/-- The paper's assumption that each time slice vanishes for large `|j|`.
It is needed for the cumulative sum, not imposed on arbitrary grid data. -/
structure FinitelySupportedConservationEvolution {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (initial : ConservationGridState)
    extends ConservationEvolution c initial where
  vanishes_outside : ∀ n, ∃ R : ℕ, ∀ j : ℤ,
    (R : ℤ) < |j| → (state n).values j = 0

/-- The cumulative value at the interface `j+1/2`, subsequently relabelled
`j` in the source. Intended for a state satisfying the paper's finite-support
assumption; the subtype restricts the sum to all integer indices `nu ≤ j`. -/
def cumulativeGridPotential {H : ℝ → ℝ} (c : ConservationSchemeConfig H)
    (s : ConservationGridState) : ℤ → ℝ :=
  fun j => ∑' nu : {nu : ℤ // nu ≤ j}, s.values nu.val * c.dx

/-- The potential update printed after (3.5), with its differences exactly
as defined in the source. The first argument is `D_- Psi (j-p+1)` and the
last is `D_+ Psi (j+q)`. Since `fwdDiff 1 v k = v (k+1) - v k`, both
endpoints are represented by one uniform stencil. This definition does not
claim that it is the evolution of `cumulativeGridPotential`. -/
def printedHamiltonJacobiStep {H : ℝ → ℝ} (c : ConservationSchemeConfig H)
    (potential : ConservationGridState) : ConservationGridState where
  values j := potential.values j - c.dt *
    c.flux (fun i => fwdDiff (1 : ℤ) potential.values
      (j - (c.p : ℤ) + (i.val : ℤ)))

/-- Successive potential states satisfying the printed Hamilton--Jacobi
update, independently of the obstructed cumulative-sum identification. -/
structure PrintedHamiltonJacobiUpdate {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H)
    (current next : ConservationGridState) : Prop where
  equation : ∀ j, next.values j = (printedHamiltonJacobiStep c current).values j

/-- Iteration of the potential algorithm as printed in the source. -/
structure PrintedHamiltonJacobiEvolution {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (initial : ConservationGridState) where
  state : ℕ → ConservationGridState
  initial_value : state 0 = initial
  update : ∀ n, PrintedHamiltonJacobiUpdate c (state n) (state (n + 1))

/-- Consistency makes every constant grid a fixed point of (3.5).
This is the common comparison state for the two maximum-principle bounds. -/
lemma conservativeStep_constant {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (r : ℝ) (j : ℤ) :
    (conservativeStep c { values := fun _ => r }).values j = r := by
  change r - (c.dt / c.dx) * (c.flux (fun _ => r) - c.flux (fun _ => r)) = r
  ring

/-- A finite stencil only enlarges the support by a fixed finite radius.
Both interface fluxes equal the background flux outside this radius, even
when `H 0` is nonzero. In particular, the weighted state and both shifted
background-subtracted fluxes vanish there as well. -/
lemma conservativeStep_tail_localization {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (s : ConservationGridState) (R : ℕ)
    (hs : ∀ j : ℤ, (R : ℤ) < |j| → s.values j = 0)
    (j : ℤ) (hj : ((R + c.p + c.q + 2 : ℕ) : ℤ) < |j|) :
    s.values j = 0 ∧
      c.flux (conservationFluxStencil c s j) = H 0 ∧
      c.flux (conservationFluxStencil c s (j - 1)) = H 0 ∧
      (conservativeStep c s).values j = 0 := by
  have hs0 : s.values j = 0 := hs j (by omega)
  have hz (k : ℤ) (hk : k = 0 ∨ k = 1) :
      conservationFluxStencil c s (j - k) = fun _ => 0 := by
    funext i
    apply hs
    have hi := i.isLt
    simp only [lt_abs] at hj ⊢
    omega
  have hf : c.flux (conservationFluxStencil c s j) = H 0 := by
    have hzero : conservationFluxStencil c s j = fun _ => 0 := by
      simpa only [sub_zero] using hz 0 (Or.inl rfl)
    rw [hzero, c.consistent]
  have hf' : c.flux (conservationFluxStencil c s (j - 1)) = H 0 := by
    rw [hz 1 (Or.inr rfl), c.consistent]
  exact ⟨hs0, hf, hf', by simp [conservativeStep, hs0, hf, hf']⟩

/-- The mesh-weighted update is a discrete difference of the localized flux
`Q j = dt * (g j - H 0)`. Subtract the background before summing: `g` itself
need not have a convergent total sum. No finite-support hypothesis is used. -/
lemma conservativeStep_weighted_update {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (s : ConservationGridState) (j : ℤ) :
    c.dx * (conservativeStep c s).values j = c.dx * s.values j -
      (c.dt * (c.flux (conservationFluxStencil c s j) - H 0) -
        c.dt * (c.flux (conservationFluxStencil c s (j - 1)) - H 0)) := by
  dsimp [conservativeStep]
  field_simp [ne_of_gt c.dx_pos]
  ring

/-- The lower half of the no-overshoot (maximum-principle) conclusion. -/
theorem conservativeStep_lower_bound {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (hm : IsMonotoneConservationScheme c)
    (s : ConservationGridState) (a : ℝ) (ha : ∀ j, a ≤ s.values j) :
    ∀ j, a ≤ (conservativeStep c s).values j := by
  intro j
  have h := hm.monotone_update j (show (fun _ : ℤ => a) ≤ s.values from ha)
  simpa only [conservativeStep_constant] using h

/-- The upper half of the no-overshoot (maximum-principle) conclusion. -/
theorem conservativeStep_upper_bound {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (hm : IsMonotoneConservationScheme c)
    (s : ConservationGridState) (b : ℝ) (hb : ∀ j, s.values j ≤ b) :
    ∀ j, (conservativeStep c s).values j ≤ b := by
  intro j
  have h := hm.monotone_update j (show s.values ≤ (fun _ : ℤ => b) from hb)
  simpa only [conservativeStep_constant] using h

/-- Conservation of total discrete mass for the finitely supported data
assumed in the source. No condition `H 0 = 0` is needed for (3.5). -/
theorem conservativeStep_total_mass {H : ℝ → ℝ}
    (c : ConservationSchemeConfig H) (s : ConservationGridState)
    (hs : ∃ R : ℕ, ∀ j : ℤ, (R : ℤ) < |j| → s.values j = 0) :
    (∑' j : ℤ, (conservativeStep c s).values j * c.dx) =
      ∑' j : ℤ, s.values j * c.dx := by
  classical
  obtain ⟨R, hR⟩ := hs
  let B : ℤ := ((R + c.p + c.q + 2 : ℕ) : ℤ)
  let Q : ℤ → ℝ := fun j =>
    c.dt * (c.flux (conservationFluxStencil c s j) - H 0)
  have htail (j : ℤ) (hj : B < |j|) :=
    conservativeStep_tail_localization c s R hR j hj
  have hsum (f : ℤ → ℝ) (hf : ∀ j, B < |j| → f j = 0) : Summable f := by
    apply summable_of_ne_finset_zero (s := Finset.Icc (-B) B)
    intro j hj
    apply hf j
    by_contra h
    exact hj (Finset.mem_Icc.mpr (abs_le.mp (le_of_not_gt h)))
  have hf : Summable (fun j => s.values j * c.dx) := by
    apply hsum
    intro j hj
    rw [(htail j hj).1, zero_mul]
  have hQ : Summable Q := by
    apply hsum
    intro j hj
    simp only [Q, (htail j hj).2.1, sub_self, mul_zero]
  have hQ' : Summable (fun j => Q (j - 1)) := by
    apply hsum
    intro j hj
    simp only [Q, (htail j hj).2.2.1, sub_self, mul_zero]
  have hshift : (∑' j : ℤ, Q (j - 1)) = ∑' j : ℤ, Q j := by
    let e : ℤ ≃ ℤ :=
      { toFun := fun j => j - 1
        invFun := fun j => j + 1
        left_inv := by intro j; change j - 1 + 1 = j; omega
        right_inv := by intro j; change j + 1 - 1 = j; omega }
    exact e.tsum_eq Q
  calc
    (∑' j : ℤ, (conservativeStep c s).values j * c.dx) =
        ∑' j : ℤ, (s.values j * c.dx - (Q j - Q (j - 1))) := by
      apply tsum_congr
      intro j
      simpa only [mul_comm] using conservativeStep_weighted_update c s j
    _ = (∑' j : ℤ, s.values j * c.dx) -
        ((∑' j : ℤ, Q j) - ∑' j : ℤ, Q (j - 1)) := by
      rw [hf.tsum_sub (hQ.sub hQ'), hQ.tsum_sub hQ']
    _ = ∑' j : ℤ, s.values j * c.dx := by rw [hshift, sub_self, sub_zero]

end OsherSethian1988
