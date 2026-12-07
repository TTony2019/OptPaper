import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_1

/-!
# HJ upwind numerical Hamiltonian

Equation (3.7) applies to the scalar physical Hamiltonian `fun u => f (u ^ 2)`.
The derivative witnesses below express the stated differentiability of `f`;
negativity of a totalized derivative alone would not do so. The CFL field is
the uniform version of the printed bound `(dt / dx) * |H'| <= 1/2`.

The potential step uses the unscaled differences specified in `algo_1`:
`D_- psi j = psi j - psi (j-1)` and `D_+ psi j = psi (j+1) - psi j`.
It is recorded independently of the cumulative-sum derivation, whose scaling
and constant-flux issues are documented in that dependency. In particular,
the monotonicity obligation under the printed CFL bound below concerns the
conservative shock update (3.5), not this unscaled potential update.

The same potential step accepts any two-point numerical Hamiltonian `g`,
including the HJ and Godunov fluxes. No multidimensional stencil is specified
by this item, so the qualitative observation about extension to several space
dimensions is not turned into an additional algorithm.
-/

noncomputable section

namespace OsherSethian1988

/-- The HJ upwind numerical Hamiltonian (3.7). -/
def hjUpwindFlux (f : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  f ((min uL 0) ^ 2 + (max uR 0) ^ 2)

/-- Mesh and assumptions for the HJ scheme, with `H(u) = f(u^2)`.
The CFL inequality is required uniformly in the scalar slope `u`. -/
structure HJUpwindConfig (f : ℝ → ℝ) where
  dx : ℝ
  dt : ℝ
  dx_pos : 0 < dx
  dt_pos : 0 < dt
  f_derivative : ∀ r : ℝ, HasDerivAt f (deriv f r) r
  f_deriv_neg : ∀ r : ℝ, deriv f r < 0
  cfl : ∀ u : ℝ,
    (dt / dx) * |deriv (fun v : ℝ => f (v ^ 2)) u| ≤ (1 / 2 : ℝ)

/-- The shock-form iteration (3.5), using (3.7) at each interface. -/
def hjUpwindConservativeStep {f : ℝ → ℝ} (c : HJUpwindConfig f)
    (s : ConservationGridState) : ConservationGridState where
  values j := s.values j - (c.dt / c.dx) *
    (hjUpwindFlux f (s.values j) (s.values (j + 1)) -
      hjUpwindFlux f (s.values (j - 1)) (s.values j))

/-- Successive states of the shock-form HJ scheme. -/
structure HJUpwindConservativeUpdate {f : ℝ → ℝ} (c : HJUpwindConfig f)
    (current next : ConservationGridState) : Prop where
  equation : ∀ j,
    next.values j = (hjUpwindConservativeStep c current).values j

/-- The printed Hamilton--Jacobi iteration for any two-point numerical
Hamiltonian. `fwdDiff 1 psi (j-1)` is `D_- psi j`, and
`fwdDiff 1 psi j` is `D_+ psi j`, with no division by `dx`. -/
def twoPointHamiltonJacobiStep (g : ℝ → ℝ → ℝ) (dt : ℝ)
    (potential : ConservationGridState) : ConservationGridState where
  values j := potential.values j - dt *
    g (fwdDiff (1 : ℤ) potential.values (j - 1))
      (fwdDiff (1 : ℤ) potential.values j)

/-- The relation between successive potential states in the printed update. -/
structure TwoPointHamiltonJacobiUpdate (g : ℝ → ℝ → ℝ) (dt : ℝ)
    (current next : ConservationGridState) : Prop where
  equation : ∀ j,
    next.values j = (twoPointHamiltonJacobiStep g dt current).values j

/-- Repeated potential updates with an arbitrary two-point numerical
Hamiltonian and specified initial data. For HJ use `g = hjUpwindFlux f`
and the time step of `HJUpwindConfig f`. -/
structure TwoPointHamiltonJacobiEvolution (g : ℝ → ℝ → ℝ) (dt : ℝ)
    (initial : ConservationGridState) where
  state : ℕ → ConservationGridState
  initial_value : state 0 = initial
  update : ∀ n, TwoPointHamiltonJacobiUpdate g dt (state n) (state (n + 1))

/-- P1: clipping controls both the square order and the change in each
argument. These bounds require only the order of the two states. -/
lemma hjUpwind_clipping_bounds (x y : ℝ) (hxy : x ≤ y) :
    (min y 0) ^ 2 ≤ (min x 0) ^ 2 ∧
    (max x 0) ^ 2 ≤ (max y 0) ^ 2 ∧
    min y 0 - min x 0 ∈ Set.Icc (0 : ℝ) (y - x) ∧
    max y 0 - max x 0 ∈ Set.Icc (0 : ℝ) (y - x) := by
  simp only [min_def, max_def, Set.mem_Icc]
  split_ifs <;> (repeat' constructor) <;> nlinarith

/-- P2: the chain rule for the smooth shifted-square expression, before
clipping. No differentiability of min or max is asserted. -/
lemma hjUpwind_shiftedSquare_hasDerivAt (f : ℝ → ℝ)
    (hf : ∀ r : ℝ, HasDerivAt f (deriv f r) r) (A x : ℝ) :
    HasDerivAt (fun y : ℝ => f (y ^ 2 + A))
      (2 * x * deriv f (x ^ 2 + A)) x := by
  convert (hf (x ^ 2 + A)).comp x (((hasDerivAt_id x).pow 2).add_const A) using 1 <;>
    dsimp <;> ring

/-- P2 at zero shift identifies the derivative used in the printed CFL
condition. -/
lemma hjUpwind_hamiltonian_deriv (f : ℝ → ℝ)
    (hf : ∀ r : ℝ, HasDerivAt f (deriv f r) r) (x : ℝ) :
    deriv (fun y : ℝ => f (y ^ 2)) x = 2 * x * deriv f (x ^ 2) := by
  simpa using (hjUpwind_shiftedSquare_hasDerivAt f hf 0 x).deriv

/-- P3: the square-root comparison used to apply the scalar CFL bound to
a shifted square. The zero case is included. -/
lemma hjUpwind_shiftedSquare_sqrt_bounds (A x : ℝ) (hA : 0 ≤ A) :
    (Real.sqrt (x ^ 2 + A)) ^ 2 = x ^ 2 + A ∧
    0 ≤ Real.sqrt (x ^ 2 + A) ∧
    |x| ≤ Real.sqrt (x ^ 2 + A) := by
  have hs := Real.sq_sqrt (show 0 ≤ x ^ 2 + A by positivity)
  have hn := Real.sqrt_nonneg (x ^ 2 + A)
  refine ⟨hs, hn, ?_⟩
  nlinarith [sq_abs x, abs_nonneg x]

/-- P3: the uniform scalar CFL bound also controls every nonnegative
shift of the squared argument. -/
lemma hjUpwind_shiftedSquare_cfl {f : ℝ → ℝ} (c : HJUpwindConfig f)
    (A x : ℝ) (hA : 0 ≤ A) :
    (c.dt / c.dx) * |2 * x * deriv f (x ^ 2 + A)| ≤ (1 / 2 : ℝ) := by
  obtain ⟨hs, hn, hx⟩ := hjUpwind_shiftedSquare_sqrt_bounds A x hA
  have hc := c.cfl (Real.sqrt (x ^ 2 + A))
  rw [hjUpwind_hamiltonian_deriv f c.f_derivative, hs] at hc
  apply le_trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt (div_pos c.dt_pos c.dx_pos))) hc
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_of_nonneg hn]
  gcongr

/-- P4: the mean-value estimate for the scaled smooth expression before
clipping, with Lipschitz constant one half. -/
lemma hjUpwind_shiftedSquare_scaled_bound {f : ℝ → ℝ}
    (c : HJUpwindConfig f) (A x y : ℝ) (hA : 0 ≤ A) :
    |(c.dt / c.dx) * (f (y ^ 2 + A) - f (x ^ 2 + A))| ≤ |y - x| / 2 := by
  let Q : ℝ → ℝ := fun z => (c.dt / c.dx) * f (z ^ 2 + A)
  have hQ (z : ℝ) : HasDerivAt Q
      ((c.dt / c.dx) * (2 * z * deriv f (z ^ 2 + A))) z :=
    (hjUpwind_shiftedSquare_hasDerivAt f c.f_derivative A z).const_mul _
  have hbound (z : ℝ) : ‖deriv Q z‖ ≤ (1 / 2 : ℝ) := by
    rw [(hQ z).deriv, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos c.dt_pos c.dx_pos)]
    exact hjUpwind_shiftedSquare_cfl c A z hA
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z (_ : z ∈ (Set.univ : Set ℝ)) => (hQ z).differentiableAt)
    (fun z (_ : z ∈ (Set.univ : Set ℝ)) => hbound z)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Q, Real.norm_eq_abs, ← mul_sub, div_eq_mul_inv, mul_comm] using h

/-- P5, left argument: the scaled flux increment is nonnegative and
consumes at most half the corresponding state increment. -/
lemma hjUpwindFlux_scaled_left_increment {f : ℝ → ℝ}
    (c : HJUpwindConfig f) (x y z : ℝ) (hxy : x ≤ y) :
    0 ≤ (c.dt / c.dx) * (hjUpwindFlux f y z - hjUpwindFlux f x z) ∧
    (c.dt / c.dx) * (hjUpwindFlux f y z - hjUpwindFlux f x z) ≤ (y - x) / 2 := by
  have hf : Antitone f := antitone_of_deriv_nonpos
    (fun r => (c.f_derivative r).differentiableAt) (fun r => (c.f_deriv_neg r).le)
  obtain ⟨hs, _, hm, _⟩ := hjUpwind_clipping_bounds x y hxy
  have hn : 0 ≤ (c.dt / c.dx) * (hjUpwindFlux f y z - hjUpwindFlux f x z) :=
    mul_nonneg (div_pos c.dt_pos c.dx_pos).le
      (sub_nonneg.mpr (hf (add_le_add_left hs _)))
  refine ⟨hn, ?_⟩
  have h := hjUpwind_shiftedSquare_scaled_bound c ((max z 0) ^ 2)
    (min x 0) (min y 0) (sq_nonneg _)
  rw [abs_of_nonneg hm.1] at h
  exact (le_abs_self _).trans (h.trans (by linarith [hm.2]))

/-- P5, right argument: reverse the flux subtraction to express its
nonnegative decrease. -/
lemma hjUpwindFlux_scaled_right_increment {f : ℝ → ℝ}
    (c : HJUpwindConfig f) (x y z : ℝ) (hxy : x ≤ y) :
    0 ≤ (c.dt / c.dx) * (hjUpwindFlux f z x - hjUpwindFlux f z y) ∧
    (c.dt / c.dx) * (hjUpwindFlux f z x - hjUpwindFlux f z y) ≤ (y - x) / 2 := by
  have hf : Antitone f := antitone_of_deriv_nonpos
    (fun r => (c.f_derivative r).differentiableAt) (fun r => (c.f_deriv_neg r).le)
  obtain ⟨_, hs, _, hm⟩ := hjUpwind_clipping_bounds x y hxy
  have hn : 0 ≤ (c.dt / c.dx) * (hjUpwindFlux f z x - hjUpwindFlux f z y) :=
    mul_nonneg (div_pos c.dt_pos c.dx_pos).le
      (sub_nonneg.mpr (hf (add_le_add_right hs _)))
  refine ⟨hn, ?_⟩
  have h := hjUpwind_shiftedSquare_scaled_bound c ((min z 0) ^ 2)
    (max y 0) (max x 0) (sq_nonneg _)
  rw [abs_sub_comm, abs_of_nonneg hm.1] at h
  simp only [hjUpwindFlux, add_comm ((min z 0) ^ 2)]
  exact (le_abs_self _).trans (h.trans (by linarith [hm.2]))

/-- P6: a three-state algebraic comparison from the two signed increment
bounds. This helper is independent of the grid and of the HJ flux formula. -/
lemma hjUpwind_threeState_comparison (g : ℝ → ℝ → ℝ) (lambda : ℝ)
    (hlambda : 0 < lambda)
    (hleft : ∀ x y z : ℝ, x ≤ y →
      0 ≤ lambda * (g y z - g x z) ∧
        lambda * (g y z - g x z) ≤ (y - x) / 2)
    (hright : ∀ x y z : ℝ, x ≤ y →
      0 ≤ lambda * (g z x - g z y) ∧
        lambda * (g z x - g z y) ≤ (y - x) / 2)
    (a b d A B D : ℝ) (ha : a ≤ A) (hb : b ≤ B) (hd : d ≤ D) :
    b - lambda * (g b d - g a b) ≤
      B - lambda * (g B D - g A B) := by
  have h₁ := hleft a A b ha
  have h₂ := hleft b B d hb
  have h₃ := hright b B A hb
  have h₄ := hright d D B hd
  nlinarith only [h₁.1, h₂.2, h₃.2, h₄.1]

/-- Consistency of (3.7) with the physical Hamiltonian `H(u) = f(u^2)`. -/
theorem hjUpwindFlux_consistent (f : ℝ → ℝ) (u : ℝ) :
    hjUpwindFlux f u u = f (u ^ 2) := by
  rcases le_total u 0 with hu | hu
  · simp [hjUpwindFlux, min_eq_left hu, max_eq_right hu]
  · simp [hjUpwindFlux, min_eq_right hu, max_eq_left hu]

/-- On nonpositive states, the HJ flux uses the left, upwind state. -/
theorem hjUpwindFlux_of_nonpos (f : ℝ → ℝ) (uL uR : ℝ)
    (hL : uL ≤ 0) (hR : uR ≤ 0) :
    hjUpwindFlux f uL uR = f (uL ^ 2) := by
  simp [hjUpwindFlux, min_eq_left hL, max_eq_right hR]

/-- On nonnegative states, the HJ flux uses the right, upwind state. -/
theorem hjUpwindFlux_of_nonneg (f : ℝ → ℝ) (uL uR : ℝ)
    (hL : 0 ≤ uL) (hR : 0 ≤ uR) :
    hjUpwindFlux f uL uR = f (uR ^ 2) := by
  simp [hjUpwindFlux, min_eq_right hL, max_eq_left hR]

/-- The numerical flux is nondecreasing in its left argument. -/
theorem hjUpwindFlux_monotone_left {f : ℝ → ℝ} (c : HJUpwindConfig f)
    (uR : ℝ) : Monotone (fun uL => hjUpwindFlux f uL uR) := by
  intro x y hxy
  have hf : Antitone f := antitone_of_deriv_nonpos
    (fun r => (c.f_derivative r).differentiableAt) (fun r => (c.f_deriv_neg r).le)
  exact hf (add_le_add_left (hjUpwind_clipping_bounds x y hxy).1 _)

/-- The numerical flux is nonincreasing in its right argument. -/
theorem hjUpwindFlux_antitone_right {f : ℝ → ℝ} (c : HJUpwindConfig f)
    (uL : ℝ) : Antitone (fun uR => hjUpwindFlux f uL uR) := by
  intro x y hxy
  have hf : Antitone f := antitone_of_deriv_nonpos
    (fun r => (c.f_derivative r).differentiableAt) (fun r => (c.f_deriv_neg r).le)
  exact hf (add_le_add_right (hjUpwind_clipping_bounds x y hxy).2.1 _)

/-- Under the stated CFL condition, the conservative HJ update is
nondecreasing in all grid values, as required by `algo_1`. -/
theorem hjUpwindConservativeStep_monotone {f : ℝ → ℝ}
    (c : HJUpwindConfig f) (j : ℤ) :
    Monotone (fun v : ℤ → ℝ =>
      (hjUpwindConservativeStep c { values := v }).values j) := by
  intro v w hvw
  exact hjUpwind_threeState_comparison (hjUpwindFlux f) (c.dt / c.dx)
    (div_pos c.dt_pos c.dx_pos)
    (hjUpwindFlux_scaled_left_increment c) (hjUpwindFlux_scaled_right_increment c)
    (v (j - 1)) (v j) (v (j + 1)) (w (j - 1)) (w j) (w (j + 1))
    (hvw (j - 1)) (hvw j) (hvw (j + 1))

end OsherSethian1988
