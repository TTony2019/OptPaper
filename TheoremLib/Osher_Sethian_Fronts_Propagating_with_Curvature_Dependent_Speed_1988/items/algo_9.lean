import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.algo_4

/-!
# Appendix B: general ENO construction

The configuration, uniform grid, nodal values, consecutive stencil, and
canonical stencil interpolant are reused from `algo_4`. Time is fixed: `s`
represents the supplied values Psi^n. The top coefficient of the degree-at-most-d
interpolant on d+1 nodes is their Newton divided difference, even when it is
zero. Thus the two endpoints in the paper's bracket notation specify the
entire consecutive block, not just a two-node first divided difference.

The explicit Newton update below stores both the polynomial and its stencil.
After k extensions the paper's M is k+1, k_min is `stencil.left`, and k_max is
`right`. Appendix B prescribes the left extension on equality, independently
of the tie option used by the more general interface in `algo_4`.

Statement limitations retained for source review:
* The supplied claim that all derivatives are as small as possible cannot
  mean simultaneous pointwise minimization of lower derivatives. For example,
  on the unit grid with values (-3,0,1,6) at (-1,0,1,2), the two quadratic
  candidates for cell [0,1] are 2*x-x^2 and 2*x^2-x. Their Newton coefficients
  are -1 and 2, so the rule chooses the former; at zero its first derivative
  has magnitude 2, whereas the rejected candidate's has magnitude 1.
  The local highest-derivative comparisons are stated below; no contradictory
  simultaneous minimization claim is substituted for the paper's summary.
* "Degree M" must allow degree less than M for degenerate data (in particular
  constant data). The unconditional mathematical guarantee is degree at most M.
* "Essentially non-oscillatory" has no quantitative definition in this entry.
  The explicit ENO selection rule is encoded, without an invented oscillation
  predicate. These limitations prevent certification of the full prose summary.
-/

noncomputable section

namespace OsherSethian1988

/-- Newton coefficient on the consecutive block left,...,left+d. This uses
the existing canonical interpolant, rather than an unconstrained coefficient. -/
def enoNewtonCoefficient (c : ENOConfig) (s : ConservationGridState)
    (left : ℤ) (d : ℕ) : ℝ :=
  (enoStencilPolynomial c s left d).coeff d

private lemma appendixStencil_degree (c : ENOConfig) (s : ConservationGridState)
    (left : ℤ) (d : ℕ) : (enoStencilPolynomial c s left d).natDegree ≤ d := by
  by_cases hz : enoStencilPolynomial c s left d = 0
  · simp [hz]
  apply Nat.le_of_lt_succ
  apply (Polynomial.natDegree_lt_iff_degree_lt hz).mpr
  have h := Lagrange.degree_interpolate_lt
    (s := (Finset.univ : Finset (Fin (d + 1))))
    (r := fun i : Fin (d + 1) => s.values (left + (i.val : ℤ)))
    (enoStencilNode_injective c left d).injOn
  simpa [enoStencilPolynomial] using h

private lemma appendixStencil_eval (c : ENOConfig) (s : ConservationGridState)
    (left : ℤ) (d : ℕ) (i : Fin (d + 1)) :
    (enoStencilPolynomial c s left d).eval (enoNode c (left + (i.val : ℤ))) =
      s.values (left + (i.val : ℤ)) := by
  exact Lagrange.eval_interpolate_at_node _
    (enoStencilNode_injective c left d).injOn (Finset.mem_univ i)

/-- The two-node canonical interpolant is the affine base in Appendix B.
Its proof uses `Lagrange.eq_interpolate_of_eval_eq` and grid injectivity. -/
lemma appendixENO_affine_interpolant (c : ENOConfig)
    (s : ConservationGridState) (left : ℤ) :
    enoStencilPolynomial c s left 1 = Polynomial.C (s.values left) +
      (Polynomial.X - Polynomial.C (enoNode c left)) *
        Polynomial.C ((s.values (left + 1) - s.values left) / c.dx) := by
  let P := enoStencilPolynomial c s left 1
  have hd : P.natDegree ≤ 1 := appendixStencil_degree c s left 1
  have hf : ∀ y : ℝ, P.eval y = P.coeff 1 * y + P.coeff 0 := by
    intro y
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd]
    simp
  have h0 := appendixStencil_eval c s left 1 (0 : Fin 2)
  have h1 := appendixStencil_eval c s left 1 (1 : Fin 2)
  change P.eval (enoNode c (left + 0)) = s.values (left + 0) at h0
  change P.eval (enoNode c (left + 1)) = s.values (left + 1) at h1
  simp only [add_zero] at h0
  rw [hf] at h0 h1
  have hn : enoNode c (left + 1) = enoNode c left + c.dx := by
    simp only [enoNode, Int.cast_add, Int.cast_one]
    ring
  rw [hn] at h1
  have hs : s.values (left + 1) - s.values left = P.coeff 1 * c.dx := by
    nlinarith
  apply Polynomial.funext
  intro x
  change P.eval x = _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  rw [hf, hs, h0.symm]
  field_simp [ne_of_gt c.dx_pos]
  <;> ring

/-- The first Newton coefficient is the forward divided difference. -/
lemma appendixENO_first_coefficient (c : ENOConfig)
    (s : ConservationGridState) (left : ℤ) :
    enoNewtonCoefficient c s left 1 =
      (s.values (left + 1) - s.values left) / c.dx := by
  simp [enoNewtonCoefficient, appendixENO_affine_interpolant,
    Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul_C]

private lemma appendixNewton_extension (c : ENOConfig) (s : ConservationGridState)
    (left : ℤ) (d : ℕ) (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ d + 1)
    (he : ∀ i : Fin (d + 1), Q.eval (enoNode c (left + (i.val : ℤ))) =
      s.values (left + (i.val : ℤ))) :
    Q = enoStencilPolynomial c s left d + Polynomial.C (Q.coeff (d + 1)) *
      Lagrange.nodal (Finset.univ : Finset (Fin (d + 1)))
        (fun i => enoNode c (left + (i.val : ℤ))) := by
  let N := Lagrange.nodal (Finset.univ : Finset (Fin (d + 1)))
    (fun i => enoNode c (left + (i.val : ℤ)))
  have hN : N.natDegree = d + 1 := by simp [N, Lagrange.natDegree_nodal]
  have htop : N.coeff (d + 1) = 1 := by
    rw [← hN]
    exact (Lagrange.nodal_monic (s := (Finset.univ : Finset (Fin (d + 1))))
      (v := fun i => enoNode c (left + (i.val : ℤ)))).coeff_natDegree
  let R := Q - Polynomial.C (Q.coeff (d + 1)) * N
  have hR : R.natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases h : m = d + 1
    · subst m
      rw [htop, mul_one, sub_self]
    · have hdm : d + 1 < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hdm),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : N.natDegree < m)]
      ring
  have hRI : R = enoStencilPolynomial c s left d := by
    apply Lagrange.eq_interpolate_of_eval_eq _ (enoStencilNode_injective c left d).injOn
    · simp only [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hR) (by exact_mod_cast Nat.lt_succ_self d)
    · intro i hi
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have hz : N.eval (enoNode c (left + (i.val : ℤ))) = 0 :=
        Lagrange.eval_nodal_at_node
          (v := fun i : Fin (d + 1) => enoNode c (left + (i.val : ℤ))) (Finset.mem_univ i)
      rw [hz, mul_zero, sub_zero, he i]
  change Q = enoStencilPolynomial c s left d + Polynomial.C (Q.coeff (d + 1)) * N
  rw [← hRI]
  dsimp [R]
  ring

/-- Adding the right adjacent node gives the Newton correction on the old
block. The coefficient can be zero; no exact-degree assumption is made. -/
lemma appendixENO_newton_right (c : ENOConfig)
    (s : ConservationGridState) (left : ℤ) (d : ℕ) :
    enoStencilPolynomial c s left (d + 1) = enoStencilPolynomial c s left d +
      Polynomial.C (enoNewtonCoefficient c s left (d + 1)) *
        Lagrange.nodal (Finset.univ : Finset (Fin (d + 1)))
          (fun i => enoNode c (left + (i.val : ℤ))) := by
  exact appendixNewton_extension c s left d _ (appendixStencil_degree c s left (d + 1))
    (fun i => appendixStencil_eval c s left (d + 1) ⟨i.val, by omega⟩)

/-- Adding the left adjacent node uses the same old nodal product. -/
lemma appendixENO_newton_left (c : ENOConfig)
    (s : ConservationGridState) (left : ℤ) (d : ℕ) :
    enoStencilPolynomial c s (left - 1) (d + 1) = enoStencilPolynomial c s left d +
      Polynomial.C (enoNewtonCoefficient c s (left - 1) (d + 1)) *
        Lagrange.nodal (Finset.univ : Finset (Fin (d + 1)))
          (fun i => enoNode c (left + (i.val : ℤ))) := by
  apply appendixNewton_extension c s left d _ (appendixStencil_degree c s (left - 1) (d + 1))
  intro i
  have h := appendixStencil_eval c s (left - 1) (d + 1) ⟨i.val + 1, by omega⟩
  have hi : left - 1 + ((i.val + 1 : ℕ) : ℤ) = left + (i.val : ℤ) := by omega
  simpa only [hi] using h

/-- At the highest allowed order, the ordinary derivative is factorial
times the corresponding coefficient, including order zero and zero data. -/
lemma appendixENO_highest_derivative_coefficient (p : Polynomial ℝ)
    (n : ℕ) (hp : p.natDegree ≤ n) (x : ℝ) :
    iteratedDeriv n (fun y => p.eval y) x =
      (n.factorial : ℝ) * p.coeff n := by
  induction n generalizing p with
  | zero =>
    have hp0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hp0]
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun y => p.eval y) = fun y => p.derivative.eval y := by
      funext y
      exact p.deriv
    rw [hd, ih p.derivative (by have := p.natDegree_derivative_le; omega)]
    rw [Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

/-- The two ENO comparisons differ by the same positive factorial factor.
The interpolant degree bound comes from `Lagrange.degree_interpolate_lt`. -/
lemma appendixENO_derivative_magnitude_coefficient (c : ENOConfig)
    (s : ConservationGridState) (left : ℤ) (n : ℕ) :
    enoDerivativeMagnitude c s left n =
      (n.factorial : ℝ) * |enoNewtonCoefficient c s left n| := by
  unfold enoDerivativeMagnitude enoNewtonCoefficient
  rw [appendixENO_highest_derivative_coefficient _ _ (appendixStencil_degree c s left n)]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ))]

/-- The polynomial and the selected stencil are both retained by the update. -/
structure AppendixENOState where
  stencil : ENOStencilState
  polynomial : Polynomial ℝ

/-- The rightmost selected index k_max = k_min + M. -/
def AppendixENOState.right (a : AppendixENOState) : ℤ :=
  a.stencil.left + (a.stencil.degree : ℤ)

/-- R^1 = Psi_j + (X-x_j) * Psi[x_j,x_(j+1)]. On the uniform
grid the first divided difference is (Psi_(j+1)-Psi_j)/dx. -/
def appendixENOInitial (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) : AppendixENOState where
  stencil := { left := j, degree := 1 }
  polynomial := Polynomial.C (s.values j) +
    (Polynomial.X - Polynomial.C (enoNode c j)) *
      Polynomial.C ((s.values (j + 1) - s.values j) / c.dx)

/-- Extend a degree-(M-1) state by one adjacent node. The right candidate
coefficient is a_M and the left candidate coefficient is b_M. The nodal
polynomial is exactly the product over the old indices k_min,...,k_max. -/
def appendixENOStep (c : ENOConfig) (s : ConservationGridState)
    (current : AppendixENOState) : AppendixENOState :=
  let d := current.stencil.degree
  let left := current.stencil.left
  let a := enoNewtonCoefficient c s left (d + 1)
  let b := enoNewtonCoefficient c s (left - 1) (d + 1)
  let factor := Lagrange.nodal (Finset.univ : Finset (Fin (d + 1)))
    (fun i => enoNode c (left + (i.val : ℤ)))
  if |a| ≥ |b| then
    { stencil := { left := left - 1, degree := d + 1 }
      polynomial := current.polynomial + Polynomial.C b * factor }
  else
    { stencil := { left := left, degree := d + 1 }
      polynomial := current.polynomial + Polynomial.C a * factor }

/-- Relation between consecutive Appendix B states. It imposes only the
actual update equation, not interpolation or minimization conclusions. -/
structure AppendixENOUpdate (c : ENOConfig) (s : ConservationGridState)
    (current next : AppendixENOState) : Prop where
  equation : next = appendixENOStep c s current

/-- k extensions of the linear initial polynomial, representing R^(k+1). -/
def appendixENOState (c : ENOConfig) (s : ConservationGridState) (j : ℤ) :
    ℕ → AppendixENOState
  | 0 => appendixENOInitial c s j
  | k + 1 => appendixENOStep c s (appendixENOState c s j k)

/-- R^M as a polynomial to be restricted to the closed cell [x_j,x_(j+1)].
The existing configuration guarantees M = c.order is positive. -/
def appendixENOCellPolynomial (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) : Polynomial ℝ :=
  (appendixENOState c s j (c.order - 1)).polynomial

/-- The initial polynomial has the displayed cellwise evaluation. -/
theorem appendixENOInitial_eval (c : ENOConfig) (s : ConservationGridState)
    (j : ℤ) (x : ℝ) :
    (appendixENOInitial c s j).polynomial.eval x = s.values j +
      (x - enoNode c j) * enoNewtonCoefficient c s j 1 := by
  simp [appendixENOInitial, appendixENO_first_coefficient]

/-- The stored degree and stencil width grow by one at each extension. -/
theorem appendixENOState_stencil_degree (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) (k : ℕ) :
    (appendixENOState c s j k).stencil.degree = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [appendixENOState, appendixENOStep]
    split_ifs <;> dsimp only <;> rw [ih]

/-- Each extension can move the left edge by at most one node. -/
lemma appendixENOState_left_lower (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) (k : ℕ) :
    j - (k : ℤ) ≤ (appendixENOState c s j k).stencil.left := by
  induction k with
  | zero => simp [appendixENOState, appendixENOInitial]
  | succ k ih =>
    simp only [appendixENOState, appendixENOStep]
    split_ifs <;> dsimp only <;> push_cast <;> omega

/-- The selected consecutive block contains the left endpoint of the cell. -/
theorem appendixENOState_contains_left (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) (k : ℕ) :
    (appendixENOState c s j k).stencil.left ≤ j := by
  induction k with
  | zero => simp [appendixENOState, appendixENOInitial]
  | succ k ih =>
    simp only [appendixENOState, appendixENOStep]
    split_ifs <;> dsimp only <;> omega

/-- The selected consecutive block contains the right endpoint of the cell. -/
theorem appendixENOState_contains_right (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) (k : ℕ) :
    j + 1 ≤ (appendixENOState c s j k).right := by
  have hl := appendixENOState_left_lower c s j k
  unfold AppendixENOState.right
  rw [appendixENOState_stencil_degree]
  push_cast
  omega

/-- The explicit Newton recursion gives the canonical interpolating polynomial
on precisely the selected stencil. -/
theorem appendixENOState_eq_interpolant (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) (k : ℕ) :
    (appendixENOState c s j k).polynomial =
      enoStencilPolynomial c s (appendixENOState c s j k).stencil.left (k + 1) := by
  have hall : ∀ k, (appendixENOState c s j k).polynomial =
      enoStencilPolynomial c s (appendixENOState c s j k).stencil.left
        (appendixENOState c s j k).stencil.degree := by
    intro k
    induction k with
    | zero => exact (appendixENO_affine_interpolant c s j).symm
    | succ k ih =>
      simp only [appendixENOState, appendixENOStep]
      split_ifs <;> dsimp only <;> rw [ih]
      · exact (appendixENO_newton_left c s _ _).symm
      · exact (appendixENO_newton_right c s _ _).symm
  simpa only [appendixENOState_stencil_degree] using hall k

/-- R^M interpolates the M+1 consecutive selected grid values. -/
theorem appendixENOCellPolynomial_interpolates (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) (i : Fin (c.order + 1)) :
    let left := (appendixENOState c s j (c.order - 1)).stencil.left
    (appendixENOCellPolynomial c s j).eval (enoNode c (left + (i.val : ℤ))) =
      s.values (left + (i.val : ℤ)) := by
  have hM : c.order - 1 + 1 = c.order := by have := c.order_pos; omega
  dsimp only
  unfold appendixENOCellPolynomial
  rw [appendixENOState_eq_interpolant, hM]
  exact appendixStencil_eval c s _ _ i

/-- The constructed polynomial has degree at most M, including degenerate data. -/
theorem appendixENOCellPolynomial_degree (c : ENOConfig)
    (s : ConservationGridState) (j : ℤ) :
    (appendixENOCellPolynomial c s j).natDegree ≤ c.order := by
  have hM : c.order - 1 + 1 = c.order := by have := c.order_pos; omega
  unfold appendixENOCellPolynomial
  rw [appendixENOState_eq_interpolant, hM]
  exact appendixStencil_degree c s _ _

/-- The chosen extension's highest derivative is no larger than the left
candidate's. This is a local comparison of the two permitted extensions. -/
theorem appendixENOStep_le_left (c : ENOConfig) (s : ConservationGridState)
    (current : AppendixENOState) :
    enoDerivativeMagnitude c s (appendixENOStep c s current).stencil.left
        (current.stencil.degree + 1) ≤
      enoDerivativeMagnitude c s (current.stencil.left - 1)
        (current.stencil.degree + 1) := by
  unfold appendixENOStep
  dsimp only
  split_ifs with h
  · exact le_rfl
  · dsimp only
    rw [appendixENO_derivative_magnitude_coefficient,
      appendixENO_derivative_magnitude_coefficient]
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) (by positivity)

/-- The corresponding local comparison with the right candidate. -/
theorem appendixENOStep_le_right (c : ENOConfig) (s : ConservationGridState)
    (current : AppendixENOState) :
    enoDerivativeMagnitude c s (appendixENOStep c s current).stencil.left
        (current.stencil.degree + 1) ≤
      enoDerivativeMagnitude c s current.stencil.left
        (current.stencil.degree + 1) := by
  unfold appendixENOStep
  dsimp only
  split_ifs with h
  · dsimp only
    rw [appendixENO_derivative_magnitude_coefficient,
      appendixENO_derivative_magnitude_coefficient]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact le_rfl

/-- Coefficient comparison realizes the dependency's derivative comparison
with the Appendix's left tie rule, irrespective of the stored polynomial. -/
lemma appendixENOStep_stencil_eq_algo4 (c : ENOConfig)
    (s : ConservationGridState) (hTie : c.leftOnTie = true)
    (current : AppendixENOState) :
    (appendixENOStep c s current).stencil = enoExtendStencil c s current.stencil := by
  have hf : (0 : ℝ) < ((current.stencil.degree + 1).factorial : ℝ) := by positivity
  unfold appendixENOStep enoExtendStencil
  dsimp only
  simp only [appendixENO_derivative_magnitude_coefficient, hTie, and_true,
    mul_lt_mul_iff_right₀ hf, mul_right_inj' (ne_of_gt hf), ← le_iff_lt_or_eq]
  split_ifs <;> rfl

/-- Iterating the matching stencil steps gives the dependency's stencil. -/
lemma appendixENOState_stencil_eq_algo4 (c : ENOConfig)
    (s : ConservationGridState) (hTie : c.leftOnTie = true) (j : ℤ) (k : ℕ) :
    (appendixENOState c s j k).stencil = enoStencil c s j k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (appendixENOStep c s (appendixENOState c s j k)).stencil =
      enoExtendStencil c s (enoStencil c s j k)
    rw [appendixENOStep_stencil_eq_algo4 c s hTie, ih]

/-- Appendix B realizes the dependency's ENO reconstruction when its tie
choice is set to the left, as explicitly prescribed in this appendix. -/
theorem appendixENOCellPolynomial_eq_algo4 (c : ENOConfig)
    (s : ConservationGridState) (hTie : c.leftOnTie = true) (j : ℤ) :
    appendixENOCellPolynomial c s j = enoCellPolynomial c s j := by
  have hM : c.order - 1 + 1 = c.order := by have := c.order_pos; omega
  unfold appendixENOCellPolynomial enoCellPolynomial
  rw [appendixENOState_eq_interpolant, hM, appendixENOState_stencil_eq_algo4 c s hTie]

end OsherSethian1988
