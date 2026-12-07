import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.ext_thm_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_1999_former1.items.algo_2

namespace BurkeQian

/-- Super-linear convergence of a sequence to `zbar`. -/
def SuperlinearlyConvergesTo {E : Type*} [NormedAddCommGroup E] (z : ℕ → E) (zbar : E) : Prop :=
  Filter.Tendsto (fun k => ‖z (k + 1) - zbar‖ / ‖z k - zbar‖) Filter.atTop (nhds 0)

/-- A finite-dimensional coordinate norm used for the matrix bounds in Theorem 3. -/
def bfgsMatrixEntryNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

/-- The coordinate norm of a linear map on finite-dimensional real vectors. -/
noncomputable def bfgsLinearMapEntryNorm {n : ℕ} (J : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ℝ :=
  ∑ i, ∑ j, |J (fun l => if l = j then 1 else 0) i|

/-- Elementary scalar parameters for the restricted affine case. -/
lemma bfgs_scalar_parameters (t : ℝ) (ht : 12 ≤ t) :
    0 < t / (1 + t) ∧ t / (1 + t) < 1 ∧ 1 < (1 + t) / t := by
  have htpos : 0 < t := by linarith
  have hden : 0 < 1 + t := by linarith
  exact ⟨div_pos htpos hden, (div_lt_one hden).2 (by linarith),
    (one_lt_div htpos).2 (by linarith)⟩

/-- The actual matrix update in dimension one reduces to the secant quotient.
This is an algebraic obligation, not an additional hypothesis on the run. -/
lemma bfgs_scalar_update (H : Matrix (Fin 1) (Fin 1) ℝ) (d s : Fin 1 → ℝ)
    (hcurvature : 0 < dotProduct d s) :
    bfgsUpdate H d s 0 0 = s 0 / d 0 := by
  have hpos : 0 < d 0 * s 0 := by simpa [dotProduct, Fin.sum_univ_one] using hcurvature
  have hd : d 0 ≠ 0 := by intro h; simp [h] at hpos
  have hs : s 0 ≠ 0 := by intro h; simp [h] at hpos
  rw [bfgsUpdate, if_pos hcurvature]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Pi.smul_apply, smul_eq_mul, outer, Pi.add_apply, Pi.sub_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  field_simp
  <;> ring

/-- The reset threshold accepts the affine inverse secant when `t ≥ 12`. -/
lemma bfgs_scalar_reset_threshold (t : ℝ) (ht : 12 ≤ t) :
    1 / t ≤ (19 / 20 : ℝ) * (t / (2 + 5 * t)) := by
  have htpos : 0 < t := by linarith
  have hden : 0 < 2 + 5 * t := by linarith
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ htpos hden).2
  nlinarith [sq_nonneg (t - 12)]

private lemma scalar_euclidean_norm (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ = |v 0| := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma scalar_euclidean_ext (x y : EuclideanSpace ℝ (Fin 1))
    (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

private lemma scalar_coordinate_norm (v : Fin 1 → ℝ) :
    bfgsCoordinateNorm v = |v 0| := by
  exact scalar_euclidean_norm (WithLp.toLp 2 v)

private lemma scalar_step (alg : BFGSUpdating (n := 1)) (k : ℕ) :
    alg.z (k + 1) 0 = alg.z k 0 + alg.H k 0 0 * alg.w k 0 := by
  rw [alg.z_eq, alg.run.step]
  simp [alg.H_eq, Matrix.mulVec, dotProduct, ← alg.z_eq, ← alg.w_eq]

section ScalarAffineRun

variable (alg : BFGSUpdating (n := 1)) (a lambda : ℝ)
variable (ha : 0 < a) (hlambda : 1 ≤ lambda) (hlarge : 12 ≤ lambda * a)
variable (hT : ∀ x, alg.T x = {a • (x - alg.zbar)})
variable (hc : ∀ k, alg.run.c k = lambda)
variable (hexact : ∀ k, alg.run.w k = alg.run.d k)

include ha hlambda hlarge hT hc hexact

/-- Solve the stored proximal residual equation for the affine operator. -/
lemma bfgs_scalar_resolvent :
    ∀ k, alg.w k 0 = -(lambda * a / (1 + lambda * a)) *
      (alg.z k 0 - alg.zbar 0) := by
  intro k
  rcases alg.run.isResidual k with ⟨p, v, hv, hz, hd⟩
  rw [hT] at hv
  have hv' : v = a • (p - alg.zbar) := Set.mem_singleton_iff.mp hv
  have hz' := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hz
  have hd' := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) hd
  simp only [hc, hv', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] at hz' hd'
  rw [alg.w_eq, hexact, alg.z_eq]
  have hden : 1 + lambda * a ≠ 0 := by linarith
  field_simp
  nlinarith

/-- Away from the solution the stored Euclidean acceptance parameter is constant. -/
lemma bfgs_scalar_gamma (k : ℕ) (hk : alg.run.z k ≠ alg.zbar) :
    alg.gamma k = lambda * a / (2 + 5 * (lambda * a)) := by
  have htpos : 0 < lambda * a := by linarith
  have hb := (bfgs_scalar_parameters (lambda * a) hlarge).1
  have he : alg.z k 0 - alg.zbar 0 ≠ 0 := by
    intro h
    apply hk
    apply scalar_euclidean_ext
    simpa [alg.z_eq] using sub_eq_zero.mp h
  have heabs : |alg.z k 0 - alg.zbar 0| ≠ 0 := abs_ne_zero.mpr he
  rw [alg.gamma_eq, acceptanceParameter, ← hexact k,
    scalar_euclidean_norm, scalar_euclidean_norm]
  simp only [PiLp.sub_apply, ← alg.w_eq, ← alg.z_eq]
  rw [bfgs_scalar_resolvent alg a lambda ha hlambda hlarge hT hc hexact,
    abs_mul, abs_neg, abs_of_pos hb]
  field_simp
  <;> ring

variable (hxi : ∀ k, alg.xi (k + 1) = (19 / 20 : ℝ))
variable (hestimate : ∀ k, alg.gammaTilde (k + 1) = alg.gamma (k + 1))
variable (hstart : alg.run.z 0 ≠ alg.zbar)

include hxi hestimate hstart

/-- The initial scalar secant, its accepted update, and the second iterate.
Use the residual reduction, scalar update and reset-threshold lemmas. -/
lemma bfgs_scalar_first_update :
    alg.z 1 0 - alg.zbar 0 = (alg.z 0 0 - alg.zbar 0) / (1 + lambda * a) ∧
    0 < dotProduct (alg.d 0) (alg.s 0) ∧
    alg.Hhat 1 0 0 = (1 + lambda * a) / (lambda * a) ∧
    alg.H 1 0 0 = (1 + lambda * a) / (lambda * a) ∧
    alg.run.z 2 = alg.zbar := by
  let t := lambda * a
  let b := t / (1 + t)
  have ht : 12 ≤ t := hlarge
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have hden : 1 + t ≠ 0 := by linarith
  have hb : 0 < b := (bfgs_scalar_parameters t ht).1
  have hbne : b ≠ 0 := ne_of_gt hb
  have hr : ∀ k, alg.w k 0 = -b * (alg.z k 0 - alg.zbar 0) :=
    bfgs_scalar_resolvent alg a lambda ha hlambda hlarge hT hc hexact
  have he0 : alg.z 0 0 - alg.zbar 0 ≠ 0 := by
    intro h
    apply hstart
    apply scalar_euclidean_ext
    simpa [alg.z_eq] using sub_eq_zero.mp h
  have hstep0 := scalar_step alg 0
  have hH0 : alg.H 0 0 0 = 1 := by rw [alg.initial.1]; simp
  rw [hH0] at hstep0
  have he1 : alg.z 1 0 - alg.zbar 0 =
      (alg.z 0 0 - alg.zbar 0) / (1 + t) := by
    rw [hr 0] at hstep0
    dsimp [b] at hstep0
    apply (eq_div_iff hden).2
    field_simp at hstep0
    nlinarith [hstep0]
  have hw0 : alg.w 0 0 ≠ 0 := by rw [hr]; exact mul_ne_zero (neg_ne_zero.mpr hbne) he0
  have hs0 : alg.s 0 0 = alg.w 0 0 := by
    simp only [alg.s_eq, Pi.sub_apply]
    linarith [hstep0]
  have hd0 : alg.d 0 0 = b * alg.w 0 0 := by
    simp only [alg.d_eq, Pi.sub_apply]
    rw [hr 1, hr 0] at *
    nlinarith [hstep0]
  have hcurv : 0 < dotProduct (alg.d 0) (alg.s 0) := by
    simp only [dotProduct, Fin.sum_univ_one, hd0, hs0]
    nlinarith [sq_pos_of_ne_zero hw0]
  have hhat : alg.Hhat 1 0 0 = (1 + t) / t := by
    rw [alg.update 0, bfgs_scalar_update _ _ _ hcurv, hd0, hs0]
    dsimp [b]
    field_simp
  have he1ne : alg.z 1 0 - alg.zbar 0 ≠ 0 := by
    rw [he1]
    exact div_ne_zero he0 hden
  have hz1ne : alg.run.z 1 ≠ alg.zbar := by
    intro h
    apply he1ne
    rw [alg.z_eq, h]
    simp
  have hgamma : alg.gamma 1 = t / (2 + 5 * t) :=
    bfgs_scalar_gamma alg a lambda ha hlambda hlarge hT hc hexact 1 hz1ne
  have habs : |1 - (1 + t) / t| = 1 / t := by
    rw [abs_of_nonpos (by linarith [(bfgs_scalar_parameters t ht).2.2])]
    field_simp
    <;> ring
  have haccept : bfgsCoordinateNorm
      (Matrix.mulVec (1 - alg.Hhat 1) (alg.w 1)) ≤
      alg.xi 1 * alg.gammaTilde 1 * bfgsCoordinateNorm (alg.w 1) := by
    rw [scalar_coordinate_norm, scalar_coordinate_norm]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.one_apply_eq, hhat, abs_mul, habs]
    rw [hxi 0, hestimate 0, hgamma]
    exact mul_le_mul_of_nonneg_right (bfgs_scalar_reset_threshold t ht) (abs_nonneg _)
  have hH1 : alg.H 1 0 0 = (1 + t) / t := by
    rw [alg.reset_rule 0, if_neg (not_lt.mpr haccept)]
    exact hhat
  have hz2 : alg.run.z 2 = alg.zbar := by
    apply scalar_euclidean_ext
    rw [← alg.z_eq]
    have hstep1 := scalar_step alg 1
    rw [hH1, hr 1] at hstep1
    dsimp [b] at hstep1
    have hcancel : (1 + t) / t * (-(t / (1 + t)) *
        (alg.z 1 0 - alg.zbar 0)) = -(alg.z 1 0 - alg.zbar 0) := by
      field_simp
      <;> ring
    rw [hcancel] at hstep1
    linarith
  exact ⟨he1, hcurv, hhat, hH1, hz2⟩

omit hstart in
private lemma scalar_accept (k : ℕ)
    (hh : alg.Hhat (k + 1) 0 0 = (1 + lambda * a) / (lambda * a)) :
    alg.H (k + 1) 0 0 = (1 + lambda * a) / (lambda * a) := by
  have htpos : 0 < lambda * a := by linarith
  have htne : lambda * a ≠ 0 := ne_of_gt htpos
  have habs : |1 - (1 + lambda * a) / (lambda * a)| = 1 / (lambda * a) := by
    rw [abs_of_nonpos (by linarith [(bfgs_scalar_parameters (lambda * a) hlarge).2.2])]
    field_simp
    <;> ring
  have haccept : bfgsCoordinateNorm
      (Matrix.mulVec (1 - alg.Hhat (k + 1)) (alg.w (k + 1))) ≤
      alg.xi (k + 1) * alg.gammaTilde (k + 1) *
        bfgsCoordinateNorm (alg.w (k + 1)) := by
    rw [scalar_coordinate_norm, scalar_coordinate_norm]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.one_apply_eq, hh, abs_mul, habs]
    by_cases hw : alg.w (k + 1) 0 = 0
    · simp [hw]
    have hz : alg.run.z (k + 1) ≠ alg.zbar := by
      intro hz
      apply hw
      rw [bfgs_scalar_resolvent alg a lambda ha hlambda hlarge hT hc hexact,
        alg.z_eq, hz]
      simp
    rw [hxi k, hestimate k,
      bfgs_scalar_gamma alg a lambda ha hlambda hlarge hT hc hexact (k + 1) hz]
    exact mul_le_mul_of_nonneg_right
      (bfgs_scalar_reset_threshold (lambda * a) hlarge) (abs_nonneg _)
  rw [alg.reset_rule, if_neg (not_lt.mpr haccept)]
  exact hh

/-- Propagate the accepted affine secant and the terminal zero residual.
Strict curvature is asserted only at the first two secants. -/
lemma bfgs_scalar_terminal_invariant :
    (∀ k, 1 ≤ k → alg.H k 0 0 = (1 + lambda * a) / (lambda * a) ∧
      alg.Hhat k 0 0 = (1 + lambda * a) / (lambda * a)) ∧
    (∀ k, 2 ≤ k → alg.run.z k = alg.zbar ∧ alg.run.w k = 0) ∧
    (∀ k, k ≤ 1 → 0 < dotProduct (alg.d k) (alg.s k)) ∧
    (∀ k, 2 ≤ k → alg.d k = 0 ∧ alg.s k = 0) := by
  let t := lambda * a
  let b := t / (1 + t)
  have ht : 12 ≤ t := hlarge
  have htpos : 0 < t := by linarith
  have htne : t ≠ 0 := ne_of_gt htpos
  have hden : 1 + t ≠ 0 := by linarith
  have hb : 0 < b := (bfgs_scalar_parameters t ht).1
  have hbne : b ≠ 0 := ne_of_gt hb
  have hr : ∀ k, alg.w k 0 = -b * (alg.z k 0 - alg.zbar 0) :=
    bfgs_scalar_resolvent alg a lambda ha hlambda hlarge hT hc hexact
  have hd : ∀ k, alg.d k 0 = b * alg.s k 0 := by
    intro k
    simp only [alg.d_eq, alg.s_eq, Pi.sub_apply, hr]
    ring
  have hfirst := bfgs_scalar_first_update alg a lambda ha hlambda hlarge hT hc hexact
    hxi hestimate hstart
  have hm : ∀ j, alg.H (j + 1) 0 0 = (1 + t) / t ∧
      alg.Hhat (j + 1) 0 0 = (1 + t) / t := by
    intro j
    induction j with
    | zero => exact ⟨hfirst.2.2.2.1, hfirst.2.2.1⟩
    | succ j ih =>
      have hh : alg.Hhat (j + 1 + 1) 0 0 = (1 + t) / t := by
        by_cases hs : alg.s (j + 1) 0 = 0
        · have hcurv : ¬ 0 < dotProduct (alg.d (j + 1)) (alg.s (j + 1)) := by
            simp [dotProduct, hs]
          rw [alg.update, bfgsUpdate, if_neg hcurv]
          exact ih.2
        · have hcurv : 0 < dotProduct (alg.d (j + 1)) (alg.s (j + 1)) := by
            simp only [dotProduct, Fin.sum_univ_one, hd]
            nlinarith [sq_pos_of_ne_zero hs]
          rw [alg.update, bfgs_scalar_update _ _ _ hcurv, hd]
          dsimp [b]
          field_simp
      exact ⟨scalar_accept alg a lambda ha hlambda hlarge hT hc hexact hxi hestimate
        (j + 1) hh, hh⟩
  have hwzero : ∀ k, alg.run.z k = alg.zbar → alg.run.w k = 0 := by
    intro k hz
    apply scalar_euclidean_ext
    rw [← alg.w_eq, hr, alg.z_eq, hz]
    simp
  have hzterm : ∀ j, alg.run.z (j + 2) = alg.zbar ∧ alg.run.w (j + 2) = 0 := by
    intro j
    induction j with
    | zero => exact ⟨hfirst.2.2.2.2, hwzero 2 hfirst.2.2.2.2⟩
    | succ j ih =>
      have hz : alg.run.z (j + 2 + 1) = alg.zbar := by
        rw [alg.run.step, ih.1, ih.2, map_zero, add_zero]
      exact ⟨hz, hwzero (j + 2 + 1) hz⟩
  have hterminal : ∀ k, 2 ≤ k → alg.run.z k = alg.zbar ∧ alg.run.w k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa [Nat.add_comm] using hzterm j
  have he0 : alg.z 0 0 - alg.zbar 0 ≠ 0 := by
    intro h
    apply hstart
    apply scalar_euclidean_ext
    simpa [alg.z_eq] using sub_eq_zero.mp h
  have he1 : alg.z 1 0 - alg.zbar 0 ≠ 0 := by
    rw [hfirst.1]
    exact div_ne_zero he0 hden
  have hs1 : alg.s 1 0 ≠ 0 := by
    simp only [alg.s_eq, Pi.sub_apply, alg.z_eq, hfirst.2.2.2.2]
    intro h
    apply he1
    rw [alg.z_eq]
    linarith
  have hcurv1 : 0 < dotProduct (alg.d 1) (alg.s 1) := by
    simp only [dotProduct, Fin.sum_univ_one, hd]
    nlinarith [sq_pos_of_ne_zero hs1]
  refine ⟨?_, hterminal, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa [Nat.add_comm] using hm j
  · intro k hk
    interval_cases k
    · exact hfirst.2.1
    · exact hcurv1
  · intro k hk
    constructor
    · ext i
      simp [alg.d_eq, alg.w_eq, (hterminal k hk).2,
        (hterminal (k + 1) (by omega)).2]
    · ext i
      simp [alg.s_eq, alg.z_eq, (hterminal k hk).1,
        (hterminal (k + 1) (by omega)).1]

/-- Two-sided inverse matrices are determined by the scalar trajectory. -/
lemma bfgs_scalar_inverse_entries (Hinv : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (hinverse : ∀ k, Hinv k * alg.H k = 1 ∧ alg.H k * Hinv k = 1) :
    ∀ k, Hinv k 0 0 = if k = 0 then 1 else lambda * a / (1 + lambda * a) := by
  have hinv := bfgs_scalar_terminal_invariant alg a lambda ha hlambda hlarge hT hc hexact
    hxi hestimate hstart
  have htne : lambda * a ≠ 0 := by linarith
  have hden : 1 + lambda * a ≠ 0 := by linarith
  intro k
  have hprod := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) (hinverse k).1
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hprod
  by_cases hk : k = 0
  · subst k
    simp [alg.initial.1] at hprod
    simpa using hprod
  · rw [if_neg hk]
    rw [(hinv.1 k (by omega)).1] at hprod
    apply (eq_div_iff hden).2
    field_simp at hprod
    nlinarith [hprod]

/-- Restricted variant of the cited Theorem 3: exact scalar BFGS for an
affine monotone operator, with the stated control sequences and `lambda*a ≥ 12`.
The finite-termination argument is a local mathematical deduction, not a
reconstruction of the citation's general theorem. See the round-2 revision draft.
All convergence norms are those of the run's Euclidean space; matrix bounds
use the existing entry norm. The error ratio uses total real division. -/
theorem external_bfgs_superlinear_convergence
    (Hinv : ℕ → Matrix (Fin 1) (Fin 1) ℝ)
    (hinverse : ∀ k, Hinv k * alg.H k = 1 ∧ alg.H k * Hinv k = 1) :
    (∀ k, 2 ≤ k → alg.run.z k = alg.zbar ∧ alg.run.w k = 0) ∧
    (∀ k, alg.H k = alg.Hhat k) ∧
    (∀ k, bfgsMatrixEntryNorm (alg.H k) ≤ (1 + lambda * a) / (lambda * a)) ∧
    (∀ k, bfgsMatrixEntryNorm (alg.Hhat k) ≤ (1 + lambda * a) / (lambda * a)) ∧
    (∀ k, bfgsMatrixEntryNorm (Hinv k) ≤ 1) ∧
    (∀ k, 0 ≤ dotProduct (alg.d k) (alg.s k)) ∧
    (∀ k, k ≤ 1 → 0 < dotProduct (alg.d k) (alg.s k)) ∧
    Filter.Tendsto alg.run.z Filter.atTop (nhds alg.zbar) ∧
    SuperlinearlyConvergesTo alg.run.z alg.zbar := by
  have hi := bfgs_scalar_terminal_invariant alg a lambda ha hlambda hlarge hT hc hexact
    hxi hestimate hstart
  have hinv := bfgs_scalar_inverse_entries alg a lambda ha hlambda hlarge hT hc hexact
    hxi hestimate hstart Hinv hinverse
  have hpar := bfgs_scalar_parameters (lambda * a) hlarge
  have hhpos : 0 < (1 + lambda * a) / (lambda * a) := by linarith [hpar.2.2]
  have heq : ∀ k, alg.H k = alg.Hhat k := by
    intro k
    by_cases hk : k = 0
    · subst k
      rw [alg.initial.1, alg.initial.2]
    · ext i j
      fin_cases i
      fin_cases j
      change alg.H k 0 0 = alg.Hhat k 0 0
      rw [(hi.1 k (by omega)).1, (hi.1 k (by omega)).2]
  have hbound : ∀ k, bfgsMatrixEntryNorm (alg.H k) ≤
      (1 + lambda * a) / (lambda * a) := by
    intro k
    simp only [bfgsMatrixEntryNorm, Fin.sum_univ_one]
    by_cases hk : k = 0
    · subst k
      simp only [alg.initial.1, Matrix.one_apply_eq, abs_one]
      exact hpar.2.2.le
    · rw [(hi.1 k (by omega)).1, abs_of_pos hhpos]
  refine ⟨hi.2.1, heq, hbound, ?_, ?_, ?_, hi.2.2.1, ?_, ?_⟩
  · intro k
    rw [← heq k]
    exact hbound k
  · intro k
    simp only [bfgsMatrixEntryNorm, Fin.sum_univ_one, hinv]
    split_ifs
    · norm_num
    · rw [abs_of_pos hpar.1]
      exact hpar.2.1.le
  · intro k
    by_cases hk : k ≤ 1
    · exact (hi.2.2.1 k hk).le
    · rw [(hi.2.2.2 k (by omega)).1]
      simp [dotProduct]
  · apply Filter.Tendsto.congr' ?_ tendsto_const_nhds
    exact Filter.eventually_atTop.2 ⟨2, fun k hk => ((hi.2.1 k hk).1).symm⟩
  · unfold SuperlinearlyConvergesTo
    apply Filter.Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
    apply Filter.eventually_atTop.2
    refine ⟨2, fun k hk => ?_⟩
    simp [(hi.2.1 k hk).1, (hi.2.1 (k + 1) (by omega)).1]

end ScalarAffineRun

end BurkeQian
