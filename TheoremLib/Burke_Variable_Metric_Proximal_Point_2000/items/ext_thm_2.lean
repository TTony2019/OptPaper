import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_4

/- Inlined from `TheoremLib.Bonnans_Variable_Metric_Proximal_Point_1995.items.def_8`. -/
section
/-- The BFGS rank-two update (4.1). -/
noncomputable def BFGS {N : Type*} [Fintype N] [DecidableEq N]
    (M : Matrix N N ℝ) (y s : N → ℝ) : Matrix N N ℝ :=
  M - (dotProduct (Matrix.mulVec M s) s)⁻¹ • (Matrix.vecMulVec (Matrix.mulVec M s) (Matrix.mulVec M s)) +
    (dotProduct y s)⁻¹ • Matrix.vecMulVec y y
end

namespace BurkeVariableMetric

/- The source theorem is a finite-dimensional real-matrix result.  In
particular, trace and determinant are essential to its proof, so the previous
arbitrary-Hilbert-space formulation was not source faithful. -/

/-- A concrete finite-dimensional matrix norm for the boundedness clauses.
All norms on this finite real matrix space are equivalent. -/
def bfgsMatrixNorm {N : Type*} [Fintype N] (A : Matrix N N ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

/-- Strict curvature excludes a zero BFGS step. -/
private theorem bfgs_step_ne_zero_local {N : Type*} [Fintype N]
    (y s : N → ℝ) (hcurvature : 0 < dotProduct y s) : s ≠ 0 := by
  intro hs
  have hzero : dotProduct y s = 0 := by simp [hs]
  linarith

/-- A strictly curved BFGS update of a positive-definite real matrix remains
positive definite.  This is the algebraic prerequisite for every inverse in
the Byrd--Nocedal theorem. -/
private theorem bfgs_posDef_step_local {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (y s : N → ℝ) (hB : B.PosDef)
    (hys : 0 < dotProduct y s) : (BFGS B y s).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [BFGS]
    apply Matrix.IsHermitian.add
    · apply Matrix.IsHermitian.sub hB.isHermitian
      apply Matrix.IsHermitian.smul
      · apply Matrix.IsHermitian.ext
        intro i j
        simp [Matrix.vecMulVec, mul_comm]
      · simp [IsSelfAdjoint]
    · apply Matrix.IsHermitian.smul
      · apply Matrix.IsHermitian.ext
        intro i j
        simp [Matrix.vecMulVec, mul_comm]
      · simp [IsSelfAdjoint]
  intro x hx
  suffices htarget : 0 < dotProduct (Matrix.mulVec (BFGS B y s) x) x by
    simpa [dotProduct_comm] using htarget
  have hs : s ≠ 0 := bfgs_step_ne_zero_local y s hys
  have ha : 0 < dotProduct (Matrix.mulVec B s) s := by
    simpa [dotProduct_comm] using hB.dotProduct_mulVec_pos hs
  have hcross : dotProduct (Matrix.mulVec B s) x = dotProduct (Matrix.mulVec B x) s := by
    have hsymmetric : ∀ i j, B i j = B j i := by
      intro i j
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun hB.isHermitian.eq i) j).symm
    rw [dotProduct_comm]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsymmetric]
    ring
  have hdecomp :
      dotProduct (Matrix.mulVec B
        (x - (dotProduct (Matrix.mulVec B s) x / dotProduct (Matrix.mulVec B s) s) • s))
        (x - (dotProduct (Matrix.mulVec B s) x / dotProduct (Matrix.mulVec B s) s) • s) =
        dotProduct (Matrix.mulVec B x) x -
          dotProduct (Matrix.mulVec B s) x * dotProduct (Matrix.mulVec B s) x /
            dotProduct (Matrix.mulVec B s) s := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    rw [hcross]
    field_simp [ne_of_gt ha]
    ring
  have hformula : dotProduct (Matrix.mulVec (BFGS B y s) x) x =
      dotProduct (Matrix.mulVec B x) x -
        dotProduct (Matrix.mulVec B s) x * dotProduct (Matrix.mulVec B s) x /
          dotProduct (Matrix.mulVec B s) s +
        dotProduct y x * dotProduct y x / dotProduct y s := by
    rw [BFGS, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct,
      IsCentralScalar.op_smul_eq_smul, smul_eq_mul]
    ring
  rw [hformula]
  by_cases hz : x -
      (dotProduct (Matrix.mulVec B s) x / dotProduct (Matrix.mulVec B s) s) • s = 0
  · have hrem : dotProduct (Matrix.mulVec B x) x -
        dotProduct (Matrix.mulVec B s) x * dotProduct (Matrix.mulVec B s) x /
          dotProduct (Matrix.mulVec B s) s = 0 := by
      rw [← hdecomp, hz, Matrix.mulVec_zero]
      simp
    have hx' : x =
        (dotProduct (Matrix.mulVec B s) x / dotProduct (Matrix.mulVec B s) s) • s :=
      sub_eq_zero.mp hz
    have hcoef : dotProduct (Matrix.mulVec B s) x / dotProduct (Matrix.mulVec B s) s ≠ 0 := by
      intro hzero
      apply hx
      rw [hx', hzero]
      simp
    have hyx : dotProduct y x ≠ 0 := by
      rw [hx', dotProduct_smul]
      exact mul_ne_zero hcoef (ne_of_gt hys)
    have hlast : 0 < dotProduct y x * dotProduct y x / dotProduct y s :=
      div_pos (mul_self_pos.mpr hyx) hys
    linarith
  · have hrem : 0 < dotProduct (Matrix.mulVec B x) x -
        dotProduct (Matrix.mulVec B s) x * dotProduct (Matrix.mulVec B s) x /
          dotProduct (Matrix.mulVec B s) s := by
      rw [← hdecomp]
      simpa [dotProduct_comm] using hB.dotProduct_mulVec_pos hz
    have hlast : 0 ≤ dotProduct y x * dotProduct y x / dotProduct y s :=
      div_nonneg (mul_self_nonneg _) (le_of_lt hys)
    linarith

/-- The exact secant identity for one strictly curved BFGS update. -/
private theorem bfgs_secant_step_local {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (y s : N → ℝ) (hB : B.PosDef)
    (hys : 0 < dotProduct y s) : (BFGS B y s).mulVec s = y := by
  have hs : s ≠ 0 := bfgs_step_ne_zero_local y s hys
  have hBs : dotProduct (Matrix.mulVec B s) s ≠ 0 := ne_of_gt <| by
    simpa [dotProduct_comm] using hB.dotProduct_mulVec_pos hs
  have hys' : dotProduct y s ≠ 0 := ne_of_gt hys
  rw [BFGS, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  simp only [Matrix.vecMulVec_mulVec]
  rw [op_smul_eq_smul, op_smul_eq_smul, smul_smul, smul_smul]
  rw [inv_mul_cancel₀ hBs, inv_mul_cancel₀ hys']
  simp

/-- The trace change in a BFGS rank-two update. -/
private theorem bfgs_trace_step_local {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (y s : N → ℝ) :
    Matrix.trace (BFGS B y s) = Matrix.trace B -
      dotProduct (Matrix.mulVec B s) (Matrix.mulVec B s) /
        dotProduct (Matrix.mulVec B s) s + dotProduct y y / dotProduct y s := by
  rw [BFGS, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_vecMulVec, Matrix.trace_vecMulVec]
  simp only [smul_eq_mul]
  ring

open Filter Matrix

open Filter

private noncomputable def bfgsEntropy (x : ℝ) : ℝ := x - 1 - Real.log x

private theorem sq_sqrt_sub_one_le_bfgsEntropy {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x - 1) ^ 2 ≤ bfgsEntropy x := by
  have hs := Real.sqrt_pos.2 hx
  have hlog := Real.log_le_sub_one_of_pos hs
  have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
    simpa [Real.sq_sqrt hx.le] using Real.log_pow (Real.sqrt x) 2
  rw [bfgsEntropy, hlogx]
  nlinarith [Real.sq_sqrt hx.le]

private theorem bfgsEntropy_bounds {x M : ℝ} (hx : 0 < x) (hM : bfgsEntropy x ≤ M) :
    Real.exp (-1 - M) ≤ x ∧ x ≤ (1 + Real.sqrt M) ^ 2 := by
  constructor
  · apply (Real.le_log_iff_exp_le hx).1
    dsimp [bfgsEntropy] at hM
    linarith
  · have hbound := (sq_sqrt_sub_one_le_bfgsEntropy hx).trans hM
    have hM0 := (sq_nonneg _).trans hbound
    have hs := Real.sqrt_nonneg M
    have habs := (sq_le_sq₀ (abs_nonneg (Real.sqrt x - 1)) hs).mp (by
      rw [sq_abs, Real.sq_sqrt hM0]
      exact hbound)
    have hroot : Real.sqrt x ≤ 1 + Real.sqrt M := by
      linarith [(le_abs_self (Real.sqrt x - 1)).trans habs]
    rw [← Real.sq_sqrt hx.le]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr hroot

private theorem tendsto_one_of_bfgsEntropy_tendsto_zero {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n)
    (ha0 : Tendsto (fun n => bfgsEntropy (a n)) atTop (nhds 0)) :
    Tendsto a atTop (nhds 1) := by
  have hbound : Tendsto (fun n => (Real.sqrt (a n) - 1) ^ 2) atTop (nhds 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n => sq_sqrt_sub_one_le_bfgsEntropy (ha n)) ha0
  have habs : Tendsto (fun n => |Real.sqrt (a n) - 1|) atTop (nhds 0) := by
    have hsq : Tendsto (fun n => Real.sqrt ((Real.sqrt (a n) - 1) ^ 2))
        atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hbound
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq
  have hdiff : Tendsto (fun n => Real.sqrt (a n) - 1) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have hsqrt : Tendsto (fun n => Real.sqrt (a n)) atTop (nhds 1) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const 1
  simpa only [Real.sq_sqrt (ha _).le, one_pow] using hsqrt.pow 2

private theorem abs_log_le_two_mul_error {x e : ℝ}
    (hx : (1 / 2 : ℝ) ≤ x) (he : |x - 1| ≤ e) :
    |Real.log x| ≤ 2 * e := by
  have hxpos : 0 < x := by linarith
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hupper := Real.log_le_sub_one_of_pos hxpos
  have hlower : 1 - x⁻¹ ≤ Real.log x := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.2 hxpos)
    rw [Real.log_inv] at hi
    linarith
  rcases abs_le.mp he with ⟨hle, hge⟩
  apply abs_le.mpr
  refine ⟨?_, by linarith⟩
  have hi : x⁻¹ - 1 ≤ 2 * e := by
    rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hxpos]
    nlinarith [mul_nonneg he0 (sub_nonneg.2 hx)]
  linarith

private theorem summable_of_potential_descent {potential loss error : ℕ → ℝ}
    (k₀ : ℕ) (hpotential : ∀ k ≥ k₀, 0 ≤ potential k)
    (hloss : ∀ k ≥ k₀, 0 ≤ loss k)
    (herror : ∀ k ≥ k₀, 0 ≤ error k)
    (herror_sum : Summable error)
    (hstep : ∀ k ≥ k₀, potential (k + 1) + loss k ≤ potential k + error k) :
    Summable (fun n => loss (n + k₀)) ∧
      ∀ n, potential (n + k₀) ≤ potential k₀ + ∑' i, error (i + k₀) := by
  have hprefix : ∀ n,
      potential (n + k₀) + ∑ i ∈ Finset.range n, loss (i + k₀) ≤
        potential k₀ + ∑ i ∈ Finset.range n, error (i + k₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_add]
      linarith [hstep (n + k₀) (by omega)]
  have hsum : Summable (fun i => error (i + k₀)) := (summable_nat_add_iff k₀).2 herror_sum
  have hbound : ∀ n, (∑ i ∈ Finset.range n, error (i + k₀)) ≤ ∑' i, error (i + k₀) :=
    fun n => hsum.sum_le_tsum _ (fun i _ => herror _ (by omega))
  constructor
  · apply summable_of_sum_range_le (fun i => hloss _ (by omega))
      (c := potential k₀ + ∑' i, error (i + k₀))
    intro n
    linarith [hprefix n, hbound n, hpotential (n + k₀) (by omega)]
  · intro n
    have ht : 0 ≤ ∑ i ∈ Finset.range n, loss (i + k₀) :=
      Finset.sum_nonneg (fun i _ => hloss _ (by omega))
    linarith [hprefix n, hbound n]

open Matrix

private theorem bfgs_det_update_local {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (y s : N → ℝ) (hB : B.PosDef)
    (hys : 0 < dotProduct y s) :
    (BFGS B y s).det = B.det * (dotProduct y s / dotProduct (B.mulVec s) s) := by
  let b := B.mulVec s
  let α := dotProduct y s
  let β := dotProduct b s
  have hs : s ≠ 0 := by
    intro heq
    simp [heq] at hys
  have hβ : 0 < β := by
    rw [show β = dotProduct s (B.mulVec s) from dotProduct_comm _ _]
    simpa using hB.dotProduct_mulVec_pos hs
  have hα : 0 < α := hys
  let U : Matrix N (Fin 2) ℝ := fun i j => if j = 0 then b i else y i
  let V : Matrix (Fin 2) N ℝ := fun i j => if i = 0 then -β⁻¹ * b j else α⁻¹ * y j
  have hupdate : BFGS B y s = B + U * V := by
    ext i j
    simp [BFGS, Matrix.mul_apply, Fin.sum_univ_two, U, V, b, α, β,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hunit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hib : B⁻¹ *ᵥ b = s := by
    dsimp [b]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hunit, Matrix.one_mulVec]
  let t := B⁻¹ *ᵥ y
  have hsymm : Bᵀ = B := by simpa [Matrix.conjTranspose] using hB.isHermitian
  have hvec : b ᵥ* B⁻¹ = s := by
    rw [show b ᵥ* B⁻¹ = (B⁻¹)ᵀ *ᵥ b by
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct_comm]]
    rw [Matrix.transpose_nonsing_inv, hsymm]
    exact hib
  have hcross : dotProduct b t = α := by
    rw [show t = B⁻¹ *ᵥ y from rfl, Matrix.dotProduct_mulVec, hvec]
    exact dotProduct_comm _ _
  let W := 1 + V * B⁻¹ * U
  have hw (i j : Fin 2) :
      W i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
        dotProduct (fun k => V i k) (B⁻¹ *ᵥ (fun k => U k j)) := by
    simp [W, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hw00 : W 0 0 = 0 := by
    rw [hw]
    simp only [U, V, if_pos rfl, Matrix.one_apply_eq]
    rw [hib, show (fun k => -β⁻¹ * b k) = (-β⁻¹) • b by rfl, smul_dotProduct]
    change 1 + -β⁻¹ * β = 0
    field_simp [hβ.ne'] <;> ring
  have hw01 : W 0 1 = -β⁻¹ * α := by
    rw [hw]
    simp only [U, V, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add]
    rw [show (fun k => -β⁻¹ * b k) = (-β⁻¹) • b by rfl, smul_dotProduct]
    change -β⁻¹ * dotProduct b t = _
    rw [hcross]
  have hw10 : W 1 0 = 1 := by
    rw [hw]
    simp only [U, V, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
    rw [hib, show (fun k => α⁻¹ * y k) = α⁻¹ • y by rfl, smul_dotProduct]
    exact inv_mul_cancel₀ hα.ne'
  rw [hupdate, Matrix.det_add_mul U V hunit]
  change B.det * W.det = _
  rw [Matrix.det_fin_two, hw00, hw01, hw10, zero_mul, mul_one, zero_sub]
  change B.det * -(-β⁻¹ * α) = B.det * (α / β)
  ring

open Matrix

private def dotSq {N : Type*} [Fintype N] (x : N → ℝ) : ℝ :=
  dotProduct x x

private noncomputable def eucl {N : Type*} [Fintype N] (x : N → ℝ) : ℝ :=
  Real.sqrt (dotSq x)

private theorem dotSq_nonneg {N : Type*} [Fintype N] (x : N → ℝ) : 0 ≤ dotSq x := by
  simp only [dotSq, dotProduct, ← pow_two]
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem dotSq_pos {N : Type*} [Fintype N] {x : N → ℝ} (hx : x ≠ 0) :
    0 < dotSq x :=
  lt_of_le_of_ne (dotSq_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

private theorem norm_le_eucl {N : Type*} [Fintype N] (x : N → ℝ) : ‖x‖ ≤ eucl x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt (dotSq_nonneg x)]
  simp only [dotSq, dotProduct, ← pow_two]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private theorem eucl_le_card_norm {N : Type*} [Fintype N] (x : N → ℝ) :
    eucl x ≤ Real.sqrt (Fintype.card N) * ‖x‖ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (dotSq_nonneg x), mul_pow, Real.sq_sqrt (by positivity)]
  unfold dotSq dotProduct
  calc
    ∑ i, x i * x i ≤ ∑ _i : N, ‖x‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← pow_two, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
    _ = _ := by simp

private theorem dotProduct_sq_bound {N : Type*} [Fintype N] (u v : N → ℝ) :
    (dotProduct u v) ^ 2 ≤ dotSq u * dotSq v := by
  simpa only [dotSq, dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private theorem abs_dotProduct_le_eucl {N : Type*} [Fintype N] (u v : N → ℝ) :
    |dotProduct u v| ≤ eucl u * eucl v := by
  apply (sq_le_sq₀ (abs_nonneg _) (by unfold eucl; positivity)).mp
  rw [sq_abs, mul_pow, eucl, eucl, Real.sq_sqrt (dotSq_nonneg u), Real.sq_sqrt (dotSq_nonneg v)]
  exact dotProduct_sq_bound u v

private theorem bfgs_dotSq_sub {N : Type*} [Fintype N] (u v : N → ℝ) :
    dotSq (u - v) = dotSq u - 2 * dotProduct u v + dotSq v := by
  simp only [dotSq, sub_dotProduct, dotProduct_sub]
  rw [dotProduct_comm v u]
  ring

private theorem bfgs_mulVec_op_bound {N : Type*} [Fintype N] (M : Matrix N N ℝ) (x : N → ℝ) :
    ‖M *ᵥ x‖ ≤ (∑ i, ∑ j, |M i j|) * ‖x‖ := by
  have hM : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).2
  intro i
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ j, M i j * x j| ≤ ∑ j, |M i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j) (abs_nonneg _)
    _ = (∑ j, |M i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => ∑ j, |M k j|)
        (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
      (norm_nonneg _)

open Matrix

private theorem bfgs_matrix_entropy_sum {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (hB : B.PosDef) :
    B.trace - Real.log B.det - Fintype.card N =
      ∑ i, (hB.1.eigenvalues i - 1 - Real.log (hB.1.eigenvalues i)) := by
  rw [hB.1.det_eq_prod_eigenvalues, hB.1.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (hB.eigenvalues_pos i).ne')]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

private theorem bfgs_eigenvalue_entropy_bound {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (hB : B.PosDef) {M : ℝ}
    (hM : B.trace - Real.log B.det - Fintype.card N ≤ M) (j : N) :
    Real.exp (-1 - M) ≤ hB.1.eigenvalues j ∧
      hB.1.eigenvalues j ≤ (1 + Real.sqrt M) ^ 2 := by
  let x := hB.1.eigenvalues j
  have hx : 0 < x := hB.eigenvalues_pos j
  have hsum :
      x - 1 - Real.log x ≤ ∑ i, (hB.1.eigenvalues i - 1 - Real.log (hB.1.eigenvalues i)) :=
    Finset.single_le_sum
      (fun i _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hB.eigenvalues_pos i)))
      (Finset.mem_univ j)
  have hbound := (bfgs_matrix_entropy_sum B hB) ▸ hM
  have hlog := hsum.trans hbound
  constructor
  · apply (Real.le_log_iff_exp_le hx).1
    linarith
  · have hs := Real.sqrt_pos.2 hx
    have hsqrtlog := Real.log_le_sub_one_of_pos hs
    have hlogx : Real.log x = 2 * Real.log (Real.sqrt x) := by
      simpa [Real.sq_sqrt hx.le] using Real.log_pow (Real.sqrt x) 2
    rw [hlogx] at hlog
    have hsq : (Real.sqrt x - 1) ^ 2 ≤ M := by nlinarith [Real.sq_sqrt hx.le]
    have hM0 := (sq_nonneg _).trans hsq
    have hroot : Real.sqrt x ≤ 1 + Real.sqrt M := by
      have ha := (sq_le_sq₀ (abs_nonneg (Real.sqrt x - 1)) (Real.sqrt_nonneg M)).mp (by
        rw [sq_abs, Real.sq_sqrt hM0]
        exact hsq)
      linarith [(le_abs_self _).trans ha]
    change x ≤ _
    rw [← Real.sq_sqrt hx.le]
    exact (sq_le_sq₀ hs.le (by positivity)).mpr hroot

private theorem bfgs_unitary_abs_entry {N : Type*} [Fintype N] [DecidableEq N]
    (U : unitary (Matrix N N ℝ)) (i j : N) : |(U : Matrix N N ℝ) i j| ≤ 1 := by
  let A : Matrix N N ℝ := U
  have hunit : A * star A = 1 := Unitary.coe_mul_star_self U
  have hrow : ∑ k, A i k ^ 2 = 1 := by
    have he := congrArg (fun X : Matrix N N ℝ => X i i) hunit
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, pow_two]
      using he
  have hsingle : A i j ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mp
  simpa only [sq_abs, one_pow] using hsingle

private theorem bfgs_conjugate_abs_entry {N : Type*} [Fintype N] [DecidableEq N]
    (U : unitary (Matrix N N ℝ)) (d : N → ℝ) (C : ℝ)
    (hd : ∀ k, |d k| ≤ C) (i j : N) :
    |((U : Matrix N N ℝ) * diagonal d * star (U : Matrix N N ℝ)) i j| ≤
      (Fintype.card N : ℝ) * C := by
  let A : Matrix N N ℝ := U
  change |(A * diagonal d * star A) i j| ≤ _
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_trivial]
  change |∑ k, (A * diagonal d) i k * A j k| ≤ _
  simp only [Matrix.mul_diagonal]
  calc
    |∑ k, A i k * d k * A j k| ≤ ∑ k, |A i k * d k * A j k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : N, C := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_mul]
      calc
        |A i k| * |d k| * |A j k| ≤ 1 * |d k| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (bfgs_unitary_abs_entry U i k) (abs_nonneg _))
            (bfgs_unitary_abs_entry U j k) (abs_nonneg _) (by positivity)
        _ ≤ C := by simpa using hd k
    _ = _ := by simp

private theorem bfgs_matrix_and_inverse_entry_bounds {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (hB : B.PosDef) {M : ℝ}
    (hM : B.trace - Real.log B.det - Fintype.card N ≤ M) :
    (∀ i j, |B i j| ≤ (Fintype.card N : ℝ) * (1 + Real.sqrt M) ^ 2) ∧
      (∀ i j, |(B⁻¹) i j| ≤ (Fintype.card N : ℝ) * (Real.exp (-1 - M))⁻¹) := by
  let U := hB.1.eigenvectorUnitary
  let A : Matrix N N ℝ := U
  let d := hB.1.eigenvalues
  have hspec : B = A * diagonal d * star A := by
    simpa [A, U, d] using hB.1.spectral_theorem
  have hunit : star A * A = 1 := Unitary.coe_star_mul_self U
  have hunit' : A * star A = 1 := Unitary.coe_mul_star_self U
  have hdiag : diagonal (fun i => (d i)⁻¹) * diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simpa [Matrix.one_apply, Matrix.diagonal_apply] using inv_mul_cancel₀ (hB.eigenvalues_pos i).ne'
    · simp [h]
  have hspec_inv : B⁻¹ = A * diagonal (fun i => (d i)⁻¹) * star A := by
    have hmul : (A * diagonal (fun i => (d i)⁻¹) * star A) * B = 1 := by
      rw [hspec]
      calc
        _ = A * (diagonal (fun i => (d i)⁻¹) * (star A * A) * diagonal d) * star A := by
          simp only [mul_assoc]
        _ = 1 := by rw [hunit, mul_one, hdiag, mul_one, hunit']
    have hu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    have he := congrArg (· * B⁻¹) hmul
    simpa [mul_assoc, Matrix.mul_nonsing_inv B hu] using he.symm
  constructor
  · intro i j
    rw [hspec]
    exact bfgs_conjugate_abs_entry U d _ (fun k => by
      rw [abs_of_pos (hB.eigenvalues_pos k)]
      exact (bfgs_eigenvalue_entropy_bound B hB hM k).2) i j
  · intro i j
    rw [hspec_inv]
    exact bfgs_conjugate_abs_entry U (fun k => (d k)⁻¹) _ (fun k => by
      rw [abs_of_pos (inv_pos.2 (hB.eigenvalues_pos k))]
      exact (inv_le_inv₀ (hB.eigenvalues_pos k) (Real.exp_pos _)).2
        (bfgs_eigenvalue_entropy_bound B hB hM k).1) i j

open Matrix
open scoped MatrixOrder

private theorem bfgs_symmetric_factor {N : Type*} [Fintype N] [DecidableEq N]
    (G : Matrix N N ℝ) (hG : G.PosDef) :
    ∃ R S : Matrix N N ℝ, Rᵀ = R ∧ Sᵀ = S ∧ R * R = G ∧
      R * S = 1 ∧ S * R = 1 := by
  let R := CFC.sqrt G
  have hR : R.PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hsymm : Rᵀ = R := by simpa [Matrix.conjTranspose] using hR.isHermitian
  have hsq : R * R = G := by
    simpa only [pow_two] using CFC.sq_sqrt G
  have hdet : IsUnit R.det := by
    have heq := congrArg Matrix.det hsq
    rw [Matrix.det_mul] at heq
    exact isUnit_of_mul_isUnit_left (heq ▸ (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
  refine ⟨R, R⁻¹, hsymm, ?_, hsq, Matrix.mul_nonsing_inv R hdet, Matrix.nonsing_inv_mul R hdet⟩
  rw [Matrix.transpose_nonsing_inv, hsymm]

private theorem bfgs_congruence {N : Type*} [Fintype N] [DecidableEq N]
    (B R S : Matrix N N ℝ) (y s : N → ℝ) (hS : Sᵀ = S) (hSR : S * R = 1) :
    S * BFGS B y s * S = BFGS (S * B * S) (S *ᵥ y) (R *ᵥ s) := by
  have hcancel (w : N → ℝ) : S *ᵥ (R *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
  have hdot (v w : N → ℝ) : dotProduct (S *ᵥ v) (R *ᵥ w) = dotProduct v w := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS,
      hcancel, dotProduct_comm]
  have hbs : (S * B * S) *ᵥ (R *ᵥ s) = S *ᵥ (B *ᵥ s) := by
    simp only [← Matrix.mulVec_mulVec, hcancel]
  have houter (v : N → ℝ) :
      S * Matrix.vecMulVec v v * S = Matrix.vecMulVec (S *ᵥ v) (S *ᵥ v) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hS]
  unfold BFGS
  rw [hbs, hdot, hdot]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, houter]

private theorem bfgs_congruence_posDef {N : Type*} [Fintype N] [DecidableEq N]
    (B R S : Matrix N N ℝ) (hB : B.PosDef) (hS : Sᵀ = S) (hRS : R * S = 1) :
    (S * B * S).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · have hSH : Sᴴ = S := by simpa [Matrix.conjTranspose] using hS
    have hBH : Bᴴ = B := hB.isHermitian
    change (S * B * S)ᴴ = S * B * S
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSH, hBH, mul_assoc]
  · intro x hx
    have hne : S *ᵥ x ≠ 0 := by
      intro h
      apply hx
      have he : R *ᵥ (S *ᵥ x) = x := by
        rw [Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec]
      rw [h, Matrix.mulVec_zero] at he
      exact he.symm
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]
    exact hB.dotProduct_mulVec_pos hne

private theorem bfgs_normalized_residuals {N : Type*} [Fintype N] [DecidableEq N]
    (B G R S : Matrix N N ℝ) (y s : N → ℝ)
    (hR : R * R = G) (hSR : S * R = 1) :
    S *ᵥ y - R *ᵥ s = S *ᵥ (y - G *ᵥ s) ∧
      (S * B * S - 1) *ᵥ (R *ᵥ s) = S *ᵥ ((B - G) *ᵥ s) := by
  have hSG : S * G = R := by
    rw [← hR, ← mul_assoc, hSR, one_mul]
  have hbs : (S * B * S) *ᵥ (R *ᵥ s) = S *ᵥ (B *ᵥ s) := by
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_mulVec s S R, hSR, Matrix.one_mulVec]
  constructor
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hSG]
  · rw [Matrix.sub_mulVec, hbs, Matrix.one_mulVec, Matrix.sub_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec s S G, hSG]

private noncomputable def bfgsPotential {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) : ℝ := B.trace - Real.log B.det - Fintype.card N

private noncomputable def bfgsLoss {N : Type*} [Fintype N]
    (B : Matrix N N ℝ) (u : N → ℝ) : ℝ :=
  dotSq (B *ᵥ u) / dotProduct (B *ᵥ u) u - 1 -
    Real.log (dotProduct (B *ᵥ u) u / dotSq u)

private theorem bfgs_loss_components {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (hB : B.PosDef) {u : N → ℝ} (hu : u ≠ 0) :
    let a := dotProduct (B *ᵥ u) u / dotSq u
    let b := dotSq (B *ᵥ u) / dotProduct (B *ᵥ u) u
    0 < a ∧ a ≤ b ∧ bfgsLoss B u = (b - a) + bfgsEntropy a ∧
      dotSq ((B - 1) *ᵥ u) / dotSq u = a * (b - a) + (a - 1) ^ 2 := by
  dsimp only
  let c := dotProduct (B *ᵥ u) u
  let d := dotSq u
  let r := dotSq (B *ᵥ u)
  have hc : 0 < c := by
    dsimp [c]
    rw [dotProduct_comm]
    exact hB.dotProduct_mulVec_pos hu
  have hd : 0 < d := dotSq_pos hu
  have hcs : c ^ 2 ≤ r * d := dotProduct_sq_bound _ _
  refine ⟨div_pos hc hd, ?_, ?_, ?_⟩
  · change c / d ≤ r / c
    apply (div_le_div_iff₀ hd hc).2
    nlinarith
  · unfold bfgsLoss bfgsEntropy
    ring
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, bfgs_dotSq_sub]
    change (r - 2 * c + d) / d = (c / d) * (r / c - c / d) + (c / d - 1) ^ 2
    field_simp [hc.ne', hd.ne']
    ring

private theorem bfgs_potential_update {N : Type*} [Fintype N] [DecidableEq N]
    (B : Matrix N N ℝ) (hB : B.PosDef) (u v : N → ℝ)
    (hcurv : 0 < dotProduct v u)
    (he : eucl (v - u) / eucl u ≤ (1 / 2 : ℝ)) :
    bfgsPotential (BFGS B v u) + bfgsLoss B u ≤
      bfgsPotential B + 5 * (eucl (v - u) / eucl u) := by
  have hu : u ≠ 0 := by intro h; simp [h] at hcurv
  let c := dotProduct (B *ᵥ u) u
  let d := dotSq u
  let w := v - u
  let e := eucl w / eucl u
  let α := dotProduct v u / d
  let β := dotSq v / dotProduct v u
  have hc : 0 < c := by dsimp [c]; rw [dotProduct_comm]; exact hB.dotProduct_mulVec_pos hu
  have hd : 0 < d := dotSq_pos hu
  have hα : 0 < α := div_pos hcurv hd
  have hn : 0 < eucl u := Real.sqrt_pos.2 hd
  have he0 : 0 ≤ e := div_nonneg (Real.sqrt_nonneg _) hn.le
  have hdd : eucl u ^ 2 = d := Real.sq_sqrt hd.le
  have hww : eucl w ^ 2 = dotSq w := Real.sq_sqrt (dotSq_nonneg _)
  have hv : v = u + w := by dsimp [w]; abel
  have hαdiff : α - 1 = dotProduct w u / d := by
    dsimp only [α]
    nth_rw 1 [hv]
    rw [add_dotProduct]
    change (d + dotProduct w u) / d - 1 = _
    field_simp [hd.ne']
    ring
  have hαe : |α - 1| ≤ e := by
    rw [hαdiff, abs_div, abs_of_pos hd]
    apply (div_le_div_iff₀ hd hn).2
    have hb := mul_le_mul_of_nonneg_right (abs_dotProduct_le_eucl w u) hn.le
    rw [← hdd]
    nlinarith
  have hαhalf : (1 / 2 : ℝ) ≤ α := by
    have hs := (abs_le.mp hαe).1
    change e ≤ 1 / 2 at he
    linarith
  have hβdiff : β - 1 = (dotProduct w u / d + e ^ 2) / α := by
    have hnum : dotSq v = d + 2 * dotProduct w u + dotSq w := by
      nth_rw 1 [hv]
      simp only [dotSq, add_dotProduct, dotProduct_add]
      rw [dotProduct_comm u w]
      change d + dotProduct w u + (dotProduct w u + dotProduct w w) = _
      ring
    have hden : dotProduct v u = d + dotProduct w u := by
      nth_rw 1 [hv]
      rw [add_dotProduct]
      rfl
    have he2 : e ^ 2 = dotSq w / d := by
      dsimp [e]
      rw [div_pow, hww, hdd]
    rw [he2]
    dsimp [β, α]
    rw [hnum, hden]
    have hne : d + dotProduct w u ≠ 0 := hden ▸ hcurv.ne'
    field_simp [hd.ne', hne]
    ring
  have hβe : β - 1 ≤ 3 * e := by
    rw [hβdiff]
    apply (div_le_iff₀ hα).2
    have hdote : dotProduct w u / d ≤ e := by
      rw [← hαdiff]
      exact (le_abs_self _).trans hαe
    have he_small : e ≤ 1 / 2 := he
    nlinarith [mul_nonneg he0 (sub_nonneg.2 he_small),
      mul_nonneg he0 (sub_nonneg.2 hαhalf)]
  have hlog : -Real.log α ≤ 2 * e :=
    (neg_le_abs _).trans (abs_log_le_two_mul_error hαhalf hαe)
  have hstep :
      bfgsPotential (BFGS B v u) + bfgsLoss B u =
        bfgsPotential B + ((β - 1) - Real.log α) := by
    have hdB : 0 < B.det := hB.det_pos
    have hratio : dotProduct v u / c =
        α / (c / d) := by
      dsimp only [α]
      field_simp [hc.ne', hd.ne']
    unfold bfgsPotential bfgsLoss
    rw [bfgs_trace_step_local, bfgs_det_update_local B v u hB hcurv]
    change _ - Real.log (B.det * (dotProduct v u / c)) - _ + _ = _
    rw [hratio, Real.log_mul hdB.ne' (div_pos hα (div_pos hc hd)).ne',
      Real.log_div hα.ne' (div_pos hc hd).ne']
    change _ - (Real.log B.det + (Real.log α - Real.log (c / d))) - _ +
      (dotSq (B *ᵥ u) / c - 1 - Real.log (c / d)) = _
    change B.trace - dotSq (B *ᵥ u) / c + β -
      (Real.log B.det + (Real.log α - Real.log (c / d))) - Fintype.card N +
      (dotSq (B *ᵥ u) / c - 1 - Real.log (c / d)) =
      B.trace - Real.log B.det - Fintype.card N + (β - 1 - Real.log α)
    ring
  rw [hstep]
  change _ ≤ bfgsPotential B + 5 * e
  linarith

private theorem bfgs_identity_metric {N : Type*} [Fintype N] [DecidableEq N]
    (B : ℕ → Matrix N N ℝ) (u v : ℕ → N → ℝ)
    (hB : ∀ k ≥ 1, (B k).PosDef)
    (hupdate : ∀ k ≥ 1, B (k + 1) = BFGS (B k) (v k) (u k))
    (hcurv : ∀ k, 0 < dotProduct (v k) (u k))
    (hsum : Summable (fun k => eucl (v k - u k) / eucl (u k))) :
    Tendsto (fun k => eucl ((B k - 1) *ᵥ (u k)) / eucl (u k)) atTop (nhds 0) ∧
      (∃ C : ℝ, ∀ k ≥ 1, ∀ i j, |B k i j| ≤ C) ∧
      (∃ C : ℝ, ∀ k ≥ 1, ∀ i j, |((B k)⁻¹) i j| ≤ C) := by
  have hu (k : ℕ) : u k ≠ 0 := by
    intro he
    have hc := hcurv k
    simp [he] at hc
  let a := fun k => dotProduct (B k *ᵥ (u k)) (u k) / dotSq (u k)
  let b := fun k => dotSq (B k *ᵥ (u k)) / dotProduct (B k *ᵥ (u k)) (u k)
  let P := fun k => bfgsPotential (B k)
  let L := fun k => bfgsLoss (B k) (u k)
  let E := fun k => eucl (v k - u k) / eucl (u k)
  have hE (k : ℕ) : 0 ≤ E k := by dsimp [E, eucl]; positivity
  have hE0 : Tendsto E atTop (nhds 0) := hsum.tendsto_atTop_zero
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hE0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let K := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKsmall : ∀ k ≥ K, E k ≤ 1 / 2 := fun k hk => hK₀ k ((le_max_right _ _).trans hk)
  have hcomp (k : ℕ) (hk : 1 ≤ k) :
      0 < a k ∧ a k ≤ b k ∧ L k = (b k - a k) + bfgsEntropy (a k) ∧
      dotSq ((B k - 1) *ᵥ (u k)) / dotSq (u k) =
        a k * (b k - a k) + (a k - 1) ^ 2 :=
    bfgs_loss_components (B k) (hB k hk) (hu k)
  have hentropy (k : ℕ) (hk : 1 ≤ k) : 0 ≤ bfgsEntropy (a k) :=
    (sq_nonneg _).trans (sq_sqrt_sub_one_le_bfgsEntropy (hcomp k hk).1)
  have hP (k : ℕ) (hk : K ≤ k) : 0 ≤ P k := by
    have hBk := hB k (hK1.trans hk)
    change 0 ≤ (B k).trace - Real.log (B k).det - Fintype.card N
    rw [bfgs_matrix_entropy_sum (B k) hBk]
    exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hBk.eigenvalues_pos i))
  have hL (k : ℕ) (hk : K ≤ k) : 0 ≤ L k := by
    have hc := hcomp k (hK1.trans hk)
    rw [hc.2.2.1]
    exact add_nonneg (sub_nonneg.mpr hc.2.1) (hentropy k (hK1.trans hk))
  have hstep (k : ℕ) (hk : K ≤ k) : P (k + 1) + L k ≤ P k + 5 * E k := by
    dsimp only [P, L, E]
    rw [hupdate k (hK1.trans hk)]
    exact bfgs_potential_update (B k) (hB k (hK1.trans hk)) (u k) (v k) (hcurv k) (hKsmall k hk)
  obtain ⟨hLs, hPt⟩ := summable_of_potential_descent K hP hL
    (fun k _ => mul_nonneg (by norm_num) (hE k)) (hsum.mul_left 5) hstep
  have hL0 : Tendsto L atTop (nhds 0) :=
    ((summable_nat_add_iff K).mp hLs).tendsto_atTop_zero
  have hdiff0 : Tendsto (fun k => b k - a k) atTop (nhds 0) := by
    apply squeeze_zero' _ _ hL0
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      exact sub_nonneg.mpr (hcomp k hk).2.1
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      rw [(hcomp k hk).2.2.1]
      exact le_add_of_nonneg_right (hentropy k hk)
  have hae0 : Tendsto (fun k => bfgsEntropy (a k)) atTop (nhds 0) := by
    apply squeeze_zero' _ _ hL0
    · exact (eventually_ge_atTop (1 : ℕ)).mono fun k hk => hentropy k hk
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      rw [(hcomp k hk).2.2.1]
      exact le_add_of_nonneg_left (sub_nonneg.mpr (hcomp k hk).2.1)
  have ha1 : Tendsto a atTop (nhds 1) := by
    let aPos := fun k => a (max k 1)
    have heq : a =ᶠ[atTop] aPos := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      simp [aPos, max_eq_left hk]
    have hPos : Tendsto (fun k => bfgsEntropy (aPos k)) atTop (nhds 0) :=
      hae0.congr' (heq.mono fun k hk => congrArg bfgsEntropy hk)
    exact (tendsto_one_of_bfgsEntropy_tendsto_zero
      (fun k => (hcomp (max k 1) (le_max_right _ _)).1) hPos).congr' heq.symm
  have hr : Tendsto (fun k => a k * (b k - a k) + (a k - 1) ^ 2) atTop (nhds 0) := by
    simpa using (ha1.mul hdiff0).add ((ha1.sub_const 1).pow 2)
  have hratioSq : Tendsto (fun k => dotSq ((B k - 1) *ᵥ (u k)) / dotSq (u k)) atTop (nhds 0) := by
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact (hcomp k hk).2.2.2.symm
  have hratio : Tendsto (fun k => eucl ((B k - 1) *ᵥ (u k)) / eucl (u k)) atTop (nhds 0) := by
    have hs : Tendsto (fun k => Real.sqrt (dotSq ((B k - 1) *ᵥ (u k)) / dotSq (u k))) atTop (nhds 0) := by
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hratioSq
    refine hs.congr' (Eventually.of_forall fun k => ?_)
    exact Real.sqrt_div (dotSq_nonneg _) _
  let M := max (P K + ∑' i, 5 * E (i + K)) (∑ k ∈ Finset.range K, max 0 (P k))
  have hM (k : ℕ) : P k ≤ M := by
    by_cases hk : K ≤ k
    · have he := hPt (k - K)
      rw [Nat.sub_add_cancel hk] at he
      exact he.trans (le_max_left _ _)
    · apply le_trans (le_max_right 0 (P k))
      apply le_trans _ (le_max_right _ _)
      exact Finset.single_le_sum (fun j _ => le_max_left 0 (P j)) (Finset.mem_range.mpr (by omega))
  exact ⟨hratio, ⟨_, fun k hk => (bfgs_matrix_and_inverse_entry_bounds (B k) (hB k hk) (hM k)).1⟩,
    ⟨_, fun k hk => (bfgs_matrix_and_inverse_entry_bounds (B k) (hB k hk) (hM k)).2⟩⟩

private theorem bfgs_norm_nonneg {N : Type*} [Fintype N] (A : Matrix N N ℝ) :
    0 ≤ bfgsMatrixNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem bfgs_norm_of_entry_le {N : Type*} [Fintype N] (A : Matrix N N ℝ)
    {C : ℝ} (h : ∀ i j, |A i j| ≤ C) :
    bfgsMatrixNorm A ≤ (Fintype.card N : ℝ) ^ 2 * C := by
  calc
    bfgsMatrixNorm A ≤ ∑ _i : N, ∑ _j : N, C := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp; ring

private theorem bfgs_norm_mul_le {N : Type*} [Fintype N] (A B : Matrix N N ℝ) :
    bfgsMatrixNorm (A * B) ≤ bfgsMatrixNorm A * bfgsMatrixNorm B := by
  unfold bfgsMatrixNorm
  calc
    ∑ i, ∑ j, |(A * B) i j| ≤ ∑ i, ∑ j, ∑ k, |A i k| * |B k j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun k => A i k * B k j) Finset.univ)
    _ = ∑ i, ∑ k, |A i k| * (∑ j, |B k j|) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, |A i k| * (∑ l, ∑ j, |B l j|) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact Finset.single_le_sum (f := fun l => ∑ j, |B l j|)
        (fun l _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ k)
    _ = _ := by simp only [Finset.sum_mul]

private theorem bfgs_stability_from_normalized {N : Type*} [Fintype N] [DecidableEq N]
    (B : ℕ → Matrix N N ℝ) (G : Matrix N N ℝ) (s y : ℕ → N → ℝ)
    (hB : ∀ k ≥ 1, (B k).PosDef)
    (hupdate : ∀ k ≥ 1, B (k + 1) = BFGS (B k) (y k) (s k))
    (hcurv : ∀ k, 0 < dotProduct (y k) (s k)) (hG : G.PosDef)
    (hsum : Summable (fun k => ‖y k - G.mulVec (s k)‖ / ‖s k‖)) :
    Filter.Tendsto (fun k => ‖(B k - G).mulVec (s k)‖ / ‖s k‖)
        Filter.atTop (nhds 0) ∧
      (∃ C : ℝ, ∀ k, 1 ≤ k → bfgsMatrixNorm (B k) ≤ C) ∧
      (∃ C : ℝ, ∀ k, 1 ≤ k → bfgsMatrixNorm ((B k)⁻¹) ≤ C) := by
  obtain ⟨R, S, hR, hS, hRR, hRS, hSR⟩ := bfgs_symmetric_factor G hG
  let C := fun k => S * B k * S
  let u := fun k => R *ᵥ (s k)
  let v := fun k => S *ᵥ (y k)
  let mR := bfgsMatrixNorm R
  let mS := bfgsMatrixNorm S
  let n := Real.sqrt (Fintype.card N)
  have hmR : 0 ≤ mR := bfgs_norm_nonneg R
  have hmS : 0 ≤ mS := bfgs_norm_nonneg S
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hC (k : ℕ) (hk : 1 ≤ k) : (C k).PosDef :=
    bfgs_congruence_posDef (B k) R S (hB k hk) hS hRS
  have hCu (k : ℕ) (hk : 1 ≤ k) : C (k + 1) = BFGS (C k) (v k) (u k) := by
    dsimp only [C, u, v]
    rw [hupdate k hk]
    exact bfgs_congruence (B k) R S (y k) (s k) hS hSR
  have hdot (k : ℕ) : 0 < dotProduct (v k) (u k) := by
    dsimp only [v, u]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS,
      Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec, dotProduct_comm]
    exact hcurv k
  have hs (k : ℕ) : s k ≠ 0 := by
    intro he
    have hc := hcurv k
    simp [he] at hc
  have hu (k : ℕ) : u k ≠ 0 := by
    intro he
    apply hs k
    have hcancel : S *ᵥ (u k) = s k := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
    simpa [he] using hcancel.symm
  have hE (k : ℕ) : eucl (v k - u k) / eucl (u k) ≤
      (n * mS ^ 2) * (‖y k - G.mulVec (s k)‖ / ‖s k‖) := by
    have hsp := norm_pos_iff.mpr (hs k)
    have hup : 0 < eucl (u k) := Real.sqrt_pos.2 (dotSq_pos (hu k))
    have hnum : eucl (v k - u k) ≤ n * mS * ‖y k - G.mulVec (s k)‖ := by
      change eucl (S *ᵥ y k - R *ᵥ s k) ≤ _
      rw [(bfgs_normalized_residuals (B k) G R S (y k) (s k) hRR hSR).1]
      exact (eucl_le_card_norm _).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bfgs_mulVec_op_bound S _) hn)
    have hden : ‖s k‖ ≤ mS * eucl (u k) := by
      have hcancel : S *ᵥ (u k) = s k := by
        dsimp only [u]
        rw [Matrix.mulVec_mulVec, hSR, Matrix.one_mulVec]
      rw [← hcancel]
      exact (bfgs_mulVec_op_bound S _).trans
        (mul_le_mul_of_nonneg_left (norm_le_eucl _) hmS)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hup hsp).2
    calc
      eucl (v k - u k) * ‖s k‖ ≤
          (n * mS * ‖y k - G.mulVec (s k)‖) * (mS * eucl (u k)) :=
        mul_le_mul hnum hden (norm_nonneg _) (by positivity)
      _ = (n * mS ^ 2 * ‖y k - G.mulVec (s k)‖) * eucl (u k) := by ring
  have hsum' : Summable (fun k => eucl (v k - u k) / eucl (u k)) :=
    (hsum.mul_left (n * mS ^ 2)).of_nonneg_of_le
      (fun _ => by unfold eucl; positivity) hE
  obtain ⟨hlim, ⟨Mb, hb⟩, ⟨Mi, hi⟩⟩ := bfgs_identity_metric C u v hC hCu hdot hsum'
  have hlim' : Tendsto (fun k => ‖(B k - G).mulVec (s k)‖ / ‖s k‖) atTop (nhds 0) := by
    have hlimScaled : Tendsto
        (fun k => (n * mR ^ 2) * (eucl ((C k - 1) *ᵥ (u k)) / eucl (u k))) atTop (nhds 0) := by
      simpa using hlim.const_mul (n * mR ^ 2)
    apply squeeze_zero (fun _ => by positivity) _ hlimScaled
    intro k
    let w := (C k - 1) *ᵥ (u k)
    have heq : w = S *ᵥ ((B k - G) *ᵥ (s k)) :=
      (bfgs_normalized_residuals (B k) G R S (y k) (s k) hRR hSR).2
    have hcancel : R *ᵥ w = (B k - G) *ᵥ (s k) := by
      rw [heq, Matrix.mulVec_mulVec, hRS, Matrix.one_mulVec]
    have hnum : ‖(B k - G) *ᵥ (s k)‖ ≤ mR * eucl w := by
      rw [← hcancel]
      exact (bfgs_mulVec_op_bound R w).trans
        (mul_le_mul_of_nonneg_left (norm_le_eucl w) hmR)
    have hden : eucl (u k) ≤ (n * mR) * ‖s k‖ := by
      apply (eucl_le_card_norm _).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (bfgs_mulVec_op_bound R (s k)) hn
    have hsp := norm_pos_iff.mpr (hs k)
    have hup : 0 < eucl (u k) := Real.sqrt_pos.2 (dotSq_pos (hu k))
    change ‖(B k - G) *ᵥ s k‖ / ‖s k‖ ≤ (n * mR ^ 2) * (eucl w / eucl (u k))
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hsp hup).2
    calc
      ‖(B k - G) *ᵥ s k‖ * eucl (u k) ≤ (mR * eucl w) * ((n * mR) * ‖s k‖) :=
        mul_le_mul hnum hden hup.le (by unfold eucl; positivity)
      _ = n * mR ^ 2 * eucl w * ‖s k‖ := by ring
  have hB_repr (k : ℕ) : B k = R * C k * R := by
    dsimp only [C]
    calc
      B k = (R * S) * B k * (S * R) := by rw [hRS, hSR, one_mul, mul_one]
      _ = R * (S * B k * S) * R := by simp only [mul_assoc]
  have hI_repr (k : ℕ) (hk : 1 ≤ k) : (B k)⁻¹ = S * (C k)⁻¹ * S := by
    have huB : IsUnit (B k).det := (Matrix.isUnit_iff_isUnit_det _).mp (hB k hk).isUnit
    have huC : IsUnit (C k).det := (Matrix.isUnit_iff_isUnit_det _).mp (hC k hk).isUnit
    have hprod : (S * (C k)⁻¹ * S) * B k = 1 := by
      nth_rw 1 [hB_repr k]
      calc
        _ = S * ((C k)⁻¹ * (S * R) * C k) * R := by simp only [mul_assoc]
        _ = 1 := by rw [hSR, mul_one, Matrix.nonsing_inv_mul _ huC, mul_one, hSR]
    have h := congrArg (· * (B k)⁻¹) hprod
    simpa [mul_assoc, Matrix.mul_nonsing_inv _ huB] using h.symm
  refine ⟨hlim', ⟨mR * ((Fintype.card N : ℝ) ^ 2 * Mb) * mR, ?_⟩,
    ⟨mS * ((Fintype.card N : ℝ) ^ 2 * Mi) * mS, ?_⟩⟩
  · intro k hk
    rw [hB_repr k]
    exact (bfgs_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((bfgs_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (bfgs_norm_of_entry_le _ (hb k hk)) hmR)) hmR)
  · intro k hk
    rw [hI_repr k hk]
    exact (bfgs_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((bfgs_norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (bfgs_norm_of_entry_le _ (hi k hk)) hmS)) hmS)

private theorem bfgs_dennis_more_stability_local {N : Type*} [Fintype N] [DecidableEq N]
    (B : ℕ → Matrix N N ℝ) (G : Matrix N N ℝ) (s y : ℕ → N → ℝ)
    (hB1 : (B 1).PosDef)
    (hupdate : ∀ k, 1 ≤ k → B (k + 1) = BFGS (B k) (y k) (s k))
    (hcurv : ∀ k, 0 < dotProduct (y k) (s k)) (hG : G.PosDef)
    (hsum : Summable (fun k => ‖y k - G.mulVec (s k)‖ / ‖s k‖)) :
    Filter.Tendsto (fun k => ‖(B k - G).mulVec (s k)‖ / ‖s k‖)
        Filter.atTop (nhds 0) ∧
      (∃ C : ℝ, ∀ k, 1 ≤ k → bfgsMatrixNorm (B k) ≤ C) ∧
      (∃ C : ℝ, ∀ k, 1 ≤ k → bfgsMatrixNorm ((B k)⁻¹) ≤ C) := by
  have hBpd : ∀ k, 1 ≤ k → (B k).PosDef := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hB1
    | succ k hk ih =>
      rw [hupdate k hk]
      exact bfgs_posDef_step_local (B k) (y k) (s k) ih (hcurv k)
  exact bfgs_stability_from_normalized B G s y hBpd hupdate hcurv hG hsum


theorem byrd_nocedal_bfgs_conclusion {N : Type*} [Fintype N] [DecidableEq N]
    (B : ℕ → Matrix N N ℝ) (G : Matrix N N ℝ) (s y : ℕ → N → ℝ)
    (hB1 : (B 1).PosDef)
    (hupdate : ∀ k, 1 ≤ k → B (k + 1) = BFGS (B k) (y k) (s k))
    (hcurv : ∀ k, 0 < dotProduct (y k) (s k))
    (hG : G.PosDef) (eps : ℕ → ℝ)
    (herror : ∀ k, ‖y k - G.mulVec (s k)‖ / ‖s k‖ ≤ eps k)
    (hsum : Summable eps) :
    Filter.Tendsto (fun k => ‖(B k - G).mulVec (s k)‖ / ‖s k‖)
        Filter.atTop (nhds 0) ∧
      Bornology.IsBounded (Set.range fun k : {k : ℕ // 1 ≤ k} => bfgsMatrixNorm (B k)) ∧
      ∃ Binv : ℕ → Matrix N N ℝ,
        (∀ k, 1 ≤ k → B k * Binv k = 1 ∧ Binv k * B k = 1) ∧
          Bornology.IsBounded (Set.range fun k : {k : ℕ // 1 ≤ k} => bfgsMatrixNorm (Binv k)) := by
  have hstep : ∀ k, s k ≠ 0 := fun k => bfgs_step_ne_zero_local (y k) (s k) (hcurv k)
  have hBpd : ∀ k, 1 ≤ k → (B k).PosDef := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hB1
    | succ k hk ih =>
      rw [hupdate k hk]
      exact bfgs_posDef_step_local (B k) (y k) (s k) ih (hcurv k)
  have hactual_nonneg : ∀ k, 0 ≤ ‖y k - G.mulVec (s k)‖ / ‖s k‖ := by
    intro k
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hactual_summable : Summable (fun k => ‖y k - G.mulVec (s k)‖ / ‖s k‖) :=
    Summable.of_nonneg_of_le hactual_nonneg herror hsum
  obtain ⟨hresidual, ⟨CB, hCB⟩, ⟨CBinv, hCBinv⟩⟩ :=
    bfgs_dennis_more_stability_local B G s y hB1 hupdate hcurv hG hactual_summable
  have hBbounded :
      Bornology.IsBounded (Set.range fun k : {k : ℕ // 1 ≤ k} => bfgsMatrixNorm (B k)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max CB 0, ?_⟩
    rintro x ⟨k, rfl⟩
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ bfgsMatrixNorm (B k) := by
      unfold bfgsMatrixNorm
      positivity
    rw [abs_of_nonneg hnonneg]
    exact (hCB k k.property).trans (le_max_left _ _)
  let Binv : ℕ → Matrix N N ℝ := fun k => (B k)⁻¹
  have hinv : ∀ k, 1 ≤ k → B k * Binv k = 1 ∧ Binv k * B k = 1 := by
    intro k hk
    have hdet : IsUnit (B k).det :=
      (Matrix.isUnit_iff_isUnit_det (B k)).mp (hBpd k hk).isUnit
    exact ⟨by simpa [Binv] using Matrix.mul_nonsing_inv (B k) hdet,
      by simpa [Binv] using Matrix.nonsing_inv_mul (B k) hdet⟩
  have hBinvbounded :
      Bornology.IsBounded (Set.range fun k : {k : ℕ // 1 ≤ k} => bfgsMatrixNorm (Binv k)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max CBinv 0, ?_⟩
    rintro x ⟨k, rfl⟩
    change ‖bfgsMatrixNorm ((B k)⁻¹)‖ ≤ max CBinv 0
    rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ bfgsMatrixNorm ((B k)⁻¹) := by
      unfold bfgsMatrixNorm
      positivity
    rw [abs_of_nonneg hnonneg]
    exact (hCBinv k k.property).trans (le_max_left _ _)
  exact ⟨hresidual, hBbounded, Binv, hinv, hBinvbounded⟩

end BurkeVariableMetric
