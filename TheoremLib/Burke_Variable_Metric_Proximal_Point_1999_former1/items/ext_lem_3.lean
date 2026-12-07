import Mathlib

namespace BurkeQian

noncomputable section

open scoped Matrix.Norms.Frobenius
open Matrix

local instance {m n : Type*} [Fintype m] [Fintype n] :
    NormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusNormedAddCommGroup

/-! These item-local prerequisites concern the explicit undamped rank-one
update below. They reconstruct a restricted variant; correspondence with the
unspecified conventions of the cited Lemma 11 remains unverified.

Matrix norms use the Frobenius instance above (`Matrix.frobenius_norm_def`).
Coordinate-vector norms are explicitly transported to `WithLp 2`, so they are
Euclidean rather than the default supremum norms on the function type. -/

private lemma broyden_frobenius_sq {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) :
    ‖E‖ ^ 2 = ∑ i, ∑ l, E i l ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

private lemma broyden_secant_denominator_pos {n : ℕ}
    (s : Fin n → ℝ) (hs : s ≠ 0) :
    (∑ l, s l ^ 2) = ‖WithLp.toLp 2 s‖ ^ 2 ∧
      0 < ∑ l, s l ^ 2 := by
  have heq : ‖WithLp.toLp 2 s‖ ^ 2 = ∑ l, s l ^ 2 := by
    simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 s)
  refine ⟨heq.symm, ?_⟩
  rw [← heq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro h
  apply hs
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  simpa using hi

private lemma broyden_projection_norm_sq {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (hs : s ≠ 0) :
    ‖E * (1 - (∑ l, s l ^ 2)⁻¹ • vecMulVec s s)‖ ^ 2 =
      ‖E‖ ^ 2 - (∑ i, (∑ l, E i l * s l) ^ 2) / (∑ l, s l ^ 2) := by
  have hd := (broyden_secant_denominator_pos s hs).2.ne'
  rw [mul_sub, mul_one, Matrix.mul_smul, mul_vecMulVec]
  simp_rw [broyden_frobenius_sq]
  have hrow (i : Fin n) :
      (∑ l, (E i l - (∑ l, s l ^ 2)⁻¹ * ((∑ l, E i l * s l) * s l)) ^ 2) =
      (∑ l, E i l ^ 2) - (∑ l, E i l * s l) ^ 2 / (∑ l, s l ^ 2) := by
    calc
      _ = (∑ l, E i l ^ 2) -
          (2 * (∑ l, s l ^ 2)⁻¹ * (∑ l, E i l * s l)) * (∑ l, E i l * s l) +
          ((∑ l, s l ^ 2)⁻¹ * (∑ l, E i l * s l)) ^ 2 * (∑ l, s l ^ 2) := by
        conv_rhs =>
          arg 1
          arg 2
          rw [Finset.mul_sum]
        conv_rhs =>
          arg 2
          rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = _ := by field_simp [hd] <;> ring
  simp only [sub_apply, smul_apply, smul_eq_mul, vecMulVec_apply, mulVec, dotProduct]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Finset.sum_div]

private lemma broyden_projection_contraction {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (hs : s ≠ 0) :
    ‖E * (1 - (∑ l, s l ^ 2)⁻¹ • vecMulVec s s)‖ ≤ ‖E‖ := by
  have heq := broyden_projection_norm_sq E s hs
  have hnonneg : 0 ≤ (∑ i, (∑ l, E i l * s l) ^ 2) / (∑ l, s l ^ 2) :=
    div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (broyden_secant_denominator_pos s hs).2.le
  nlinarith [norm_nonneg E,
    norm_nonneg (E * (1 - (∑ l, s l ^ 2)⁻¹ • vecMulVec s s))]

private lemma broyden_rank_one_size {n : ℕ}
    (u s : Fin n → ℝ) (hs : s ≠ 0) :
    ‖(∑ l, s l ^ 2)⁻¹ • vecMulVec u s‖ =
      ‖WithLp.toLp 2 u‖ / ‖WithLp.toLp 2 s‖ := by
  have hd := (broyden_secant_denominator_pos s hs).2.ne'
  have hu : ‖WithLp.toLp 2 u‖ ^ 2 = ∑ i, u i ^ 2 := by
    simpa using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 u)
  have hs' := (broyden_secant_denominator_pos s hs).1.symm
  have hnorm : ‖(∑ l, s l ^ 2)⁻¹ • vecMulVec u s‖ ^ 2 =
      (∑ l, s l ^ 2)⁻¹ ^ 2 * (∑ i, u i ^ 2) * (∑ l, s l ^ 2) := by
    rw [broyden_frobenius_sq]
    simp only [smul_apply, smul_eq_mul, vecMulVec_apply, mul_pow]
    simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum]
  have heq : ‖(∑ l, s l ^ 2)⁻¹ • vecMulVec u s‖ ^ 2 =
      (‖WithLp.toLp 2 u‖ / ‖WithLp.toLp 2 s‖) ^ 2 := by
    rw [hnorm, div_pow, hu, hs']
    field_simp [hd]
  nlinarith [norm_nonneg ((∑ l, s l ^ 2)⁻¹ • vecMulVec u s),
    div_nonneg (norm_nonneg (WithLp.toLp 2 u)) (norm_nonneg (WithLp.toLp 2 s))]

private lemma broyden_update_error_identity {n : ℕ}
    (A G : Matrix (Fin n) (Fin n) ℝ) (y s : Fin n → ℝ) (hs : s ≠ 0) :
    (A + (∑ l, s l ^ 2)⁻¹ • vecMulVec (y - A *ᵥ s) s) - G =
      (A - G) * (1 - (∑ l, s l ^ 2)⁻¹ • vecMulVec s s) +
        (∑ l, s l ^ 2)⁻¹ • vecMulVec (y - G *ᵥ s) s := by
  rw [mul_sub, mul_one, Matrix.mul_smul, mul_vecMulVec]
  ext i l
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, vecMulVec_apply,
    mulVec, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma broyden_update_error_bound {n : ℕ}
    (A G : Matrix (Fin n) (Fin n) ℝ) (y s : Fin n → ℝ) (hs : s ≠ 0) :
    ‖(A + (∑ l, s l ^ 2)⁻¹ • vecMulVec (y - A *ᵥ s) s) - G‖ ≤
      ‖A - G‖ + ‖WithLp.toLp 2 (y - G *ᵥ s)‖ / ‖WithLp.toLp 2 s‖ := by
  rw [broyden_update_error_identity A G y s hs]
  exact (norm_add_le _ _).trans (add_le_add
    (broyden_projection_contraction (A - G) s hs)
    (broyden_rank_one_size (y - G *ᵥ s) s hs).le)

/- The already proved conditional telescope is retained as an internal tool.
The public theorem assumes the update itself, independently of G. -/
private theorem broyden_error_telescope {n : ℕ}
    (A : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (y s : ℕ → Fin n → ℝ) (k : ℕ)
    (h_broyden_step : ∀ j,
      ‖A (j + 1) - G‖ ≤ ‖A j - G‖ + ‖WithLp.toLp 2 (y j - G *ᵥ s j)‖ / ‖WithLp.toLp 2 (s j)‖) :
    ‖A (k + 1) - G‖ ≤ ‖A 0 - G‖ + ∑ j ∈ Finset.range (k + 1),
      ‖WithLp.toLp 2 (y j - G *ᵥ s j)‖ / ‖WithLp.toLp 2 (s j)‖ := by
  induction k with
  | zero => simpa using h_broyden_step 0
  | succ k ih =>
      have hnext := h_broyden_step (k + 1)
      have hih_add :
          ‖A (k + 1) - G‖ + ‖WithLp.toLp 2 (y (k + 1) - G *ᵥ s (k + 1))‖ /
              ‖WithLp.toLp 2 (s (k + 1))‖ ≤
            (‖A 0 - G‖ + ∑ j ∈ Finset.range (k + 1),
              ‖WithLp.toLp 2 (y j - G *ᵥ s j)‖ / ‖WithLp.toLp 2 (s j)‖) +
                ‖WithLp.toLp 2 (y (k + 1) - G *ᵥ s (k + 1))‖ /
              ‖WithLp.toLp 2 (s (k + 1))‖ := by
        linarith
      simpa [Nat.succ_eq_add_one, Finset.sum_range_succ, add_assoc] using
        hnext.trans hih_add

/-- Restricted variant with a specified undamped rank-one update, nonzero
secants, two-sided inverse linkage, Frobenius matrix norms, and Euclidean
vector norms. This statement does not certify the unspecified setup of [3]. -/
theorem external_broyden_inverse_update_bound {n : ℕ}
    (A Hhat : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ)
    (y s : ℕ → Fin n → ℝ) (k : ℕ)
    (h_inverse : ∀ j, A j * Hhat j = 1 ∧ Hhat j * A j = 1)
    (h_secant : ∀ j, s j ≠ 0)
    (h_update : ∀ j, A (j + 1) = A j +
      (∑ l, s j l ^ 2)⁻¹ • vecMulVec (y j - A j *ᵥ s j) (s j)) :
    ‖A (k + 1) - G‖ ≤ ‖A 0 - G‖ + ∑ j ∈ Finset.range (k + 1),
      ‖WithLp.toLp 2 (y j - G *ᵥ s j)‖ / ‖WithLp.toLp 2 (s j)‖ := by
  apply broyden_error_telescope A G y s k
  intro j
  rw [h_update j]
  exact broyden_update_error_bound (A j) G (y j) (s j) (h_secant j)

end

end BurkeQian
