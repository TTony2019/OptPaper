import Mathlib

namespace BurkeVariableMetric

noncomputable def frobeniusNorm {n : Type*} [Fintype n] (E : Matrix n n ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, E i j ^ 2)

noncomputable def euclideanNorm {n : Type*} [Fintype n] (v : n → ℝ) : ℝ :=
  Real.sqrt (dotProduct v v)

private theorem euclideanNorm_sq {n : Type*} [Fintype n] (v : n → ℝ) :
    euclideanNorm v ^ 2 = dotProduct v v := by
  unfold euclideanNorm dotProduct
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem frobeniusNorm_sq {n : Type*} [Fintype n] (E : Matrix n n ℝ) :
    frobeniusNorm E ^ 2 = ∑ i, ∑ j, E i j ^ 2 := by
  unfold frobeniusNorm
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private theorem row_projection_sq {n : Type*} [Fintype n]
    (x s : n → ℝ) (q : ℝ) (hq : q = dotProduct s s) (hq0 : q ≠ 0) :
    ∑ j, (x j - dotProduct x s * s j / q) ^ 2 =
      (∑ j, x j ^ 2) - (dotProduct x s) ^ 2 / q := by
  let p : ℝ := dotProduct x s
  have hdotx : (∑ j, x j * s j) = p := by
    simp [p, dotProduct]
  have hdots : (∑ j, s j ^ 2) = q := by
    simpa [dotProduct, pow_two] using hq.symm
  have hcross : ∑ j, 2 * x j * (p * s j / q) = 2 * p ^ 2 / q := by
    calc
      ∑ j, 2 * x j * (p * s j / q) =
          (2 * p / q) * ∑ j, x j * s j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        field_simp [hq0]
      _ = 2 * p ^ 2 / q := by
        rw [hdotx]
        field_simp [hq0]
  have hquad : ∑ j, (p * s j / q) ^ 2 = p ^ 2 / q := by
    calc
      ∑ j, (p * s j / q) ^ 2 =
          (p ^ 2 / q ^ 2) * ∑ j, s j ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        field_simp [hq0]
      _ = p ^ 2 / q := by
        rw [hdots]
        field_simp [hq0]
  change ∑ j, (x j - p * s j / q) ^ 2 = (∑ j, x j ^ 2) - p ^ 2 / q
  calc
    ∑ j, (x j - p * s j / q) ^ 2 =
        ∑ j, (x j ^ 2 - 2 * x j * (p * s j / q) + (p * s j / q) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = (∑ j, x j ^ 2) - (∑ j, 2 * x j * (p * s j / q)) +
          ∑ j, (p * s j / q) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ j, x j ^ 2) - p ^ 2 / q := by
      rw [hcross, hquad]
      ring

theorem frobenius_projection_sq {n : Type*} [Fintype n] [DecidableEq n]
    (s : n → ℝ) (E : Matrix n n ℝ) (hs : s ≠ 0) :
    frobeniusNorm (E * (1 - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)) ^ 2 =
      frobeniusNorm E ^ 2 - (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2 := by
  have hq0 : dotProduct s s ≠ 0 := by
    intro h
    exact hs (dotProduct_self_eq_zero.mp h)
  have hq : 0 < dotProduct s s := by
    have hnonneg : 0 ≤ dotProduct s s := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact lt_of_le_of_ne hnonneg (Ne.symm hq0)
  have hmatrix : E * (1 - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s) =
      E - (dotProduct s s)⁻¹ • Matrix.vecMulVec (Matrix.mulVec E s) s := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec]
  rw [hmatrix, frobeniusNorm_sq, frobeniusNorm_sq, div_pow,
    euclideanNorm_sq, euclideanNorm_sq]
  have hrows : ∀ i,
      ∑ j, (E i j - (Matrix.mulVec E s) i * s j / dotProduct s s) ^ 2 =
        (∑ j, E i j ^ 2) - ((Matrix.mulVec E s) i) ^ 2 / dotProduct s s := by
    intro i
    simpa [Matrix.mulVec] using
      row_projection_sq (E i) s (dotProduct s s) rfl hq0
  simp only [Matrix.sub_apply]
  simp [Matrix.vecMulVec, inv_mul_eq_div]
  rw [show (∑ i, ∑ j, (E i j - (Matrix.mulVec E s) i * s j / dotProduct s s) ^ 2) =
      ∑ i, ((∑ j, E i j ^ 2) - ((Matrix.mulVec E s) i) ^ 2 / dotProduct s s) by
        apply Finset.sum_congr rfl
        intro i _
        exact hrows i]
  rw [Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_div]
  have hmulvec_sq : (∑ i, (Matrix.mulVec E s i) ^ 2) =
      dotProduct (Matrix.mulVec E s) (Matrix.mulVec E s) := by
    simp [dotProduct, pow_two]
  have hnorm_ratio :
      (dotProduct (Matrix.mulVec E s) (Matrix.mulVec E s) / dotProduct s s) =
        (Real.sqrt (dotProduct (Matrix.mulVec E s) (Matrix.mulVec E s)) /
          Real.sqrt (dotProduct s s)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _),
      Real.sq_sqrt (le_of_lt hq)]
  rw [hmulvec_sq, hnorm_ratio]

private theorem sqrt_sub_sq_le_linear {r a : ℝ} (hr : 0 < r)
    (ha2 : a ^ 2 ≤ r ^ 2) :
    Real.sqrt (r ^ 2 - a ^ 2) ≤ r - (1 / (2 * r)) * a ^ 2 := by
  have hrad : 0 ≤ r ^ 2 - a ^ 2 := by linarith
  have hrhs : 0 ≤ r - (1 / (2 * r)) * a ^ 2 := by
    have : a ^ 2 / (2 * r) ≤ r / 2 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
    have h' : (1 / (2 * r)) * a ^ 2 ≤ r / 2 := by
      convert this using 1 <;> field_simp [ne_of_gt hr] <;> ring
    linarith
  refine Real.sqrt_le_iff.mpr ⟨hrhs, ?_⟩
  field_simp [ne_of_gt hr]
  nlinarith [sq_nonneg (a ^ 2)]

/-- Dennis--Schnabel's Frobenius projection estimate (Lemma 4), with the
correction term continuously extended by zero at the zero matrix. -/
theorem frobenius_projection_estimate {n : Type*} [Fintype n] [DecidableEq n]
    (s : n → ℝ) (E : Matrix n n ℝ) (hs : s ≠ 0) :
    frobeniusNorm (E * (1 - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)) =
      Real.sqrt (frobeniusNorm E ^ 2 - (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2) ∧
    Real.sqrt (frobeniusNorm E ^ 2 - (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2) ≤
      frobeniusNorm E - (if frobeniusNorm E = 0 then 0 else
        (1 / (2 * frobeniusNorm E)) *
          (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2) := by
  have hsq := frobenius_projection_sq s E hs
  have hrad : 0 ≤ frobeniusNorm E ^ 2 -
      (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2 := by
    have hleftsq : 0 ≤ frobeniusNorm
        (E * (1 - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)) ^ 2 := sq_nonneg _
    rwa [hsq] at hleftsq
  have ha2 : (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2 ≤
      frobeniusNorm E ^ 2 := by
    linarith
  constructor
  · have hL : 0 ≤ frobeniusNorm
        (E * (1 - (dotProduct s s)⁻¹ • Matrix.vecMulVec s s)) := by
      unfold frobeniusNorm
      exact Real.sqrt_nonneg _
    have hR : 0 ≤ Real.sqrt (frobeniusNorm E ^ 2 -
        (euclideanNorm (Matrix.mulVec E s) / euclideanNorm s) ^ 2) :=
      Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hL hR).mp
    rw [hsq, Real.sq_sqrt hrad]
  · by_cases hE : E = 0
    · subst E
      simp [frobeniusNorm, euclideanNorm]
    · have hFnonneg : 0 ≤ frobeniusNorm E := by
        unfold frobeniusNorm
        exact Real.sqrt_nonneg _
      have hFne : frobeniusNorm E ≠ 0 := by
        intro hF0
        have hF2 : frobeniusNorm E ^ 2 = 0 := by rw [hF0]; norm_num
        rw [frobeniusNorm_sq] at hF2
        apply hE
        ext i j
        have hi : ∑ k, E i k ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (E k l))).mp hF2 i
            (Finset.mem_univ _)
        have hij : E i j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun k _ => sq_nonneg (E i k))).mp hi j (Finset.mem_univ _)
        exact (sq_eq_zero_iff).mp hij
      have hr : 0 < frobeniusNorm E :=
        lt_of_le_of_ne hFnonneg (Ne.symm hFne)
      rw [if_neg hFne]
      exact sqrt_sub_sq_le_linear hr ha2

end BurkeVariableMetric
