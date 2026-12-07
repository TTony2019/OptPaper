import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_3
import Mathlib

/-! Lemma A.7: the discrete weighted descent inequality. -/

/-- Products occurring after the positive tail begins have nonnegative
factors. -/
private theorem tail_product_nonneg (alpha : ℝ) (M i k : ℕ)
    (hMalpha : alpha < (M : ℝ)) (hi : M ≤ i) :
    0 ≤ ∏ j ∈ Finset.Icc (i + 1) k, (1 - alpha / (j : ℝ)) := by
  apply Finset.prod_nonneg
  intro j hj
  have hjM : M ≤ j := by
    have : i + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact hi.trans (Nat.le_of_lt (Nat.succ_le_iff.mp this))
  cases j with
  | zero => norm_num
  | succ j =>
      have hjpos : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
      have halpha : alpha < ((j + 1 : ℕ) : ℝ) :=
        hMalpha.trans_le (by exact_mod_cast hjM)
      exact sub_nonneg.mpr ((div_le_one₀ hjpos).mpr halpha.le)

/-- One row of the tail kernel gains precisely its top coefficient. -/
private theorem tail_product_row_succ (alpha : ℝ) (M i n : ℕ) (hin : i ≤ n) :
    (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
      (1 - alpha / (j : ℝ))) =
      (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
        (1 - alpha / (j : ℝ))) * (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) := by
  rw [Finset.prod_Icc_succ_top]
  omega

/-- The finite mass of one kernel row, retaining the terminal remainder. -/
private theorem tail_product_row_identity (alpha : ℝ) (M i K : ℕ) (hiK : i ≤ K) :
    (alpha - 1) *
        (∑ n ∈ Finset.Icc i K,
          ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ))) =
      (M + i : ℝ) - (M + K + 1 : ℝ) *
        (∏ j ∈ Finset.Icc (M + i + 1) (M + K + 1),
          (1 - alpha / (j : ℝ))) := by
  induction K, hiK using Nat.le_induction with
  | base =>
      have hprod : (∏ j ∈ Finset.Icc (M + i + 1) (M + i),
          (1 - alpha / (j : ℝ))) = 1 := by
        rw [Finset.Icc_eq_empty_of_lt (by omega)]
        simp
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [hprod]
      simp only [Finset.prod_singleton]
      have hne : ((M + i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring

  | succ K hiK ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      rw [mul_add, ih]
      rw [tail_product_row_succ alpha M i (K + 1) (by omega)]
      have hne : ((M + K + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring

/-- Every positive tail kernel row has the standard reciprocal linear bound. -/
private theorem tail_product_row_sum_le (alpha : ℝ) (M i K : ℕ)
    (halpha : 1 < alpha) (hMone : 1 ≤ M) (hMalpha : alpha < (M : ℝ))
    (hiK : i ≤ K) :
    (∑ n ∈ Finset.Icc i K,
      ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ))) ≤
      (M + i : ℝ) / (alpha - 1) := by
  have ha : 0 < alpha - 1 := by linarith
  have hp : 0 ≤ ∏ j ∈ Finset.Icc (M + i + 1) (M + K + 1),
      (1 - alpha / (j : ℝ)) := by
    apply tail_product_nonneg alpha M (M + i) (M + K + 1) hMalpha
    omega
  have hMK : 0 ≤ (M + K + 1 : ℝ) := by positivity
  apply (le_div_iff₀ ha).mpr
  rw [mul_comm, tail_product_row_identity alpha M i K hiK]
  linarith [mul_nonneg hMK hp]

/-- Finite variation of constants on a tail where the coefficients
`1 - α / k` are nonnegative.  This is the algebraic part of the product
argument in Lemma A.7. -/
private theorem tail_unfolded_recurrence (h omega theta : ℕ → ℝ) (alpha : ℝ)
    (M n : ℕ) (hMone : 1 ≤ M) (hMalpha : alpha < (M : ℝ))
    (hrec : ∀ k ≥ 1, (h (k + 1) - h k) -
      (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) + omega k ≤ theta k) :
    (h (M + n + 1) - h (M + n)) +
        ∑ i ∈ Finset.range (n + 1),
          (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
            (1 - alpha / (j : ℝ))) * omega (M + i) ≤
      (∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) *
          (h M - h (M - 1)) +
        ∑ i ∈ Finset.range (n + 1),
          (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
            (1 - alpha / (j : ℝ))) * theta (M + i) := by
  have hcoef : ∀ k : ℕ, M ≤ k → 0 ≤ 1 - alpha / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := hMone.trans hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk1
    have hak : alpha < (k : ℝ) := hMalpha.trans_le (by exact_mod_cast hk)
    exact sub_nonneg.mpr ((div_le_one₀ hkpos).mpr hak.le)
  induction n with
  | zero =>
      have hstep := hrec M hMone
      simp at ⊢
      linarith
  | succ n ih =>
      have hnext := hrec (M + n + 1) (by omega)
      have hnext_nonneg : 0 ≤ 1 - alpha / ((M + n + 1 : ℕ) : ℝ) :=
        hcoef _ (by omega)
      have hmul := mul_le_mul_of_nonneg_left ih hnext_nonneg
      have hprod_left :
          (∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) *
              (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) =
            ∏ j ∈ Finset.Icc M (M + n + 1), (1 - alpha / (j : ℝ)) := by
        rw [Finset.prod_Icc_succ_top (by omega)]
      have hrows : ∀ i ∈ Finset.range (n + 1),
          (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
            (1 - alpha / (j : ℝ))) *
              (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) =
            ∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
              (1 - alpha / (j : ℝ)) := by
        intro i hi
        have hilt : i < n + 1 := Finset.mem_range.mp hi
        have hin : i ≤ n := by omega
        rw [Finset.prod_Icc_succ_top (by omega)]
      have hsum_omega :
          (∑ i ∈ Finset.range (n + 1),
            (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
              (1 - alpha / (j : ℝ))) * omega (M + i)) *
              (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range (n + 1),
              (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
                (1 - alpha / (j : ℝ))) * omega (M + i) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        calc
          _ = ((∏ j ∈ Finset.Icc (M + i + 1) (M + n),
              (1 - alpha / (j : ℝ))) *
                (1 - alpha / ((M + n + 1 : ℕ) : ℝ))) * omega (M + i) := by ring
          _ = _ := by rw [hrows i hi]
      have hsum_theta :
          (∑ i ∈ Finset.range (n + 1),
            (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
              (1 - alpha / (j : ℝ))) * theta (M + i)) *
              (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) =
            ∑ i ∈ Finset.range (n + 1),
              (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
                (1 - alpha / (j : ℝ))) * theta (M + i) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        calc
          _ = ((∏ j ∈ Finset.Icc (M + i + 1) (M + n),
              (1 - alpha / (j : ℝ))) *
                (1 - alpha / ((M + n + 1 : ℕ) : ℝ))) * theta (M + i) := by ring
          _ = _ := by rw [hrows i hi]
      have hdiag : (∏ j ∈ Finset.Icc (M + (n + 1) + 1) (M + n + 1),
          (1 - alpha / (j : ℝ))) = 1 := by
        rw [Finset.Icc_eq_empty_of_lt (by omega)]
        simp
      have hmul' :
          (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) *
                (h (M + n + 1) - h (M + n)) +
              ∑ i ∈ Finset.range (n + 1),
                (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
                  (1 - alpha / (j : ℝ))) * omega (M + i) ≤
            (∏ j ∈ Finset.Icc M (M + n + 1), (1 - alpha / (j : ℝ))) *
                (h M - h (M - 1)) +
              ∑ i ∈ Finset.range (n + 1),
                (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
                  (1 - alpha / (j : ℝ))) * theta (M + i) := by
        calc
          _ = (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) *
                (h (M + n + 1) - h (M + n) +
                  ∑ i ∈ Finset.range (n + 1),
                    (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
                      (1 - alpha / (j : ℝ))) * omega (M + i)) := by
              rw [← hsum_omega]
              ring
          _ ≤ _ := hmul
          _ = ((∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) *
                (1 - alpha / ((M + n + 1 : ℕ) : ℝ))) * (h M - h (M - 1)) +
              ((∑ i ∈ Finset.range (n + 1),
                (∏ j ∈ Finset.Icc (M + i + 1) (M + n),
                  (1 - alpha / (j : ℝ))) * theta (M + i)) *
                (1 - alpha / ((M + n + 1 : ℕ) : ℝ))) := by
              ring
          _ = _ := by rw [hprod_left, hsum_theta]
      have hgoal :
          h (M + n + 1 + 1) - h (M + n + 1) +
              (∑ i ∈ Finset.range (n + 1),
                (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
                  (1 - alpha / (j : ℝ))) * omega (M + i)) + omega (M + n + 1) ≤
            (∏ j ∈ Finset.Icc M (M + n + 1), (1 - alpha / (j : ℝ))) *
                (h M - h (M - 1)) +
              (∑ i ∈ Finset.range (n + 1),
                (∏ j ∈ Finset.Icc (M + i + 1) (M + n + 1),
                  (1 - alpha / (j : ℝ))) * theta (M + i)) + theta (M + n + 1) := by
        have hnext' :
            h (M + n + 1 + 1) - h (M + n + 1) -
                (1 - alpha / ((M + n + 1 : ℕ) : ℝ)) *
                  (h (M + n + 1) - h (M + n)) + omega (M + n + 1) ≤
              theta (M + n + 1) := by
          simpa [Nat.add_assoc] using hnext
        linarith [hmul', hnext']
      simpa [Finset.sum_range_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
        add_assoc, hdiag] using hgoal

/-- Bernoulli's elementary lower estimate, in the form needed for the
finite product blocks below. -/
private theorem one_sub_pow_lower (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℕ) :
    1 - (t : ℝ) * x ≤ (1 - x) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      have hfac : 0 ≤ 1 - x := sub_nonneg.mpr hx1
      have hmul := mul_le_mul_of_nonneg_right ih hfac
      rw [pow_succ]
      have ht : 0 ≤ (t : ℝ) * x ^ 2 := mul_nonneg (by positivity) (sq_nonneg x)
      norm_num [Nat.cast_add, Nat.cast_one] at hmul ⊢
      nlinarith

/-- A uniformly long initial part of a positive tail product stays above
one half. -/
private theorem tail_product_row_endpoint_half (alpha : ℝ) (M i Q r : ℕ)
    (halpha : 1 < alpha) (hMone : 1 ≤ M) (hMalpha : alpha < (M : ℝ))
    (hQ : 2 * alpha < (Q : ℝ)) (hr : r ≤ (M + i) / Q) :
    (1 : ℝ) / 2 ≤
      ∏ j ∈ Finset.Icc (M + i + 1) (M + i + r),
        (1 - alpha / (j : ℝ)) := by
  have hQpos : 0 < (Q : ℝ) := by linarith
  have hdpos : 0 < ((M + i + 1 : ℕ) : ℝ) := by positivity
  have hQnat : 0 < Q := by exact_mod_cast hQpos
  have hrQnat : r * Q ≤ M + i := (Nat.le_div_iff_mul_le hQnat).mp hr
  have hrQ : (r : ℝ) * (Q : ℝ) ≤ (M + i : ℝ) := by exact_mod_cast hrQnat
  have hsmall : (r : ℝ) * alpha / ((M + i + 1 : ℕ) : ℝ) < (1 : ℝ) / 2 := by
    have hMi : (M + i : ℝ) < ((M + i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M + i < M + i + 1)
    apply (div_lt_iff₀ hdpos).mpr
    have hqdiff : 0 ≤ (Q : ℝ) - 2 * alpha := by linarith
    have hmul : 2 * (r : ℝ) * alpha ≤ (r : ℝ) * (Q : ℝ) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ (r : ℝ)) hqdiff]
    nlinarith [hrQ]
  have hbase : 0 ≤ 1 - alpha / ((M + i + 1 : ℕ) : ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_one₀ hdpos).mpr
    exact hMalpha.le.trans (by exact_mod_cast (by omega : M ≤ M + i + 1))
  have hprod :
      (∏ _ ∈ Finset.Icc (M + i + 1) (M + i + r),
        (1 - alpha / ((M + i + 1 : ℕ) : ℝ))) ≤
      ∏ j ∈ Finset.Icc (M + i + 1) (M + i + r),
        (1 - alpha / (j : ℝ)) := by
    apply Finset.prod_le_prod
    · intro j hj
      exact hbase
    intro j hj
    have hjd : (M + i + 1 : ℕ) ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : 0 < (j : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M + i + 1) hjd)
    have hdj : ((M + i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjd
    have hdiv : alpha / (j : ℝ) ≤ alpha / ((M + i + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by linarith) hdpos hdj
    linarith
  have hcard : (Finset.Icc (M + i + 1) (M + i + r)).card = r := by
    rw [Nat.card_Icc]
    omega
  have hpow : (1 : ℝ) / 2 ≤
      (1 - alpha / ((M + i + 1 : ℕ) : ℝ)) ^ r := by
    have hber := one_sub_pow_lower (alpha / ((M + i + 1 : ℕ) : ℝ))
      (by positivity) (by linarith [hsmall]) r
    calc
      (1 : ℝ) / 2 ≤ 1 - (r : ℝ) * alpha / ((M + i + 1 : ℕ) : ℝ) := by linarith
      _ = 1 - (r : ℝ) * (alpha / ((M + i + 1 : ℕ) : ℝ)) := by ring
      _ ≤ _ := hber
  rw [Finset.prod_const, hcard] at hprod
  simpa using hpow.trans hprod

/-- A finite positive tail row has mass linear in its initial index once it
is allowed to run through one quotient-sized block. -/
private theorem tail_product_row_block_lower (alpha : ℝ) (M i K Q : ℕ)
    (halpha : 1 < alpha) (hMone : 1 ≤ M) (hMalpha : alpha < (M : ℝ))
    (hQ : 2 * alpha < (Q : ℝ)) (hiK : i + (M + i) / Q ≤ K) :
    ((M + i : ℕ) : ℝ) / (2 * (Q : ℝ)) ≤
      ∑ n ∈ Finset.Icc i K,
        ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ)) := by
  let R : ℕ := (M + i) / Q
  have hQpos : 0 < (Q : ℝ) := by linarith
  have hQnat : 0 < Q := by exact_mod_cast hQpos
  have hblock : ((R + 1 : ℕ) : ℝ) / 2 ≤
      ∑ r ∈ Finset.range (R + 1),
        ∏ j ∈ Finset.Icc (M + i + 1) (M + i + r), (1 - alpha / (j : ℝ)) := by
    calc
      ((R + 1 : ℕ) : ℝ) / 2 =
          ∑ _ ∈ Finset.range (R + 1), (1 : ℝ) / 2 := by
            simp [div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro r hr
        apply tail_product_row_endpoint_half alpha M i Q r halpha hMone hMalpha hQ
        exact Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have hreindex :
      (∑ r ∈ Finset.range (R + 1),
        ∏ j ∈ Finset.Icc (M + i + 1) (M + i + r), (1 - alpha / (j : ℝ))) =
      ∑ n ∈ Finset.Icc i (i + R),
        ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ)) := by
    induction R with
    | zero => simp
    | succ R ih =>
        rw [Finset.sum_range_succ, ih]
        conv_rhs => rw [show i + (R + 1) = (i + R) + 1 by omega]
        rw [Finset.sum_Icc_succ_top (by omega)]
        simp [Nat.add_assoc]
  have hsubset : Finset.Icc i (i + R) ⊆ Finset.Icc i K := by
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have hnonneg : ∀ n ∈ Finset.Icc i K,
      n ∉ Finset.Icc i (i + R) →
        0 ≤ ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ)) := by
    intro n _ _
    apply tail_product_nonneg alpha M (M + i) (M + n) hMalpha
    omega
  have henlarge :
      (∑ n ∈ Finset.Icc i (i + R),
        ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ))) ≤
      ∑ n ∈ Finset.Icc i K,
        ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset hnonneg
  have hdiv_nat : M + i < Q * (R + 1) := by
    have hmod : (M + i) % Q < Q := Nat.mod_lt _ hQnat
    dsimp [R]
    calc
      M + i = (M + i) % Q + Q * ((M + i) / Q) := (Nat.mod_add_div _ _).symm
      _ < Q + Q * ((M + i) / Q) := Nat.add_lt_add_right hmod _
      _ = Q * ((M + i) / Q + 1) := by simp [Nat.mul_add, Nat.add_comm]
  have hdiv : ((M + i : ℕ) : ℝ) / (2 * (Q : ℝ)) ≤
      ((R + 1 : ℕ) : ℝ) / 2 := by
    have hcast : (M + i : ℝ) < (Q : ℝ) * (R + 1 : ℝ) := by
      exact_mod_cast hdiv_nat
    calc
      ((M + i : ℕ) : ℝ) / (2 * (Q : ℝ)) = ((M + i : ℕ) : ℝ) / (Q : ℝ) / 2 := by
        field_simp [ne_of_gt hQpos]
      _ ≤ ((R + 1 : ℕ) : ℝ) / 2 := by
        apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr
        apply (div_le_iff₀ hQpos).mpr
        have hcast' : ((M + i : ℕ) : ℝ) ≤
            (Q : ℝ) * ((R + 1 : ℕ) : ℝ) := by
          exact_mod_cast hdiv_nat.le
        calc
          ((M + i : ℕ) : ℝ) ≤ (Q : ℝ) * ((R + 1 : ℕ) : ℝ) := hcast'
          _ = ((R + 1 : ℕ) : ℝ) * (Q : ℝ) := by ring
  exact hdiv.trans (hblock.trans (hreindex.le.trans henlarge))

/-- The increment part of the finite triangle telescopes. -/
private theorem tail_increment_sum (h : ℕ → ℝ) (M N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
      (h (M + n + 1) - h (M + n))) = h (M + N + 1) - h M := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      ring

/-- Exchange the order of the finite lower-triangular sum. -/
private theorem triangle_reindex_tail (F : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), F i n) =
      ∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc i N, F i n := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsplit :
          (∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc i (N + 1), F i n) =
            (∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc i N, F i n) +
              ∑ i ∈ Finset.range (N + 1), F i (N + 1) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_Icc_succ_top]
        · exact (Finset.mem_range.mp hi).le
      calc
        _ = (∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1), F i n) +
              ∑ i ∈ Finset.range (N + 1 + 1), F i (N + 1) := by
              rw [Finset.sum_range_succ]
        _ = (∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc i N, F i n) +
              ∑ i ∈ Finset.range (N + 1 + 1), F i (N + 1) := by rw [ih]
        _ = ∑ i ∈ Finset.range (N + 1 + 1), ∑ n ∈ Finset.Icc i (N + 1), F i n := by
              conv_rhs => rw [Finset.sum_range_succ]
              rw [hsplit]
              simp [Finset.sum_range_succ]
              ring

theorem discrete_weighted_descent (h omega theta : ℕ → ℝ) (alpha : ℝ)
    (_halpha : 1 < alpha) (_homega : ∀ k, 0 ≤ omega k)
    (_htheta : ∀ k, 0 ≤ theta k) (hlower : ∃ c, ∀ k, c ≤ h k)
    (hrec : ∀ k ≥ 1, (h (k + 1) - h k) - (1 - alpha / k) * (h k - h (k - 1)) + omega k ≤ theta k)
    (hsum : Summable (fun k => k * theta k)) :
    Summable (fun k => positivePart (h k - h (k - 1))) ∧ Summable (fun k => k * omega k) := by
  obtain ⟨N, hN⟩ := exists_nat_gt alpha
  let M : ℕ := max 1 N
  have hMone : 1 ≤ M := le_max_left _ _
  have hMalpha : alpha < (M : ℝ) := by
    apply lt_of_lt_of_le hN
    exact_mod_cast (le_max_right 1 N)
  let b : ℕ → ℝ := fun k => positivePart (h k - h (k - 1))
  have hbnonneg : ∀ k, 0 ≤ b k := by
    intro k
    dsimp [b, positivePart]
    exact le_max_right _ _
  have hcoef : ∀ k : ℕ, M ≤ k → 0 ≤ 1 - alpha / (k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := hMone.trans hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk1
    have hak : alpha < (k : ℝ) := lt_of_lt_of_le hMalpha (by exact_mod_cast hk)
    apply sub_nonneg.mpr
    exact (div_le_one₀ hkpos).mpr hak.le
  have hstep : ∀ k : ℕ, M ≤ k →
      b (k + 1) ≤ (1 - alpha / (k : ℝ)) * b k + theta k := by
    intro k hk
    have hk1 : 1 ≤ k := hMone.trans hk
    have hr := hrec k hk1
    have hd : h (k + 1) - h k ≤
        (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) + theta k := by
      linarith [_homega k]
    have hc := hcoef k hk
    have hdelta : h k - h (k - 1) ≤ b k := by
      dsimp [b, positivePart]
      exact le_max_left _ _
    have hright : 0 ≤ (1 - alpha / (k : ℝ)) * b k + theta k :=
      add_nonneg (mul_nonneg hc (hbnonneg k)) (_htheta k)
    dsimp [b, positivePart]
    apply max_le
    · simpa [b] using hd.trans (add_le_add (mul_le_mul_of_nonneg_left hdelta hc) le_rfl)
    · exact hright
  have htel : ∀ n : ℕ,
      ((M + n : ℕ) : ℝ) * b (M + n + 1) + (alpha - 1) *
          (∑ i ∈ Finset.range (n + 1), b (M + i)) ≤
        ((M : ℝ) - 1) * b M +
          ∑ i ∈ Finset.range (n + 1), ((M + i : ℕ) : ℝ) * theta (M + i) := by
    intro n
    induction n with
    | zero =>
        have hs := mul_le_mul_of_nonneg_left (hstep M le_rfl) (by positivity)
        norm_num [Finset.sum_range_one] at hs ⊢
        field_simp at hs
        nlinarith
    | succ n ih =>
        have hs := mul_le_mul_of_nonneg_left (hstep (M + n + 1) (by omega)) (by positivity)
        field_simp at hs
        simp [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.add_assoc,
          Nat.add_left_comm, Nat.add_comm] at ih hs ⊢
        nlinarith
  have htheta_tail : Summable (fun i : ℕ => ((M + i : ℕ) : ℝ) * theta (M + i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff M).mpr hsum
  have hbound : ∀ r : ℕ, (∑ i ∈ Finset.range r, b (M + i)) ≤
      (((M : ℝ) - 1) * b M + ∑' i, ((M + i : ℕ) : ℝ) * theta (M + i)) / (alpha - 1) := by
    intro r
    cases r with
    | zero =>
        simp
        have : 0 ≤ ((M : ℝ) - 1) * b M := by
          have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMone
          have : (0 : ℝ) ≤ (M : ℝ) - 1 := by linarith
          exact mul_nonneg this (hbnonneg M)
        exact div_nonneg (add_nonneg this (tsum_nonneg fun i => mul_nonneg (by positivity) (_htheta _))) (by linarith)
    | succ n =>
        have ht := htel n
        have hend : 0 ≤ ((M + n : ℕ) : ℝ) * b (M + n + 1) :=
          mul_nonneg (by positivity) (hbnonneg _)
        have hsumle := htheta_tail.sum_le_tsum (Finset.range (n + 1))
          (fun i _ => mul_nonneg (by positivity) (_htheta _))
        apply (le_div_iff₀ (by linarith : 0 < alpha - 1)).mpr
        nlinarith
  have hb_tail : Summable (fun i : ℕ => b (M + i)) :=
    summable_of_sum_range_le (fun i => hbnonneg (M + i)) hbound
  have hb_sum : Summable b := by
    apply (summable_nat_add_iff M).mp
    simpa [Nat.add_comm] using hb_tail
  refine ⟨?_, ?_⟩
  · exact hb_sum
  · -- The original recurrence has a more useful weighted, telescoping form.
    -- On the tail `M ≤ k`, its coefficient is positive, so clearing the
    -- denominator does not reverse the inequality.
    have hweighted_step : ∀ k : ℕ, M ≤ k →
        (k : ℝ) * omega k ≤ (k : ℝ) * theta k -
          (k : ℝ) * (h (k + 1) - h k) +
          ((k : ℝ) - alpha) * (h k - h (k - 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := hMone.trans hk
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk1
      have hr := mul_le_mul_of_nonneg_left (hrec k hk1) hkpos.le
      have hcancel : (k : ℝ) * (1 - alpha / (k : ℝ)) = (k : ℝ) - alpha := by
        field_simp [ne_of_gt hkpos]
      have hr' : (k : ℝ) * (h (k + 1) - h k) -
          ((k : ℝ) - alpha) * (h k - h (k - 1)) + (k : ℝ) * omega k ≤
          (k : ℝ) * theta k := by
        calc
          _ = (k : ℝ) *
              ((h (k + 1) - h k) - (1 - alpha / (k : ℝ)) *
                (h k - h (k - 1)) + omega k) := by rw [← hcancel]; ring
          _ ≤ _ := hr
      linarith
    -- A direct weighted telescope leaves the uncontrolled term
    -- `-(K : ℝ) * (h (K+1) - h K)`.  The product-kernel argument of the
    -- paper is required to avoid this endpoint.
    obtain ⟨Q, hQ⟩ := exists_nat_gt (2 * alpha)
    have hQpos : 0 < (Q : ℝ) := by linarith [_halpha]
    let P : ℕ → ℕ → ℝ := fun i n =>
      ∏ j ∈ Finset.Icc (M + i + 1) (M + n), (1 - alpha / (j : ℝ))
    have hPnonneg : ∀ i n : ℕ, i ≤ n → 0 ≤ P i n := by
      intro i n hin
      dsimp [P]
      apply tail_product_nonneg alpha M (M + i) (M + n) hMalpha
      omega
    let R : ℕ → ℕ → ℝ := fun i n => ∑ j ∈ Finset.Icc i n, P i j
    let aM : ℝ := 1 - alpha / (M : ℝ)
    have htriangle : ∀ N : ℕ,
        h (M + N + 1) - h M +
            ∑ i ∈ Finset.range (N + 1), omega (M + i) * R i N ≤
          (∑ n ∈ Finset.range (N + 1),
              ∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) *
              (h M - h (M - 1)) +
            ∑ i ∈ Finset.range (N + 1), theta (M + i) * R i N := by
      intro N
      have hraw := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun n hn =>
        tail_unfolded_recurrence h omega theta alpha M n hMone hMalpha hrec)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hraw
      rw [tail_increment_sum h M N] at hraw
      rw [triangle_reindex_tail (fun i n => P i n * omega (M + i)) N] at hraw
      rw [triangle_reindex_tail (fun i n => P i n * theta (M + i)) N] at hraw
      have homega_rewrite :
          (∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc i N, P i n * omega (M + i)) =
            ∑ i ∈ Finset.range (N + 1), omega (M + i) * R i N := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [R]
        calc
          _ = (∑ n ∈ Finset.Icc i N, P i n) * omega (M + i) := by
            rw [Finset.sum_mul]
          _ = _ := by ring
      have htheta_rewrite :
          (∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc i N, P i n * theta (M + i)) =
            ∑ i ∈ Finset.range (N + 1), theta (M + i) * R i N := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [R]
        calc
          _ = (∑ n ∈ Finset.Icc i N, P i n) * theta (M + i) := by
            rw [Finset.sum_mul]
          _ = _ := by ring
      rw [homega_rewrite, htheta_rewrite, ← Finset.sum_mul] at hraw
      exact hraw
    have hrow_upper : ∀ i N : ℕ, i ≤ N → R i N ≤ (M + i : ℝ) / (alpha - 1) := by
      intro i N hiN
      dsimp [R, P]
      exact tail_product_row_sum_le alpha M i N _halpha hMone hMalpha hiN
    have haMnonneg : 0 ≤ aM := by
      dsimp [aM]
      exact hcoef M le_rfl
    have hfactor : ∀ n : ℕ,
        (∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) = aM * P 0 n := by
      intro n
      dsimp [aM, P]
      rw [← Finset.Ico_add_one_right_eq_Icc,
        Finset.prod_eq_prod_Ico_succ_bot (by omega),
        Finset.Ico_add_one_right_eq_Icc]
    have hinitial_upper : ∀ N : ℕ,
        ∑ n ∈ Finset.range (N + 1),
          ∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ)) ≤
          aM * ((M : ℝ) / (alpha - 1)) := by
      intro N
      rw [show (∑ n ∈ Finset.range (N + 1),
          ∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) =
          ∑ n ∈ Finset.range (N + 1), aM * P 0 n by
            apply Finset.sum_congr rfl
            intro n _
            exact hfactor n]
      calc
        _ = aM * (∑ n ∈ Finset.range (N + 1), P 0 n) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ haMnonneg
          rw [Nat.range_succ_eq_Icc_zero]
          simpa [R, Nat.cast_add] using hrow_upper 0 N (by omega)
    have hinitial_nonneg : ∀ N : ℕ, 0 ≤
        ∑ n ∈ Finset.range (N + 1),
          ∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ)) := by
      intro N
      apply Finset.sum_nonneg
      intro n _
      apply Finset.prod_nonneg
      intro j hj
      exact hcoef j (Finset.mem_Icc.mp hj).1
    obtain ⟨c, hc⟩ := hlower
    let Cinit : ℝ := max 0 ((h M - h (M - 1)) * (aM * ((M : ℝ) / (alpha - 1))))
    have hinit_bound : ∀ N : ℕ, (h M - h (M - 1)) *
        (∑ n ∈ Finset.range (N + 1),
          ∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ))) ≤ Cinit := by
      intro N
      dsimp [Cinit]
      by_cases hd : 0 ≤ h M - h (M - 1)
      · exact (mul_le_mul_of_nonneg_left (hinitial_upper N) hd).trans (le_max_right _ _)
      · have hneg : h M - h (M - 1) < 0 := lt_of_not_ge hd
        exact (mul_nonpos_of_nonpos_of_nonneg hneg.le (hinitial_nonneg N)).trans (le_max_left _ _)
    have htheta_tail : Summable (fun i : ℕ => ((M + i : ℕ) : ℝ) * theta (M + i)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff M).mpr hsum
    let B : ℝ := Cinit + (h M - c) +
      (∑' i, ((M + i : ℕ) : ℝ) * theta (M + i)) / (alpha - 1)
    have hkernel_bound : ∀ N : ℕ,
        ∑ i ∈ Finset.range (N + 1), R i N * omega (M + i) ≤ B := by
      intro N
      have htheta_fin : ∑ i ∈ Finset.range (N + 1), R i N * theta (M + i) ≤
          (∑ i ∈ Finset.range (N + 1), ((M + i : ℕ) : ℝ) * theta (M + i)) /
            (alpha - 1) := by
        calc
          _ ≤ ∑ i ∈ Finset.range (N + 1),
              (((M + i : ℕ) : ℝ) / (alpha - 1)) * theta (M + i) := by
                apply Finset.sum_le_sum
                intro i hi
                exact mul_le_mul_of_nonneg_right
                  (by simpa [Nat.cast_add] using (hrow_upper i N
                    (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (_htheta _)
          _ = _ := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i _
            ring
      have htheta_sum := htheta_tail.sum_le_tsum (Finset.range (N + 1))
        (fun i _ => mul_nonneg (by positivity) (_htheta _))
      have hlow := hc (M + N + 1)
      have htri : h (M + N + 1) - h M +
          ∑ i ∈ Finset.range (N + 1), R i N * omega (M + i) ≤
          (h M - h (M - 1)) *
              ∑ n ∈ Finset.range (N + 1),
                ∏ j ∈ Finset.Icc M (M + n), (1 - alpha / (j : ℝ)) +
            ∑ i ∈ Finset.range (N + 1), R i N * theta (M + i) := by
        simpa [mul_comm] using htriangle N
      dsimp [B]
      have hden : 0 < alpha - 1 := by linarith
      have htheta_all : (∑ i ∈ Finset.range (N + 1), ((M + i : ℕ) : ℝ) * theta (M + i)) /
          (alpha - 1) ≤ (∑' i, ((M + i : ℕ) : ℝ) * theta (M + i)) / (alpha - 1) :=
        div_le_div_of_nonneg_right htheta_sum hden.le
      linarith [hinit_bound N]
    have hBnonneg : 0 ≤ B := by
      have hk := hkernel_bound 0
      have hleft : 0 ≤ ∑ i ∈ Finset.range (0 + 1), R i 0 * omega (M + i) := by
        apply Finset.sum_nonneg
        intro i hi
        apply mul_nonneg
        · dsimp [R]
          apply Finset.sum_nonneg
          intro j hj
          exact hPnonneg i j (Finset.mem_Icc.mp hj).1
        · exact _homega _
      linarith
    have homega_bound : ∀ r : ℕ,
        ∑ i ∈ Finset.range r, ((M + i : ℕ) : ℝ) * omega (M + i) ≤ 2 * (Q : ℝ) * B := by
      intro r
      cases r with
      | zero => simp [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) * (Q : ℝ)) hBnonneg]
      | succ T =>
        let K : ℕ := T + (M + T) / Q
        have hTK : T ≤ K := by
          dsimp [K]
          exact Nat.le_add_right _ _
        have hsub : Finset.range (T + 1) ⊆ Finset.range (K + 1) := by
          intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hTK))
        have hpoint : ∀ i ∈ Finset.range (T + 1),
            ((M + i : ℕ) : ℝ) / (2 * (Q : ℝ)) * omega (M + i) ≤ R i K * omega (M + i) := by
          intro i hi
          have hiT : i ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have hiK : i + (M + i) / Q ≤ K := by
            have hMi : M + i ≤ M + T := Nat.add_le_add_left hiT M
            have hdiv : (M + i) / Q ≤ (M + T) / Q := Nat.div_le_div_right hMi
            dsimp [K]
            omega
          exact mul_le_mul_of_nonneg_right
            (by simpa [R, P, Nat.cast_add] using
              (tail_product_row_block_lower alpha M i K Q
                _halpha hMone hMalpha hQ hiK)) (_homega _)
        have hsmall : ∑ i ∈ Finset.range (T + 1),
            ((M + i : ℕ) : ℝ) / (2 * (Q : ℝ)) * omega (M + i) ≤
            ∑ i ∈ Finset.range (K + 1), R i K * omega (M + i) := by
          calc
            _ ≤ ∑ i ∈ Finset.range (T + 1), R i K * omega (M + i) :=
              Finset.sum_le_sum hpoint
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
              intro i _ _
              apply mul_nonneg
              · dsimp [R]
                apply Finset.sum_nonneg
                intro j hj
                exact hPnonneg i j (Finset.mem_Icc.mp hj).1
              · exact _homega _)
        have hbig := hkernel_bound K
        have hQpositive : 0 < 2 * (Q : ℝ) := by positivity
        have hscale := mul_le_mul_of_nonneg_left (hsmall.trans hbig) hQpositive.le
        calc
          _ = 2 * (Q : ℝ) *
              (∑ i ∈ Finset.range (T + 1),
                ((M + i : ℕ) : ℝ) / (2 * (Q : ℝ)) * omega (M + i)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i _
              field_simp [ne_of_gt hQpositive]
          _ ≤ _ := hscale
    have homega_tail : Summable (fun i : ℕ => ((M + i : ℕ) : ℝ) * omega (M + i)) :=
      summable_of_sum_range_le (fun i => mul_nonneg (by positivity) (_homega _)) homega_bound
    have homega_sum : Summable (fun k => k * omega k) := by
      apply (summable_nat_add_iff M).mp
      simpa [Nat.add_comm] using homega_tail
    exact homega_sum
