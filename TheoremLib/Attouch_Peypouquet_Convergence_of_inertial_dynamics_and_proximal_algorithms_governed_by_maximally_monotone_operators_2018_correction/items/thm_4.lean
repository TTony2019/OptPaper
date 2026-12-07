import Foundation.SetValued.Resolvent
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_3
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_3
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_10
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_11
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_lem_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_2

open scoped Pointwise
/-! Theorem 4.2: weak convergence of perturbed RIPA. -/

private theorem perturbed_epsilon_pos (alpha epsilon s : ℝ) (hs : 0 < s)
    (halpha : 2 < alpha) (hepsilon : (2 + s) / (alpha - 2) < epsilon) :
    0 < epsilon := by
  have hnum : 0 < 2 + s := by linarith
  have hden : 0 < alpha - 2 := by linarith
  exact lt_trans (div_pos hnum hden) hepsilon

private theorem perturbed_lambda_add_pos (alpha epsilon s : ℝ) (hs : 0 < s)
    (halpha : 2 < alpha) (hepsilon : (2 + s) / (alpha - 2) < epsilon)
    (k : ℕ) :
    0 < (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s := by
  have heps : 0 < epsilon := perturbed_epsilon_pos alpha epsilon s hs halpha hepsilon
  have hfactor : 0 < 1 + s / 2 + epsilon := by linarith
  have halpha0 : 0 < alpha := by linarith
  have halpha_sq : 0 < alpha ^ 2 := sq_pos_of_pos halpha0
  have hnonneg : 0 ≤ (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 := by
    positivity
  linarith

/-- The strict coefficient margin retained by the weighted telescope. -/
private theorem perturbed_margin_pos (alpha epsilon s : ℝ) (hs : 0 < s)
    (halpha : 2 < alpha) (hepsilon : (2 + s) / (alpha - 2) < epsilon) :
    0 < epsilon - 2 * ((1 + s / 2 + epsilon) / alpha) := by
  have halpha0 : 0 < alpha := by linarith
  have hden : 0 < alpha - 2 := by linarith
  have hsource_num : 0 < 2 + s := by linarith
  have hscaled : 2 + s < epsilon * (alpha - 2) := by
    exact (div_lt_iff₀ hden).mp hepsilon
  have hident :
      epsilon - 2 * ((1 + s / 2 + epsilon) / alpha) =
        (epsilon * (alpha - 2) - (2 + s)) / alpha := by
    field_simp [halpha0.ne']
    ring
  rw [hident]
  exact div_pos (by linarith) halpha0

/-- The momentum norm expansion used in the perturbed energy estimate. -/
private theorem perturbed_momentum_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v y z : H) (a : ℝ)
    (hy : y = u + a • (u - v)) :
    ‖y - z‖ ^ 2 = ‖u - z‖ ^ 2 + a * (‖u - z‖ ^ 2 - ‖v - z‖ ^ 2) +
      (a + a ^ 2) * ‖u - v‖ ^ 2 := by
  have huv : u - v = (u - z) - (v - z) := by abel
  have hyz : y - z = (u - z) + a • (u - v) := by rw [hy]; abel
  have hcross : 2 * inner ℝ (u - z) (u - v) =
      ‖u - z‖ ^ 2 - ‖v - z‖ ^ 2 + ‖u - v‖ ^ 2 := by
    have hnorm : ‖u - v‖ ^ 2 =
        ‖u - z‖ ^ 2 - 2 * inner ℝ (u - z) (v - z) + ‖v - z‖ ^ 2 := by
      rw [huv]
      exact norm_sub_sq_real _ _
    calc
      2 * inner ℝ (u - z) (u - v) =
          2 * (‖u - z‖ ^ 2 - inner ℝ (u - z) (v - z)) := by
            rw [huv, inner_sub_right, real_inner_self_eq_norm_sq]
      _ = ‖u - z‖ ^ 2 - ‖v - z‖ ^ 2 + ‖u - v‖ ^ 2 := by rw [hnorm]; ring
  rw [hyz, norm_add_sq_real]
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  calc
    ‖u - z‖ ^ 2 + 2 * (a * inner ℝ (u - z) (u - v)) + a ^ 2 * ‖u - v‖ ^ 2 =
        ‖u - z‖ ^ 2 + a * (2 * inner ℝ (u - z) (u - v)) + a ^ 2 * ‖u - v‖ ^ 2 := by ring
    _ = _ := by rw [hcross]; ring

private theorem perturbed_half_norm_sq_sub_eq_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v z : H) :
    (1 / 2 : ℝ) * ‖u - z‖ ^ 2 - (1 / 2 : ℝ) * ‖v - z‖ ^ 2 =
      inner ℝ (u - v) (u - z) - (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
  have huv : u - v = (u - z) - (v - z) := by abel
  have hnorm : ‖u - v‖ ^ 2 =
      ‖u - z‖ ^ 2 - 2 * inner ℝ (u - z) (v - z) + ‖v - z‖ ^ 2 := by
    rw [huv]
    exact norm_sub_sq_real _ _
  have hinter : inner ℝ (u - v) (u - z) =
      ‖u - z‖ ^ 2 - inner ℝ (u - z) (v - z) := by
    rw [huv, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (v - z) (u - z)]
  rw [hinter, hnorm]
  ring

/-- Equation (70), whose proof is algebraic and has no sign condition on `a`. -/
private theorem perturbed_discrete_anchor_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (a : ℕ → ℝ) (z : H)
    (hmomentum : ∀ k ≥ 1, y k = x k + a k • (x k - x (k - 1))) :
    ∀ k ≥ 1,
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
            (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) -
          inner ℝ (x (k + 1) - y k) (x (k + 1) - z) +
          (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 =
        (1 / 2 : ℝ) * (a k + a k ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
  intro k hk
  have hnorm := perturbed_momentum_norm_sq (x k) (x (k - 1)) (y k) z (a k)
    (hmomentum k hk)
  have hnorm_half := congrArg (fun r : ℝ => (1 / 2 : ℝ) * r) hnorm
  dsimp at hnorm_half
  have hinc :
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
            (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) =
        (1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 -
          (1 / 2 : ℝ) * ‖y k - z‖ ^ 2 +
          (1 / 2 : ℝ) * (a k + a k ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hnorm_half]
    ring
  rw [hinc, perturbed_half_norm_sq_sub_eq_inner (x (k + 1)) (y k) z]
  ring

private theorem perturbed_update_displacement {H : Type*} [NormedAddCommGroup H]
    [Module ℝ H] (x y f : ℕ → H) (Y : ℝ → H → H) (lambda : ℕ → ℝ) (s : ℝ)
    (hupdate : ∀ k : ℕ, k ≥ 1 →
      x (k + 1) = (y k + s • f k) - s • Y (lambda k + s) (y k + s • f k)) :
    ∀ k ≥ 1, x (k + 1) - y k = s • (f k - Y (lambda k + s) (y k + s • f k)) := by
  intro k hk
  rw [hupdate k hk]
  module

/-- The displacement-square identity used to turn the Yosida estimate into
the weighted recurrence. -/
private theorem perturbed_displacement_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (alpha : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hmomentum : y k = x k + (1 - alpha / (k : ℝ)) • (x k - x (k - 1))) :
    ‖x (k + 1) - y k‖ ^ 2 =
      (1 - alpha / (k : ℝ)) *
          ‖(x (k + 1) - x k) - (x k - x (k - 1))‖ ^ 2 +
        alpha ^ 2 / (k : ℝ) ^ 2 * ‖x k - x (k - 1)‖ ^ 2 +
        alpha / (k : ℝ) *
          (‖x (k + 1) - x k‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2) := by
  let d : ℕ → H := fun n => x n - x (n - 1)
  have hdisp : x (k + 1) - y k = d (k + 1) -
      (1 - alpha / (k : ℝ)) • d k := by
    rw [hmomentum]
    dsimp [d]
    module
  have hk0 : (k : ℝ) ≠ 0 := by
    exact_mod_cast (show k ≠ 0 by omega)
  have hcross : 2 * inner ℝ (d (k + 1)) (d k) =
      ‖d (k + 1)‖ ^ 2 + ‖d k‖ ^ 2 - ‖d (k + 1) - d k‖ ^ 2 := by
    nlinarith [norm_sub_sq_real (d (k + 1)) (d k)]
  have hsq : ‖d (k + 1) - (1 - alpha / (k : ℝ)) • d k‖ ^ 2 =
      (1 - alpha / (k : ℝ)) * ‖d (k + 1) - d k‖ ^ 2 +
        alpha ^ 2 / (k : ℝ) ^ 2 * ‖d k‖ ^ 2 +
        alpha / (k : ℝ) * (‖d (k + 1)‖ ^ 2 - ‖d k‖ ^ 2) := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hcross' : inner ℝ (d (k + 1)) (d k) =
        (‖d (k + 1)‖ ^ 2 + ‖d k‖ ^ 2 - ‖d (k + 1) - d k‖ ^ 2) / 2 := by
      linarith [hcross]
    rw [hcross']
    field_simp [hk0]
    ring
  calc
    ‖x (k + 1) - y k‖ ^ 2 =
        ‖d (k + 1) - (1 - alpha / (k : ℝ)) • d k‖ ^ 2 := by rw [hdisp]
    _ = _ := by simpa [d, Nat.add_sub_cancel] using hsq

/-- A selected Yosida residual belongs to the original graph at its resolvent
point.  This is the graph datum used in the final weak--strong closedness step. -/
private theorem perturbed_yosida_graph_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : SetValuedOperator H H) (rho : ℝ)
    (hrho : 0 < rho) (u q : H)
    (hq : q ∈ paperYosidaApproximation A rho hrho u) : q ∈ A (u - rho • q) := by
  rcases hq with ⟨p, hp, hup⟩
  rw [SetValuedOperator.mem_resolvent_smul_iff,
    SetValuedOperator.identityAddScaled] at hp
  rcases hp with ⟨a, ha, hpa⟩
  have hp_eq : p = u - rho • q := by
    rw [← hup]
    abel
  have hq_eq : q = a := by
    have : rho • q = rho • a := by
      calc
        rho • q = u - p := hup.symm
        _ = rho • a := by rw [← hpa]; abel
    have hcancel := congrArg (fun v : H => rho⁻¹ • v) this
    simpa [smul_smul, inv_mul_cancel₀ hrho.ne', one_smul] using hcancel
  rw [← hp_eq, hq_eq]
  exact ha

private theorem perturbed_momentum_tail_nonneg (alpha : ℝ) (M k : ℕ)
    (halpha : 0 < alpha) (hM : alpha < M) (hMk : M ≤ k) :
    0 ≤ 1 - alpha / (k : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by
    have hMpos : 0 < (M : ℝ) := lt_trans halpha hM
    have hMnat : 0 < M := by exact_mod_cast hMpos
    have hMkpos : 0 < k := lt_of_lt_of_le hMnat hMk
    exact_mod_cast hMkpos
  have hak : alpha ≤ (k : ℝ) := by
    exact le_trans hM.le (by exact_mod_cast hMk)
  exact sub_nonneg.mpr ((div_le_one₀ hkpos).mpr hak)

/-- The finite weighted telescope behind equations (76)--(78).  In contrast
to the generic descent lemma, this keeps the signed difference of `g` as an
exact boundary term. -/
private theorem perturbed_tail_telescope_78 (h g theta : ℕ → ℝ)
    (alpha epsilon beta : ℝ) (M K : ℕ) (hMone : 1 ≤ M)
    (hrec : ∀ k, M ≤ k →
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
          epsilon * g k + beta * (k : ℝ) * (g (k + 1) - g k) ≤ theta k)
    (hK : M ≤ K) :
    (K : ℝ) * (h (K + 1) - h K) + (alpha - 1) * h K +
        beta * (K : ℝ) ^ 2 * g (K + 1) +
        (epsilon - 2 * beta) * ∑ k ∈ Finset.Icc M K, (k : ℝ) * g k +
        beta * ∑ k ∈ Finset.Icc M K, g k ≤
      ((M - 1 : ℕ) : ℝ) * (h M - h (M - 1)) + (alpha - 1) * h (M - 1) +
        beta * ((M - 1 : ℕ) : ℝ) ^ 2 * g M +
        ∑ k ∈ Finset.Icc M K, (k : ℝ) * theta k := by
  induction K, hK using Nat.le_induction with
  | base =>
      have hstep := hrec M le_rfl
      have hMpos : 0 < (M : ℝ) := by exact_mod_cast hMone
      have hmul := mul_le_mul_of_nonneg_left hstep hMpos.le
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      field_simp [hMne] at hmul
      rw [Nat.cast_sub hMone]
      norm_num at ⊢
      ring_nf at hmul ⊢
      linarith
  | succ K hMK ih =>
      have hstep := hrec (K + 1) (by omega)
      have hKpos : 0 < ((K + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep hKpos.le
      have hKne : ((K + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hKpos
      rw [Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      field_simp [hKne] at hmul
      simp only [Nat.add_sub_cancel] at hmul
      push_cast at hmul ⊢
      rw [Nat.cast_sub hMone] at ih ⊢
      norm_num at ih ⊢
      ring_nf at ih hmul ⊢
      linarith

/-- Cocoercivity of a selected Yosida residual against a zero of `A`.

This is the analytic input for the shifted perturbation estimate: unlike the
unperturbed descent lemma, its argument `u` is arbitrary and may therefore be
`y k + s • f k`. -/
theorem perturbed_yosida_cocoercive_at_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (Y : ℝ → H → H) (rho : ℝ) (hrho : 0 < rho)
    (u z : H) (hz : z ∈ zeroSet A)
    (hY : Y rho u ∈ paperYosidaApproximation A rho hrho u) :
    rho * ‖Y rho u‖ ^ 2 ≤ inner ℝ (Y rho u) (u - z) := by
  rcases yosida_regularization_properties A hA rho 1 hrho zero_lt_one with
    ⟨_, _, hcoco, _, _, hzero⟩
  have hYzero : (0 : H) ∈ paperYosidaApproximation A rho hrho z := by
    change z ∈ {w | 0 ∈ paperYosidaApproximation A rho hrho w}
    rwa [← hzero]
  simpa using hcoco u z (Y rho u) 0 hY hYzero

/-- The shifted version of the one-step descent calculation (paper (74)).

The auxiliary vector equalities are deliberately kept separate: this is the
part of the perturbation argument where the shifted Yosida argument matters. -/
private theorem perturbed_descent_74 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (Y : ℝ → H → H)
    (x y f : ℕ → H) (alpha epsilon s : ℝ) (z : H) (hs : 0 < s)
    (halpha : 2 < alpha) (hepsilon : (2 + s) / (alpha - 2) < epsilon)
    (hz : z ∈ zeroSet A)
    (hselection : ∀ k : ℕ,
      Y ((1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s)
          (y k + s • f k) ∈ paperYosidaApproximation A
          ((1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s)
          (perturbed_lambda_add_pos alpha epsilon s hs halpha hepsilon k)
          (y k + s • f k))
    (hmomentum : ∀ k ≥ 1,
      y k = x k + (1 - alpha / (k : ℝ)) • (x k - x (k - 1)))
    (hanchor : ∀ k ≥ 1,
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          (1 - alpha / (k : ℝ)) * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
            (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) -
          inner ℝ (x (k + 1) - y k) (x (k + 1) - z) +
          (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 =
        (1 / 2 : ℝ) * ((1 - alpha / (k : ℝ)) + (1 - alpha / (k : ℝ)) ^ 2) *
          ‖x k - x (k - 1)‖ ^ 2)
    (hdisplacement : ∀ k ≥ 1,
      x (k + 1) - y k = s • (f k -
        Y ((1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s)
          (y k + s • f k)) ) :
    ∀ k : ℕ, k ≥ 1 → 0 ≤ 1 - alpha / (k : ℝ) →
      let delta := ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          (1 - alpha / (k : ℝ)) * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
            (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)
      let L := (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2
      let error := s * (1 / 2 + s + L) * ‖f k‖ ^ 2 +
        s * ‖x k - z‖ * ‖f k‖ + (1 + s / 2) * ‖x k - x (k - 1)‖ ^ 2
      (delta + L / (2 * s) * ‖x (k + 1) - y k‖ ^ 2 ≤ error) ∧
        (delta + s / 2 * (L + s) * ‖Y (L + s) (y k + s • f k)‖ ^ 2 ≤ error) := by
  intro k hk hnonneg
  let rho : ℝ := (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s
  let q : H := Y rho (y k + s • f k)
  let D : H := x (k + 1) - y k
  have hD : D = s • (f k - q) := by
    simpa [D, q, rho] using hdisplacement k hk
  have hcs : rho * ‖q‖ ^ 2 ≤ inner ℝ q (y k + s • f k - z) := by
    refine perturbed_yosida_cocoercive_at_zero A hA Y rho ?_
      (y k + s • f k) z hz ?_
    · simpa [rho] using
        (perturbed_lambda_add_pos alpha epsilon s hs halpha hepsilon k)
    · simpa [q, rho] using hselection k
  let a : ℝ := 1 - alpha / (k : ℝ)
  let L : ℝ := (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2
  let d : H := x k - x (k - 1)
  have ha0 : 0 ≤ a := hnonneg
  have hapos : 0 < alpha := by linarith
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ha1 : a ≤ 1 := sub_le_self _ (div_nonneg hapos.le hkpos.le)
  have heps := perturbed_epsilon_pos alpha epsilon s hs halpha hepsilon
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hDsq : ‖D‖ ^ 2 = s ^ 2 * (‖f k‖ ^ 2 - 2 * inner ℝ (f k) q + ‖q‖ ^ 2) := by
    rw [hD, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, norm_sub_sq_real]
  have hxz : x (k + 1) - z = (y k - z) + D := by dsimp [D]; abel
  have hinner :
      inner ℝ D (x (k + 1) - z) - (1 / 2 : ℝ) * ‖D‖ ^ 2 =
        s * inner ℝ (f k) (y k - z) - s * inner ℝ q (y k + s • f k - z) +
          s ^ 2 / 2 * (‖f k‖ ^ 2 + ‖q‖ ^ 2) := by
    rw [hxz, inner_add_right, real_inner_self_eq_norm_sq, hDsq]
    rw [hD, real_inner_smul_left, inner_sub_left]
    rw [show y k + s • f k - z = (y k - z) + s • f k by abel,
      inner_add_right, real_inner_smul_right, real_inner_comm q (f k)]
    ring
  have hfnorm : inner ℝ (f k) (y k - z) ≤
      ‖f k‖ * ‖x k - z‖ + ‖f k‖ * ‖d‖ := by
    have hy : y k - z = (x k - z) + a • d := by
      rw [hmomentum k hk]
      dsimp [a, d]
      abel
    rw [hy, inner_add_right, real_inner_smul_right]
    have hfd := real_inner_le_norm (f k) d
    have hab := mul_le_mul_of_nonneg_left hfd ha0
    have hab' := mul_le_mul_of_nonneg_right ha1
      (mul_nonneg (norm_nonneg (f k)) (norm_nonneg d))
    linarith only [real_inner_le_norm (f k) (x k - z), hab, hab']
  have hcross := mul_le_mul_of_nonneg_left hfnorm hs.le
  have hyoung : s * (‖f k‖ * ‖d‖) ≤ s / 2 * (‖f k‖ ^ 2 + ‖d‖ ^ 2) := by
    have hy : ‖f k‖ * ‖d‖ ≤ (‖f k‖ ^ 2 + ‖d‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖f k‖ - ‖d‖)]
    linarith only [mul_le_mul_of_nonneg_left hy hs.le]
  have hac : (1 / 2 : ℝ) * (a + a ^ 2) ≤ 1 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hac' := mul_le_mul_of_nonneg_right hac (sq_nonneg ‖d‖)
  have hcs' := mul_le_mul_of_nonneg_left hcs hs.le
  change s * ((L + s) * ‖q‖ ^ 2) ≤ s * inner ℝ q (y k + s • f k - z) at hcs'
  have hmajor : ‖D‖ ^ 2 ≤ 2 * s ^ 2 * (‖f k‖ ^ 2 + ‖q‖ ^ 2) := by
    rw [hDsq]
    have hc : ‖f k‖ ^ 2 - 2 * inner ℝ (f k) q + ‖q‖ ^ 2 ≤
        2 * (‖f k‖ ^ 2 + ‖q‖ ^ 2) := by
      have h := real_inner_le_norm (-(f k)) q
      rw [inner_neg_left, norm_neg] at h
      nlinarith [sq_nonneg (‖f k‖ - ‖q‖)]
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg s)]
  have hmajor' : L / (2 * s) * ‖D‖ ^ 2 ≤ L * s * (‖f k‖ ^ 2 + ‖q‖ ^ 2) := by
    calc
      _ ≤ L / (2 * s) * (2 * s ^ 2 * (‖f k‖ ^ 2 + ‖q‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmajor (by positivity)
      _ = _ := by field_simp [hs.ne']
  have hanchor_k := hanchor k hk
  change _ - a * _ - inner ℝ D (x (k + 1) - z) + (1 / 2 : ℝ) * ‖D‖ ^ 2 =
    (1 / 2 : ℝ) * (a + a ^ 2) * ‖d‖ ^ 2 at hanchor_k
  constructor
  · change _ - a * _ + L / (2 * s) * ‖D‖ ^ 2 ≤
      s * (1 / 2 + s + L) * ‖f k‖ ^ 2 + s * ‖x k - z‖ * ‖f k‖ +
        (1 + s / 2) * ‖d‖ ^ 2
    nlinarith only [hanchor_k, hinner, hcross, hyoung, hac', hcs', hmajor',
      mul_nonneg (sq_nonneg s) (sq_nonneg ‖f k‖),
      mul_nonneg (sq_nonneg s) (sq_nonneg ‖q‖)]
  · change _ - a * _ + s / 2 * (L + s) * ‖q‖ ^ 2 ≤
      s * (1 / 2 + s + L) * ‖f k‖ ^ 2 + s * ‖x k - z‖ * ‖f k‖ +
        (1 + s / 2) * ‖d‖ ^ 2
    nlinarith only [hanchor_k, hinner, hcross, hyoung, hac', hcs',
      mul_nonneg (mul_nonneg hs.le hL) (sq_nonneg ‖q‖),
      mul_nonneg (mul_nonneg hs.le hL) (sq_nonneg ‖f k‖)]

/-- The weighted telescope controls the anchor and both kinetic terms once
Young's inequality absorbs the boundary difference of the anchor. -/
private theorem perturbed_kinetic_estimates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x : ℕ → H) (z : H) (alpha epsilon beta : ℝ)
    (M : ℕ) (hM : 1 ≤ M) (hbeta : 0 < beta)
    (hcoercive : 1 < beta * (alpha - 2)) (hmargin : 0 < epsilon - 2 * beta)
    (E b : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (hb : ∀ k, 0 ≤ b k)
    (hEs : Summable (fun k : ℕ => (k : ℝ) * E k)) (hbs : Summable b)
    (hrec : ∀ k, M ≤ k →
      let h := fun j => (1 / 2 : ℝ) * ‖x j - z‖ ^ 2
      let g := fun j => ‖x j - x (j - 1)‖ ^ 2
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
        epsilon * g k + beta * (k : ℝ) * (g (k + 1) - g k) ≤
        E k + b k * ‖x k - z‖ / (k : ℝ)) :
    (∃ C : ℝ, ∀ k, 1 ≤ k → ‖x (k + 1) - x k‖ ≤ C / (k : ℝ)) ∧
      Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
      (∃ R : ℝ, 0 ≤ R ∧ ∀ k, ‖x k - z‖ ≤ R) := by
  let a : ℕ → ℝ := fun k => ‖x k - z‖
  let h : ℕ → ℝ := fun k => (1 / 2 : ℝ) * a k ^ 2
  let g : ℕ → ℝ := fun k => ‖x k - x (k - 1)‖ ^ 2
  let B := ((M - 1 : ℕ) : ℝ) * (h M - h (M - 1)) + (alpha - 1) * h (M - 1) +
    beta * ((M - 1 : ℕ) : ℝ) ^ 2 * g M
  let C := max 0 (B + ∑' k : ℕ, (k : ℝ) * E k) + ∑ k ∈ Finset.range M, a k ^ 2
  have ha (k : ℕ) : 0 ≤ a k := norm_nonneg _
  have hg (k : ℕ) : 0 ≤ g k := sq_nonneg _
  have hC : 0 ≤ C := add_nonneg (le_max_left _ _) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have henergy (K : ℕ) (hK : M ≤ K) :
      h K + beta / 2 * (K : ℝ) ^ 2 * g (K + 1) +
        (epsilon - 2 * beta) * ∑ k ∈ Finset.Icc M K, (k : ℝ) * g k ≤
        C + ∑ k ∈ Finset.Icc 1 K, b k * a k := by
    have ht := perturbed_tail_telescope_78 h g (fun k => E k + b k * a k / (k : ℝ))
      alpha epsilon beta M K hM hrec hK
    have hsum : (∑ k ∈ Finset.Icc M K, (k : ℝ) * (E k + b k * a k / (k : ℝ))) =
        (∑ k ∈ Finset.Icc M K, (k : ℝ) * E k) + ∑ k ∈ Finset.Icc M K, b k * a k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk0 : (k : ℝ) ≠ 0 := by
        exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
      field_simp [hk0]
    rw [hsum] at ht
    have hEbound := hEs.sum_le_tsum (Finset.Icc M K) (fun k _ =>
      mul_nonneg (Nat.cast_nonneg k) (hE k))
    have hbbound : ∑ k ∈ Finset.Icc M K, b k * a k ≤
        ∑ k ∈ Finset.Icc 1 K, b k * a k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by
        intro k hk
        exact Finset.mem_Icc.mpr ⟨hM.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
        (fun k _ _ => mul_nonneg (hb k) (ha k))
    have hBC : B + ∑' k : ℕ, (k : ℝ) * E k ≤ C :=
      (le_max_right _ _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _))
    have hplain : 0 ≤ beta * ∑ k ∈ Finset.Icc M K, g k :=
      mul_nonneg hbeta.le (Finset.sum_nonneg fun k _ => hg k)
    let v := x (K + 1) - x K
    have hnorm : ‖x (K + 1) - z‖ ^ 2 = a K ^ 2 +
        2 * inner ℝ (x K - z) v + ‖v‖ ^ 2 := by
      rw [show x (K + 1) - z = (x K - z) + v by dsimp [v]; abel, norm_add_sq_real]
    have hstep : -(a K * ‖v‖) ≤ h (K + 1) - h K := by
      have hi := real_inner_le_norm (-(x K - z)) v
      rw [inner_neg_left, norm_neg] at hi
      dsimp only [h]
      change -(a K * ‖v‖) ≤ (1 / 2 : ℝ) * ‖x (K + 1) - z‖ ^ 2 -
        (1 / 2 : ℝ) * a K ^ 2
      rw [hnorm]
      linarith only [hi, sq_nonneg ‖v‖]
    have hyoung : a K * ((K : ℝ) * ‖v‖) ≤
        (alpha - 2) * h K + beta / 2 * (K : ℝ) ^ 2 * g (K + 1) := by
      have hg' : g (K + 1) = ‖v‖ ^ 2 := by simp [g, v]
      rw [hg']
      have hsq := sq_nonneg (a K - beta * ((K : ℝ) * ‖v‖))
      have hc := mul_le_mul_of_nonneg_right
        (show 1 ≤ beta * (alpha - 2) from hcoercive.le) (sq_nonneg (a K))
      apply (mul_le_mul_iff_right₀ hbeta).mp
      dsimp only [h]
      nlinarith only [hsq, hc]
    have hstep' := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg K)
    change _ + _ + _ + _ + _ ≤ B + (_ + _) at ht
    linarith only [ht, hEbound, hbbound, hBC, hplain, hstep', hyoung]
  have hquad (K : ℕ) : a K ^ 2 ≤ (Real.sqrt (2 * C)) ^ 2 +
      ∑ k ∈ Finset.Icc 1 K, (2 * b k) * a k := by
    rw [Real.sq_sqrt (by positivity)]
    rw [show (∑ k ∈ Finset.Icc 1 K, (2 * b k) * a k) =
        2 * ∑ k ∈ Finset.Icc 1 K, b k * a k by simp_rw [mul_assoc, Finset.mul_sum]]
    by_cases hK : M ≤ K
    · have henergyK := henergy K hK
      have hg1 : 0 ≤ beta / 2 * (K : ℝ) ^ 2 * g (K + 1) := by positivity
      have hg2 : 0 ≤ (epsilon - 2 * beta) * ∑ k ∈ Finset.Icc M K, (k : ℝ) * g k :=
        mul_nonneg hmargin.le (Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (hg k))
      dsimp only [h] at henergyK
      linarith only [henergyK, hg1, hg2]
    · have hpre := Finset.single_le_sum (f := fun k => a k ^ 2)
        (fun k _ => sq_nonneg (a k)) (Finset.mem_range.mpr (lt_of_not_ge hK))
      change a K ^ 2 ≤ ∑ k ∈ Finset.range M, a k ^ 2 at hpre
      have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 K, b k * a k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (ha k)
      have hpre0 : 0 ≤ ∑ k ∈ Finset.range M, a k ^ 2 :=
        Finset.sum_nonneg fun k _ => sq_nonneg (a k)
      dsimp only [C]
      linarith only [hpre, hpre0, hsum0, le_max_left (0 : ℝ) (B + ∑' k : ℕ, (k : ℝ) * E k)]
  let R := Real.sqrt (2 * C) + ∑' j : ℕ, 2 * b (j + 1)
  have hR (k : ℕ) : a k ≤ R :=
    discreteQuadraticEstimate _ a (fun k => 2 * b k) (Real.sqrt_nonneg _) ha
      (fun k => mul_nonneg (by norm_num) (hb k)) (hbs.mul_left 2) hquad k
  have hR0 : 0 ≤ R := (ha 0).trans (hR 0)
  let U := C + (∑' k, b k) * R
  have hU : 0 ≤ U := add_nonneg hC (mul_nonneg (tsum_nonneg hb) hR0)
  have hbound (K : ℕ) (hK : M ≤ K) :
      beta / 2 * (K : ℝ) ^ 2 * g (K + 1) +
        (epsilon - 2 * beta) * ∑ k ∈ Finset.Icc M K, (k : ℝ) * g k ≤ U := by
    have hsum : ∑ k ∈ Finset.Icc 1 K, b k * a k ≤ (∑' k, b k) * R := by
      calc
        _ ≤ ∑ k ∈ Finset.Icc 1 K, b k * R :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hR k) (hb k)
        _ = (∑ k ∈ Finset.Icc 1 K, b k) * R := by rw [Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbs.sum_le_tsum _ fun k _ => hb k) hR0
    have hnonneg : 0 ≤ h K := by dsimp [h]; positivity
    dsimp only [U]
    linarith only [henergy K hK, hsum, hnonneg]
  refine ⟨?_, ?_, R, hR0, hR⟩
  · refine ⟨Real.sqrt (U / (beta / 2)) +
      ∑ k ∈ Finset.range M, (k : ℝ) * ‖x (k + 1) - x k‖, ?_⟩
    intro k hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    apply (le_div_iff₀ hkpos).mpr
    rw [mul_comm]
    have hpre0 : 0 ≤ ∑ k ∈ Finset.range M, (k : ℝ) * ‖x (k + 1) - x k‖ :=
      Finset.sum_nonneg fun i _ => by positivity
    by_cases hMk : M ≤ k
    · have htail0 : 0 ≤ (epsilon - 2 * beta) * ∑ j ∈ Finset.Icc M k, (j : ℝ) * g j :=
        mul_nonneg hmargin.le (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg j) (hg j))
      have hbnd := hbound k hMk
      have hg' : g (k + 1) = ‖x (k + 1) - x k‖ ^ 2 := by simp [g]
      rw [hg'] at hbnd
      have hsq : ((k : ℝ) * ‖x (k + 1) - x k‖) ^ 2 ≤ U / (beta / 2) := by
        apply (le_div_iff₀ (show 0 < beta / 2 by positivity)).mpr
        nlinarith only [hbnd, htail0]
      exact (Real.le_sqrt_of_sq_le hsq).trans (le_add_of_nonneg_right hpre0)
    · have hs := Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * ‖x (j + 1) - x j‖)
        (fun j _ => show 0 ≤ (j : ℝ) * ‖x (j + 1) - x j‖ by positivity)
        (Finset.mem_range.mpr (lt_of_not_ge hMk))
      exact hs.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · change Summable (fun k : ℕ => (k : ℝ) * g k)
    refine summable_of_sum_range_le (fun k => mul_nonneg (Nat.cast_nonneg k) (hg k))
      (c := (∑ k ∈ Finset.range M, (k : ℝ) * g k) + U / (epsilon - 2 * beta)) ?_
    intro n
    have htail : ∑ k ∈ Finset.Icc M n, (k : ℝ) * g k ≤ U / (epsilon - 2 * beta) := by
      by_cases hn : M ≤ n
      · apply (le_div_iff₀ hmargin).mpr
        have hd := hbound n hn
        have hg1 : 0 ≤ beta / 2 * (n : ℝ) ^ 2 * g (n + 1) := by positivity
        linarith only [hd, hg1]
      · rw [Finset.Icc_eq_empty hn, Finset.sum_empty]
        positivity
    have hsubset : Finset.range n ⊆ Finset.range M ∪ Finset.Icc M n := by
      intro k hk
      have hkn := Finset.mem_range.mp hk
      by_cases hkm : k < M
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hkm)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_of_not_gt hkm, hkn.le⟩)
    have hdisj : Disjoint (Finset.range M) (Finset.Icc M n) := by
      refine Finset.disjoint_left.mpr fun k hk hk' => ?_
      exact (not_lt_of_ge (Finset.mem_Icc.mp hk').1) (Finset.mem_range.mp hk)
    calc
      _ ≤ ∑ k ∈ Finset.range M ∪ Finset.Icc M n, (k : ℝ) * g k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ =>
          mul_nonneg (Nat.cast_nonneg k) (hg k))
      _ = _ + ∑ k ∈ Finset.Icc M n, (k : ℝ) * g k := Finset.sum_union hdisj
      _ ≤ _ := add_le_add_right htail _

open Filter

/-- Weighted descent gives residual summability and convergence of the distance
to the anchor. The finite prefix is included in the forcing term. -/
private theorem perturbed_residual_summable {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (z : H) (alpha : ℝ) (M : ℕ)
    (halpha : 1 < alpha) (omega error : ℕ → ℝ)
    (homega : ∀ k, 0 ≤ omega k) (herror : ∀ k, 0 ≤ error k)
    (herrors : Summable (fun k : ℕ => (k : ℝ) * error k))
    (hrec : ∀ k, M ≤ k →
      let h := fun j => (1 / 2 : ℝ) * ‖x j - z‖ ^ 2
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
        omega k ≤ error k) :
    (∃ l : ℝ, Tendsto (fun k => ‖x k - z‖) atTop (nhds l)) ∧
      Summable (fun k : ℕ => (k : ℝ) * omega k) := by
  let h (k : ℕ) := (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
  let delta (k : ℕ) := (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1))
  let theta (k : ℕ) := if M ≤ k then error k else max 0 (delta k + omega k)
  have hh (k : ℕ) : 0 ≤ h k := by dsimp [h]; positivity
  have htheta (k : ℕ) : 0 ≤ theta k := by
    dsimp [theta]
    split
    · exact herror k
    · exact le_max_left _ _
  have hsum : Summable (fun k : ℕ => (k : ℝ) * theta k) := by
    apply (summable_nat_add_iff M).mp
    have ht := (summable_nat_add_iff M).mpr herrors
    exact ht.congr (fun k => by
      dsimp only [theta]
      rw [if_pos (by omega : M ≤ k + M)])
  have hstep (k : ℕ) (_ : 1 ≤ k) : delta k + omega k ≤ theta k := by
    dsimp only [theta]
    split
    · rename_i hk
      exact hrec k hk
    · exact le_max_right _ _
  obtain ⟨hpos, hs⟩ := discrete_weighted_descent h omega theta alpha halpha homega htheta
    ⟨0, hh⟩ hstep hsum
  refine ⟨?_, hs⟩
  let p (k : ℕ) := positivePart (h (k + 1) - h k)
  have hp : Summable p := by
    simpa [p] using (summable_nat_add_iff 1).mpr hpos
  let P (n : ℕ) := ∑ k ∈ Finset.range n, p k
  let H (n : ℕ) := h n - P n
  have hH : Antitone H := by
    apply antitone_nat_of_succ_le
    intro n
    have hdiff : h (n + 1) - h n ≤ p n := le_max_left _ _
    dsimp only [H, P]
    rw [Finset.sum_range_succ]
    linarith only [hdiff]
  have hHbdd : BddBelow (Set.range H) := by
    refine ⟨-(∑' k, p k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hP := hp.sum_le_tsum (Finset.range n) (fun k _ =>
      show 0 ≤ p k from le_max_right _ _)
    dsimp only [H, P]
    linarith only [hP, hh n]
  have hlim := (tendsto_atTop_ciInf hH hHbdd).add hp.hasSum.tendsto_sum_nat
  have hlim' : Tendsto h atTop (nhds ((⨅ i, H i) + ∑' k, p k)) :=
    hlim.congr (fun n => by dsimp [H, P]; ring)
  refine ⟨_, (hlim'.const_mul 2 |>.sqrt).congr (fun n => ?_)⟩
  dsimp [h]
  rw [show 2 * (1 / 2 * ‖x n - z‖ ^ 2) = ‖x n - z‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

/-- The norm of the displacement from a point to its resolvent is
nondecreasing in the positive resolvent parameter. -/
private theorem perturbed_scaled_residual_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    {s rho : ℝ} (hs : 0 < s) (hsrho : s ≤ rho) (u v w : H)
    (hv : v ∈ A (u - s • v)) (hw : w ∈ A (u - rho • w)) :
    s * ‖v‖ ≤ rho * ‖w‖ := by
  have hrho : 0 < rho := hs.trans_le hsrho
  have hm := hA.1 v hv w hw
  rw [show (u - s • v) - (u - rho • w) = rho • w - s • v by abel,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w v] at hm
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm w v)
    (show 0 ≤ rho + s by positivity)
  by_contra! hlt
  have hnorm : ‖w‖ < ‖v‖ := by
    by_contra! hge
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hge hs.le))
      ((mul_le_mul_of_nonneg_right hsrho (norm_nonneg w)).trans_lt hlt)
  have hp := mul_pos (sub_pos.mpr hnorm) (sub_pos.mpr hlt)
  nlinarith only [hm, hc, hp]

/-- The two weighted series give summable variation of the squared residual.
Divergence of the harmonic series then forces its limit to vanish. -/
private theorem perturbed_residual_tendsto_zero (a d : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hlip : ∀ k, |a (k + 1) - a k| ≤ d k)
    (has : Summable (fun k : ℕ => a k ^ 2 / ((k : ℝ) + 1)))
    (hds : Summable (fun k : ℕ => ((k : ℝ) + 1) * d k ^ 2)) :
    Tendsto a atTop (nhds 0) := by
  let w (k : ℕ) := (k : ℝ) + 1
  let b (k : ℕ) := a k ^ 2 / w k
  have hw (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hbs : Summable b := has
  have hnext : Summable (fun k : ℕ => b (k + 1)) :=
    (summable_nat_add_iff 1).mpr hbs
  let e (k : ℕ) := w k * d k ^ 2 + b k + 2 * b (k + 1)
  have hes : Summable e := (hds.add hbs).add (hnext.mul_left 2)
  have hb (k : ℕ) : 0 ≤ b k := div_nonneg (sq_nonneg _) (hw k).le
  have hdist (k : ℕ) : dist (a k ^ 2) (a (k + 1) ^ 2) ≤ e k := by
    have hsum : 0 ≤ a (k + 1) + a k := add_nonneg (ha _) (ha _)
    have hnear : w (k + 1) ≤ 2 * w k := by dsimp [w]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hn : a (k + 1) ^ 2 / w k ≤ 2 * b (k + 1) := by
      apply (div_le_iff₀ (hw k)).mpr
      have hprod := mul_le_mul_of_nonneg_right hnear (hb (k + 1))
      have hid : w (k + 1) * b (k + 1) = a (k + 1) ^ 2 := by
        dsimp only [b]
        field_simp [(hw (k + 1)).ne']
      rw [hid] at hprod
      linarith only [hprod]
    have hcur : w k * b k = a k ^ 2 := by dsimp only [b]; field_simp [(hw k).ne']
    have hyoung : d k * (a (k + 1) + a k) ≤ e k := by
      apply (mul_le_mul_iff_right₀ (hw k)).mp
      have hn' := (div_le_iff₀ (hw k)).mp hn
      dsimp only [e]
      nlinarith only [hcur, hn', sq_nonneg (w k * d k - a k),
        sq_nonneg (w k * d k - a (k + 1))]
    rw [Real.dist_eq, show a k ^ 2 - a (k + 1) ^ 2 =
      -(a (k + 1) - a k) * (a (k + 1) + a k) by ring, abs_mul, abs_neg,
      abs_of_nonneg hsum]
    exact (mul_le_mul_of_nonneg_right (hlip k) hsum).trans hyoung
  have hdsq : Summable (fun k => dist (a k ^ 2) (a (k + 1) ^ 2)) :=
    hes.of_nonneg_of_le (fun _ => dist_nonneg) hdist
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdsq)
  have hl0 : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun k => sq_nonneg (a k))
  have hlz : l = 0 := by
    by_contra hne
    have hp : 0 < l / 2 := by positivity
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hl.eventually_const_lt (show l / 2 < l by linarith))
    have htail := (summable_nat_add_iff K).mpr hbs
    have hsmall : Summable (fun k : ℕ => (l / 2) * (w (k + K))⁻¹) := by
      refine htail.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hK (k + K) (by omega)).le (hw _).le
    have hdiv : Summable (fun k : ℕ => (l / 2) * (w k)⁻¹) :=
      (summable_nat_add_iff K).mp hsmall
    have hinv : Summable (fun k : ℕ => (w k)⁻¹) := by
      refine (hdiv.mul_left (l / 2)⁻¹).congr (fun k => ?_)
      rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff 1).mp
    simpa [w] using hinv
  rw [hlz] at hl
  simpa only [Real.sqrt_zero, Real.sqrt_sq (ha _)] using hl.sqrt

theorem perturbed_ripa_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x y f : ℕ → H) (alpha epsilon s : ℝ)
    (hS : (zeroSet A).Nonempty) (halpha : 2 < alpha) (hepsilon : (2+s)/(alpha-2) < epsilon)
    (hf1 : Summable (fun k : ℕ => (k:ℝ)*‖f k‖))
    (hf2 : Summable (fun k : ℕ => (k:ℝ)^3*‖f k‖^2))
    (hripa : PerturbedRIPA A hA alpha x y f (fun k => 1 - alpha / (k : ℝ))
      (fun k => (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2) s) :
    (∃ C, ∀ k ≥ 1, ‖x (k+1)-x k‖ ≤ C/k) ∧ Summable (fun k : ℕ => (k:ℝ)*‖x k-x (k-1)‖^2) ∧
    (∃ z ∈ zeroSet A, Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop (nhds (toWeakSpace ℝ H z)) ∧
      Filter.Tendsto (fun k => toWeakSpace ℝ H (y k)) Filter.atTop (nhds (toWeakSpace ℝ H z))) := by
  rcases hripa with ⟨hs, hparameter, _, hmomentum, hupdate⟩
  let Y (rho : ℝ) (u : H) : H :=
    if hrho : 0 < rho then A.yosidaRegularization hA rho hrho u else 0
  have heps : 0 < epsilon := perturbed_epsilon_pos alpha epsilon s hs halpha hepsilon
  have hlambda : ∀ k : ℕ, 0 <
      (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s := by
    intro k
    exact perturbed_lambda_add_pos alpha epsilon s hs halpha hepsilon k
  have hselected : ∀ k : ℕ,
      Y ((1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s)
          (y k + s • f k) ∈
        paperYosidaApproximation A
          ((1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2 + s)
          (hlambda k) (y k + s • f k) := by
    intro k
    rw [paperYosidaApproximation_eq_foundation A hA, Function.toSetValuedOperator_apply,
      Set.mem_singleton_iff]
    simp only [Y, dif_pos (hlambda k)]
  have hdisplacement := perturbed_update_displacement x y f Y
    (fun k => (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2) s (by
      intro k hk
      simpa only [Y, dif_pos (hparameter k hk)] using hupdate k hk)
  have ha : 0 < alpha := by linarith
  let beta := (1 + s / 2 + epsilon) / alpha
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hmargin : 0 < epsilon - 2 * beta :=
    perturbed_margin_pos alpha epsilon s hs halpha hepsilon
  have hcoercive : 1 < beta * (alpha - 2) := by
    have h := (div_lt_iff₀ (show 0 < alpha - 2 by linarith)).mp hepsilon
    have hscaled : alpha < (1 + s / 2 + epsilon) * (alpha - 2) := by
      nlinarith only [h, mul_nonneg hs.le (show 0 ≤ alpha - 2 by linarith), hs]
    dsimp [beta]
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha, one_mul]
    exact hscaled
  obtain ⟨N, hN⟩ := exists_nat_gt alpha
  let M := max 1 N
  have hM : 1 ≤ M := le_max_left _ _
  have hMa : alpha < (M : ℝ) := hN.trans_le (by exact_mod_cast le_max_right 1 N)
  let L (k : ℕ) := (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2
  let c := (1 + s / 2 + epsilon) * 2 * s / alpha ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hL (k : ℕ) : L k = c * (k : ℝ) ^ 2 := by dsimp [L, c]; ring
  have hL0 (k : ℕ) : 0 ≤ L k := by rw [hL]; positivity
  let E (k : ℕ) := s * (1 / 2 + s + L k) * ‖f k‖ ^ 2
  let b (k : ℕ) := s * ((k : ℝ) * ‖f k‖)
  let g (k : ℕ) := ‖x k - x (k - 1)‖ ^ 2
  let q (k : ℕ) := Y (L k + s) (y k + s • f k)
  have hE0 (k : ℕ) : 0 ≤ E k := by dsimp only [E]; positivity
  have hb0 (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
  have hbs : Summable b := hf1.mul_left s
  have hf1sq : Summable (fun k : ℕ => (k : ℝ) * ‖f k‖ ^ 2) := by
    refine hf2.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hk' : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg (k : ℝ)),
        mul_nonneg (sub_nonneg.mpr hk1) (Nat.cast_nonneg (α := ℝ) k)]
    exact mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
  have hEs : Summable (fun k : ℕ => (k : ℝ) * E k) := by
    refine ((hf1sq.mul_left (s * (1 / 2 + s))).add (hf2.mul_left (s * c))).congr ?_
    intro k
    dsimp only [E]
    rw [hL]
    ring
  have hdescent (z : H) (hz : z ∈ zeroSet A) :=
    perturbed_descent_74 A hA Y x y f alpha epsilon s z hs halpha hepsilon hz hselected
      hmomentum (perturbed_discrete_anchor_identity x y _ z hmomentum) hdisplacement
  have hkinetic (z : H) (hz : z ∈ zeroSet A) :=
    perturbed_kinetic_estimates x z alpha epsilon beta M hM hbeta hcoercive hmargin
      E b hE0 hb0 hEs hbs (by
        intro k hkM
        have hk := hM.trans hkM
        have ha0 := perturbed_momentum_tail_nonneg alpha M k ha hMa hkM
        have hd := (hdescent z hz k hk ha0).1
        have hsq := perturbed_displacement_sq x y alpha k hk (hmomentum k hk)
        have hbase : (1 + s / 2 + epsilon) * g k +
            beta * (k : ℝ) * (g (k + 1) - g k) ≤
            L k / (2 * s) * ‖x (k + 1) - y k‖ ^ 2 := by
          let j := (k : ℝ)
          have hj : j ≠ 0 := by
            dsimp [j]
            exact_mod_cast (show k ≠ 0 by omega)
          have hscaled := mul_le_mul_of_nonneg_left
            (show alpha ^ 2 / j ^ 2 * g k + alpha / j * (g (k + 1) - g k) ≤
                ‖x (k + 1) - y k‖ ^ 2 by
              have hpos := mul_nonneg ha0
                (sq_nonneg ‖(x (k + 1) - x k) - (x k - x (k - 1))‖)
              dsimp only [j, g]
              simp only [Nat.add_sub_cancel] at hsq ⊢
              linarith only [hsq, hpos])
            (div_nonneg (hL0 k) (by positivity : 0 ≤ 2 * s))
          convert hscaled using 1
          change (1 + s / 2 + epsilon) * g k + beta * j * (g (k + 1) - g k) =
            L k / (2 * s) * (alpha ^ 2 / j ^ 2 * g k + alpha / j * (g (k + 1) - g k))
          change _ = ((1 + s / 2 + epsilon) * 2 * s * j ^ 2 / alpha ^ 2) / (2 * s) * _
          dsimp only [beta]
          field_simp [ha.ne', hj, hs.ne']
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hbdiv : b k * ‖x k - z‖ / (k : ℝ) = s * ‖x k - z‖ * ‖f k‖ := by
          dsimp only [b]
          field_simp [hk0]
        dsimp only at hd ⊢
        change _ + L k / (2 * s) * ‖x (k + 1) - y k‖ ^ 2 ≤
          E k + s * ‖x k - z‖ * ‖f k‖ + (1 + s / 2) * g k at hd
        rw [hbdiv]
        linarith only [hd, hbase])
  obtain ⟨z, hz⟩ := hS
  obtain ⟨hrate, hgs, R, hR0, hR⟩ := hkinetic z hz
  refine ⟨hrate, hgs, ?_⟩
  let omega (k : ℕ) := s / 2 * (L k + s) * ‖q k‖ ^ 2
  have hdecay (u : H) (hu : u ∈ zeroSet A) :=
    perturbed_residual_summable x u alpha M (by linarith) omega
      (fun k => E k + s * (R + ‖z - u‖) * ‖f k‖ + (1 + s / 2) * g k)
      (fun k => by dsimp only [omega]; positivity)
      (fun k => by dsimp only [g]; positivity)
      (by
        refine ((hEs.add (hf1.mul_left (s * (R + ‖z - u‖)))).add
          (hgs.mul_left (1 + s / 2))).congr ?_
        intro k
        change (k : ℝ) * E k + s * (R + ‖z - u‖) * ((k : ℝ) * ‖f k‖) +
          (1 + s / 2) * ((k : ℝ) * g k) =
          (k : ℝ) * (E k + s * (R + ‖z - u‖) * ‖f k‖ + (1 + s / 2) * g k)
        ring)
      (by
        intro k hMk
        have hd := (hdescent u hu k (hM.trans hMk)
          (perturbed_momentum_tail_nonneg alpha M k ha hMa hMk)).2
        have hxu : ‖x k - u‖ ≤ R + ‖z - u‖ := by
          rw [show x k - u = (x k - z) + (z - u) by abel]
          exact (norm_add_le _ _).trans (add_le_add_left (hR k) _)
        have hbnd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxu hs.le)
          (norm_nonneg (f k))
        dsimp only
        change _ ≤ E k + s * ‖x k - u‖ * ‖f k‖ + (1 + s / 2) * g k at hd
        exact hd.trans (by linarith only [hbnd]))
  have hqs : Summable (fun k : ℕ => (k : ℝ) * ((L k + s) * ‖q k‖ ^ 2)) := by
    refine ((hdecay z hz).2.mul_left (2 / s)).congr ?_
    intro k
    dsimp only [omega]
    field_simp [hs.ne']
  -- A fixed parameter gives a Lipschitz residual along the unshifted iterates.
  let r (u : H) := s • A.yosidaRegularization hA s hs u
  let a (k : ℕ) := ‖r (x k)‖
  obtain ⟨_, hlip, hgraph, _, _⟩ := A.yosidaRegularization_properties hA s hs
  have hrlip (u v : H) : ‖r u - r v‖ ≤ ‖u - v‖ := by
    dsimp only [r]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc
      _ ≤ s * ((1 / s) * ‖u - v‖) := mul_le_mul_of_nonneg_left (hlip v u) hs.le
      _ = _ := by field_simp [hs.ne']
  have hyx (k : ℕ) (hMk : M ≤ k) : ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ := by
    rw [hmomentum k (hM.trans hMk), add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (perturbed_momentum_tail_nonneg alpha M k ha hMa hMk)]
    have hcoef : 1 - alpha / (k : ℝ) ≤ 1 := sub_le_self _ (by positivity)
    simpa using mul_le_mul_of_nonneg_right hcoef (norm_nonneg (x k - x (k - 1)))
  have hres (k : ℕ) (hMk : M ≤ k) : a k ≤
      (L k + s) * ‖q k‖ + ‖x k - x (k - 1)‖ + s * ‖f k‖ := by
    let u := y k + s • f k
    have hqu : q k ∈ A (u - (L k + s) • q k) :=
      perturbed_yosida_graph_point A (L k + s) (hlambda k) u (q k) (hselected k)
    have hru : ‖r u‖ ≤ (L k + s) * ‖q k‖ := by
      dsimp only [r]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact perturbed_scaled_residual_le A hA hs (by linarith [hL0 k]) u _ _ (hgraph u) hqu
    have hu : ‖x k - u‖ ≤ ‖x k - x (k - 1)‖ + s * ‖f k‖ := by
      rw [show x k - u = (-(y k - x k)) + (-(s • f k)) by dsimp [u]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact add_le_add_left (hyx k hMk) _
    have htri : a k ≤ ‖r (x k) - r u‖ + ‖r u‖ := by
      dsimp only [a]
      simpa only [sub_add_cancel] using norm_add_le (r (x k) - r u) (r u)
    linarith only [htri, hrlip (x k) u, hru, hu]
  have has : Summable (fun k : ℕ => a k ^ 2 / ((k : ℝ) + 1)) := by
    let F (k : ℕ) := 3 * (c + s) * ((k : ℝ) * ((L k + s) * ‖q k‖ ^ 2)) +
      3 * ((k : ℝ) * g k) + (3 * s ^ 2) * ((k : ℝ) * ‖f k‖ ^ 2)
    have hF : Summable F := ((hqs.mul_left (3 * (c + s))).add (hgs.mul_left 3)).add
      (hf1sq.mul_left (3 * s ^ 2))
    have hbound (k : ℕ) (hk : M ≤ k) : a k ^ 2 / ((k : ℝ) + 1) ≤ F k := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hM.trans hk
      let w := (k : ℝ) + 1
      let t := (L k + s) * ‖q k‖
      let d := ‖x k - x (k - 1)‖
      let e := s * ‖f k‖
      have ht : 0 ≤ t := by dsimp only [t]; positivity
      have hd : 0 ≤ d := norm_nonneg _
      have he : 0 ≤ e := by dsimp only [e]; positivity
      have hw : 0 < w := by dsimp [w]; positivity
      have hsq : a k ^ 2 ≤ 3 * (t ^ 2 + d ^ 2 + e ^ 2) := by
        have hle : a k ^ 2 ≤ (t + d + e) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hres k hk) _
        nlinarith only [hle, sq_nonneg (t - d), sq_nonneg (t - e), sq_nonneg (d - e)]
      have hkw : 1 ≤ (k : ℝ) * w := by
        dsimp [w]
        nlinarith only [hk1, sq_nonneg (k : ℝ)]
      have hLw : L k + s ≤ (c + s) * ((k : ℝ) * w) := by
        rw [hL]
        have hc' := mul_le_mul_of_nonneg_left
          (show (k : ℝ) ^ 2 ≤ (k : ℝ) * w by dsimp [w]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) hc.le
        nlinarith only [hc', mul_le_mul_of_nonneg_left hkw hs.le]
      have hq' := mul_le_mul_of_nonneg_right hLw
        (show 0 ≤ (L k + s) * ‖q k‖ ^ 2 by positivity)
      have hd' := mul_le_mul_of_nonneg_right hkw (sq_nonneg d)
      have he' := mul_le_mul_of_nonneg_right hkw (sq_nonneg e)
      change a k ^ 2 / w ≤ F k
      apply (div_le_iff₀ hw).mpr
      dsimp only [F]
      dsimp only [t, d, e] at hsq
      dsimp only [d] at hd'
      dsimp only [e] at he'
      nlinarith only [hsq, hq', hd', he']
    apply (summable_nat_add_iff M).mp
    exact ((summable_nat_add_iff M).mpr hF).of_nonneg_of_le (fun k => by positivity)
      (fun k => hbound (k + M) (by omega))
  have har : Tendsto a atTop (nhds 0) := by
    refine perturbed_residual_tendsto_zero a (fun k => ‖x (k + 1) - x k‖)
      (fun _ => norm_nonneg _) ?_ has ?_
    · intro k
      exact (abs_norm_sub_norm_le _ _).trans (hrlip (x (k + 1)) (x k))
    · simpa [Nat.cast_add, Nat.add_sub_cancel] using (summable_nat_add_iff 1).mpr hgs
  have hr0 : Tendsto (fun k => r (x k)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr har
  have hweak : Continuous (toWeakSpace ℝ H) := (toWeakSpaceCLM ℝ H).continuous
  have hcluster (u : H) (hu : IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H u)) : u ∈ zeroSet A := by
    obtain ⟨φ, hφ, hxu⟩ := hu
    have hres0 := hr0.comp hφ.tendsto_atTop
    have hq0 : Tendsto (fun k => A.yosidaRegularization hA s hs (x (φ k))) atTop (nhds 0) := by
      have h := tendsto_const_nhds (x := s⁻¹) |>.smul hres0
      simpa [Function.comp_def, r, smul_smul, inv_mul_cancel₀ hs.ne'] using h
    have hwr := (hweak.tendsto 0).comp hres0
    have hweakgraph : Tendsto (fun k => toWeakSpace ℝ H (x (φ k) - r (x (φ k)))) atTop
        (nhds (toWeakSpace ℝ H u)) := by
      simpa [Function.comp_def] using hxu.sub hwr
    exact maximalMonotoneGraphWeakStrongClosed A hA u 0
      (fun k => x (φ k) - r (x (φ k))) (fun k => A.yosidaRegularization hA s hs (x (φ k)))
      hweakgraph hq0 (fun k => hgraph (x (φ k)))
  obtain ⟨u, hu, hx⟩ := opialDiscretePaperFormulation (zeroSet A) x ⟨z, hz⟩
    (fun v hv => (hdecay v hv).1) hcluster
  refine ⟨u, hu, hx, ?_⟩
  have hg0 : Tendsto g atTop (nhds 0) := by
    apply Summable.tendsto_atTop_zero
    refine hgs.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simp [g]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (sq_nonneg ‖x k - x (k - 1)‖)
  have hd0 : Tendsto (fun k => ‖x k - x (k - 1)‖) atTop (nhds 0) := by
    simpa [g, Real.sqrt_sq (norm_nonneg _)] using hg0.sqrt
  have hdiff : Tendsto (fun k => y k - x k) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop M).mono fun k hk => hyx k hk) hd0
  simpa [Function.comp_def, ← map_add, sub_add_cancel] using ((hweak.tendsto 0).comp hdiff).add hx
