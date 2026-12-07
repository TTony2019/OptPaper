import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_3
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_1

/-! Lemma 3.3, the discrete anchor identity. -/

private theorem momentum_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v y z : H) (a : ℝ) (hy : y = u + a • (u - v)) :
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

private theorem half_norm_sq_sub_eq_inner {H : Type*} [NormedAddCommGroup H]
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
    rw [huv, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (v - z) (u - z)]
  rw [hinter, hnorm]
  ring

theorem discrete_anchor_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (alpha : ℕ → ℝ) (z : H)
    (hmomentum : ∀ k ≥ 1, y k = x k + alpha k • (x k - x (k - 1)))
    (_halpha : ∀ k ≥ 1, 0 ≤ alpha k) :
    ∀ k ≥ 1,
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) -
          inner ℝ (x (k + 1) - y k) (x (k + 1) - z) +
          (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 =
        (1 / 2 : ℝ) * (alpha k + alpha k ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
  intro k hk
  have h45 := momentum_norm_sq (x k) (x (k - 1)) (y k) z (alpha k) (hmomentum k hk)
  have h45half := congrArg (fun r : ℝ => (1 / 2 : ℝ) * r) h45
  dsimp at h45half
  have hinc :
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) =
        (1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖y k - z‖ ^ 2 +
          (1 / 2 : ℝ) * (alpha k + alpha k ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [h45half]
    ring
  rw [hinc, half_norm_sq_sub_eq_inner (x (k + 1)) (y k) z]
  ring
