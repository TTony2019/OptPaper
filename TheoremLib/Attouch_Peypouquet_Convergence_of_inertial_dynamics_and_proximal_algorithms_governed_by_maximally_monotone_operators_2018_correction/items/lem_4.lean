import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_3
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_3
/-! Lemma 3.4, discrete cocoercive descent. -/
theorem discrete_cocoercive_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (a : ℝ)
    (x y : ℕ → H) (alpha lambda : ℕ → ℝ) (s : ℝ) (z : H)
    (hS : z ∈ zeroSet A) (halpha : ∀ k ≥ 1, 0 ≤ alpha k ∧ alpha k ≤ 1)
    (hripa : RIPA A hA a x y alpha lambda s) :
    ∀ k : ℕ, ∀ hk : k ≥ 1, ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 -
      (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
      alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
        (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
      s * lambda k *
        ‖A.yosidaRegularization hA (lambda k + s) (hripa.parameter_pos k hk) (y k)‖ ^ 2 ≤
      alpha k * ‖x k - x (k-1)‖ ^ 2 := by
  intro k hk
  have hs := hripa.s_pos
  have hrho := hripa.parameter_pos k hk
  rcases halpha k hk with ⟨hak0, hak1⟩
  let q : H := A.yosidaRegularization hA (lambda k + s) hrho (y k)
  rcases yosida_regularization_properties A hA (lambda k + s) 1 hrho (by norm_num) with
    ⟨_, _, hcoco, _, _, hzeroSet⟩
  have hYy : q ∈ paperYosidaApproximation A (lambda k + s) hrho (y k) := by
    rw [paperYosidaApproximation_eq_foundation A hA]
    simp only [Function.toSetValuedOperator_apply, Set.mem_singleton_iff, q]
  have hYz : (0 : H) ∈ paperYosidaApproximation A (lambda k + s) hrho z := by
    change z ∈ {u | 0 ∈ paperYosidaApproximation A (lambda k + s) hrho u}
    rwa [← hzeroSet]
  have hYlower : (lambda k + s) * ‖q‖ ^ 2 ≤ inner ℝ q (y k - z) := by
    simpa using hcoco (y k) z q 0 hYy hYz
  have hxnext : x (k + 1) = y k - s • q := by
    simpa [q] using hripa.update k hk
  have h33 := discrete_anchor_identity x y alpha z hripa.momentum
    (fun i hi => (halpha i hi).1) k hk
  have hdelta : y k - s • q - y k = -s • q := by
    calc
      y k - s • q - y k = -(s • q) := by abel
      _ = -s • q := by rw [neg_smul]
  have hterm :
      -inner ℝ (y k - s • q - y k) (y k - s • q - z) +
          (1 / 2 : ℝ) * ‖y k - s • q - y k‖ ^ 2 =
        s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [hdelta, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hxnext] at h33
  have henergy :
      (((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)) +
        s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
      (1 / 2 : ℝ) * (alpha k + alpha k ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hxnext]
    calc
      ((1 / 2 : ℝ) * ‖y k - s • q - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
            alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
          s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
          ((1 / 2 : ℝ) * ‖y k - s • q - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
            alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) -
          inner ℝ (y k - s • q - y k) (y k - s • q - z) +
            (1 / 2 : ℝ) * ‖y k - s • q - y k‖ ^ 2 := by linarith [hterm]
      _ = _ := h33
  have hexpand :
      s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
        s * inner ℝ q (y k - z) - s ^ 2 * ‖q‖ ^ 2 + (s ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [show y k - s • q - z = (y k - z) - s • q by abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hscaled : s * ((lambda k + s) * ‖q‖ ^ 2) ≤ s * inner ℝ q (y k - z) :=
    mul_le_mul_of_nonneg_left hYlower hs.le
  have hstrong :
      (((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          alpha k * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)) +
        s * (lambda k + s / 2) * ‖q‖ ^ 2 ≤
      (1 / 2 : ℝ) * (alpha k + alpha k ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    nlinarith [henergy, hexpand, sq_nonneg s, sq_nonneg ‖q‖]
  have halpha_bound : (1 / 2 : ℝ) * (alpha k + alpha k ^ 2) ≤ alpha k := by
    nlinarith [mul_nonneg hak0 (sub_nonneg.mpr hak1)]
  have hdrop : 0 ≤ s * (s / 2) * ‖q‖ ^ 2 := by positivity
  have hscaled_alpha := mul_le_mul_of_nonneg_right halpha_bound (sq_nonneg ‖x k - x (k - 1)‖)
  dsimp [q] at hstrong ⊢
  dsimp [q] at hdrop
  nlinarith only [hstrong, hdrop, hscaled_alpha]
