import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_3
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_4

/-! Lemma 3.5, the parameterized discrete descent recurrence. -/

private theorem ripa_parameter_norm_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) (alpha k : ℝ) (hk : k ≠ 0) :
    ‖u - (1 - alpha / k) • v‖ ^ 2 =
      (1 - alpha / k) * ‖u - v‖ ^ 2 + (alpha ^ 2 / k ^ 2) * ‖v‖ ^ 2 +
        (alpha / k) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
  have huv : 2 * inner ℝ u v = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
    rw [norm_sub_sq_real]
    ring
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]
  have hcross : 2 * ((1 - alpha / k) * inner ℝ u v) =
      (1 - alpha / k) * (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) := by
    calc
      2 * ((1 - alpha / k) * inner ℝ u v) =
          (1 - alpha / k) * (2 * inner ℝ u v) := by ring
      _ = _ := by rw [huv]
  rw [hcross]
  field_simp [hk]
  ring

private theorem localized_discrete_cocoercive_descent {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (Y : ℝ → H → H)
    (x y : ℕ → H) (a lam s : ℝ) (z : H) (k : ℕ)
    (hS : z ∈ zeroSet A) (hs : 0 < s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hlam0 : 0 ≤ lam) (hrho : 0 < lam + s)
    (hselection : Y (lam + s) (y k) ∈ paperYosidaApproximation A (lam + s) hrho (y k))
    (hmomentum : y k = x k + a • (x k - x (k - 1)))
    (hupdate : x (k + 1) = y k - s • Y (lam + s) (y k)) :
    ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
        a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
        s * lam * ‖Y (lam + s) (y k)‖ ^ 2 ≤ a * ‖x k - x (k - 1)‖ ^ 2 := by
  let q : H := Y (lam + s) (y k)
  rcases yosida_regularization_properties A hA (lam + s) 1 hrho (by norm_num) with
    ⟨_, _, hcoco, _, _, hzeroSet⟩
  have hYy : q ∈ paperYosidaApproximation A (lam + s) hrho (y k) := by
    simpa [q] using hselection
  have hYz : (0 : H) ∈ paperYosidaApproximation A (lam + s) hrho z := by
    change z ∈ {u | 0 ∈ paperYosidaApproximation A (lam + s) hrho u}
    rwa [← hzeroSet]
  have hYlower : (lam + s) * ‖q‖ ^ 2 ≤ inner ℝ q (y k - z) := by
    simpa using hcoco (y k) z q 0 hYy hYz
  have hanchor :
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) -
          inner ℝ (x (k + 1) - y k) (x (k + 1) - z) +
          (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 =
        (1 / 2 : ℝ) * (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    have h45 : ‖y k - z‖ ^ 2 = ‖x k - z‖ ^ 2 +
        a * (‖x k - z‖ ^ 2 - ‖x (k - 1) - z‖ ^ 2) +
          (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
      have huv : x k - x (k - 1) = (x k - z) - (x (k - 1) - z) := by abel
      have hyz : y k - z = (x k - z) + a • (x k - x (k - 1)) := by rw [hmomentum]; abel
      have hcross : 2 * inner ℝ (x k - z) (x k - x (k - 1)) =
          ‖x k - z‖ ^ 2 - ‖x (k - 1) - z‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 := by
        have hnorm : ‖x k - x (k - 1)‖ ^ 2 = ‖x k - z‖ ^ 2 -
            2 * inner ℝ (x k - z) (x (k - 1) - z) + ‖x (k - 1) - z‖ ^ 2 := by
          rw [huv]
          exact norm_sub_sq_real _ _
        calc
          2 * inner ℝ (x k - z) (x k - x (k - 1)) =
              2 * (‖x k - z‖ ^ 2 - inner ℝ (x k - z) (x (k - 1) - z)) := by
                rw [huv, inner_sub_right, real_inner_self_eq_norm_sq]
          _ = _ := by rw [hnorm]; ring
      rw [hyz, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      calc
        ‖x k - z‖ ^ 2 + 2 * (a * inner ℝ (x k - z) (x k - x (k - 1))) +
              a ^ 2 * ‖x k - x (k - 1)‖ ^ 2 =
            ‖x k - z‖ ^ 2 + a * (2 * inner ℝ (x k - z) (x k - x (k - 1))) +
              a ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by ring
        _ = _ := by rw [hcross]; ring
    have hhalf := congrArg (fun r : ℝ => (1 / 2 : ℝ) * r) h45
    have hinc :
        ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
            a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) =
          (1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖y k - z‖ ^ 2 +
            (1 / 2 : ℝ) * (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
      dsimp at hhalf
      nlinarith [hhalf]
    have huv : x (k + 1) - y k = (x (k + 1) - z) - (y k - z) := by abel
    have hnorm : ‖x (k + 1) - y k‖ ^ 2 = ‖x (k + 1) - z‖ ^ 2 -
        2 * inner ℝ (x (k + 1) - z) (y k - z) + ‖y k - z‖ ^ 2 := by
      rw [huv]
      exact norm_sub_sq_real _ _
    have hinter : inner ℝ (x (k + 1) - y k) (x (k + 1) - z) =
        ‖x (k + 1) - z‖ ^ 2 - inner ℝ (x (k + 1) - z) (y k - z) := by
      rw [huv, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (y k - z) (x (k + 1) - z)]
    rw [hinc, hinter, hnorm]
    ring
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
  have henergy :
      (((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)) +
        s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
      (1 / 2 : ℝ) * (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hupdate] at hanchor
    rw [hupdate]
    dsimp [q] at hanchor hterm ⊢
    linarith [hanchor, hterm]
  have hexpand :
      s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
        s * inner ℝ q (y k - z) - s ^ 2 * ‖q‖ ^ 2 + (s ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [show y k - s • q - z = (y k - z) - s • q by abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hscaled : s * ((lam + s) * ‖q‖ ^ 2) ≤ s * inner ℝ q (y k - z) :=
    mul_le_mul_of_nonneg_left hYlower hs.le
  have hstrong :
      (((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)) +
        s * (lam + s / 2) * ‖q‖ ^ 2 ≤
      (1 / 2 : ℝ) * (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    nlinarith [henergy, hexpand, sq_nonneg s, sq_nonneg ‖q‖]
  have habound : (1 / 2 : ℝ) * (a + a ^ 2) ≤ a := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hdrop : 0 ≤ s * (s / 2) * ‖q‖ ^ 2 := by positivity
  dsimp [q] at hstrong ⊢
  nlinarith

theorem parameterized_discrete_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x y : ℕ → H) (alpha epsilon s : ℝ) (z : H)
    (hS : z ∈ zeroSet A) (halpha : 2 < alpha) (hepsilon : 0 < epsilon)
    (hripa : RIPA A hA alpha x y (fun k => 1 - alpha / k)
      (fun k => (1 + epsilon) * s * k ^ 2 / alpha ^ 2) s) :
    ∀ k : ℕ, ∀ hk : 1 ≤ k, alpha ≤ (k : ℝ) →
      (discreteAnchor x z (k + 1) (by omega) - discreteAnchor x z k (by omega)) -
        (1 - alpha / (k : ℝ)) *
          (discreteAnchor x z k hk - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
        epsilon * ‖x k - x (k - 1)‖ ^ 2 +
          ((1 + epsilon) / alpha) * (k : ℝ) *
            (‖x (k + 1) - x k‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2) ≤ 0 := by
  intro k hk hkalpha
  have hs := hripa.s_pos
  let a : ℝ := 1 - alpha / (k : ℝ)
  let lam : ℝ := (1 + epsilon) * s * (k : ℝ) ^ 2 / alpha ^ 2
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have halpha0 : 0 < alpha := lt_trans (by norm_num) halpha
  have hdiv : 0 ≤ alpha / (k : ℝ) := div_nonneg halpha0.le hk0.le
  have ha0 : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr ((div_le_one₀ hk0).mpr hkalpha)
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hrho : 0 < lam + s := by linarith
  have hmom : y k = x k + a • (x k - x (k - 1)) := by
    simpa [a] using hripa.momentum k hk
  let Y (rho : ℝ) (u : H) : H :=
    if h : 0 < rho then A.yosidaRegularization hA rho h u else 0
  have hselection : Y (lam + s) (y k) ∈
      paperYosidaApproximation A (lam + s) hrho (y k) := by
    rw [paperYosidaApproximation_eq_foundation A hA, Function.toSetValuedOperator_apply,
      Set.mem_singleton_iff]
    simp only [Y, dif_pos hrho]
  have hupd : x (k + 1) = y k - s • Y (lam + s) (y k) := by
    simpa only [Y, dif_pos hrho, lam] using hripa.update k hk
  have hdesc := localized_discrete_cocoercive_descent A hA Y x y a lam s z k hS hs ha0 ha1
    hlam0 hrho hselection hmom hupd
  have hw : x (k + 1) - y k = -(s • Y (lam + s) (y k)) := by rw [hupd]; abel
  have hscale : (lam / s) * ‖x (k + 1) - y k‖ ^ 2 =
      s * lam * ‖Y (lam + s) (y k)‖ ^ 2 := by
    rw [hw, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    field_simp [hs.ne']
  rw [← hscale] at hdesc
  let u : H := x (k + 1) - x k
  let v : H := x k - x (k - 1)
  have hxy : x (k + 1) - y k = u - a • v := by
    rw [hmom]
    dsimp [u, v]
    abel
  have hnorm : ‖x (k + 1) - y k‖ ^ 2 =
      a * ‖u - v‖ ^ 2 + (alpha ^ 2 / (k : ℝ) ^ 2) * ‖v‖ ^ 2 +
        (alpha / (k : ℝ)) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rw [hxy]
    simpa [a] using ripa_parameter_norm_identity u v alpha (k : ℝ) hk0.ne'
  rw [hnorm] at hdesc
  have hdrop : 0 ≤ (lam / s) * (a * ‖u - v‖ ^ 2) :=
    mul_nonneg (div_nonneg hlam0 hs.le) (mul_nonneg ha0 (sq_nonneg _))
  have hreduced :
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
        (lam / s) * (alpha ^ 2 / (k : ℝ) ^ 2) * ‖v‖ ^ 2 +
        (lam / s) * (alpha / (k : ℝ)) * (‖u‖ ^ 2 - ‖v‖ ^ 2) ≤
      a * ‖v‖ ^ 2 := by
    dsimp [v]
    nlinarith [hdesc, hdrop]
  have hcoefv : (lam / s) * (alpha ^ 2 / (k : ℝ) ^ 2) = 1 + epsilon := by
    dsimp [lam]
    field_simp [hs.ne', halpha0.ne', hk0.ne']
  have hcoefu : (lam / s) * (alpha / (k : ℝ)) = ((1 + epsilon) / alpha) * (k : ℝ) := by
    dsimp [lam]
    field_simp [hs.ne', halpha0.ne', hk0.ne']
  rw [hcoefv, hcoefu] at hreduced
  have hneg : -(alpha / (k : ℝ) * ‖v‖ ^ 2) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg hdiv (sq_nonneg _))
  dsimp [u, v, a] at hreduced hneg ⊢
  simp only [discreteAnchor]
  nlinarith [hreduced, hneg]
