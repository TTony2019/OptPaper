import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_def_6
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.prop_4

/-- The critical energy with coefficients matched to the inertial factor
`1 - 3/k`. Its real-valued representative is used on the finite tail. -/
noncomputable def criticalIFBTailEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : ℝ) (x : ℕ → H) (z : H) (gap : ℕ → ℝ) (k : ℕ) : ℝ :=
  s * ((k : ℝ) - 1) ^ 2 * gap k +
    2 * ‖x k - z + (((k : ℝ) - 3) / 2) • (x k - x (k - 1))‖ ^ 2

theorem critical_discrete_energy_monotonicity (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (s : ℝ) (hyp : IFBHypothesis H P 3 s) (x : ℕ → H) (y : ℕ+ → H)
    (extrapolation : ∀ k : ℕ+, y k = x k +
      (1 - 3 / ((k : ℕ) : ℝ)) • (x k - x ((k : ℕ) - 1)))
    (update : ∀ (k : ℕ+) (u : H),
      P.Psi (x ((k : ℕ) + 1)) +
          ((‖x ((k : ℕ) + 1) - (y k - s • P.gradPhi (y k))‖ ^ 2 / (2 * s) : ℝ) : EReal) ≤
        P.Psi u + ((‖u - (y k - s • P.gradPhi (y k))‖ ^ 2 / (2 * s) : ℝ) : EReal))
    (z : H) (hz : z ∈ hyp.minimizers) :
    let gap : ℕ → ℝ := fun k => (P.objective (x k) - hyp.objective_inf).toReal
    (∀ k ≥ 2, P.objective (x k) ≠ ⊤) ∧
    (∀ k ≥ 2, criticalIFBTailEnergy s x z gap (k + 1) ≤
      criticalIFBTailEnergy s x z gap k) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → gap k ≤ C * (k : ℝ)⁻¹ ^ 2 := by
  let it : IFB H P 3 s := ⟨hyp.step_pos, x, y, extrapolation, fun k =>
    ERealFunction.mem_argmin_iff.mpr (isMinOn_univ_iff.mpr (update k))⟩
  intro gap
  let G := forwardBackwardOperator P s hyp.step_pos
  have hzobj := (hyp.minimizer_spec z).mp hz
  have hbot (u : H) : P.objective u ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, P.Psi_proper.1 u⟩
  have hzfin : P.objective z ≠ ⊤ := by
    obtain ⟨u, hu⟩ := P.Psi_proper.2
    have hu' := ((ERealFunction.mem_dom_iff P.Psi u).mp hu).ne
    have hle := hyp.objective_inf_le u
    rw [← hzobj] at hle
    have hufin : P.objective u ≠ ⊤ := by
      change (P.Phi u : EReal) + P.Psi u ≠ ⊤
      rw [← EReal.coe_toReal hu' (P.Psi_proper.1 u), ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact fun he => hufin (top_unique (he ▸ hle))
  have hupdate (j : ℕ+) : it.x ((j : ℕ) + 1) = it.y j - s • G (it.y j) := by
    have hp := (proximalMap_existsUnique P s hyp.step_pos
      (it.y j - s • P.gradPhi (it.y j))).unique
      (it.update j) (ifbProximalPoint_mem P s hyp.step_pos _)
    rw [hp]
    simp [G, forwardBackwardOperator, smul_smul, hyp.step_pos.ne', sub_sub_cancel]
  have hdesc (u : H) (j : ℕ+) :
      P.objective (it.x ((j : ℕ) + 1)) ≤ P.objective u +
        ((inner ℝ (G (it.y j)) (it.y j - u) - s / 2 * ‖G (it.y j)‖ ^ 2 : ℝ) : EReal) := by
    rw [hupdate]
    exact (forward_backward_descent_rule H P hyp).1 u (it.y j)
  have hfinite (k : ℕ) (hk : 2 ≤ k) : P.objective (it.x k) ≠ ⊤ := by
    let j : ℕ+ := ⟨k - 1, by omega⟩
    have hj : (j : ℕ) + 1 = k := Nat.sub_add_cancel (by omega)
    have h := hdesc z j
    rw [hj, ← EReal.coe_toReal hzfin (hbot z), ← EReal.coe_add] at h
    exact fun he => EReal.coe_ne_top _ (top_unique (he ▸ h))
  let d : H → ℝ := fun u => (P.objective u).toReal - (P.objective z).toReal
  have hd (k : ℕ) (hk : 2 ≤ k) : gap k = d (it.x k) := by
    dsimp [gap, d]
    rw [← hzobj, ← EReal.coe_toReal (hfinite k hk) (hbot _),
      ← EReal.coe_toReal hzfin (hbot z), ← EReal.coe_sub]
    simp only [EReal.toReal_coe]
  have hgap (k : ℕ) (hk : 2 ≤ k) : 0 ≤ gap k := by
    have h := hyp.objective_inf_le (it.x k)
    rw [← hzobj, ← EReal.coe_toReal hzfin (hbot z),
      ← EReal.coe_toReal (hfinite k hk) (hbot _), EReal.coe_le_coe_iff] at h
    rw [hd k hk]
    exact sub_nonneg.mpr h
  have hreal (u : H) (hu : P.objective u ≠ ⊤) (j : ℕ+) :
      gap ((j : ℕ) + 1) ≤ d u +
        inner ℝ (G (it.y j)) (it.y j - u) - s / 2 * ‖G (it.y j)‖ ^ 2 := by
    have hj : 2 ≤ (j : ℕ) + 1 := by have := j.pos; omega
    have h := hdesc u j
    rw [← EReal.coe_toReal hu (hbot u),
      ← EReal.coe_toReal (hfinite _ hj) (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [hd _ hj]
    dsimp [d]
    linarith only [h]
  let E := criticalIFBTailEnergy s it.x z gap
  have hstep (k : ℕ) (hk : 2 ≤ k) : E (k + 1) ≤ E k := by
    let j : ℕ+ := ⟨k, by omega⟩
    let t : ℝ := (k : ℝ) / 2
    let g := G (it.y j)
    let A := it.x k - z + (((k : ℝ) - 3) / 2) • (it.x k - it.x (k - 1))
    let B := it.x (k + 1) - z + (t - 1) • (it.x (k + 1) - it.x k)
    have ht : 1 ≤ t := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      dsimp [t]
      linarith
    have hk0 : (k : ℝ) ≠ 0 := by
      exact_mod_cast (show k ≠ 0 by omega)
    have hA : A = (it.y j - z) + (t - 1) • (it.y j - it.x k) := by
      rw [it.extrapolation j]
      change _ = (it.x k + (1 - 3 / (k : ℝ)) • _ - z) +
        (t - 1) • ((it.x k + (1 - 3 / (k : ℝ)) • _) - it.x k)
      let v := it.x k - it.x (k - 1)
      let a : ℝ := 1 - 3 / (k : ℝ)
      change A = (it.x k + a • v - z) + (t - 1) • (it.x k + a • v - it.x k)
      rw [show it.x k + a • v - it.x k = a • v by abel,
        show it.x k + a • v - z = (it.x k - z) + a • v by abel,
        add_assoc, smul_smul, ← add_smul]
      have hcoef : a + (t - 1) * a = ((k : ℝ) - 3) / 2 := by
        dsimp [a, t]
        field_simp
        <;> ring
      rw [hcoef]
    have hB : B = A - (t * s) • g := by
      dsimp [B]
      have hup : it.x (k + 1) = it.y j - s • g := hupdate j
      rw [hup, hA]
      module
    have hweighted : t ^ 2 * gap (k + 1) ≤ t * (t - 1) * gap k +
        t * inner ℝ g A - t ^ 2 * (s / 2) * ‖g‖ ^ 2 := by
      have hx := hreal (it.x k) (hfinite k hk) j
      have hz' := hreal z hzfin j
      change gap (k + 1) ≤ d (it.x k) + inner ℝ g (it.y j - it.x k) -
        s / 2 * ‖g‖ ^ 2 at hx
      change gap (k + 1) ≤ d z + inner ℝ g (it.y j - z) - s / 2 * ‖g‖ ^ 2 at hz'
      rw [← hd k hk] at hx
      simp [d] at hz'
      have hx' := mul_le_mul_of_nonneg_left hx (mul_nonneg (by linarith : 0 ≤ t) (by linarith : 0 ≤ t - 1))
      have hz'' := mul_le_mul_of_nonneg_left hz' (by linarith : 0 ≤ t)
      rw [hA, inner_add_right, real_inner_smul_right]
      linarith only [hx', hz'']
    have hnorm : ‖B‖ ^ 2 = ‖A‖ ^ 2 - 2 * (t * s) * inner ℝ g A +
        (t * s) ^ 2 * ‖g‖ ^ 2 := by
      rw [hB, norm_sub_sq_real, real_inner_smul_right, real_inner_comm A g, norm_smul]
      simp [mul_pow, sq_abs]
      <;> ring
    have hcoef : t * (t - 1) ≤ (((k : ℝ) - 1) / 2) ^ 2 := by
      dsimp [t]
      nlinarith
    have hcmp := mul_le_mul_of_nonneg_right hcoef (hgap k hk)
    have hweighted' : t ^ 2 * gap (k + 1) ≤
        (((k : ℝ) - 1) / 2) ^ 2 * gap k +
          t * inner ℝ g A - t ^ 2 * (s / 2) * ‖g‖ ^ 2 := by
      linarith only [hweighted, hcmp]
    have hscaled := mul_le_mul_of_nonneg_left hweighted' hyp.step_pos.le
    change s * ((↑(k + 1) : ℝ) - 1) ^ 2 * gap (k + 1) +
      2 * ‖it.x (k + 1) - z + (((↑(k + 1) : ℝ) - 3) / 2) •
        (it.x (k + 1) - it.x (k + 1 - 1))‖ ^ 2 ≤
      s * ((k : ℝ) - 1) ^ 2 * gap k + 2 * ‖A‖ ^ 2
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      show ((k : ℝ) + 1 - 3) / 2 = t - 1 by dsimp [t]; ring]
    change s * ((k : ℝ) + 1 - 1) ^ 2 * gap (k + 1) + 2 * ‖B‖ ^ 2 ≤ _
    rw [hnorm, show (k : ℝ) + 1 - 1 = 2 * t by dsimp [t]; ring]
    linarith only [hscaled]
  refine ⟨hfinite, hstep, ?_⟩
  let C := 4 * E 2 / s + 1
  have hE2 : 0 ≤ E 2 :=
    add_nonneg (mul_nonneg (by positivity [hyp.step_pos]) (hgap 2 le_rfl)) (by positivity)
  have hC : 0 < C := by
    dsimp [C]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hE2) hyp.step_pos.le]
  refine ⟨C, hC, fun k hk => ?_⟩
  have hbound : E k ≤ E 2 :=
    Nat.le_induction le_rfl (fun n hn ih => (hstep n hn).trans ih) k hk
  have hkg : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hcoef : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
      (show 0 ≤ 3 * (k : ℝ) - 2 by linarith)]
  have hmain : s * ((k : ℝ) - 1) ^ 2 * gap k ≤ E 2 :=
    (le_add_of_nonneg_right (show 0 ≤ 2 * ‖it.x k - z + (((k : ℝ) - 3) / 2) •
      (it.x k - it.x (k - 1))‖ ^ 2 by positivity) : _ ≤ E k).trans hbound
  have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hyp.step_pos.le (hgap k hk))
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ (sq_pos_of_pos hk0)).2
  have hscaled : (gap k * (k : ℝ) ^ 2) * s ≤ C * s := by
    dsimp [C]
    rw [add_mul, div_mul_cancel₀ _ hyp.step_pos.ne', one_mul]
    linarith only [hmul, hmain, hyp.step_pos.le]
  exact le_of_mul_le_mul_right hscaled hyp.step_pos
