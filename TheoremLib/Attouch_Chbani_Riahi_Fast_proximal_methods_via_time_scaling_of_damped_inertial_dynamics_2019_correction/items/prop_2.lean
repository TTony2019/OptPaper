import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.algo_1

open scoped InnerProductSpace

private theorem extrapolated_distance_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (αk : ℝ) (a d z : H) :
    ‖(a + αk • d) - z‖ ^ 2 =
      ‖a - z‖ ^ 2 + αk * (‖a - z‖ ^ 2 - ‖(a - d) - z‖ ^ 2) +
        (αk ^ 2 + αk) * ‖d‖ ^ 2 := by
  rw [show (a + αk • d) - z = (a - z) + αk • d by abel]
  rw [show (a - d) - z = (a - z) - d by abel]
  rw [← real_inner_self_eq_norm_sq ((a - z) + αk • d),
    ← real_inner_self_eq_norm_sq (a - z), ← real_inner_self_eq_norm_sq ((a - z) - d),
    ← real_inner_self_eq_norm_sq d]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, starRingEnd_apply]
  rw [real_inner_comm d a, real_inner_comm z a, real_inner_comm d z]
  simp only [star_trivial]
  ring

private theorem proximal_inner_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (hΦ : IsProperConvexFunction Φ)
    {l : ℝ} {y p z : H} (hl : 0 < l)
    (hprox : IsExtendedProximalPoint Φ l y p)
    (hz : z ∈ ERealFunction.argminOn Φ Set.univ) :
    -inner ℝ (y - p) (y - z) ≤
      -l * ((Φ p).toReal - (ERealFunction.minimumValue Φ).toReal) - ‖y - p‖ ^ 2 := by
  have hsub := (isExtendedProximalPoint_iff_subdifferential Φ hΦ hl y p).mp hprox
  have hmin := attouch_mem_argmin_iff.mp hz
  obtain ⟨u, hu⟩ := hΦ.1.2
  rw [ERealFunction.mem_dom_iff] at hu
  have hp : Φ p ≠ ⊤ := by
    intro hp
    have h := hsub u
    change Φ p + (inner ℝ (l⁻¹ • (y - p)) (u - p) : EReal) ≤ Φ u at h
    rw [hp] at h
    simp at h
    exact hu.ne h
  have hz_top : Φ z ≠ ⊤ := by
    have hle : ERealFunction.minimumValue Φ ≤ Φ u := by
      unfold ERealFunction.minimumValue
      exact csInf_le' ⟨u, rfl⟩
    rw [← hmin] at hle
    exact ne_top_of_le_ne_top hu.ne hle
  have hsubz := hsub z
  let r : ℝ := l⁻¹ * inner ℝ (y - p) (z - p)
  change Φ p + (inner ℝ (l⁻¹ • (y - p)) (z - p) : EReal) ≤ Φ z at hsubz
  simp only [inner_smul_left, starRingEnd_apply, star_trivial] at hsubz
  change Φ p + (r : EReal) ≤ Φ z at hsubz
  have hnotbot : Φ p + (r : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hΦ.1.1 p, EReal.coe_ne_bot r⟩
  have hsubz_real := EReal.toReal_le_toReal hsubz hnotbot hz_top
  rw [EReal.toReal_add hp (hΦ.1.1 p) (EReal.coe_ne_top r) (EReal.coe_ne_bot r),
    EReal.toReal_coe] at hsubz_real
  change (Φ p).toReal + l⁻¹ * inner ℝ (y - p) (z - p) ≤ (Φ z).toReal at hsubz_real
  have hmul := mul_le_mul_of_nonneg_left hsubz_real (le_of_lt hl)
  rw [mul_add, ← mul_assoc l l⁻¹, mul_inv_cancel₀ hl.ne', one_mul,
    show z - p = -(y - z) + (y - p) by abel,
    inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, hmin] at hmul
  linarith

/-- Proposition 4.1: the fundamental distance inequality for IPA. -/
theorem inertial_proximal_distance_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Φ : H → EReal) (α l : ℕ → ℝ) (x : ℕ → H)
    (htraj : IsInertialProximalTrajectory Φ α l x) (_hΦlsc : LowerSemicontinuous Φ) (z : H) :
    ∀ k, 0 < k → let h : ℕ → ℝ := fun n => ‖x n - z‖ ^ 2 / 2
      h (k + 1) - h k - α k * (h k - h (k - 1)) =
        (α k ^ 2 + α k) / 2 * ‖x k - x (k - 1)‖ ^ 2 -
          inner ℝ (x k + α k • (x k - x (k - 1)) - x (k + 1))
            (x k + α k • (x k - x (k - 1)) - z) +
          ‖x k + α k • (x k - x (k - 1)) - x (k + 1)‖ ^ 2 / 2 ∧
      (z ∈ ERealFunction.argminOn Φ Set.univ →
        h (k + 1) - h k - α k * (h k - h (k - 1)) ≤
          (α k ^ 2 + α k) / 2 * ‖x k - x (k - 1)‖ ^ 2 -
            l k * ((Φ (x (k + 1))).toReal - (ERealFunction.minimumValue Φ).toReal) -
            ‖x k + α k • (x k - x (k - 1)) - x (k + 1)‖ ^ 2 / 2) := by
  intro k hk
  dsimp
  let d : H := x k - x (k - 1)
  let y : H := x k + α k • d
  let p : H := x (k + 1)
  let e : H := y - p
  let q : H := y - z
  have hy : ‖y - z‖ ^ 2 =
      ‖x k - z‖ ^ 2 + α k * (‖x k - z‖ ^ 2 - ‖x (k - 1) - z‖ ^ 2) +
        (α k ^ 2 + α k) * ‖d‖ ^ 2 := by
    simpa [y, d] using extrapolated_distance_sq (α k) (x k) (x k - x (k - 1)) z
  have hsq : ‖p - z‖ ^ 2 / 2 - ‖y - z‖ ^ 2 / 2 =
      inner ℝ (p - y) (y - z) + ‖p - y‖ ^ 2 / 2 := by
    rw [show p - z = (p - y) + (y - z) by abel]
    rw [← real_inner_self_eq_norm_sq ((p - y) + (y - z)),
      ← real_inner_self_eq_norm_sq (p - y), ← real_inner_self_eq_norm_sq (y - z)]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (y - z) (p - y)]
    ring
  have hA : ‖p - z‖ ^ 2 / 2 - ‖x k - z‖ ^ 2 / 2 -
      α k * (‖x k - z‖ ^ 2 / 2 - ‖x (k - 1) - z‖ ^ 2 / 2) =
      ‖p - z‖ ^ 2 / 2 - ‖y - z‖ ^ 2 / 2 +
        (α k ^ 2 + α k) / 2 * ‖d‖ ^ 2 := by
    linarith [hy]
  have hidentity : ‖p - z‖ ^ 2 / 2 - ‖x k - z‖ ^ 2 / 2 -
      α k * (‖x k - z‖ ^ 2 / 2 - ‖x (k - 1) - z‖ ^ 2 / 2) =
      (α k ^ 2 + α k) / 2 * ‖d‖ ^ 2 - inner ℝ e q + ‖e‖ ^ 2 / 2 := by
    rw [hA, hsq, show p - y = -e by dsimp [e]; abel, norm_neg, inner_neg_left]
    change -inner ℝ e q + ‖e‖ ^ 2 / 2 + _ = _
    ring
  refine ⟨hidentity, ?_⟩
  intro hz
  have hprox : IsExtendedProximalPoint Φ (l k) y p := htraj.step k hk
  have hbound := proximal_inner_bound Φ htraj.proper_convex (htraj.l_pos k hk) hprox hz
  change _ ≤ (α k ^ 2 + α k) / 2 * ‖d‖ ^ 2 -
    l k * ((Φ p).toReal - (ERealFunction.minimumValue Φ).toReal) - ‖e‖ ^ 2 / 2
  rw [hidentity]
  linarith only [hbound]
