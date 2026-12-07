import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1

set_option maxHeartbeats 600000

private lemma tendsto_zero_of_summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    (u : ℕ → H) (hsq : Summable (fun k => ‖u k‖ ^ 2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

/-- Theorem 2.2: Under the same assumptions as Theorem 2.1, IPAHDD-C1 reaches the
    steepest-descent recurrence in finite time:
    `∃ k₀, ∀ k ≥ k₀, (1/h)(x_{k+1} - x_k) + β ∇f(x_k) = 0`. -/
theorem thm_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (f φ : H → ℝ) (grad prox : H → H)
    (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hpos : 0 < h ∧ 0 < γ ∧ 0 < β)
    (hparams : h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = 0 := by
  rcases thm_1 x y f φ grad prox L r h γ β hL hdf hr hbdd hpos hparams hlam hprox hgen with
    ⟨_, hgrad_sq, hstep_sq⟩
  have hgrad0 := tendsto_zero_of_summable_norm_sq (fun k => grad (x k))
    ((summable_nat_add_iff 1).mp hgrad_sq)
  have hstep0 := tendsto_zero_of_summable_norm_sq (fun k => x (k + 1) - x k)
    ((summable_nat_add_iff 1).mp hstep_sq)
  have hy_succ_rhs : Filter.Tendsto
      (fun k => h⁻¹ • (x (k + 1) - x k) + β • grad (x k))
      Filter.atTop (nhds 0) := by
    simpa using (hstep0.const_smul h⁻¹).add (hgrad0.const_smul β)
  have hy_succ : Filter.Tendsto (fun k => y (k + 1)) Filter.atTop (nhds 0) := by
    convert hy_succ_rhs using 1
    ext k
    simpa only [Nat.add_sub_cancel] using (hgen (k + 1) (by omega)).1
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hy_succ
  let z : ℕ → H := fun k =>
    (1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)
  have hz0 : Filter.Tendsto z Filter.atTop (nhds 0) := by
    dsimp [z]
    simpa using
      (hy0.const_smul ((1 + γ * h)⁻¹)).add
        (hgrad0.const_smul (((γ * β - 1) * h) / (1 + γ * h)))
  have hrad : 0 < (h / (1 + γ * h)) * r := mul_pos hlam hr
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hz0 ((h / (1 + γ * h)) * r) hrad
  have hthreshold := (lem_1 r (h / (1 + γ * h)) φ prox hdf hlam (def_2_of_isProxPoint hprox)).2
  refine ⟨max 1 k₀, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hzk : ‖z k‖ ≤ (h / (1 + γ * h)) * r := by
    simpa [dist_zero_right] using le_of_lt (hk₀ k (le_trans (le_max_right _ _) hk))
  have hprox0 : prox (z k) = 0 := hthreshold (z k) hzk
  have hyprox : y (k + 1) = prox (z k) := by
    rcases hpos with ⟨hh, _, _⟩
    rcases hgen k hk1 with ⟨_, hx⟩
    rcases hgen (k + 1) (by omega) with ⟨hy, _⟩
    simp only [Nat.add_sub_cancel] at hy
    rw [hx] at hy
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    have hinv_bh : h⁻¹ * (β * h) = β := by
      field_simp
    calc
      y (k + 1) = h⁻¹ • (x k - (β * h) • grad (x k) + h • prox (z k) - x k) +
          β • grad (x k) := hy
      _ = prox (z k) := by
        simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
        abel
  have hyzero : y (k + 1) = 0 := hyprox.trans hprox0
  simpa only [Nat.add_sub_cancel] using ((hgen (k + 1) (by omega)).1).symm.trans hyzero
