import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.thm_7
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.prop_3
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

open Filter

private theorem polynomial_theta_growth (α θ μ δ : ℝ) (hα : 3 < α) (hμ : 0 < μ)
    (hδ : 0 ≤ δ ∧ δ < α - 3) :
    SatisfiesThetaGrowthConditionPlus α θ (fun k => μ * (k : ℝ) ^ δ) := by
  let ε : ℝ := (α - 3 - δ) / 3
  let b : ℝ := δ + ε
  let ρ : ℝ := ε / (α - 1)
  let C : ℝ := α - θ - ρ * (α - 1)
  have hε : 0 < ε := by dsimp [ε]; linarith [hδ.2]
  have hα₁ : 0 < α - 1 := by linarith
  have hρ : 0 < ρ := div_pos hε hα₁
  have hC : C = α - θ - ε := by
    dsimp [C, ρ]
    rw [div_mul_cancel₀ _ hα₁.ne']
  let t : ℕ → ℝ := fun k => (k : ℝ)⁻¹
  have ht : Tendsto t atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htpos : ∀ᶠ k : ℕ in atTop, 0 < t k := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact inv_pos.mpr (by exact_mod_cast (show 0 < k by omega))
  have ht' : Tendsto t atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [htpos] with k hk
    simpa using hk.ne'
  have hd : HasDerivAt (fun u : ℝ => u ^ δ) δ 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x := 1) (p := δ) (Or.inl one_ne_zero))
  have hslope : Tendsto (fun k => (t k)⁻¹ * ((1 + t k) ^ δ - 1)) atTop (nhds δ) := by
    simpa only [Function.comp_def, smul_eq_mul, Real.one_rpow] using
      hd.tendsto_slope_zero.comp ht'
  have hpow : ∀ᶠ k in atTop, (1 + t k) ^ δ ≤ 1 + b * t k := by
    filter_upwards [hslope (Iio_mem_nhds (show δ < b by dsimp [b]; linarith)), htpos]
      with k hk hkpos
    change (t k)⁻¹ * ((1 + t k) ^ δ - 1) < b at hk
    rw [inv_mul_eq_div] at hk
    linarith [(div_lt_iff₀ hkpos).mp hk]
  -- This polynomial is the coefficient after subtracting 1 and dividing by t.
  let P : ℝ → ℝ := fun u =>
    3 - θ + b + (2 - θ + b * (3 - θ)) * u + b * (2 - θ) * u ^ 2
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hPC : P 0 < C := by rw [hC]; dsimp [P, b, ε]; ring_nf; linarith [hδ.2]
  have hpoly : ∀ᶠ k in atTop, P (t k) < C :=
    (hP.continuousAt.tendsto.comp ht) (Iio_mem_nhds hPC)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 θ)
  have hNθ : θ < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hN0 : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hgrowth : ∀ᶠ k : ℕ in atTop,
      μ * ((k + 1 : ℕ) : ℝ) ^ δ ≤
        (k : ℝ) * ((k : ℝ) + C) /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * (μ * (k : ℝ) ^ δ) := by
    filter_upwards [hpow, hpoly, eventually_ge_atTop N] with k hkpow hkpoly hkN
    have hkNR : (N : ℝ) ≤ k := by exact_mod_cast hkN
    have hk0 := hN0.trans_le hkNR
    have hkθ := hNθ.trans_le hkNR
    have ht0 : 0 < t k := inv_pos.mpr hk0
    have hkt : (k : ℝ) * t k = 1 := mul_inv_cancel₀ hk0.ne'
    have hden : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2 - θ) := by
      exact mul_pos (by linarith) (by linarith)
    have hproduct : (1 + t k) * (1 + (2 - θ) * t k) * (1 + b * t k) ≤
        1 + C * t k := by
      calc
        _ = 1 + P (t k) * t k := by dsimp [P]; ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hkpoly.le ht0.le) _
    have hfactor₁ : (k : ℝ) * (1 + t k) = (k : ℝ) + 1 := by
      rw [mul_add, mul_one, hkt]
    have hfactor₂ : (k : ℝ) * (1 + (2 - θ) * t k) = (k : ℝ) + 2 - θ := by
      calc
        _ = (k : ℝ) + (2 - θ) * ((k : ℝ) * t k) := by ring
        _ = _ := by rw [hkt]; ring
    have hfactor₃ : (k : ℝ) * (1 + C * t k) = (k : ℝ) + C := by
      calc
        _ = (k : ℝ) + C * ((k : ℝ) * t k) := by ring
        _ = _ := by rw [hkt, mul_one]
    have hscaled := mul_le_mul_of_nonneg_left hproduct (sq_nonneg (k : ℝ))
    rw [show (k : ℝ) ^ 2 * ((1 + t k) * (1 + (2 - θ) * t k) *
        (1 + b * t k)) = ((k : ℝ) * (1 + t k)) *
          ((k : ℝ) * (1 + (2 - θ) * t k)) * (1 + b * t k) by ring,
      show (k : ℝ) ^ 2 * (1 + C * t k) = (k : ℝ) * ((k : ℝ) * (1 + C * t k)) by ring,
      hfactor₁, hfactor₂, hfactor₃] at hscaled
    have hp : (1 + t k) ^ δ ≤ (k : ℝ) * ((k : ℝ) + C) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2 - θ)) :=
      hkpow.trans ((le_div_iff₀ hden).mpr (by linarith only [hscaled]))
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, ← hfactor₁,
      Real.mul_rpow hk0.le (by positivity : 0 ≤ 1 + t k)]
    rw [hfactor₁]
    calc
      μ * ((k : ℝ) ^ δ * (1 + t k) ^ δ) =
          (1 + t k) ^ δ * (μ * (k : ℝ) ^ δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hgrowth
  refine ⟨K, ρ, hρ, fun k hk => ?_⟩
  have heq : (k : ℝ) + α - θ - ρ * (α - 1) = (k : ℝ) + C := by
    dsimp [C]
    ring
  simpa only [heq] using hK k hk

/-- Corollary 7.6: polynomial scaling of the theta scheme. -/
theorem theta_polynomial_scaling_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α θ μ δ : ℝ) (a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty) (hμ : 0 < μ) (hα : 3 < α)
    (hδ : 0 ≤ δ ∧ δ < α - 3)
    (hIPA : ∀ k : ℕ, 0 < k → (k : ℝ) + α - θ ≠ 0 ∧ 0 < a k ∧ 0 < l k)
    (hinc : (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - θ) / ((k : ℝ) + α - θ) ∧
      l k = (k : ℝ) * (μ * (k : ℝ) ^ δ) / ((k : ℝ) + α - θ)) ∧
      ∀ k : ℕ, 0 < k →
        ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
        (k : ℝ) • (x (k + 1) - 2 • x k + x (k - 1)) + (α - θ) • (x (k + 1) - x k) +
          θ • (x k - x (k - 1)) + (k : ℝ) • ((μ * (k : ℝ) ^ δ) • ξ k) = 0) :
    IsLittleOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
      (fun k => 1 / ((k + 1 : ℕ) : ℝ)^(2 + δ)) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ (δ + 1) *
      (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) ∧
    Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
  let β : ℕ → ℝ := fun k => μ * (k : ℝ) ^ δ
  let gap : ℕ → ℝ := fun k => (Φ (x (k + 1))).toReal - (ERealFunction.minimumValue Φ).toReal
  have hαbase : 1 < α := by linarith
  have hθ : θ < 1 := by
    by_contra! hθ
    have hk : 0 < ⌊θ⌋₊ := Nat.le_floor (by exact_mod_cast hθ)
    have hden : 0 < (⌊θ⌋₊ : ℝ) + α - θ := by linarith [Nat.lt_floor_add_one θ]
    have ha := (hIPA ⌊θ⌋₊ hk).2.1
    rw [(hinc.1 ⌊θ⌋₊ hk).1] at ha
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Nat.floor_le (by linarith))) hden.le)) ha
  have hαθ : 1 + θ / 2 < α := by linarith
  have hβ := polynomial_theta_growth α θ μ δ hα hμ hδ
  have hrate := theta_ipa_little_o_rate Φ α θ β a l x ξ hΦ hΦlsc hminfinite hargmin
    hαθ hαbase hinc.1 hβ hIPA hinc.2
  have hsum := theta_ipa_velocity_summability Φ α θ β a l x ξ hαθ hαbase
    hΦ hΦlsc hminfinite hargmin hβ hinc.1 hIPA hinc.2
  refine ⟨⟨fun k => by positivity, ?_⟩, ?_, hsum.1⟩
  · intro η hη
    obtain ⟨K, hK⟩ := hrate.2 (η * μ) (mul_pos hη hμ)
    refine ⟨K, fun k hk => ?_⟩
    have hk0 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have heq : ((k + 1 : ℕ) : ℝ) ^ (2 + δ) =
        ((k + 1 : ℕ) : ℝ)^2 * ((k + 1 : ℕ) : ℝ) ^ δ := by
      rw [Real.rpow_add hk0, Real.rpow_two]
    calc
      |gap k| ≤ η * μ * (1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := hK k hk
      _ = η * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 + δ)) := by
        rw [heq]
        dsimp [β]
        field_simp [hμ.ne', hk0.ne', (Real.rpow_pos_of_pos hk0 δ).ne']
  · have hs := hsum.2.2.mul_left μ⁻¹
    apply hs.congr
    intro k
    change μ⁻¹ * ((k : ℝ) * β k * gap k) = (k : ℝ) ^ (δ + 1) * gap k
    by_cases hk : k = 0
    · subst k
      have hd : δ + 1 ≠ 0 := by linarith [hδ.1]
      simp [Real.zero_rpow hd]
    · have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      rw [Real.rpow_add_one hk0]
      dsimp [β]
      field_simp [hμ.ne']
