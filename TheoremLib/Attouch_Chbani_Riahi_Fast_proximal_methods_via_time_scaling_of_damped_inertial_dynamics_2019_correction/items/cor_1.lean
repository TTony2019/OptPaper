import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.thm_3
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

private theorem polynomial_beta_pos (δ : ℝ) :
    ∀ k : ℕ, 0 < (if k = 0 then (1 : ℝ) else (k : ℝ) ^ δ) := by
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    simp [hk, Real.rpow_pos_of_pos hkpos]

private theorem polynomial_rpow_growth_plus (α δ : ℝ) (hα : 3 < α)
    (_hδ0 : 0 ≤ δ) (hδ : δ < α - 3) :
    SatisfiesGrowthConditionPlus α
      (fun k : ℕ => if k = 0 then (1 : ℝ) else (k : ℝ) ^ δ) := by
  let ε : ℝ := α - 3 - δ
  let ρ : ℝ := ε / (2 * (α - 1))
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hα1 : 0 < α - 1 := by linarith
  have hρ : 0 < ρ := div_pos hε (by positivity)
  have hmargin : δ < (α - 1) * (1 - ρ) - 2 := by
    dsimp [ρ, ε]
    field_simp
    nlinarith
  let B : ℝ := (α - 1) * (1 - ρ)
  have hmargin' : δ < B - 2 := by simpa [B] using hmargin
  have hinv : Filter.Tendsto (fun k : ℕ => 1 / (k : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hslope : Filter.Tendsto
      (fun k : ℕ => slope (fun t : ℝ => t ^ δ) 1 (1 + 1 / (k : ℝ)))
      Filter.atTop (nhds δ) := by
    have hd : HasDerivAt (fun t : ℝ => t ^ δ) δ 1 := by
      convert Real.hasDerivAt_rpow_const (x := 1) (p := δ) (Or.inl one_ne_zero) using 1
      all_goals simp
    have ht : Filter.Tendsto (fun k : ℕ => 1 + 1 / (k : ℝ)) Filter.atTop
        (nhdsWithin 1 ({1}ᶜ : Set ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using tendsto_const_nhds.add hinv
      · filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with k hk
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
        intro heq
        exact (one_div_ne_zero hkR) (by linarith)
    exact hd.tendsto_slope.comp ht
  have hrat : Filter.Tendsto
      (fun k : ℕ => (k : ℝ) * ((k : ℝ) * ((k : ℝ) + B) /
        ((k + 1 : ℕ) : ℝ)^2 - 1)) Filter.atTop (nhds (B - 2)) := by
    have hform : Filter.Tendsto
        (fun k : ℕ => ((B - 2) - 1 / (k : ℝ)) / (1 + 1 / (k : ℝ))^2)
        Filter.atTop (nhds (B - 2)) := by
      convert (tendsto_const_nhds.sub hinv).div
        ((tendsto_const_nhds.add hinv).pow 2) (show ((1 : ℝ) + 0) ^ 2 ≠ 0 by norm_num) using 1
      all_goals simp
    apply hform.congr'
    filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with k hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hkR, hkp1]
    ring
  let η : ℝ := (B - 2 - δ) / 3
  have hη : 0 < η := by dsimp [η]; linarith
  have hleft : ∀ᶠ k : ℕ in Filter.atTop,
      slope (fun t : ℝ => t ^ δ) 1 (1 + 1 / (k : ℝ)) < δ + η :=
    hslope.eventually_lt tendsto_const_nhds (by dsimp [η]; linarith)
  have hright : ∀ᶠ k : ℕ in Filter.atTop,
      B - 2 - η < (k : ℝ) * ((k : ℝ) * ((k : ℝ) + B) /
        ((k + 1 : ℕ) : ℝ)^2 - 1) :=
    tendsto_const_nhds.eventually_lt hrat (by dsimp [η]; linarith)
  rcases Filter.eventually_atTop.1
      (hleft.and (hright.and (Filter.eventually_gt_atTop (0 : ℕ)))) with ⟨K, hK⟩
  refine ⟨K, ρ, hρ, ?_⟩
  intro k hk
  rcases hK k hk with ⟨hs, hr, hkpos⟩
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hkpos
  have hkRpos : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hcoef : (1 + 1 / (k : ℝ)) ^ δ ≤
      (k : ℝ) * ((k : ℝ) + B) / ((k + 1 : ℕ) : ℝ)^2 := by
    have hsep : δ + η < B - 2 - η := by
      dsimp [η]
      linarith
    have hmain : slope (fun t : ℝ => t ^ δ) 1 (1 + 1 / (k : ℝ)) ≤
        (k : ℝ) * ((k : ℝ) * ((k : ℝ) + B) / ((k + 1 : ℕ) : ℝ)^2 - 1) := by
      exact (le_of_lt (hs.trans (hsep.trans hr)))
    rw [slope_def_field] at hmain
    norm_num [Nat.cast_add, Nat.cast_one] at hmain ⊢
    field_simp [hkR] at hmain ⊢
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hcoef
    (le_of_lt (Real.rpow_pos_of_pos hkRpos δ))
  have hbase : (k : ℝ) * (1 + 1 / (k : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
    norm_num [Nat.cast_add, Nat.cast_one]
    field_simp [hkR]
  simp only [Nat.ne_of_gt hkpos, Nat.succ_ne_zero]
  rw [mul_comm, ← Real.mul_rpow (le_of_lt hkRpos) (by positivity), hbase] at hmul
  exact hmul

/-- Corollary 3.5: polynomial scaling specialization. -/
theorem polynomial_scaling_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α δ : ℝ) (a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty) (hα : 3 < α)
    (hδ : 0 ≤ δ ∧ δ < α - 3)
    (hinc : (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * (k : ℝ) ^ δ / ((k : ℝ) + α - 1)) ∧
      ∀ k : ℕ, 0 < k →
        ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
        (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
          (1 / (k : ℝ)) • (x k - x (k - 1)) + (k : ℝ) ^ δ • ξ k = 0) :
    IsLittleOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
      (fun k => 1 / ((k + 1 : ℕ) : ℝ)^(2 + δ)) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ (2 * (1 + δ)) * ‖ξ k‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ (δ + 1) *
      (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) ∧
    Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) := by
  let β : ℕ → ℝ := fun k => if k = 0 then 1 else (k : ℝ) ^ δ
  have hβpos : ∀ k, 0 < β k := polynomial_beta_pos δ
  have hβgrowth : SatisfiesGrowthConditionPlus α β :=
    polynomial_rpow_growth_plus α δ hα hδ.1 hδ.2
  rcases hinc with ⟨hparams, hstep⟩
  have hparamsβ : ∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1) := by
    intro k hk
    simpa [β, Nat.ne_of_gt hk] using hparams k hk
  have hincβ : (∀ k, 0 < β k) ∧ (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1)) ∧ ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0 := by
    refine ⟨hβpos, hparamsβ, ?_⟩
    intro k hk
    convert hstep k hk using 1
    all_goals simp [β, Nat.ne_of_gt hk, one_div]
  have hα' : 3 / 2 < α := by linarith
  have hlittle := ipa_little_o_rate Φ α β a l x ξ hα' hΦ hΦlsc hminfinite hargmin
    hparamsβ hβgrowth hincβ
  have hvel := ipa_velocity_summability Φ α β a l x ξ hα' hΦ hΦlsc hminfinite hargmin
    (fun k _ => hβpos k) hβgrowth ⟨hparamsβ, hincβ.2.2⟩
  have hord : ∃ k₀ : ℕ, ∀ k : ℕ, k ≥ k₀ →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) /
        ((k + 1 : ℕ) : ℝ)^2 * β k := by
    rcases hβgrowth with ⟨K, ρ, hρ, hplus⟩
    refine ⟨K, ?_⟩
    intro k hk
    have hp := hplus k hk
    have hcoef : (k : ℝ) + (α - 1) * (1 - ρ) ≤ (k : ℝ) + α - 1 := by
      nlinarith
    have hfac : 0 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ)^2 * β k := by positivity
    have hm := mul_le_mul_of_nonneg_right hcoef hfac
    have hm' : (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) /
          ((k + 1 : ℕ) : ℝ)^2 * β k ≤
        (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k := by
      convert hm using 1 <;> ring
    exact hp.trans hm'
  have hrate := ipa_rate_under_growth Φ α β a l x ξ (by linarith : 1 ≤ α)
    hΦ hΦlsc hminfinite hargmin hparamsβ hord hincβ
  have hlittle' : IsLittleOAtTop
      (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))
      (fun k => 1 / ((k + 1 : ℕ) : ℝ)^(2 + δ)) := by
    convert hlittle using 1
    funext k
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    simp [β]
    have hpow2 : ((k + 1 : ℕ) : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt hk)
    have hpowδ : ((k + 1 : ℕ) : ℝ) ^ δ ≠ 0 :=
      (Real.rpow_pos_of_pos hk δ).ne'
    field_simp [hpow2, hpowδ]
    rw [← Real.rpow_natCast]
    simpa [Nat.cast_add, Nat.cast_one] using (Real.rpow_add hk 2 δ).symm
  have hxi : Summable (fun k : ℕ => (k : ℝ) ^ (2 * (1 + δ)) * ‖ξ k‖ ^ 2) := by
    apply Summable.congr hrate.2.1
    intro k
    by_cases hk : k = 0
    · rw [hk]
      simp only [Nat.cast_zero, β, ite_true]
      rw [Real.zero_rpow (by linarith [hδ.1] : 2 * (1 + δ) ≠ 0)]
      norm_num
    · have hkpos : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [show 2 * (1 + δ) = 2 + 2 * δ by ring, Real.rpow_add hkpos]
      simp only [β, if_neg hk]
      have hp : ((k : ℝ) ^ δ) ^ 2 = (k : ℝ) ^ (2 * δ) := by
        calc
          ((k : ℝ) ^ δ) ^ 2 = ((k : ℝ) ^ δ) ^ (2 : ℝ) :=
            (Real.rpow_natCast _ 2).symm
          _ = (k : ℝ) ^ (δ * 2) := (Real.rpow_mul hkpos.le δ 2).symm
          _ = (k : ℝ) ^ (2 * δ) := by ring
      rw [hp]
      rw [show (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ 2 by
        exact Real.rpow_natCast _ 2]
  have hvalue : Summable (fun k : ℕ => (k : ℝ) ^ (δ + 1) *
      (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) := by
    apply Summable.congr hvel.2.2
    intro k
    by_cases hk : k = 0
    · rw [hk]
      simp only [Nat.cast_zero, zero_mul, β, ite_true]
      rw [Real.zero_rpow (by linarith [hδ.1] : δ + 1 ≠ 0)]
      norm_num
    · have hkpos : 0 < (k : ℝ) := by positivity
      rw [Real.rpow_add hkpos]
      simp only [β, if_neg hk]
      rw [Real.rpow_one]
      ring
  exact ⟨hlittle', hxi, hvalue, hvel.1⟩
