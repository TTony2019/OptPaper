import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_3
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_4
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

/-! Small bridges between the extended-real formulation of the inclusion and
the real-valued energy used below. -/

private theorem finite_value_of_extended_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    {y ξ : H} (hξ : ξ ∈ extendedConvexSubdifferential Φ hΦ y) :
    Φ y ≠ ⊤ ∧ Φ y ≠ ⊥ := by
  constructor
  · rcases hΦ.1.2 with ⟨u, hu⟩
    rw [ERealFunction.mem_dom_iff] at hu
    intro hy
    have hsub := hξ u
    change Φ u ≥ Φ y + (inner ℝ ξ (u - y) : EReal) at hsub
    rw [hy] at hsub
    simp at hsub
    exact hu.ne hsub
  · exact hΦ.1.1 y

private theorem ipa_gap_nonneg {H : Type*} (Φ : H → EReal)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    {y : H} (hyfinite : Φ y ≠ ⊤ ∧ Φ y ≠ ⊥) :
    0 ≤ EReal.toReal (Φ y) - EReal.toReal (ERealFunction.minimumValue Φ) := by
  have hle : ERealFunction.minimumValue Φ ≤ Φ y := by
    unfold ERealFunction.minimumValue
    exact csInf_le' ⟨y, rfl⟩
  have hreal := EReal.toReal_le_toReal hle hminfinite.2 hyfinite.1
  linarith

private theorem ereal_subgradient_toReal {A B : EReal} {r : ℝ}
    (hA : A ≠ ⊤ ∧ A ≠ ⊥) (hB : B ≠ ⊤ ∧ B ≠ ⊥)
    (h : B + (r : EReal) ≤ A) : r ≤ EReal.toReal A - EReal.toReal B := by
  have hleftbot : B + (r : EReal) ≠ ⊥ := by
    exact EReal.add_ne_bot_iff.mpr ⟨hB.2, EReal.coe_ne_bot r⟩
  have hreal := EReal.toReal_le_toReal h hleftbot hA.1
  rw [EReal.toReal_add hB.1 hB.2 (EReal.coe_ne_top r) (EReal.coe_ne_bot r),
    show EReal.toReal (r : EReal) = r by simp] at hreal
  linarith

/-- Theorem 3.1: rate and energy summability under `(H_β)`. -/
theorem ipa_rate_under_growth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H) (hα : 1 ≤ α)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (_hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (_hparams : ∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1))
    (hβ : ∃ k₁ : ℕ, ∀ k : ℕ, k ≥ k₁ →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k)
    (hinc : (∀ k, 0 < β k) ∧ (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1)) ∧ ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0) :
    IsBigOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) ∧
    Summable (fun k : ℕ => (k : ℝ)^2 * β k ^ 2 * ‖ξ k‖ ^ 2) ∧
    Summable (fun k : ℕ => ((k : ℝ) * ((k : ℝ) + α - 1) * β k -
      ((k + 1 : ℕ) : ℝ)^2 * β (k + 1)) *
        (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) := by
  rcases hinc with ⟨hβpos, hparamInc, hstep⟩
  rcases hβ with ⟨k₁, hk₁⟩
  rcases hargmin with ⟨z, hz⟩
  rw [ERealFunction.mem_argmin_iff_eq_sInf] at hz
  change Φ z = ERealFunction.minimumValue Φ at hz
  have hfinite : ∀ k : ℕ, 0 < k → Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    intro k hk
    exact finite_value_of_extended_subgradient Φ hΦ ((hstep k hk).1)
  have hgap_nonneg : ∀ k : ℕ, 0 < k →
      0 ≤ EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ) := by
    intro k hk
    exact ipa_gap_nonneg Φ hminfinite (hfinite k hk)
  let gap : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  let v : ℕ → H := fun j =>
    (α - 1) • (x j - z) + ((j : ℝ) - 1) • (x j - x (j - 1))
  let E : ℕ → ℝ := fun j =>
    (j : ℝ)^2 * β j * gap j + (1 / 2 : ℝ) * ‖v j‖^2
  let xiLoss : ℕ → ℝ := fun k => (k : ℝ)^2 * β k^2 * ‖ξ k‖^2
  let Γ : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + α - 1) * β k - ((k + 1 : ℕ) : ℝ)^2 * β (k + 1)
  have hvel : ∀ k : ℕ, 0 < k →
      v (k + 1) - v k = -((k : ℝ) * β k) • ξ k := by
    intro k hk
    have hdisc := (hstep k hk).2
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hscaled := congrArg (fun q : H => (k : ℝ) • q) hdisc
    have hαact (u : H) : (k : ℝ) • (((α - 1) / k) • u) = (α - 1) • u := by
      rw [smul_smul]
      congr 1
      field_simp
    have honeact (u : H) : (k : ℝ) • ((1 / (k : ℝ)) • u) = u := by
      rw [smul_smul]
      simp [hk0]
    change (k : ℝ) •
      ((x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / (k : ℝ)) •
        (x (k + 1) - x k) + (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k) =
      (k : ℝ) • 0 at hscaled
    simp only [smul_add, smul_sub, smul_smul, smul_zero, hαact, honeact] at hscaled
    dsimp [v]
    norm_num [Nat.cast_add, Nat.cast_one]
    apply (eq_neg_iff_add_eq_zero).2
    convert hscaled using 1; module
  let K : ℕ := max 2 k₁
  have hKtwo : 2 ≤ K := le_max_left _ _
  have hKβ : k₁ ≤ K := le_max_right _ _
  have hgap_tail : ∀ j : ℕ, K ≤ j → 0 ≤ gap j := by
    intro j hj
    have hjtwo : 2 ≤ j := le_trans hKtwo hj
    have hjpos : 0 < j - 1 := by omega
    have hjform : j = (j - 1) + 1 := by omega
    dsimp [gap]
    rw [hjform]
    exact hgap_nonneg (j - 1) hjpos
  have hE_nonneg : ∀ j : ℕ, K ≤ j → 0 ≤ E j := by
    intro j hj
    dsimp [E]
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (hβpos j)))
        (hgap_tail j hj)
    · positivity
  have hΓ_nonneg : ∀ k : ℕ, K ≤ k → 0 ≤ Γ k := by
    intro k hk
    have hkβ : k₁ ≤ k := le_trans hKβ hk
    have hgrowth := hk₁ k hkβ
    have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
    have hgrowth' : β (k + 1) ≤
        ((k : ℝ) * ((k : ℝ) + α - 1) * β k) / ((k + 1 : ℕ) : ℝ)^2 := by
      convert hgrowth using 1; ring
    have hmul := (le_div_iff₀ hden).mp hgrowth'
    dsimp [Γ]
    nlinarith
  have hxi_nonneg : ∀ k : ℕ, 0 ≤ xiLoss k / 2 := by
    intro k
    dsimp [xiLoss]
    positivity
  have hsubz : ∀ k : ℕ, 0 < k →
      inner ℝ (ξ k) (z - x (k + 1)) ≤ - gap (k + 1) := by
    intro k hk
    have hsub := (hstep k hk).1 z
    change Φ z ≥ Φ (x (k + 1)) + (inner ℝ (ξ k) (z - x (k + 1)) : EReal) at hsub
    have hzfinite : Φ z ≠ ⊤ ∧ Φ z ≠ ⊥ := by
      rw [hz]
      exact hminfinite
    have hreal := ereal_subgradient_toReal hzfinite (hfinite k hk) hsub
    dsimp [gap]
    rw [hz] at hreal
    linarith
  have hsubx : ∀ k : ℕ, 1 < k →
      inner ℝ (ξ k) (x k - x (k + 1)) ≤ gap k - gap (k + 1) := by
    intro k hk
    have hk' : 0 < k - 1 := by omega
    have hkform : k = (k - 1) + 1 := by omega
    have hsub := (hstep k (by omega)).1 (x k)
    change Φ (x k) ≥ Φ (x (k + 1)) +
      (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) at hsub
    have hreal := ereal_subgradient_toReal (by rw [hkform]; exact hfinite (k - 1) hk')
      (hfinite k (by omega)) hsub
    dsimp [gap]
    convert hreal using 1; ring
  have hnorm (k : ℕ) :
      (1 / 2 : ℝ) * ‖v (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖v k‖ ^ 2 =
        inner ℝ (v (k + 1) - v k) (v (k + 1)) -
          (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (v k) (v (k + 1))]
    ring
  have hloss : ∀ k : ℕ, 0 < k → ‖v (k + 1) - v k‖ ^ 2 = xiLoss k := by
    intro k hk
    rw [hvel k hk]
    simp only [norm_smul, norm_neg, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    dsimp [xiLoss]
    ring
  have hinner : ∀ k : ℕ, K ≤ k →
      inner ℝ (v (k + 1) - v k) (v (k + 1)) ≤
        -((α - 1) * (k : ℝ) * β k) * gap (k + 1) +
          ((k : ℝ)^2 * β k) * (gap k - gap (k + 1)) := by
    intro k hk
    have hk2 : 2 ≤ k := le_trans hKtwo hk
    have hkpos : 0 < k := by omega
    have hkgt : 1 < k := by omega
    have hvnext : v (k + 1) =
        (α - 1) • (x (k + 1) - z) + (k : ℝ) • (x (k + 1) - x k) := by
      dsimp [v]
      norm_num [Nat.cast_add, Nat.cast_one]
    have hc1 : 0 ≤ (α - 1) * (k : ℝ) * β k := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) (by exact_mod_cast (le_of_lt hkpos)))
        (le_of_lt (hβpos k))
    have hc2 : 0 ≤ (k : ℝ)^2 * β k :=
      mul_nonneg (sq_nonneg _) (le_of_lt (hβpos k))
    have hs1 := mul_le_mul_of_nonneg_left (hsubz k hkpos) hc1
    have hs2 := mul_le_mul_of_nonneg_left (hsubx k hkgt) hc2
    rw [hvel k hkpos, hvnext]
    have heq :
        inner ℝ (-((k : ℝ) * β k) • ξ k)
            ((α - 1) • (x (k + 1) - z) + (k : ℝ) • (x (k + 1) - x k)) =
          ((α - 1) * (k : ℝ) * β k) * inner ℝ (ξ k) (z - x (k + 1)) +
            ((k : ℝ)^2 * β k) * inner ℝ (ξ k) (x k - x (k + 1)) := by
      have h1 : inner ℝ (ξ k) (x (k + 1) - z) =
          - inner ℝ (ξ k) (z - x (k + 1)) := by
        rw [show x (k + 1) - z = -(z - x (k + 1)) by module, inner_neg_right]
      have h2 : inner ℝ (ξ k) (x (k + 1) - x k) =
          - inner ℝ (ξ k) (x k - x (k + 1)) := by
        rw [show x (k + 1) - x k = -(x k - x (k + 1)) by module, inner_neg_right]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, map_neg,
        starRingEnd_apply, star_trivial, h1, h2]
      ring
    rw [heq]
    nlinarith
  have hdescent : ∀ k : ℕ, K ≤ k →
      E (k + 1) - E k + xiLoss k / 2 + Γ k * gap (k + 1) ≤ 0 := by
    intro k hk
    have hkpos : 0 < k := by omega
    have hEexpand : E (k + 1) - E k =
        (((k + 1 : ℕ) : ℝ)^2 * β (k + 1) - (k : ℝ)^2 * β k) * gap (k + 1) +
          (k : ℝ)^2 * β k * (gap (k + 1) - gap k) +
          ((1 / 2 : ℝ) * ‖v (k + 1)‖^2 - (1 / 2 : ℝ) * ‖v k‖^2) := by
      dsimp [E]
      ring
    rw [hEexpand, hnorm k, hloss k hkpos]
    have hi := hinner k hk
    dsimp [Γ]
    nlinarith
  have hsumE : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (E (K + i) - E (K + i + 1))) = E K - E (K + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hnat : K + N + 1 = K + (N + 1) := by omega
      rw [hnat]
      ring
  have htel : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (xiLoss (K + i) / 2 + Γ (K + i) * gap (K + i + 1)) ≤ E K := by
    intro N
    have hpoint : ∀ i ∈ Finset.range N,
        xiLoss (K + i) / 2 + Γ (K + i) * gap (K + i + 1) ≤
          E (K + i) - E (K + i + 1) := by
      intro i hi
      have hd := hdescent (K + i) (Nat.le_add_right _ _)
      linarith
    calc
      ∑ i ∈ Finset.range N, (xiLoss (K + i) / 2 + Γ (K + i) * gap (K + i + 1)) ≤
          ∑ i ∈ Finset.range N, (E (K + i) - E (K + i + 1)) := Finset.sum_le_sum hpoint
      _ = E K - E (K + N) := hsumE N
      _ ≤ E K := by linarith [hE_nonneg (K + N) (Nat.le_add_right _ _)]
  have hxiSum : ∀ N : ℕ, ∑ i ∈ Finset.range N, xiLoss (K + i) / 2 ≤ E K := by
    intro N
    have hγsum : 0 ≤ ∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1) := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hΓ_nonneg _ (Nat.le_add_right _ _))
        (hgap_tail _ (by omega))
    have hboth : (∑ i ∈ Finset.range N, xiLoss (K + i) / 2) +
        (∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1)) ≤ E K := by
      simpa only [Finset.sum_add_distrib] using htel N
    linarith
  have hgammaSum : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1) ≤ E K := by
    intro N
    have hξsum : 0 ≤ ∑ i ∈ Finset.range N, xiLoss (K + i) / 2 := by
      apply Finset.sum_nonneg
      intro i hi
      exact hxi_nonneg _
    have hboth : (∑ i ∈ Finset.range N, xiLoss (K + i) / 2) +
        (∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1)) ≤ E K := by
      simpa only [Finset.sum_add_distrib] using htel N
    linarith
  have hxiSummable : Summable xiLoss := by
    have hs : Summable (fun i : ℕ => xiLoss (K + i) / 2) :=
      summable_of_sum_range_le (fun i => hxi_nonneg _) hxiSum
    have hs' : Summable (fun i : ℕ => xiLoss (K + i)) := by
      convert hs.mul_left 2 using 1; ring_nf
    apply (summable_nat_add_iff K).mp
    simpa [Nat.add_comm] using hs'
  have hgammaSummable : Summable (fun k : ℕ => Γ k * gap (k + 1)) := by
    have hnonneg : ∀ i : ℕ, 0 ≤ Γ (K + i) * gap (K + i + 1) := by
      intro i
      exact mul_nonneg (hΓ_nonneg _ (Nat.le_add_right _ _)) (hgap_tail _ (by omega))
    have hs : Summable (fun i : ℕ => Γ (K + i) * gap (K + i + 1)) :=
      summable_of_sum_range_le hnonneg hgammaSum
    apply (summable_nat_add_iff K).mp
    simpa [Nat.add_comm] using hs
  have hmonoSum : ∀ N : ℕ, E (K + N) ≤ E K := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hd := hdescent (K + N) (Nat.le_add_right _ _)
      have hξ : 0 ≤ xiLoss (K + N) / 2 := hxi_nonneg _
      have hγ : 0 ≤ Γ (K + N) * gap (K + N + 1) :=
        mul_nonneg (hΓ_nonneg _ (Nat.le_add_right _ _)) (hgap_tail _ (by omega))
      have hstepmono : E (K + N + 1) ≤ E (K + N) := by linarith
      simpa [Nat.add_assoc] using le_trans hstepmono ih
  have hEbound : ∀ j : ℕ, K ≤ j → E j ≤ E K := by
    intro j hj
    have hj' : K + (j - K) = j := Nat.add_sub_of_le hj
    rw [← hj']
    exact hmonoSum (j - K)
  have hBigO : IsBigOAtTop (fun k => gap (k + 1))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
    unfold IsBigOAtTop
    have hweightpos : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) := by
      intro k
      apply mul_pos (sq_pos_of_pos ?_) (hβpos _)
      exact_mod_cast Nat.succ_pos k
    refine ⟨fun k => one_div_pos.mpr (hweightpos k), ?_⟩
    let C : ℝ := max (E K) 1
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C, hCpos, K, ?_⟩
    intro k hk
    have hgap : 0 ≤ gap (k + 1) := hgap_tail _ (by omega)
    rw [abs_of_nonneg hgap]
    have henergy : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ E (k + 1) := by
      dsimp [E]
      nlinarith [sq_nonneg ‖v (k + 1)‖]
    have hbound : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ C := by
      exact le_trans henergy (le_trans (hEbound _ (by omega)) (le_max_left _ _))
    have hbound' : gap (k + 1) * (((k + 1 : ℕ) : ℝ)^2 * β (k + 1)) ≤ C := by
      rw [mul_comm]
      exact hbound
    have hdiv := (le_div_iff₀ (hweightpos k)).mpr hbound'
    simpa [div_eq_mul_inv] using hdiv
  refine ⟨?_, ?_, ?_⟩
  · simpa [gap] using hBigO
  · simpa [xiLoss] using hxiSummable
  · simpa [Γ, gap] using hgammaSummable
