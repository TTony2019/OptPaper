import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.algo_4
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_5
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_4
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

/-! Extended-real bridges for the theta energy proof. -/

private theorem finite_value_of_extended_subgradient_theta {H : Type*} [NormedAddCommGroup H]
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

private theorem ipa_gap_nonneg_theta {H : Type*} (Φ : H → EReal)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    {y : H} (hyfinite : Φ y ≠ ⊤ ∧ Φ y ≠ ⊥) :
    0 ≤ EReal.toReal (Φ y) - EReal.toReal (ERealFunction.minimumValue Φ) := by
  have hle : ERealFunction.minimumValue Φ ≤ Φ y := by
    unfold ERealFunction.minimumValue
    exact csInf_le' ⟨y, rfl⟩
  have hreal := EReal.toReal_le_toReal hle hminfinite.2 hyfinite.1
  linarith

private theorem ereal_subgradient_toReal_theta {A B : EReal} {r : ℝ}
    (hA : A ≠ ⊤ ∧ A ≠ ⊥) (hB : B ≠ ⊤ ∧ B ≠ ⊥)
    (h : B + (r : EReal) ≤ A) : r ≤ EReal.toReal A - EReal.toReal B := by
  have hleftbot : B + (r : EReal) ≠ ⊥ := by
    exact EReal.add_ne_bot_iff.mpr ⟨hB.2, EReal.coe_ne_bot r⟩
  have hreal := EReal.toReal_le_toReal h hleftbot hA.1
  rw [EReal.toReal_add hB.1 hB.2 (EReal.coe_ne_top r) (EReal.coe_ne_bot r),
    show EReal.toReal (r : EReal) = r by simp] at hreal
  linarith

/-- Theorem 7.1: rate for the theta-parametrized IPA. -/
theorem theta_ipa_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α θ : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H) (hα : 1 ≤ α)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - θ) / ((k : ℝ) + α - θ) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - θ))
    (hIPA : ∀ k : ℕ, 0 < k → (k : ℝ) + α - θ ≠ 0 ∧ 0 < a k ∧ 0 < l k)
    (k₁ : ℕ)
    (hβ : ∀ k : ℕ, 0 < k → k₁ ≤ k →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - θ) /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * β k)
    (hstep : ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (k : ℝ) • (x (k + 1) - 2 • x k + x (k - 1)) + (α - θ) • (x (k + 1) - x k) +
        θ • (x k - x (k - 1)) + (k : ℝ) • (β k • ξ k) = 0) :
    IsBigOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) ∧
    Summable (fun k : ℕ => (k : ℝ)^2 * β k ^ 2 * ‖ξ k‖ ^ 2) ∧
    Summable (fun k : ℕ => ((k : ℝ) * ((k : ℝ) + α - θ) * β k -
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) * β (k + 1)) *
        (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) ∧
    (∀ k : ℕ, 0 < k → k₁ ≤ k →
      0 ≤ (k : ℝ) * ((k : ℝ) + α - θ) * β k -
        ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) * β (k + 1)) := by
  have hθlt : θ < 1 := by
    by_contra! hθ
    have hkfloor : 1 ≤ ⌊θ⌋₊ := Nat.le_floor (by exact_mod_cast hθ)
    have hden : 0 < (⌊θ⌋₊ : ℝ) + α - θ := by
      linarith [Nat.lt_floor_add_one θ]
    have hn : (⌊θ⌋₊ : ℝ) - θ ≤ 0 := sub_nonpos.mpr (Nat.floor_le (by linarith))
    have ha := (hIPA ⌊θ⌋₊ hkfloor).2.1
    rw [(hparams ⌊θ⌋₊ hkfloor).1] at ha
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn hden.le)) ha
  have hβpos (k : ℕ) (hk : 0 < k) : 0 < β k := by
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    have hkreal : 0 < (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < (k : ℝ) + α - θ := by linarith
    have hl := (hIPA k hk).2.2
    rw [(hparams k hk).2] at hl
    exact (mul_pos_iff_of_pos_left hkreal).mp ((div_pos_iff_of_pos_right hden).mp hl)
  rcases hargmin with ⟨z, hz⟩
  rw [ERealFunction.mem_argmin_iff_eq_sInf] at hz
  change Φ z = ERealFunction.minimumValue Φ at hz
  have hfinite : ∀ k : ℕ, 0 < k → Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    intro k hk
    exact finite_value_of_extended_subgradient_theta Φ hΦ ((hstep k hk).1)
  have hgap_nonneg : ∀ k : ℕ, 0 < k →
      0 ≤ EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ) := by
    intro k hk
    exact ipa_gap_nonneg_theta Φ hminfinite (hfinite k hk)
  let gap : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  let v : ℕ → H := fun j =>
    (α - 1) • (x j - z) + ((j : ℝ) - θ) • (x j - x (j - 1))
  let W : ℕ → ℝ := fun j => (j : ℝ) * ((j : ℝ) + 1 - θ) * β j
  let E : ℕ → ℝ := fun j => W j * gap j + (1 / 2 : ℝ) * ‖v j‖^2
  let xiLoss : ℕ → ℝ := fun k => (k : ℝ)^2 * β k^2 * ‖ξ k‖^2
  let Γ : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + α - θ) * β k -
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) * β (k + 1)
  have hvel : ∀ k : ℕ, 0 < k →
      v (k + 1) - v k = -((k : ℝ) * β k) • ξ k := by
    intro k hk
    have hdisc := (hstep k hk).2
    dsimp [v]
    norm_num [Nat.cast_add, Nat.cast_one]
    apply (eq_neg_iff_add_eq_zero).2
    convert hdisc using 1 ; module
  let K : ℕ := max 2 k₁
  have hKtwo : 2 ≤ K := le_max_left _ _
  have hKβ : k₁ ≤ K := le_max_right _ _
  have hweight (k : ℕ) : 0 ≤ (k : ℝ) + 1 - θ := by
    have hkreal : 0 ≤ (k : ℝ) := by positivity
    linarith
  have hgap_tail : ∀ j : ℕ, K ≤ j → 0 ≤ gap j := by
    intro j hj
    have hjtwo : 2 ≤ j := hKtwo.trans hj
    have hjpos : 0 < j - 1 := by omega
    have hjform : j = (j - 1) + 1 := by omega
    dsimp [gap]
    rw [hjform]
    exact hgap_nonneg (j - 1) hjpos
  have hE_nonneg : ∀ j : ℕ, K ≤ j → 0 ≤ E j := by
    intro j hj
    dsimp [E, W]
    apply add_nonneg
    · apply mul_nonneg
      · exact mul_nonneg (mul_nonneg (by exact_mod_cast (Nat.zero_le j)) (hweight j))
          (le_of_lt (hβpos j (by omega)))
      · exact hgap_tail j hj
    · positivity
  have hΓ_growth : ∀ k : ℕ, 0 < k → k₁ ≤ k → 0 ≤ Γ k := by
    intro k hkpos hk
    have hden : 0 < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) := by
      apply mul_pos (by positivity)
      have hkreal : 0 ≤ (k : ℝ) := by positivity
      push_cast
      linarith
    have hgrowth := hβ k hkpos hk
    have hgrowth' : β (k + 1) ≤
        ((k : ℝ) * ((k : ℝ) + α - θ) * β k) /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) := by
      convert hgrowth using 1 ; ring
    have hmul := (le_div_iff₀ hden).mp hgrowth'
    dsimp [Γ]
    nlinarith
  have hΓ_nonneg (k : ℕ) (hk : K ≤ k) : 0 ≤ Γ k :=
    hΓ_growth k (by omega) (hKβ.trans hk)
  have hxi_nonneg : ∀ k : ℕ, 0 ≤ xiLoss k / 2 := by
    intro k
    dsimp [xiLoss]
    positivity
  have hsubz : ∀ k : ℕ, 0 < k →
      inner ℝ (ξ k) (z - x (k + 1)) ≤ - gap (k + 1) := by
    intro k hk
    have hsub := (hstep k hk).1 z
    change Φ z ≥ Φ (x (k + 1)) + (inner ℝ (ξ k) (z - x (k + 1)) : EReal) at hsub
    have hzfinite : Φ z ≠ ⊤ ∧ Φ z ≠ ⊥ := by rw [hz]; exact hminfinite
    have hreal := ereal_subgradient_toReal_theta hzfinite (hfinite k hk) hsub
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
    have hreal := ereal_subgradient_toReal_theta (by rw [hkform]; exact hfinite (k - 1) hk')
      (hfinite k (by omega)) hsub
    dsimp [gap]
    convert hreal using 1 ; ring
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
          ((k : ℝ) * ((k : ℝ) + 1 - θ) * β k) * (gap k - gap (k + 1)) := by
    intro k hk
    have hkpos : 0 < k := by omega
    have hkgt : 1 < k := by omega
    have hvnext : v (k + 1) =
        (α - 1) • (x (k + 1) - z) + ((k : ℝ) + 1 - θ) • (x (k + 1) - x k) := by
      dsimp [v]
      norm_num [Nat.cast_add, Nat.cast_one]
    have hc1 : 0 ≤ (α - 1) * (k : ℝ) * β k := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) (by exact_mod_cast (le_of_lt hkpos)))
        (le_of_lt (hβpos k hkpos))
    have hc2 : 0 ≤ (k : ℝ) * ((k : ℝ) + 1 - θ) * β k := by
      exact mul_nonneg (mul_nonneg (by exact_mod_cast (Nat.zero_le k)) (hweight k))
        (le_of_lt (hβpos k hkpos))
    have hs1 := mul_le_mul_of_nonneg_left (hsubz k hkpos) hc1
    have hs2 := mul_le_mul_of_nonneg_left (hsubx k hkgt) hc2
    rw [hvel k hkpos, hvnext]
    have heq :
        inner ℝ (-((k : ℝ) * β k) • ξ k)
            ((α - 1) • (x (k + 1) - z) + ((k : ℝ) + 1 - θ) • (x (k + 1) - x k)) =
          ((α - 1) * (k : ℝ) * β k) * inner ℝ (ξ k) (z - x (k + 1)) +
            ((k : ℝ) * ((k : ℝ) + 1 - θ) * β k) *
              inner ℝ (ξ k) (x k - x (k + 1)) := by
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
        (W (k + 1) - W k) * gap (k + 1) + W k * (gap (k + 1) - gap k) +
          ((1 / 2 : ℝ) * ‖v (k + 1)‖^2 - (1 / 2 : ℝ) * ‖v k‖^2) := by
      dsimp [E]
      ring
    rw [hEexpand, hnorm k, hloss k hkpos]
    have hi := hinner k hk
    dsimp [W, Γ]
    norm_num [Nat.cast_add, Nat.cast_one]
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
      exact mul_nonneg (hΓ_nonneg _ (Nat.le_add_right _ _)) (hgap_tail _ (by omega))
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
      convert hs.mul_left 2 using 1 ; ring_nf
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
      apply mul_pos (sq_pos_of_pos ?_) (hβpos _ (Nat.succ_pos k))
      exact_mod_cast Nat.succ_pos k
    refine ⟨fun k => one_div_pos.mpr (hweightpos k), ?_⟩
    let C : ℝ := max (E K) 1
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨C, hCpos, K, ?_⟩
    intro k hk
    have hgap : 0 ≤ gap (k + 1) := hgap_tail _ (by omega)
    rw [abs_of_nonneg hgap]
    have hcompare : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) ≤ W (k + 1) := by
      have hj : 0 ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left
        (show ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 - θ by linarith) hj
      dsimp [W]
      simpa only [pow_two] using mul_le_mul_of_nonneg_right h (hβpos _ (Nat.succ_pos k)).le
    have henergy : W (k + 1) * gap (k + 1) ≤ E (k + 1) := by
      dsimp [E]
      nlinarith [sq_nonneg ‖v (k + 1)‖]
    have hbound : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ C :=
      (mul_le_mul_of_nonneg_right hcompare hgap).trans
        (henergy.trans ((hEbound _ (by omega)).trans (le_max_left _ _)))
    have hbound' : gap (k + 1) * (((k + 1 : ℕ) : ℝ)^2 * β (k + 1)) ≤ C := by
      rw [mul_comm]
      exact hbound
    have hdiv := (le_div_iff₀ (hweightpos k)).mpr hbound'
    simpa [div_eq_mul_inv] using hdiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [gap] using hBigO
  · simpa [xiLoss] using hxiSummable
  · simpa [Γ, gap] using hgammaSummable
  · exact hΓ_growth
