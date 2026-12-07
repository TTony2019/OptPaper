import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.def_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.thm_2
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

/-! Local bridges for the extended-real subgradient formulation. -/

private theorem finite_value_of_extended_subgradient_local {H : Type*} [NormedAddCommGroup H]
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

private theorem ipa_gap_nonneg_local {H : Type*} (Φ : H → EReal)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    {y : H} (hyfinite : Φ y ≠ ⊤ ∧ Φ y ≠ ⊥) :
    0 ≤ EReal.toReal (Φ y) - EReal.toReal (ERealFunction.minimumValue Φ) := by
  have hle : ERealFunction.minimumValue Φ ≤ Φ y := by
    unfold ERealFunction.minimumValue
    exact csInf_le' ⟨y, rfl⟩
  have hreal := EReal.toReal_le_toReal hle hminfinite.2 hyfinite.1
  linarith

/-- Proposition 3.3: summability of velocities, accelerations, and values. -/
theorem ipa_velocity_summability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H) (hα : 3 / 2 < α)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hβpos : ∀ k : ℕ, 0 < k → 0 < β k) (hβ : SatisfiesGrowthConditionPlus α β)
    (hinc : (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1)) ∧ ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0) :
    Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ)^2 * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ) * β k *
      (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) := by
  rcases hβ with ⟨k₁, ρ, hρ, hplus⟩
  have hα1 : 1 ≤ α := by linarith
  let K : ℕ := max 1 k₁
  have hKone : 1 ≤ K := le_max_left _ _
  have hKβ : k₁ ≤ K := le_max_right _ _
  -- Theorem 3.1 uses a positive extension of the step sequence at index zero.
  let β' : ℕ → ℝ := fun k => if k = 0 then 1 else β k
  have hβeq (k : ℕ) (hk : 0 < k) : β' k = β k := by
    simp [β', Nat.ne_of_gt hk]
  have hβ'pos (k : ℕ) : 0 < β' k := by
    by_cases hk : k = 0
    · simp [β', hk]
    · rw [hβeq k (Nat.pos_of_ne_zero hk)]
      exact hβpos k (Nat.pos_of_ne_zero hk)
  have hord : ∃ k₀ : ℕ, ∀ k : ℕ, k ≥ k₀ →
      β' (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β' k := by
    refine ⟨K, ?_⟩
    intro k hk
    have hkpos : 0 < k := by omega
    rw [hβeq k hkpos, hβeq (k + 1) (Nat.succ_pos k)]
    have hp := hplus k (hKβ.trans hk)
    have hcoef : (k : ℝ) + (α - 1) * (1 - ρ) ≤ (k : ℝ) + α - 1 := by
      nlinarith
    have hfac : 0 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ)^2 * β k := by
      exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (hβpos k hkpos).le
    have hmul := mul_le_mul_of_nonneg_right hcoef hfac
    have hmul' : (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) /
        ((k + 1 : ℕ) : ℝ)^2 * β k ≤
        (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k := by
      convert hmul using 1 <;> ring
    exact le_trans hp hmul'
  have hparams k (hk : 0 < k) :
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
        l k = (k : ℝ) * β' k / ((k : ℝ) + α - 1) := by
    rw [hβeq k hk]
    exact hinc.1 k hk
  have hrate := ipa_rate_under_growth Φ α β' a l x ξ hα1 hΦ hΦlsc hminfinite hargmin
    hparams hord ⟨hβ'pos, hparams, fun k hk => by rw [hβeq k hk]; exact hinc.2 k hk⟩
  let gap : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  let Γ : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + α - 1) * β k - ((k + 1 : ℕ) : ℝ)^2 * β (k + 1)
  have hΓsum : Summable (fun k : ℕ => Γ k * gap (k + 1)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Γ, gap, hβeq _ (Nat.succ_pos _)] using (summable_nat_add_iff 1).mpr hrate.2.2
  have hfinite : ∀ k : ℕ, 0 < k → Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    intro k hk
    exact finite_value_of_extended_subgradient_local Φ hΦ ((hinc.2 k hk).1)
  have hgap : ∀ k : ℕ, 0 < k → 0 ≤ gap (k + 1) := by
    intro k hk
    exact ipa_gap_nonneg_local Φ hminfinite (hfinite k hk)
  have hΓlower : ∀ k : ℕ, K ≤ k → ρ * (α - 1) * (k : ℝ) * β k ≤ Γ k := by
    intro k hk
    have hp := hplus k (le_trans hKβ hk)
    have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
    have hp' : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) ≤
        (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) * β k := by
      have hp'' : β (k + 1) ≤
          ((k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) * β k) /
            ((k + 1 : ℕ) : ℝ)^2 := by
        convert hp using 1 <;> ring
      simpa [mul_comm] using (le_div_iff₀ hden).mp hp''
    dsimp [Γ]
    nlinarith
  have hconst : 0 < ρ * (α - 1) := mul_pos hρ (by linarith)
  have hthird : Summable (fun k : ℕ => (k : ℝ) * β k * gap (k + 1)) := by
    have hshift : Summable (fun i : ℕ => Γ (K + i) * gap (K + i + 1)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hΓsum
    have hmajor : Summable (fun i : ℕ =>
        (ρ * (α - 1))⁻¹ * (Γ (K + i) * gap (K + i + 1))) := hshift.mul_left _
    have hnonneg : ∀ i : ℕ, 0 ≤ (K + i : ℕ) * β (K + i) * gap (K + i + 1) := by
      intro i
      have hki : 0 < K + i := by omega
      exact mul_nonneg (mul_nonneg (by positivity) (hβpos _ hki).le) (hgap _ hki)
    have hle : ∀ i : ℕ, (K + i : ℕ) * β (K + i) * gap (K + i + 1) ≤
        (ρ * (α - 1))⁻¹ * (Γ (K + i) * gap (K + i + 1)) := by
      intro i
      have hg := hΓlower (K + i) (Nat.le_add_right _ _)
      have hgap' := hgap (K + i) (by omega)
      have hprod := mul_le_mul_of_nonneg_right hg hgap'
      have hrewrite : (K + i : ℕ) * β (K + i) * gap (K + i + 1) =
          (ρ * (α - 1))⁻¹ *
            ((ρ * (α - 1) * (K + i : ℕ) * β (K + i)) * gap (K + i + 1)) := by
        calc
          (K + i : ℕ) * β (K + i) * gap (K + i + 1) =
              1 * ((K + i : ℕ) * β (K + i) * gap (K + i + 1)) := by ring
          _ = ((ρ * (α - 1))⁻¹ * (ρ * (α - 1))) *
              ((K + i : ℕ) * β (K + i) * gap (K + i + 1)) := by
                rw [inv_mul_cancel₀ (ne_of_gt hconst)]
          _ = _ := by ring
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hconst.le)
    have htail := Summable.of_nonneg_of_le hnonneg hle hmajor
    apply (summable_nat_add_iff K).mp
    simpa [Nat.add_comm] using htail
  let w : ℕ → H := fun k => x k - x (k - 1)
  let E : ℕ → ℝ := fun k => (k : ℝ)^2 * (β k * gap k + ‖w k‖^2 / 2)
  let U : ℕ → ℝ := fun k => (k : ℝ) * ‖w k‖^2
  let Q : ℕ → ℝ := fun k => (k : ℝ)^2 * ‖w (k + 1) - w k‖^2
  let R : ℕ → ℝ := fun k => (α - 1) * ((k : ℝ) * β k * gap (k + 1))
  have hU (k : ℕ) : 0 ≤ U k := by dsimp [U]; positivity
  have hQ (k : ℕ) : 0 ≤ Q k := by dsimp [Q]; positivity
  have hRsum : Summable R := hthird.mul_left (α - 1)
  rcases exists_nat_gt ((1 / 2 : ℝ) / (α - 3 / 2)) with ⟨N, hN⟩
  let L : ℕ := max (max K 2) N
  have hLtwo : 2 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLK : K ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLN : N ≤ L := le_max_right _ _
  have hE (k : ℕ) (hk : L ≤ k) : 0 ≤ E k := by
    have hk₂ : 2 ≤ k := le_trans hLtwo hk
    have hgapk : 0 ≤ gap k := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hgap (k - 1) (by omega)
    dsimp [E]
    exact mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (hβpos k (by omega)).le hgapk) (by positivity))
  have hw (k : ℕ) : w (k + 1) = x (k + 1) - x k := by simp [w]
  have hd (k : ℕ) : w (k + 1) - w k = x (k + 1) - 2 • x k + x (k - 1) := by
    rw [hw]
    dsimp [w]
    module
  have hdescent (k : ℕ) (hk : L ≤ k) :
      E (k + 1) - E k + U k / 2 + Q k / 4 ≤ R k := by
    have hk₂ : 2 ≤ k := le_trans hLtwo hk
    have hkpos : 0 < k := by omega
    have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hfinite_k : Φ (x k) ≠ ⊤ ∧ Φ (x k) ≠ ⊥ := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hfinite (k - 1) (by omega)
    have hsub := (hinc.2 k hkpos).1 (x k)
    change Φ (x (k + 1)) + (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) ≤ Φ (x k) at hsub
    have hleft : Φ (x (k + 1)) + (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨(hfinite k hkpos).2, EReal.coe_ne_bot _⟩
    have hsubReal := EReal.toReal_le_toReal hsub hleft hfinite_k.1
    rw [EReal.toReal_add (hfinite k hkpos).1 (hfinite k hkpos).2
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _), EReal.toReal_coe] at hsubReal
    have hsub' : gap (k + 1) - gap k ≤ inner ℝ (ξ k) (w (k + 1)) := by
      rw [hw, show x (k + 1) - x k = -(x k - x (k + 1)) by module, inner_neg_right]
      dsimp [gap]
      linarith only [hsubReal]
    have hdisc := (hinc.2 k hkpos).2
    rw [← hd k, ← hw k] at hdisc
    change (w (k + 1) - w k) + ((α - 1) / (k : ℝ)) • w (k + 1) +
      ((1 : ℝ) / (k : ℝ)) • w k + β k • ξ k = 0 at hdisc
    have hinner := congrArg (fun u : H => inner ℝ u (w (k + 1))) hdisc
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_zero_left, real_inner_self_eq_norm_sq] at hinner
    have hinner' : (k : ℝ)^2 * inner ℝ (w (k + 1) - w k) (w (k + 1)) +
        ((α - 1) * (k : ℝ)) * ‖w (k + 1)‖^2 +
        (k : ℝ) * inner ℝ (w k) (w (k + 1)) +
        ((k : ℝ)^2 * β k) * inner ℝ (ξ k) (w (k + 1)) = 0 := by
      linear_combination (norm := (field_simp [hk0] <;> ring)) (k : ℝ)^2 * hinner
    have hnorm : 2 * inner ℝ (w (k + 1) - w k) (w (k + 1)) =
        ‖w (k + 1)‖^2 - ‖w k‖^2 + ‖w (k + 1) - w k‖^2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm (w (k + 1)) (w k)]
      ring
    have hcross : 2 * inner ℝ (w k) (w (k + 1)) =
        ‖w (k + 1)‖^2 + ‖w k‖^2 - ‖w (k + 1) - w k‖^2 := by
      have hs := hnorm
      simp only [inner_sub_left, real_inner_self_eq_norm_sq] at hs
      linarith only [hs]
    have hobj := mul_le_mul_of_nonneg_left hsub'
      (mul_nonneg (sq_nonneg (k : ℝ)) (hβpos k hkpos).le)
    have hΓk : 0 ≤ Γ k := by
      have hbound := hΓlower k (le_trans hLK hk)
      have hprod : 0 ≤ ρ * (α - 1) * (k : ℝ) * β k :=
        mul_nonneg (mul_nonneg hconst.le (by positivity)) (hβpos k hkpos).le
      exact hprod.trans hbound
    have hΓgap := mul_nonneg hΓk (hgap k hkpos)
    have hlarge : (1 / 2 : ℝ) ≤ (α - 3 / 2) * (k : ℝ) := by
      have hNk : (N : ℝ) ≤ k := by exact_mod_cast le_trans hLN hk
      have hdiv := (div_lt_iff₀ (sub_pos.mpr hα)).mp (hN.trans_le hNk)
      nlinarith only [hdiv]
    have hnext := mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg ‖w (k + 1)‖)
    have hac := mul_nonneg (mul_nonneg (show 0 ≤ (k : ℝ) by positivity)
      (sub_nonneg.mpr hkreal)) (sq_nonneg ‖w (k + 1) - w k‖)
    dsimp [E, U, Q, R]
    dsimp [Γ] at hΓgap
    simp only [Nat.cast_add, Nat.cast_one] at hΓgap ⊢
    linarith only [hinner', hobj, hΓgap, hnext, hac,
      congrArg (fun y : ℝ => (k : ℝ)^2 / 2 * y) hnorm,
      congrArg (fun y : ℝ => (k : ℝ) / 2 * y) hcross]
  have hpartial (n : ℕ) :
      (∑ i ∈ Finset.range n, (U (L + i) / 2 + Q (L + i) / 4)) + E (L + n) ≤
        E L + ∑ i ∈ Finset.range n, R (L + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.add_assoc]
      have hs := hdescent (L + n) (Nat.le_add_right _ _)
      linarith only [ih, hs]
  have hRtail : Summable (fun i : ℕ => R (L + i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff L).mpr hRsum
  have hRnonneg (i : ℕ) : 0 ≤ R (L + i) := by
    have hi : 0 < L + i := by omega
    dsimp [R]
    exact mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (by positivity) (hβpos _ hi).le) (hgap _ hi))
  have hLoss : Summable (fun i : ℕ => U (L + i) / 2 + Q (L + i) / 4) := by
    apply summable_of_sum_range_le (c := E L + ∑' i : ℕ, R (L + i))
      (fun i => add_nonneg (by linarith [hU (L + i)])
      (by linarith [hQ (L + i)]))
    intro n
    have hRbound := hRtail.sum_le_tsum (Finset.range n) (fun i _ => hRnonneg i)
    linarith only [hpartial n, hE (L + n) (Nat.le_add_right _ _), hRbound]
  have hUs : Summable U := by
    apply (summable_nat_add_iff L).mp
    have hbound : Summable (fun i : ℕ => 2 * (U (L + i) / 2 + Q (L + i) / 4)) :=
      hLoss.mul_left 2
    have hs := Summable.of_nonneg_of_le (fun i => hU (L + i))
      (fun i => by linarith only [hQ (L + i)]) hbound
    simpa [Nat.add_comm] using hs
  have hQs : Summable Q := by
    apply (summable_nat_add_iff L).mp
    have hbound : Summable (fun i : ℕ => 4 * (U (L + i) / 2 + Q (L + i) / 4)) :=
      hLoss.mul_left 4
    have hs := Summable.of_nonneg_of_le (fun i => hQ (L + i))
      (fun i => by linarith only [hU (L + i)]) hbound
    simpa [Nat.add_comm] using hs
  exact ⟨by simpa only [U, w] using hUs, by simpa only [Q, hd] using hQs,
    by simpa only [gap] using hthird⟩
