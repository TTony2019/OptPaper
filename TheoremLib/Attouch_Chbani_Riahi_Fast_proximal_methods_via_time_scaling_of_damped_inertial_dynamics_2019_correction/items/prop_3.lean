import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.def_2
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.thm_6
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

open scoped BigOperators

set_option maxHeartbeats 1000000

/-- Proposition 7.3: theta-scheme velocity summability. -/
theorem theta_ipa_velocity_summability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α θ : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H) (hα : 1 + θ / 2 < α)
    (hαbase : 1 < α)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hβ : SatisfiesThetaGrowthConditionPlus α θ β)
    (hparams : ∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - θ) / ((k : ℝ) + α - θ) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - θ))
    (hIPA : ∀ k : ℕ, 0 < k → (k : ℝ) + α - θ ≠ 0 ∧ 0 < a k ∧ 0 < l k)
    (hstep : ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (k : ℝ) • (x (k + 1) - 2 • x k + x (k - 1)) + (α - θ) • (x (k + 1) - x k) +
        θ • (x k - x (k - 1)) + (k : ℝ) • (β k • ξ k) = 0) :
    Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ)^2 * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ) * β k *
      (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) := by
  rcases hβ with ⟨k₁, ρ, hρ, hplus⟩
  have hα1 : 1 ≤ α := le_of_lt hαbase
  have hθlt : θ < 1 := by
    by_contra! hθ
    have hk : 1 ≤ ⌊θ⌋₊ := Nat.le_floor (by exact_mod_cast hθ)
    have hden : 0 < (⌊θ⌋₊ : ℝ) + α - θ := by
      linarith [Nat.lt_floor_add_one θ]
    have hn : (⌊θ⌋₊ : ℝ) - θ ≤ 0 := sub_nonpos.mpr (Nat.floor_le (by linarith))
    have ha := (hIPA ⌊θ⌋₊ hk).2.1
    rw [(hparams ⌊θ⌋₊ hk).1] at ha
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn hden.le)) ha
  have hβpos (k : ℕ) (hk : 0 < k) : 0 < β k := by
    have hkreal : 0 < (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < (k : ℝ) + α - θ := by linarith
    have hl := (hIPA k hk).2.2
    rw [(hparams k hk).2] at hl
    exact (mul_pos_iff_of_pos_left hkreal).mp ((div_pos_iff_of_pos_right hden).mp hl)
  have hord : ∀ k : ℕ, 0 < k → k₁ ≤ k →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - θ) /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * β k := by
    intro k hk hk₁
    have hp := hplus k hk₁
    have hden : 0 < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) := by
      apply mul_pos
      · exact_mod_cast Nat.succ_pos k
      · norm_num [Nat.cast_add, Nat.cast_one]
        have hkreal : 0 ≤ (k : ℝ) := by positivity
        linarith
    have hcoef : (k : ℝ) + α - θ - ρ * (α - 1) ≤ (k : ℝ) + α - θ := by
      nlinarith [mul_pos hρ (sub_pos.mpr hαbase)]
    have hfac : 0 ≤ (k : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * β k := by
      exact mul_nonneg (div_nonneg (by positivity) hden.le) (hβpos k hk).le
    have hmul := mul_le_mul_of_nonneg_right hcoef hfac
    have hmul' : (k : ℝ) * ((k : ℝ) + α - θ - ρ * (α - 1)) /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * β k ≤
        (k : ℝ) * ((k : ℝ) + α - θ) /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) * β k := by
      convert hmul using 1 <;> ring
    exact le_trans hp hmul'
  have hrate := theta_ipa_rate Φ α θ β a l x ξ hα1 hΦ hminfinite hargmin
    hparams hIPA k₁ hord hstep
  let gap : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  let Γ : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + α - θ) * β k -
      ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) * β (k + 1)
  have hΓsum : Summable (fun k : ℕ => Γ k * gap (k + 1)) := by
    simpa [Γ, gap] using hrate.2.2.1
  have hfinite : ∀ k : ℕ, 0 < k → Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    intro k hk
    rcases hΦ.1.2 with ⟨u, hu⟩
    constructor
    · rw [ERealFunction.mem_dom_iff] at hu
      intro hy
      have hs := (hstep k hk).1 u
      change Φ u ≥ Φ (x (k + 1)) + (inner ℝ (ξ k) (u - x (k + 1)) : EReal) at hs
      rw [hy] at hs
      simp at hs
      exact hu.ne hs
    · exact hΦ.1.1 _
  have hgap : ∀ k : ℕ, 0 < k → 0 ≤ gap (k + 1) := by
    intro k hk
    have hle : ERealFunction.minimumValue Φ ≤ Φ (x (k + 1)) := by
      unfold ERealFunction.minimumValue
      exact csInf_le' ⟨x (k + 1), rfl⟩
    have hr := EReal.toReal_le_toReal hle hminfinite.2 (hfinite k hk).1
    dsimp [gap]
    linarith
  rcases exists_nat_gt θ with ⟨Nθ, hNθ⟩
  let K : ℕ := max (max 1 k₁) Nθ
  have hKone : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKβ : k₁ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKNθ : Nθ ≤ K := le_max_right _ _
  have hΓlower : ∀ k : ℕ, K ≤ k → ρ * (α - 1) * (k : ℝ) * β k ≤ Γ k := by
    intro k hk
    have hp := hplus k (le_trans hKβ hk)
    have hθk : θ < (k : ℝ) := lt_of_lt_of_le hNθ (by exact_mod_cast le_trans hKNθ hk)
    have hden : 0 < ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ) := by
      apply mul_pos
      · exact_mod_cast Nat.succ_pos k
      · norm_num [Nat.cast_add, Nat.cast_one]
        linarith
    have hp'' : β (k + 1) ≤
        ((k : ℝ) * ((k : ℝ) + α - θ - ρ * (α - 1)) * β k) /
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) - θ)) := by
      convert hp using 1 <;> ring
    have hp' := (le_div_iff₀ hden).mp hp''
    dsimp [Γ]
    nlinarith
  have hconst : 0 < ρ * (α - 1) := mul_pos hρ (sub_pos.mpr hαbase)
  have hthird : Summable (fun k : ℕ => (k : ℝ) * β k * gap (k + 1)) := by
    have hshift : Summable (fun i : ℕ => Γ (K + i) * gap (K + i + 1)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hΓsum
    have hmajor := hshift.mul_left (ρ * (α - 1))⁻¹
    have hnonneg : ∀ i : ℕ, 0 ≤ (K + i : ℕ) * β (K + i) * gap (K + i + 1) := by
      intro i
      have hKi : 0 < K + i := by omega
      exact mul_nonneg (mul_nonneg (by positivity) (hβpos _ hKi).le)
        (hgap _ hKi)
    have hle : ∀ i : ℕ, (K + i : ℕ) * β (K + i) * gap (K + i + 1) ≤
        (ρ * (α - 1))⁻¹ * (Γ (K + i) * gap (K + i + 1)) := by
      intro i
      have hKi : 0 < K + i := by omega
      have hp := mul_le_mul_of_nonneg_right (hΓlower (K + i) (Nat.le_add_right _ _))
        (hgap _ hKi)
      have heq : (K + i : ℕ) * β (K + i) * gap (K + i + 1) =
          (ρ * (α - 1))⁻¹ *
            ((ρ * (α - 1) * (K + i : ℕ) * β (K + i)) * gap (K + i + 1)) := by
        calc
          (K + i : ℕ) * β (K + i) * gap (K + i + 1) =
              1 * ((K + i : ℕ) * β (K + i) * gap (K + i + 1)) := by ring
          _ = ((ρ * (α - 1))⁻¹ * (ρ * (α - 1))) *
              ((K + i : ℕ) * β (K + i) * gap (K + i + 1)) := by
                rw [inv_mul_cancel₀ (ne_of_gt hconst)]
          _ = _ := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hconst.le)
    have htail := Summable.of_nonneg_of_le hnonneg hle hmajor
    apply (summable_nat_add_iff K).mp
    simpa [Nat.add_comm] using htail
  let w : ℕ → H := fun k => x k - x (k - 1)
  let d : ℕ → H := fun k => x (k + 1) - 2 • x k + x (k - 1)
  have hdifference (k : ℕ) : d k = w (k + 1) - w k := by
    dsimp [d, w]
    module
  have hnormdiff (k : ℕ) :
      (1 / 2 : ℝ) * ‖w (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖w k‖ ^ 2 =
        -(1 / 2 : ℝ) * ‖d k‖ ^ 2 + inner ℝ (d k) (w (k + 1)) := by
    rw [hdifference k, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (w k) (w (k + 1))]
    ring
  have hsubx : ∀ k : ℕ, 1 < k →
      inner ℝ (ξ k) (x k - x (k + 1)) ≤ gap k - gap (k + 1) := by
    intro k hk
    have hk' : 0 < k - 1 := by omega
    have hkform : k = (k - 1) + 1 := by omega
    have hfinitek : Φ (x k) ≠ ⊤ ∧ Φ (x k) ≠ ⊥ := by
      rw [hkform]
      exact hfinite (k - 1) hk'
    have hs := (hstep k (by omega)).1 (x k)
    change Φ (x k) ≥ Φ (x (k + 1)) +
      (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) at hs
    have hleftbot : Φ (x (k + 1)) + (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) ≠ ⊥ := by
      exact EReal.add_ne_bot_iff.mpr ⟨(hfinite k (by omega)).2, EReal.coe_ne_bot _⟩
    have hreal := EReal.toReal_le_toReal hs hleftbot hfinitek.1
    rw [EReal.toReal_add (hfinite k (by omega)).1 (hfinite k (by omega)).2
      (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hreal
    change EReal.toReal (Φ (x k)) ≥ EReal.toReal (Φ (x (k + 1))) +
      inner ℝ (ξ k) (x k - x (k + 1)) at hreal
    dsimp [gap]
    linarith
  have hstepw : ∀ k : ℕ, 0 < k →
      (k : ℝ) • d k + (α - θ) • w (k + 1) + θ • w k +
        (k : ℝ) • (β k • ξ k) = 0 := by
    intro k hk
    dsimp [d, w]
    convert (hstep k hk).2 using 1 <;> module
  have hcross (k : ℕ) :
      2 * inner ℝ (w (k + 1)) (w k) =
        ‖w (k + 1)‖ ^ 2 + ‖w k‖ ^ 2 - ‖d k‖ ^ 2 := by
    rw [hdifference k, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (w k) (w (k + 1))]
    ring
  let U : ℕ → ℝ := fun k => (k : ℝ) * ‖w k‖ ^ 2
  let Q : ℕ → ℝ := fun k => (k : ℝ)^2 * ‖d k‖ ^ 2
  let R : ℕ → ℝ := fun k => (α - 1) * ((k : ℝ) * β k * gap (k + 1))
  let c : ℝ := (α - 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  -- The adjusted kinetic coefficient absorbs the previous-velocity term
  -- from the polarization identity for either sign of θ.
  let E : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + 1 - θ) * β k * gap k +
      ((k : ℝ) - θ) * ((k : ℝ) + 1 - θ) / 2 * ‖w k‖ ^ 2
  let L : ℕ := max K 2
  have hU (k : ℕ) : 0 ≤ U k := by dsimp [U]; positivity
  have hQ (k : ℕ) : 0 ≤ Q k := by dsimp [Q]; positivity
  have htail (k : ℕ) (hk : L ≤ k) : 2 ≤ k ∧ K ≤ k :=
    ⟨(le_max_right K 2).trans hk, (le_max_left K 2).trans hk⟩
  have hE (k : ℕ) (hk : L ≤ k) : 0 ≤ E k := by
    have hk₂ := (htail k hk).1
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
    have hgapk : 0 ≤ gap k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact hgap j (by omega)
    dsimp [E]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith))
        (hβpos k (by omega)).le) hgapk)
      (mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
        (sq_nonneg _))
  have hdescent (k : ℕ) (hk : L ≤ k) :
      E (k + 1) - E k + (c * U (k + 1) + Q k / 4) ≤ R k := by
    have ⟨hk₂, hkK⟩ := htail k hk
    have hkpos : 0 < k := by omega
    have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
    have ht : 0 ≤ (k : ℝ) + 1 - θ := by linarith
    have hinner := congrArg (fun y : H => inner ℝ y (w (k + 1))) (hstepw k hkpos)
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
      real_inner_self_eq_norm_sq] at hinner
    rw [real_inner_comm (w (k + 1)) (w k)] at hinner
    have hinner' := congrArg (fun s : ℝ => ((k : ℝ) + 1 - θ) * s) hinner
    have hsub := hsubx k (by omega)
    have hneg : x k - x (k + 1) = -w (k + 1) := by dsimp [w]; abel
    rw [hneg, inner_neg_right] at hsub
    have hobj := mul_le_mul_of_nonneg_left
      (show gap (k + 1) - gap k ≤ inner ℝ (ξ k) (w (k + 1)) by linarith only [hsub])
      (mul_nonneg (mul_nonneg (show 0 ≤ (k : ℝ) by positivity) ht) (hβpos k hkpos).le)
    have hΓk : 0 ≤ Γ k :=
      (mul_nonneg (mul_nonneg hconst.le (by positivity)) (hβpos k hkpos).le).trans
        (hΓlower k hkK)
    have hΓgap := mul_nonneg hΓk (hgap k hkpos)
    have hmain :
        E (k + 1) - E k + (α - 1) * ((k : ℝ) + 1 - θ) * ‖w (k + 1)‖ ^ 2 +
          (((k : ℝ) + 1 - θ) * ((k : ℝ) - θ) / 2) * ‖d k‖ ^ 2 ≤ R k := by
      dsimp [E, R]
      dsimp [Γ] at hΓgap
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hΓgap ⊢
      linarith only [hinner', hobj, hΓgap,
        congrArg (fun s : ℝ => (k : ℝ) * ((k : ℝ) + 1 - θ) * s) (hnormdiff k),
        congrArg (fun s : ℝ => θ * ((k : ℝ) + 1 - θ) / 2 * s) (hcross k)]
    have hvel : c * U (k + 1) ≤
        (α - 1) * ((k : ℝ) + 1 - θ) * ‖w (k + 1)‖ ^ 2 := by
      have hcoef : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) + 1 - θ := by linarith
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hα1))
        (sq_nonneg ‖w (k + 1)‖)
      simp only [U, c, Nat.cast_add, Nat.cast_one]
      linarith only [h]
    have hacc : Q k / 4 ≤
        ((k : ℝ) + 1 - θ) * ((k : ℝ) - θ) / 2 * ‖d k‖ ^ 2 := by
      have hcoef : (k : ℝ) * ((k : ℝ) / 2) ≤ ((k : ℝ) + 1 - θ) * ((k : ℝ) - θ) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) ht
      have h := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖d k‖)
      dsimp [Q]
      linarith only [h]
    linarith only [hmain, hvel, hacc]
  have hpartial (n : ℕ) :
      (∑ i ∈ Finset.range n, (c * U (L + i + 1) + Q (L + i) / 4)) + E (L + n) ≤
        E L + ∑ i ∈ Finset.range n, R (L + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.add_assoc]
      have hs := hdescent (L + n) (Nat.le_add_right _ _)
      linarith only [ih, hs]
  have hRtail : Summable (fun i : ℕ => R (L + i)) := by
    simpa [R, Nat.add_comm] using (summable_nat_add_iff L).mpr (hthird.mul_left (α - 1))
  have hRnonneg (i : ℕ) : 0 ≤ R (L + i) := by
    have hi : 0 < L + i := lt_of_lt_of_le (by decide : 0 < 2)
      (htail _ (Nat.le_add_right _ _)).1
    exact mul_nonneg (sub_nonneg.mpr hα1)
      (mul_nonneg (mul_nonneg (by positivity) (hβpos _ hi).le) (hgap _ hi))
  have hLoss : Summable (fun i : ℕ => c * U (L + i + 1) + Q (L + i) / 4) := by
    apply summable_of_sum_range_le (c := E L + ∑' i : ℕ, R (L + i))
      (fun i => add_nonneg (mul_nonneg hc.le (hU _)) (div_nonneg (hQ _) (by norm_num)))
    intro n
    have hRbound := hRtail.sum_le_tsum (Finset.range n) (fun i _ => hRnonneg i)
    linarith only [hpartial n, hE (L + n) (Nat.le_add_right _ _), hRbound]
  have hUs : Summable U := by
    have hscaled : Summable (fun i : ℕ => c * U (L + i + 1)) :=
      Summable.of_nonneg_of_le (fun i => mul_nonneg hc.le (hU _))
        (fun i => le_add_of_nonneg_right (div_nonneg (hQ _) (by norm_num))) hLoss
    have hu : Summable (fun i : ℕ => U (L + i + 1)) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hscaled.mul_left c⁻¹
    apply (summable_nat_add_iff (L + 1)).mp
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hu
  have hQs : Summable Q := by
    apply (summable_nat_add_iff L).mp
    have hbound : Summable (fun i : ℕ => 4 * (c * U (L + i + 1) + Q (L + i) / 4)) :=
      hLoss.mul_left 4
    have hs := Summable.of_nonneg_of_le (fun i => hQ (L + i))
      (fun i => by linarith only [mul_nonneg hc.le (hU (L + i + 1))]) hbound
    simpa [Nat.add_comm] using hs
  exact ⟨by simpa only [U, w] using hUs, by simpa only [Q, d] using hQs,
    by simpa only [gap] using hthird⟩
