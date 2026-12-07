import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.rem_2
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

open scoped BigOperators

set_option maxHeartbeats 1600000 in
private theorem theta_energy_tendsto (A ω : ℕ → ℝ)
    (hA : ∀ k, 0 ≤ A k) (hω : Summable ω)
    (hstep : ∀ k, A (k + 1) - A k ≤ ω k) :
    ∃ c : ℝ, Filter.Tendsto A Filter.atTop (nhds c) := by
  let B : ℕ → ℝ := fun k => A k - ∑ i ∈ Finset.range k, ω i
  have hBanti : Antitone B := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [B]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have hωabs : Summable (fun i : ℕ => |ω i|) := by
    simpa only [Real.norm_eq_abs] using hω.norm
  have hbound : BddBelow (Set.range B) := by
    refine ⟨-∑' i, |ω i|, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [B]
    have hsum : |∑ i ∈ Finset.range k, ω i| ≤ ∑' i, |ω i| := by
      calc
        |∑ i ∈ Finset.range k, ω i| ≤ ∑ i ∈ Finset.range k, |ω i| := by
          simpa only [Real.norm_eq_abs] using (norm_sum_le (s := Finset.range k) ω)
        _ ≤ ∑' i, |ω i| := hωabs.sum_le_tsum _ (fun i _ => abs_nonneg _)
    have hsum' : ∑ i ∈ Finset.range k, ω i ≤ ∑' i, |ω i| :=
      (abs_le.mp hsum).2
    linarith [hA k]
  have hb : Filter.Tendsto B Filter.atTop (nhds (⨅ k, B k)) :=
    tendsto_atTop_ciInf hBanti hbound
  have hsum : Filter.Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, ω i) Filter.atTop
      (nhds (∑' i, ω i)) := hω.hasSum.tendsto_sum_nat
  refine ⟨(⨅ k, B k) + ∑' i, ω i, ?_⟩
  have hadd := hb.add hsum
  apply hadd.congr
  intro k
  dsimp [B]
  ring

set_option maxHeartbeats 1600000 in
/-- Theorem 7.4: little-o rate for the theta scheme. -/
theorem theta_ipa_little_o_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α θ : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hα : 1 + θ / 2 < α)
    (hαbase : 1 < α)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - θ) / ((k : ℝ) + α - θ) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - θ))
    (hβ : SatisfiesThetaGrowthConditionPlus α θ β)
    (hIPA : ∀ k : ℕ, 0 < k → (k : ℝ) + α - θ ≠ 0 ∧ 0 < a k ∧ 0 < l k)
    (hstep : ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (k : ℝ) • (x (k + 1) - 2 • x k + x (k - 1)) + (α - θ) • (x (k + 1) - x k) +
        θ • (x k - x (k - 1)) + (k : ℝ) • (β k • ξ k) = 0) :
    IsLittleOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
  have hβcopy := hβ
  rcases hβcopy with ⟨k₁, ρ, hρ, hplus⟩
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
  have hs := theta_ipa_velocity_summability Φ α θ β a l x ξ hα hαbase hΦ hΦlsc
    hminfinite hargmin hβ hparams hIPA hstep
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
  let E : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + 1 - θ) * β k * gap k +
      ((k : ℝ) - θ) * ((k : ℝ) + 1 - θ) / 2 * ‖w k‖ ^ 2
  let L : ℕ := max 2 k₁
  let R : ℕ → ℝ := fun k => (α - 1) * ((k : ℝ) * β k * gap (k + 1))
  have hAstep (k : ℕ) (hk : L ≤ k) : E (k + 1) - E k ≤ R k := by
    have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
    have hkK : k₁ ≤ k := (le_max_right _ _).trans hk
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
    have hΓk : 0 ≤ Γ k := hrate.2.2.2 k hkpos hkK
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
    have hd0 := mul_nonneg (div_nonneg (mul_nonneg ht
      (show 0 ≤ (k : ℝ) - θ by linarith)) (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ‖d k‖)
    have hw0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1) ht)
      (sq_nonneg ‖w (k + 1)‖)
    linarith only [hmain, hd0, hw0]
  have hnext (k : ℕ) (hk : L ≤ k) :
      0 ≤ E (k + 1) ∧
      ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ E (k + 1) := by
    have hkpos : 0 < k := by dsimp [L] at hk; omega
    have hg := hgap k hkpos
    have hb := (hβpos (k + 1) (by omega)).le
    have hp : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hweight : ((k + 1 : ℕ) : ℝ)^2 ≤
        ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1 - θ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hm := mul_le_mul_of_nonneg_right hweight (mul_nonneg hb hg)
    have hkin : 0 ≤ (((k + 1 : ℕ) : ℝ) - θ) *
        (((k + 1 : ℕ) : ℝ) + 1 - θ) / 2 * ‖w (k + 1)‖ ^ 2 := by
      push_cast
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
        (sq_nonneg _)
    have hle : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ E (k + 1) := by
      dsimp [E]
      linarith only [hm, hkin]
    exact ⟨(mul_nonneg (mul_nonneg (sq_nonneg _) hb) hg).trans hle, hle⟩
  let C : ℝ := 1 + |α - θ - 1|
  let D : ℝ := (1 + |θ|) * (2 + |θ|) / 2
  have hmajor (k : ℕ) (hk : L ≤ k) :
      E (k + 1) / ((k + 1 : ℕ) : ℝ) ≤
        C * ((k : ℝ) * β k * gap (k + 1)) +
          D * (((k + 1 : ℕ) : ℝ) * ‖w (k + 1)‖ ^ 2) := by
    have hkpos : 0 < k := by dsimp [L] at hk; omega
    have hj : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hjpos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hΓk : 0 ≤ Γ k := hrate.2.2.2 k hkpos ((le_max_right _ _).trans hk)
    have hobj := mul_nonneg hΓk (hgap k hkpos)
    have hcoef : (k : ℝ) + α - θ ≤ ((k + 1 : ℕ) : ℝ) * C := by
      dsimp [C]
      push_cast
      nlinarith [le_abs_self (α - θ - 1), mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (abs_nonneg (α - θ - 1))]
    have hvalue := mul_le_mul_of_nonneg_right hcoef
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (hβpos k hkpos).le) (hgap k hkpos))
    have ht1 : ((k + 1 : ℕ) : ℝ) - θ ≤ ((k + 1 : ℕ) : ℝ) * (1 + |θ|) := by
      nlinarith [neg_le_abs θ, mul_nonneg (sub_nonneg.mpr hj) (abs_nonneg θ)]
    have ht2 : ((k + 1 : ℕ) : ℝ) + 1 - θ ≤ ((k + 1 : ℕ) : ℝ) * (2 + |θ|) := by
      nlinarith [neg_le_abs θ, mul_nonneg (sub_nonneg.mpr hj) (abs_nonneg θ)]
    have hkin := mul_le_mul_of_nonneg_right
      (mul_le_mul ht1 ht2 (by linarith) (by positivity)) (sq_nonneg ‖w (k + 1)‖)
    apply (div_le_iff₀ hjpos).2
    dsimp [Γ] at hobj
    dsimp [E, D]
    push_cast at hobj hvalue hkin ⊢
    linarith only [hobj, hvalue, hkin]
  have hweighted' : Summable (fun j : ℕ => E j / (j : ℝ)) := by
    have hv := (summable_nat_add_iff 1).mpr hs.1
    have hbound := (hs.2.2.mul_left C).add (hv.mul_left D)
    have hshift : Summable (fun k : ℕ => E (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
      apply Summable.of_norm_bounded_eventually_nat hbound
      filter_upwards [Filter.eventually_ge_atTop L] with k hk
      rw [Real.norm_of_nonneg (div_nonneg (hnext k hk).1 (by positivity))]
      exact hmajor k hk
    exact (summable_nat_add_iff 1).mp hshift
  let A : ℕ → ℝ := fun i => E (L + i + 1)
  let S : ℕ → ℝ := fun i => R (L + i + 1)
  have hA (i : ℕ) : 0 ≤ A i := hnext (L + i) (Nat.le_add_right _ _) |>.1
  have hS : Summable S := by
    simpa [S, R, gap, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (summable_nat_add_iff (L + 1)).mpr (hs.2.2.mul_left (α - 1))
  obtain ⟨c, hc⟩ := theta_energy_tendsto A S hA hS (by
    intro i
    simpa [A, S, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hAstep (L + i + 1) (by omega))
  have hc0 : 0 ≤ c := ge_of_tendsto hc (Filter.Eventually.of_forall hA)
  have hcz : c = 0 := by
    by_contra hne
    have hp : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
    have htail : Summable (fun i : ℕ => A i / ((L + i + 1 : ℕ) : ℝ)) := by
      simpa [A, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (summable_nat_add_iff (L + 1)).mpr hweighted'
    have hdiv : Summable (fun i : ℕ => (c / 2) / ((L + i + 1 : ℕ) : ℝ)) := by
      apply Summable.of_norm_bounded_eventually_nat htail
      have he : ∀ᶠ i in Filter.atTop, c / 2 < A i := hc (Ioi_mem_nhds (by linarith))
      filter_upwards [he] with i hi
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right hi.le (by positivity)
    have hh : Summable (fun i : ℕ => 1 / ((L + i + 1 : ℕ) : ℝ)) := by
      apply (hdiv.mul_left (c / 2)⁻¹).congr
      intro i
      rw [div_eq_mul_inv (c / 2), ← mul_assoc, inv_mul_cancel₀ (by positivity : c / 2 ≠ 0)]
      rw [one_div, one_mul]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (L + 1)).mp
      (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh))
  rw [hcz] at hc
  change IsLittleOAtTop (fun k => gap (k + 1))
    (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1)))
  refine ⟨fun k => one_div_pos.mpr (mul_pos (by positivity) (hβpos _ (by omega))), ?_⟩
  intro ε hε
  have he : ∀ᶠ i in Filter.atTop, A i < ε := hc (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 he
  refine ⟨L + N, fun k hk => ?_⟩
  have hE : E (k + 1) < ε := by
    simpa [A, show L + (k - L) = k by omega] using hN (k - L) (by omega)
  have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) := mul_pos (by positivity)
    (hβpos _ (by omega))
  rw [abs_of_nonneg (hgap k (by dsimp [L] at *; omega)), mul_one_div]
  exact (le_div_iff₀ hden).mpr (by
    simpa [mul_comm] using ((hnext k (by omega)).2.trans hE.le))
