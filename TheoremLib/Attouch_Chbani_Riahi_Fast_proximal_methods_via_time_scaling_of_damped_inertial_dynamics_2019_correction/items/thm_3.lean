import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.rem_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

/-! Extended-real bridges used by the local energy calculation. -/

private theorem finite_value_of_extended_subgradient_thm3 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : H → EReal)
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

private theorem ipa_gap_nonneg_thm3 {H : Type*} (Φ : H → EReal)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    {y : H} (hyfinite : Φ y ≠ ⊤ ∧ Φ y ≠ ⊥) :
    0 ≤ EReal.toReal (Φ y) - EReal.toReal (ERealFunction.minimumValue Φ) := by
  have hle : ERealFunction.minimumValue Φ ≤ Φ y := by
    unfold ERealFunction.minimumValue
    exact csInf_le' ⟨y, rfl⟩
  linarith [EReal.toReal_le_toReal hle hminfinite.2 hyfinite.1]

private theorem ereal_subgradient_toReal_thm3 {A B : EReal} {r : ℝ}
    (hA : A ≠ ⊤ ∧ A ≠ ⊥) (hB : B ≠ ⊤ ∧ B ≠ ⊥)
    (h : B + (r : EReal) ≤ A) : r ≤ EReal.toReal A - EReal.toReal B := by
  have hleftbot : B + (r : EReal) ≠ ⊥ := by
    exact EReal.add_ne_bot_iff.mpr ⟨hB.2, EReal.coe_ne_bot r⟩
  have hreal := EReal.toReal_le_toReal h hleftbot hA.1
  rw [EReal.toReal_add hB.1 hB.2 (EReal.coe_ne_top r) (EReal.coe_ne_bot r),
    show EReal.toReal (r : EReal) = r by simp] at hreal
  linarith

/-! Scalar sequence facts used by the zero-forcing part of Theorem 3.4. -/

private theorem one_sided_increment_tendsto (A ω : ℕ → ℝ)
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

private theorem harmonic_weighted_limit_eq_zero_thm3 {E : ℕ → ℝ} {L : ℝ}
    (hE0 : ∀ m, 0 ≤ E m) (hlim : Filter.Tendsto E Filter.atTop (nhds L))
    (hweighted : Summable (fun m => E m / ((m : ℝ) + 1))) : L = 0 := by
  have hL0 : 0 ≤ L := ge_of_tendsto hlim (by
    filter_upwards with m
    exact hE0 m)
  by_contra hne
  have hL : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
  have hevent : ∀ᶠ m : ℕ in Filter.atTop, L / 2 ≤ E m := by
    have hnear : ∀ᶠ m : ℕ in Filter.atTop, E m ∈ Set.Ioi (L / 2) :=
      hlim (Ioi_mem_nhds (by linarith))
    filter_upwards [hnear] with m hm
    exact le_of_lt hm
  have hmajor : ∀ᶠ m : ℕ in Filter.atTop,
      (L / 2) / ((m : ℝ) + 1) ≤ E m / ((m : ℝ) + 1) := by
    filter_upwards [hevent] with m hm
    exact (div_le_div_iff_of_pos_right (by positivity)).2 hm
  have hscaled : Summable (fun m : ℕ => (L / 2) / ((m : ℝ) + 1)) :=
    Summable.of_norm_bounded_eventually_nat hweighted (by
      filter_upwards [hmajor] with m hm
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact hm)
  have hharmonic : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    have hscale := hscaled.mul_left (L / 2)⁻¹
    convert hscale using 1
    ext m
    field_simp [ne_of_gt (by linarith : 0 < L / 2)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simpa [Nat.cast_add, Nat.cast_one] using hharmonic))

private theorem tail_limit_zero_of_summable_weighted_thm3 {A W : ℕ → ℝ}
    {K : ℕ} {c : ℝ} (hK : 1 ≤ K) (hA_nonneg : ∀ i, 0 ≤ A (K + i))
    (hlim : Filter.Tendsto (fun i => A (K + i)) Filter.atTop (nhds c))
    (hweighted : Summable (fun i => ((K + i : ℕ) : ℝ) * W (K + i)))
    (hAeq : A = fun j : ℕ => (j : ℝ) ^ 2 * W j) : c = 0 := by
  have hc0 : 0 ≤ c := ge_of_tendsto hlim (by
    filter_upwards with i
    exact hA_nonneg i)
  by_contra hne
  have hc : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
  have hevent : ∀ᶠ i : ℕ in Filter.atTop, c / 2 ≤ A (K + i) := by
    have hnear : ∀ᶠ i : ℕ in Filter.atTop, A (K + i) ∈ Set.Ioi (c / 2) :=
      hlim (Ioi_mem_nhds (by linarith))
    filter_upwards [hnear] with i hi
    exact le_of_lt hi
  have hmajor : ∀ᶠ i : ℕ in Filter.atTop,
      (c / 2) / ((K + i : ℕ) : ℝ) ≤ ((K + i : ℕ) : ℝ) * W (K + i) := by
    filter_upwards [hevent] with i hi
    have hki : 0 < ((K + i : ℕ) : ℝ) := by
      have : 0 < K + i := by omega
      exact_mod_cast this
    rw [hAeq] at hi
    calc
      (c / 2) / ((K + i : ℕ) : ℝ) ≤
          (((K + i : ℕ) : ℝ)^2 * W (K + i)) / ((K + i : ℕ) : ℝ) :=
        (div_le_div_iff_of_pos_right hki).2 hi
      _ = ((K + i : ℕ) : ℝ) * W (K + i) := by
        field_simp [ne_of_gt hki]
  have hscaled : Summable (fun i : ℕ => (c / 2) / ((K + i : ℕ) : ℝ)) :=
    Summable.of_norm_bounded_eventually_nat hweighted (by
      filter_upwards [hmajor] with i hi
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact hi)
  have hharmonic : Summable (fun i : ℕ => 1 / ((K + i : ℕ) : ℝ)) := by
    have hscale := hscaled.mul_left (c / 2)⁻¹
    convert hscale using 1
    ext i
    field_simp [ne_of_gt (by linarith : 0 < c / 2)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff K).mp (by
    simpa [Nat.cast_add, add_comm] using hharmonic))

private theorem shifted_gap_summability_thm3 (alpha : ℝ) (beta gap : ℕ → ℝ)
    (hbeta_pos : ∀ k, 0 < beta k)
    (hord : ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      beta (k + 1) ≤ (k : ℝ) * ((k : ℝ) + alpha - 1) /
        ((k + 1 : ℕ) : ℝ)^2 * beta k)
    (hsum : Summable (fun k : ℕ => (k : ℝ) * beta k * gap (k + 1))) :
    Summable (fun k : ℕ => (k : ℝ) * beta k * gap k) := by
  rcases hord with ⟨k0, hk0⟩
  let s : ℕ → ℝ := fun j => (j : ℝ) * beta j * gap (j + 1)
  let t : ℕ → ℝ := fun j => (j : ℝ) * beta j * gap j
  have hs : Summable s := by simpa [s] using hsum
  let K : ℕ := max 1 k0
  have hKone : 1 ≤ K := le_max_left _ _
  let C : ℝ := 1 + |alpha - 2|
  have hratio : ∀ j : ℕ, K ≤ j →
      0 ≤ ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ∧
        ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ≤ C := by
    intro j hj
    have hjone : 1 ≤ j := hKone.trans hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjone
    have hpr : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have hden : 0 < (j : ℝ) * beta j := mul_pos hjr (hbeta_pos j)
    have hnum : 0 < ((j + 1 : ℕ) : ℝ) * beta (j + 1) :=
      mul_pos hpr (hbeta_pos (j + 1))
    have hmul : ((j + 1 : ℕ) : ℝ) * beta (j + 1) ≤
        ((j : ℝ) * ((j : ℝ) + alpha - 1) * beta j) /
          ((j + 1 : ℕ) : ℝ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * beta (j + 1) ≤
            ((j + 1 : ℕ) : ℝ) *
              ((j : ℝ) * ((j : ℝ) + alpha - 1) /
                ((j + 1 : ℕ) : ℝ) ^ 2 * beta j) :=
          mul_le_mul_of_nonneg_left (hk0 j ((le_max_right 1 k0).trans hj)) hpr.le
        _ = ((j : ℝ) * ((j : ℝ) + alpha - 1) * beta j) /
              ((j + 1 : ℕ) : ℝ) := by
          field_simp
    have hratio' : ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ≤
        ((j : ℝ) + alpha - 1) / ((j + 1 : ℕ) : ℝ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ≤
            (((j : ℝ) * ((j : ℝ) + alpha - 1) * beta j) /
              ((j + 1 : ℕ) : ℝ)) / ((j : ℝ) * beta j) :=
          div_le_div_of_nonneg_right hmul hden.le
        _ = ((j : ℝ) + alpha - 1) / ((j + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt (hbeta_pos j)]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      push_cast
      ring
    have hC : ((j : ℝ) + alpha - 1) / ((j + 1 : ℕ) : ℝ) ≤ C := by
      apply (div_le_iff₀ hpr).2
      dsimp [C]
      rw [hcast]
      nlinarith [le_abs_self (alpha - 2),
        mul_nonneg (abs_nonneg (alpha - 2)) (show 0 ≤ (j : ℝ) from hjr.le)]
    exact ⟨div_nonneg hnum.le hden.le, hratio'.trans hC⟩
  have hbound : ∀ i : ℕ, ‖t (K + i + 1)‖ ≤ C * ‖s (K + i)‖ := by
    intro i
    let j := K + i
    have hj : K ≤ j := Nat.le_add_right _ _
    rcases hratio j hj with ⟨hrnonneg, hrle⟩
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hKone.trans hj
    have hrewrite : t (j + 1) =
        (((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j)) * s j := by
      dsimp [t, s]
      field_simp [ne_of_gt (mul_pos hjr (hbeta_pos j)), ne_of_gt (hbeta_pos j)]
    change ‖t (j + 1)‖ ≤ C * ‖s j‖
    rw [hrewrite, norm_mul, Real.norm_of_nonneg hrnonneg]
    exact mul_le_mul_of_nonneg_right hrle (norm_nonneg _)
  have hsTail : Summable (fun i : ℕ => ‖s (K + i)‖) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hs.norm
  have hmajor : Summable (fun i : ℕ => C * ‖s (K + i)‖) := hsTail.mul_left C
  have htTail : Summable (fun i : ℕ => t (K + i + 1)) :=
    hmajor.of_norm_bounded hbound
  have htTail' : Summable (fun i : ℕ => t (i + (K + 1))) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htTail
  have ht : Summable t := (summable_nat_add_iff (K + 1)).mp htTail'
  simpa [t] using ht

/-- Theorem 3.4: little-o value rate. -/
theorem ipa_little_o_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H) (hα : 3 / 2 < α)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1))
    (hβ : SatisfiesGrowthConditionPlus α β)
    (hinc : (∀ k, 0 < β k) ∧ (∀ k : ℕ, 0 < k →
      a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1)) ∧ ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) ∧
      (x (k + 1) - 2 • x k + x (k - 1)) + ((α - 1) / k) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0) :
    IsLittleOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
  have hα1 : 1 ≤ α := by linarith
  have htraj : ∀ k : ℕ, 0 < k → 0 < l k ∧
      (l k)⁻¹ • (x k + a k • (x k - x (k - 1)) - x (k + 1)) ∈
        extendedConvexSubdifferential Φ hΦ (x (k + 1)) := by
    intro k hk
    rcases hparams k hk with ⟨ha, hl⟩
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hden : (k : ℝ) + α - 1 ≠ 0 := by
      have : 0 < (k : ℝ) + α - 1 := by
        have : 0 < (k : ℝ) := by exact_mod_cast hk
        linarith
      exact ne_of_gt this
    have hlpos : 0 < l k := by
      rw [hl]
      apply div_pos
      · exact mul_pos (by exact_mod_cast hk) (hinc.1 k)
      · exact sub_pos.mpr (by
          have : 0 < (k : ℝ) := by exact_mod_cast hk
          linarith)
    refine ⟨hlpos, ?_⟩
    have hdisc := (hinc.2.2 k hk).2
    have hscaled : x k + a k • (x k - x (k - 1)) - x (k + 1) = l k • ξ k := by
      have hdisc' := congrArg (fun q : H => (k : ℝ) • q) hdisc
      simp only [smul_add, smul_sub, smul_smul, smul_zero] at hdisc'
      have hkinv : (k : ℝ) * ((α - 1) / (k : ℝ)) = α - 1 := by
        field_simp [hkR]
      have hone : (k : ℝ) * (1 / (k : ℝ)) = 1 := by
        field_simp [hkR]
      rw [hkinv, hone] at hdisc'
      have hD : ((k : ℝ) + α - 1) •
          (x k + a k • (x k - x (k - 1)) - x (k + 1)) =
          ((k : ℝ) * β k) • ξ k := by
        rw [ha]
        have hcoef : ((k : ℝ) + α - 1) *
            (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) = (k : ℝ) - 1 := by
          field_simp [hden]
        have hneg : -(((k : ℝ) + α - 1) •
            (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) •
              (x k - x (k - 1)) - x (k + 1))) +
            ((k : ℝ) * β k) • ξ k = 0 := by
          simp only [smul_add, smul_sub, smul_smul, hcoef]
          convert hdisc' using 1; module
        have hneg' : -(((k : ℝ) + α - 1) •
            (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) •
              (x k - x (k - 1)) - x (k + 1))) =
            -(((k : ℝ) * β k) • ξ k) := eq_neg_of_add_eq_zero_left hneg
        exact neg_injective hneg'
      rw [hl]
      calc
        x k + a k • (x k - x (k - 1)) - x (k + 1) =
            ((k : ℝ) + α - 1)⁻¹ •
              (((k : ℝ) + α - 1) •
                (x k + a k • (x k - x (k - 1)) - x (k + 1))) := by
              rw [smul_smul, inv_mul_cancel₀ hden, one_smul]
        _ = ((k : ℝ) + α - 1)⁻¹ • (((k : ℝ) * β k) • ξ k) :=
              congrArg (((k : ℝ) + α - 1)⁻¹ • ·) hD
        _ = ((k : ℝ) * β k / ((k : ℝ) + α - 1)) • ξ k := by
              rw [smul_smul]
              congr 1
              field_simp [hden]
    have heq : (l k)⁻¹ • (x k + a k • (x k - x (k - 1)) - x (k + 1)) = ξ k := by
      calc
        (l k)⁻¹ • (x k + a k • (x k - x (k - 1)) - x (k + 1)) =
            (l k)⁻¹ • (l k • ξ k) := congrArg ((l k)⁻¹ • ·) hscaled
        _ = ξ k := by rw [smul_smul]; simp [ne_of_gt hlpos]
    rw [heq]
    exact (hinc.2.2 k hk).1
  have hsummability := ipa_velocity_summability Φ α β a l x ξ hα hΦ hΦlsc
    hminfinite hargmin (fun k _ => hinc.1 k) hβ hinc.2
  have hvelocity_sum : Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) :=
    hsummability.1
  have hgap_sum : Summable (fun k : ℕ => (k : ℝ) * β k *
      (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))) :=
    hsummability.2.2
  -- The prior formalization delegated the zero-perturbation case to Theorem
  -- 6.1.  That creates a reverse edge (Theorem 3.4 -> Theorem 6.1), whereas
  -- the paper DAG has Theorem 6.1 depend on Theorem 3.4.  Keep the trajectory
  -- conversion above local; the remaining zero-forcing energy argument belongs
  -- here and must not import the later perturbed theorem.
  let gap : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  let d : ℕ → H := fun j => x j - x (j - 1)
  let W : ℕ → ℝ := fun j => β j * gap j + (1 / 2 : ℝ) * ‖d j‖ ^ 2
  let Γ : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + α - 1) * β k - ((k + 1 : ℕ) : ℝ)^2 * β (k + 1)
  have hfinite : ∀ k : ℕ, 0 < k → Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    intro k hk
    exact finite_value_of_extended_subgradient_thm3 Φ hΦ ((hinc.2.2 k hk).1)
  have hgap_nonneg : ∀ k : ℕ, 0 < k → 0 ≤ gap (k + 1) := by
    intro k hk
    exact ipa_gap_nonneg_thm3 Φ hminfinite (hfinite k hk)
  have hsubx : ∀ k : ℕ, 1 < k →
      inner ℝ (ξ k) (x k - x (k + 1)) ≤ gap k - gap (k + 1) := by
    intro k hk
    have hk' : 0 < k - 1 := by omega
    have hkform : k = (k - 1) + 1 := by omega
    have hsub := (hinc.2.2 k (by omega)).1 (x k)
    change Φ (x k) ≥ Φ (x (k + 1)) +
      (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) at hsub
    have hreal := ereal_subgradient_toReal_thm3
      (by rw [hkform]; exact hfinite (k - 1) hk') (hfinite k (by omega)) hsub
    dsimp [gap]
    convert hreal using 1
    ring
  have hvel : ∀ k : ℕ, 0 < k →
      (((k : ℝ) + α - 1) • d (k + 1) - ((k : ℝ) - 1) • d k) =
        -((k : ℝ) * β k) • ξ k := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hdisc := (hinc.2.2 k hk).2
    have hscaled := congrArg (fun q : H => (k : ℝ) • q) hdisc
    simp only [smul_add, smul_sub, smul_smul, smul_zero] at hscaled
    have hcoef1 : (k : ℝ) * ((α - 1) / (k : ℝ)) = α - 1 := by
      field_simp [hk0]
    have hcoef2 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by
      field_simp [hk0]
    rw [hcoef1, hcoef2] at hscaled
    dsimp [d]
    norm_num [Nat.cast_add, Nat.cast_one]
    apply (eq_neg_iff_add_eq_zero).2
    convert hscaled using 1
    module
  have hvel_inner : ∀ k : ℕ, 0 < k →
      inner ℝ ((((k : ℝ) + α - 1) • d (k + 1) - ((k : ℝ) - 1) • d k))
        (d (k + 1)) =
        -((k : ℝ) * β k) * inner ℝ (ξ k) (d (k + 1)) := by
    intro k hk
    rw [hvel k hk]
    simp only [inner_smul_left, map_neg, starRingEnd_apply, star_trivial]
  have hord : ∃ k₀ : ℕ, ∀ k : ℕ, k ≥ k₀ →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) /
        ((k + 1 : ℕ) : ℝ)^2 * β k := by
    rcases hβ with ⟨k₁, ρ, hρ, hplus⟩
    refine ⟨k₁, ?_⟩
    intro k hk
    have hp := hplus k hk
    have hcoef : (k : ℝ) + (α - 1) * (1 - ρ) ≤ (k : ℝ) + α - 1 := by
      nlinarith
    have hfac : 0 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ)^2 * β k := by
      exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (le_of_lt (hinc.1 _))
    have hmul := mul_le_mul_of_nonneg_right hcoef hfac
    have hmul' : (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) /
        ((k + 1 : ℕ) : ℝ)^2 * β k ≤
        (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k := by
      convert hmul using 1 <;> ring
    exact le_trans hp hmul'
  have hrate := ipa_rate_under_growth Φ α β a l x ξ hα1 hΦ hΦlsc hminfinite hargmin
    hparams hord hinc
  have hGamma_sum : Summable (fun k : ℕ => Γ k * gap (k + 1)) := by
    simpa [Γ, gap] using hrate.2.2
  rcases hβ with ⟨Kρ, rho, hrho, hplus⟩
  have hαminus : 0 < α - 1 := by linarith
  have hGamma_lower : ∀ k : ℕ, Kρ ≤ k →
      rho * (α - 1) * (k : ℝ) * β k ≤ Γ k := by
    intro k hk
    have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
    have hp := hplus k hk
    have hp' : β (k + 1) ≤
        ((k : ℝ) * ((k : ℝ) + (α - 1) * (1 - rho)) * β k) /
          ((k + 1 : ℕ) : ℝ)^2 := by
      convert hp using 1
      ring
    have hmul := (le_div_iff₀ hden).mp hp'
    have hmul' : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) ≤
        (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - rho)) * β k := by
      simpa [mul_comm] using hmul
    dsimp [Γ]
    nlinarith
  -- It remains to establish the local form of the paper's energy inequality
  -- (3.5), which turns `hGamma_sum` into convergence of `k^2 * W k`.
  have hnormdiff : ∀ k : ℕ,
      (1 / 2 : ℝ) * ‖d (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖d k‖ ^ 2 =
        -(1 / 2 : ℝ) * ‖d (k + 1) - d k‖ ^ 2 +
          inner ℝ (d (k + 1) - d k) (d (k + 1)) := by
    intro k
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (d k) (d (k + 1))]
    ring
  have hcross : ∀ k : ℕ,
      2 * inner ℝ (d (k + 1)) (d k) =
        ‖d (k + 1)‖ ^ 2 + ‖d k‖ ^ 2 - ‖d (k + 1) - d k‖ ^ 2 := by
    intro k
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (d k) (d (k + 1))]
    ring
  rcases hord with ⟨Kord, hord⟩
  have hglobal : ∀ k : ℕ, 1 < k → Kord ≤ k →
      ((k + 1 : ℕ) : ℝ)^2 * W (k + 1) - (k : ℝ)^2 * W k +
        (k : ℝ) * ((k : ℝ) - 1) / 2 * ‖d (k + 1) - d k‖ ^ 2 +
        ((α - 3 / 2) * (k : ℝ) - 1 / 2) * ‖d (k + 1)‖ ^ 2 +
        (k : ℝ) / 2 * ‖d k‖ ^ 2 ≤
          (α - 1) * (k : ℝ) * β k * gap (k + 1) := by
    intro k hk hkord
    have hkpos : 0 < k := by omega
    have hgap : 0 ≤ gap (k + 1) := hgap_nonneg k hkpos
    have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
    have hb := hord k hkord
    have hb' : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) ≤
        (k : ℝ) * ((k : ℝ) + α - 1) * β k := by
      calc
        ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) ≤
            ((k : ℝ) * ((k : ℝ) + α - 1) /
              ((k + 1 : ℕ) : ℝ)^2 * β k) * ((k + 1 : ℕ) : ℝ)^2 :=
          by simpa [mul_comm] using mul_le_mul_of_nonneg_right hb hden.le
        _ = (k : ℝ) * ((k : ℝ) + α - 1) * β k := by
          field_simp [ne_of_gt hden]
    have hcoef :
        ((k + 1 : ℕ) : ℝ)^2 * (β (k + 1) - β k) +
            (2 * (k : ℝ) + 1) * β k ≤
          (α - 1) * (k : ℝ) * β k := by
      norm_num [Nat.cast_add, Nat.cast_one] at hb' ⊢
      nlinarith
    have hcoefgap := mul_le_mul_of_nonneg_right hcoef hgap
    have hsub0 := hsubx k hk
    have hsub' : -inner ℝ (ξ k) (d (k + 1)) ≤ gap k - gap (k + 1) := by
      dsimp [d]
      rw [inner_sub_right] at hsub0 ⊢
      linarith
    have hsub := mul_le_mul_of_nonneg_left hsub'
      (mul_nonneg (sq_nonneg (k : ℝ)) (le_of_lt (hinc.1 k)))
    have hinner : (k : ℝ)^2 * inner ℝ (d (k + 1) - d k) (d (k + 1)) =
        -(α - 1) * (k : ℝ) * ‖d (k + 1)‖ ^ 2 -
          (k : ℝ) * inner ℝ (d (k + 1)) (d k) -
          (k : ℝ)^2 * β k * inner ℝ (ξ k) (d (k + 1)) := by
      have hv := hvel_inner k hkpos
      simp only [inner_sub_left, inner_smul_left, map_sub, map_add,
        starRingEnd_apply, star_trivial] at hv
      rw [real_inner_self_eq_norm_sq] at hv
      have hcomm : inner ℝ (d (k + 1)) (d k) =
          inner ℝ (d k) (d (k + 1)) := real_inner_comm _ _
      norm_num [Nat.cast_add, Nat.cast_one] at hv
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hcomm]
      linear_combination (k : ℝ) * hv
    have hWexpand :
        ((k + 1 : ℕ) : ℝ)^2 * W (k + 1) - (k : ℝ)^2 * W k =
          (((k + 1 : ℕ) : ℝ)^2 * (β (k + 1) - β k) +
              (2 * (k : ℝ) + 1) * β k) * gap (k + 1) +
            (k : ℝ)^2 * β k * (gap (k + 1) - gap k) +
            (k : ℝ)^2 * ((1 / 2 : ℝ) * ‖d (k + 1)‖ ^ 2 -
              (1 / 2 : ℝ) * ‖d k‖ ^ 2) +
            (2 * (k : ℝ) + 1) / 2 * ‖d (k + 1)‖ ^ 2 := by
      dsimp [W]
      norm_num [Nat.cast_add, Nat.cast_one]
      ring
    rw [hWexpand, hnormdiff]
    nlinarith [hcross k]
  have hdelta : 0 < α - 3 / 2 := by linarith
  obtain ⟨Kc, hKc⟩ := exists_nat_gt (1 / (2 * (α - 3 / 2)))
  let Kleft : ℕ := max (max 2 Kord) Kρ
  let K : ℕ := max Kleft (Kc + 1)
  have hKtwo : 2 ≤ K := by
    exact le_trans (le_trans (le_max_left 2 Kord)
      (le_max_left (max 2 Kord) Kρ)) (le_max_left Kleft (Kc + 1))
  have hKKord : Kord ≤ K := by
    exact le_trans (le_trans (le_max_right 2 Kord)
      (le_max_left (max 2 Kord) Kρ)) (le_max_left Kleft (Kc + 1))
  have hKKrho : Kρ ≤ K := by
    exact le_trans (le_max_right (max 2 Kord) Kρ) (le_max_left Kleft (Kc + 1))
  have hKKc : Kc < K := by
    exact lt_of_lt_of_le (Nat.lt_succ_self Kc) (le_max_right Kleft (Kc + 1))
  have hcoef_tail : ∀ k : ℕ, K ≤ k →
      0 ≤ (α - 3 / 2) * (k : ℝ) - 1 / 2 := by
    intro k hk
    have hkKc : Kc < k := lt_of_lt_of_le hKKc hk
    have hkKcR : (Kc : ℝ) < (k : ℝ) := by exact_mod_cast hkKc
    have hkR : 1 / (2 * (α - 3 / 2)) < (k : ℝ) := lt_trans hKc hkKcR
    have hmul := mul_lt_mul_of_pos_left hkR hdelta
    have hhalf : (α - 3 / 2) * (1 / (2 * (α - 3 / 2))) = (1 / 2 : ℝ) := by
      have hden : 2 * (α - 3 / 2) ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) hdelta)
      field_simp [hden, ne_of_gt hdelta]
      apply div_self
      nlinarith [hdelta]
    rw [hhalf] at hmul
    exact sub_nonneg.mpr (le_of_lt hmul)
  let A : ℕ → ℝ := fun k => (k : ℝ)^2 * W k
  let ω : ℕ → ℝ := fun k => rho⁻¹ * (Γ k * gap (k + 1))
  have hAstep : ∀ k : ℕ, K ≤ k → A (k + 1) - A k ≤ ω k := by
    intro k hk
    have hk2 : 1 < k := by omega
    have hkord : Kord ≤ k := le_trans hKKord hk
    have hkrho : Kρ ≤ k := le_trans hKKrho hk
    have hT1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * ‖d (k + 1) - d k‖ ^ 2 := by
      have hkone : 1 ≤ k := by omega
      have hkoneR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkone
      have hkm1 : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr hkoneR
      have hfac : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg k) hkm1) (by norm_num)
      exact mul_nonneg hfac (sq_nonneg _)
    have hT2 : 0 ≤ ((α - 3 / 2) * (k : ℝ) - 1 / 2) * ‖d (k + 1)‖ ^ 2 :=
      mul_nonneg (hcoef_tail k hk) (sq_nonneg _)
    have hT3 : 0 ≤ (k : ℝ) / 2 * ‖d k‖ ^ 2 := by positivity
    have hg := hglobal k hk2 hkord
    have hbase : A (k + 1) - A k ≤ (α - 1) * (k : ℝ) * β k * gap (k + 1) := by
      dsimp [A]
      linarith [hg, hT1, hT2, hT3]
    have hmul := mul_le_mul_of_nonneg_right (hGamma_lower k hkrho)
      (hgap_nonneg k (by omega))
    have hforce : (α - 1) * (k : ℝ) * β k * gap (k + 1) ≤ ω k := by
      dsimp [ω]
      have hrinv : 0 ≤ rho⁻¹ := le_of_lt (inv_pos.mpr hrho)
      have hh := mul_le_mul_of_nonneg_left hmul hrinv
      have hnorm : rho⁻¹ * (rho * (α - 1) * (k : ℝ) * β k * gap (k + 1)) =
          (α - 1) * (k : ℝ) * β k * gap (k + 1) := by
        calc
          rho⁻¹ * (rho * (α - 1) * (k : ℝ) * β k * gap (k + 1)) =
              (rho⁻¹ * rho) * ((α - 1) * (k : ℝ) * β k * gap (k + 1)) := by ring
          _ = (α - 1) * (k : ℝ) * β k * gap (k + 1) := by
              rw [inv_mul_cancel₀ (ne_of_gt hrho), one_mul]
      rw [hnorm] at hh
      simpa [mul_assoc] using hh
    exact hbase.trans hforce
  have hWnonneg : ∀ k : ℕ, 2 ≤ k → 0 ≤ W k := by
    intro k hk
    have hgap : 0 ≤ gap k := by
      have : 0 < k - 1 := by omega
      simpa [show (k - 1) + 1 = k by omega] using hgap_nonneg (k - 1) this
    dsimp [W]
    exact add_nonneg (mul_nonneg (le_of_lt (hinc.1 k)) hgap)
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hKone : 1 ≤ K := le_trans (by omega : 1 ≤ 2) hKtwo
  have hAnonnneg : ∀ i : ℕ, 0 ≤ A (K + i) := by
    intro i
    dsimp [A]
    have hKi : 2 ≤ K + i := le_trans hKtwo (Nat.le_add_right K i)
    exact mul_nonneg (sq_nonneg _) (hWnonneg _ hKi)
  have hωsum : Summable ω := by
    exact hGamma_sum.mul_left rho⁻¹
  have hωtail : Summable (fun i : ℕ => ω (K + i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hωsum
  let AT : ℕ → ℝ := fun i => A (K + i)
  let ωT : ℕ → ℝ := fun i => ω (K + i)
  have hATstep : ∀ i : ℕ, AT (i + 1) - AT i ≤ ωT i := by
    intro i
    dsimp [AT, ωT]
    convert hAstep (K + i) (by omega) using 1
  obtain ⟨c, hATlim⟩ := one_sided_increment_tendsto AT ωT (by
    intro i; exact hAnonnneg i) (by simpa [ωT] using hωtail) hATstep
  have hgap_weighted : Summable (fun k : ℕ => (k : ℝ) * β k * gap k) := by
    exact shifted_gap_summability_thm3 α β gap hinc.1 ⟨Kord, hord⟩ (by
      simpa [gap] using hgap_sum)
  have hWweighted : Summable (fun k : ℕ => (k : ℝ) * W k) := by
    have hv := hvelocity_sum.mul_left (1 / 2 : ℝ)
    have hs := hgap_weighted.add hv
    convert hs using 1
    ext k
    dsimp [W, d]
    ring
  have hWtail : Summable (fun i : ℕ => ((K + i : ℕ) : ℝ) * W (K + i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hWweighted
  have hczero : c = 0 := tail_limit_zero_of_summable_weighted_thm3 hKone
    hAnonnneg (by simpa [AT] using hATlim) hWtail (by
      funext j
      rfl)
  have hATzero : Filter.Tendsto AT Filter.atTop (nhds 0) := by simpa [hczero] using hATlim
  refine ⟨?_, ?_⟩
  · intro k
    exact one_div_pos.mpr (mul_pos (sq_pos_of_pos (by positivity)) (hinc.1 _))
  · intro ε hε
    have hevent : ∀ᶠ i : ℕ in Filter.atTop, AT i < ε :=
      hATzero (Iio_mem_nhds hε)
    rcases (Filter.eventually_atTop.1 hevent) with ⟨N, hN⟩
    refine ⟨K + N, ?_⟩
    intro k hk
    let i : ℕ := k + 1 - K
    have hiN : N ≤ i := by dsimp [i]; omega
    have hindex : K + i = k + 1 := by dsimp [i]; omega
    have hAk : A (k + 1) < ε := by
      have := hN i hiN
      simpa [AT, hindex] using this
    have hgap : 0 ≤ gap (k + 1) := hgap_nonneg k (by omega)
    have hD : 0 < ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) :=
      mul_pos (sq_pos_of_pos (by positivity)) (hinc.1 _)
    have henergy : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ A (k + 1) := by
      have hWgap : β (k + 1) * gap (k + 1) ≤ W (k + 1) := by
        dsimp [W]
        linarith [sq_nonneg ‖d (k + 1)‖]
      have henergy' := mul_le_mul_of_nonneg_left hWgap
        (sq_nonneg ((k + 1 : ℕ) : ℝ))
      simpa [A, mul_assoc, mul_left_comm, mul_comm] using henergy'
    rw [abs_of_nonneg hgap]
    have hnum : gap (k + 1) * (((k + 1 : ℕ) : ℝ)^2 * β (k + 1)) ≤ A (k + 1) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using henergy
    have hdiv : gap (k + 1) ≤ ε / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1)) :=
      (le_div_iff₀ hD).mpr (le_trans hnum (le_of_lt hAk))
    simpa [div_eq_mul_inv] using hdiv
