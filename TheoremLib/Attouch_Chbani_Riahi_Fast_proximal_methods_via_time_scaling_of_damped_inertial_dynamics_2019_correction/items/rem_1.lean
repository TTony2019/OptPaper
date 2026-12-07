import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.prop_1

set_option maxHeartbeats 800000
private theorem summable_weighted_values_of_shift (β g : ℕ → ℝ)
    (α : ℝ) (hβpos : ∀ k : ℕ, 0 < k → 0 < β k) (hβ : ∃ k₁ : ℕ, ∀ k : ℕ, k ≥ k₁ →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k)
    (h : Summable (fun k : ℕ => (k : ℝ) * β k * g (k + 1))) :
    Summable (fun k : ℕ => (k : ℝ) * β k * g k) := by
  rcases hβ with ⟨k₁, hk₁⟩
  let s : ℕ → ℝ := fun j => (j : ℝ) * β j * g (j + 1)
  let t : ℕ → ℝ := fun j => (j : ℝ) * β j * g j
  have hs : Summable s := h
  let K : ℕ := max 1 k₁
  have hKone : 1 ≤ K := le_max_left _ _
  let C : ℝ := 1 + |α - 2|
  have hratio : ∀ j : ℕ, K ≤ j →
      0 ≤ ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ∧
        ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ≤ C := by
    intro j hj
    have hjone : 1 ≤ j := hKone.trans hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjone
    have hpr : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have hden : 0 < (j : ℝ) * β j := mul_pos hjr (hβpos j hjone)
    have hnum : 0 < ((j + 1 : ℕ) : ℝ) * β (j + 1) :=
      mul_pos hpr (hβpos (j + 1) (Nat.succ_pos j))
    have hmul : ((j + 1 : ℕ) : ℝ) * β (j + 1) ≤
        ((j : ℝ) * ((j : ℝ) + α - 1) * β j) / ((j + 1 : ℕ) : ℝ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * β (j + 1) ≤
            ((j + 1 : ℕ) : ℝ) *
              ((j : ℝ) * ((j : ℝ) + α - 1) /
                ((j + 1 : ℕ) : ℝ) ^ 2 * β j) :=
          mul_le_mul_of_nonneg_left (hk₁ j ((le_max_right 1 k₁).trans hj)) hpr.le
        _ = ((j : ℝ) * ((j : ℝ) + α - 1) * β j) /
              ((j + 1 : ℕ) : ℝ) := by
          field_simp
    have hratio' : ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ≤
        ((j : ℝ) + α - 1) / ((j + 1 : ℕ) : ℝ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ≤
            (((j : ℝ) * ((j : ℝ) + α - 1) * β j) /
              ((j + 1 : ℕ) : ℝ)) / ((j : ℝ) * β j) :=
          div_le_div_of_nonneg_right hmul hden.le
        _ = ((j : ℝ) + α - 1) / ((j + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt (hβpos j hjone)]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      push_cast
      ring
    have hpone : 1 ≤ ((j + 1 : ℕ) : ℝ) := by rw [hcast]; linarith
    have hC : ((j : ℝ) + α - 1) / ((j + 1 : ℕ) : ℝ) ≤ C := by
      apply (div_le_iff₀ hpr).2
      dsimp [C]
      rw [hcast]
      nlinarith [le_abs_self (α - 2),
        mul_nonneg (abs_nonneg (α - 2)) (show 0 ≤ (j : ℝ) from hjr.le)]
    exact ⟨div_nonneg hnum.le hden.le, hratio'.trans hC⟩
  have hbound : ∀ i : ℕ, ‖t (K + i + 1)‖ ≤ C * ‖s (K + i)‖ := by
    intro i
    let j := K + i
    have hj : K ≤ j := Nat.le_add_right _ _
    have hjpos : 0 < j := hKone.trans hj
    rcases hratio j hj with ⟨hrnonneg, hrle⟩
    have hjr : 0 < (j : ℝ) := by
      exact_mod_cast hjpos
    have hrewrite : t (j + 1) =
        (((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j)) * s j := by
      dsimp [t, s]
      field_simp [ne_of_gt (mul_pos hjr (hβpos j hjpos)), ne_of_gt (hβpos j hjpos)]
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
  exact ht

/-- Remark 2 with the domain condition at the initial positive index. -/
theorem shifted_value_summability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = 0)
    (hinit : Φ (x 1) ≠ ⊤) :
    (∀ k : ℕ, 0 < k → Φ (x k) ≠ ⊤ ∧ Φ (x k) ≠ ⊥) ∧
    Summable (fun k : ℕ => (k : ℝ) * β k *
      (EReal.toReal (Φ (x k)) - EReal.toReal (ERealFunction.minimumValue Φ))) := by
  have hshift := (ipa_velocity_summability Φ α β a l x ξ hα hΦ hΦlsc
    hminfinite hargmin hβpos hβ hinc).2.2
  rcases (satisfiesGrowthConditionPlus_iff_growthGamma α β).mp hβ with ⟨k₁, ρ, hρ, hΓ⟩
  have hordinary : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k := by
    refine ⟨max 1 k₁, fun k hk => ?_⟩
    have hkpos : 0 < k := (le_max_left 1 k₁).trans hk
    have hnonneg : 0 ≤ ρ * (α - 1) * (k : ℝ) * β k :=
      mul_nonneg (mul_nonneg (mul_nonneg hρ.le (by linarith)) (by positivity))
        (hβpos k hkpos).le
    have hΓk := hnonneg.trans (hΓ k ((le_max_right 1 k₁).trans hk))
    unfold growthGamma at hΓk
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [hΓk]
  refine ⟨?_, summable_weighted_values_of_shift β _ α hβpos hordinary hshift⟩
  intro k hk
  refine ⟨?_, hΦ.1.1 _⟩
  by_cases h : k = 1
  · simpa [h] using hinit
  · have hkprev : 0 < k - 1 := by omega
    have heq : k - 1 + 1 = k := by omega
    have hsub := (hinc.2 (k - 1) hkprev).1
    rw [heq] at hsub
    rcases hΦ.1.2 with ⟨u, hu⟩
    rw [ERealFunction.mem_dom_iff] at hu
    intro htop
    have hs := hsub u
    change Φ (x k) + (inner ℝ (ξ (k - 1)) (u - x k) : EReal) ≤ Φ u at hs
    rw [htop] at hs
    simp at hs
    exact hu.ne hs
