import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.prop_3

/-- Remark 4 with the domain condition at the initial positive index. -/
theorem theta_shifted_value_summability {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α θ : ℝ) (β a l : ℕ → ℝ) (x ξ : ℕ → H)
    (hα : 1 + θ / 2 < α) (hαbase : 1 < α)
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
        θ • (x k - x (k - 1)) + (k : ℝ) • (β k • ξ k) = 0)
    (hinit : Φ (x 1) ≠ ⊤) :
    (∀ k : ℕ, 0 < k → Φ (x k) ≠ ⊤ ∧ Φ (x k) ≠ ⊥) ∧
    Summable (fun k : ℕ => (k : ℝ) * β k *
      (EReal.toReal (Φ (x k)) - EReal.toReal (ERealFunction.minimumValue Φ))) := by
  have h := (theta_ipa_velocity_summability Φ α θ β a l x ξ hα hαbase hΦ hΦlsc
    hminfinite hargmin hβ hparams hIPA hstep).2.2
  refine ⟨?_, ?_⟩
  · intro k hk
    refine ⟨?_, hΦ.1.1 _⟩
    by_cases hfirst : k = 1
    · simpa [hfirst] using hinit
    · have hkprev : 0 < k - 1 := by omega
      have heq : k - 1 + 1 = k := by omega
      have hsub := (hstep (k - 1) hkprev).1
      rw [heq] at hsub
      rcases hΦ.1.2 with ⟨u, hu⟩
      rw [ERealFunction.mem_dom_iff] at hu
      intro htop
      have hs := hsub u
      change Φ (x k) + (inner ℝ (ξ (k - 1)) (u - x k) : EReal) ≤ Φ u at hs
      rw [htop] at hs
      simp at hs
      exact hu.ne hs
  have hβpos (k : ℕ) (hk : 0 < k) (hθk : θ < (k : ℝ)) : 0 < β k := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hden : 0 < (k : ℝ) + α - θ := by linarith
    have hl := (hIPA k hk).2.2
    rw [(hparams k hk).2] at hl
    exact (mul_pos_iff_of_pos_left hkR).mp ((div_pos_iff_of_pos_right hden).mp hl)
  rcases hβ with ⟨k₁, ρ, hρ, hplus⟩
  let g : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  let s : ℕ → ℝ := fun j => (j : ℝ) * β j * g (j + 1)
  let t : ℕ → ℝ := fun j => (j : ℝ) * β j * g j
  have hs : Summable s := by simpa [s, g] using h
  rcases exists_nat_gt θ with ⟨Nθ, hNθ⟩
  let K : ℕ := max (max 1 k₁) Nθ
  have hKone : 1 ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKβ : k₁ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKNθ : Nθ ≤ K := le_max_right _ _
  let C : ℝ := 1 + |α - 2 - ρ * (α - 1)|
  have hratio : ∀ j : ℕ, K ≤ j →
      0 ≤ ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ∧
        ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ≤ C := by
    intro j hj
    have hjone : 1 ≤ j := hKone.trans hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjone
    have hθj : θ < (j : ℝ) :=
      lt_of_lt_of_le hNθ (by exact_mod_cast hKNθ.trans hj)
    have hpr : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have hβj := hβpos j hjone hθj
    have hβnext := hβpos (j + 1) (Nat.succ_pos j) (hθj.trans_le (by exact_mod_cast Nat.le_succ j))
    have hden : 0 < (j : ℝ) * β j := mul_pos hjr hβj
    have hnum : 0 < ((j + 1 : ℕ) : ℝ) * β (j + 1) :=
      mul_pos hpr hβnext
    have hdenθ : 0 < ((j + 2 : ℕ) : ℝ) - θ := by
      norm_num [Nat.cast_add, Nat.cast_one]
      linarith
    have hmul : ((j + 1 : ℕ) : ℝ) * β (j + 1) ≤
        ((j : ℝ) * ((j : ℝ) + α - θ - ρ * (α - 1)) * β j) /
          (((j + 2 : ℕ) : ℝ) - θ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * β (j + 1) ≤
            ((j + 1 : ℕ) : ℝ) *
              ((j : ℝ) * ((j : ℝ) + α - θ - ρ * (α - 1)) /
                (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) - θ)) * β j) :=
          mul_le_mul_of_nonneg_left (hplus j (hKβ.trans hj)) hpr.le
        _ = ((j : ℝ) * ((j : ℝ) + α - θ - ρ * (α - 1)) * β j) /
              (((j + 2 : ℕ) : ℝ) - θ) := by
          field_simp [ne_of_gt hpr, ne_of_gt hdenθ]
    have hratio' : ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ≤
        ((j : ℝ) + α - θ - ρ * (α - 1)) / (((j + 2 : ℕ) : ℝ) - θ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j) ≤
            (((j : ℝ) * ((j : ℝ) + α - θ - ρ * (α - 1)) * β j) /
              (((j + 2 : ℕ) : ℝ) - θ)) / ((j : ℝ) * β j) :=
          div_le_div_of_nonneg_right hmul hden.le
        _ = ((j : ℝ) + α - θ - ρ * (α - 1)) /
              (((j + 2 : ℕ) : ℝ) - θ) := by
          field_simp [ne_of_gt hjr, ne_of_gt hβj, ne_of_gt hdenθ]
    have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by
      push_cast
      ring
    have hone : 1 ≤ ((j + 2 : ℕ) : ℝ) - θ := by
      rw [hcast]
      linarith
    have hC : ((j : ℝ) + α - θ - ρ * (α - 1)) /
          (((j + 2 : ℕ) : ℝ) - θ) ≤ C := by
      apply (div_le_iff₀ hdenθ).2
      dsimp [C]
      rw [hcast]
      nlinarith [le_abs_self (α - 2 - ρ * (α - 1)),
        mul_nonneg (abs_nonneg (α - 2 - ρ * (α - 1))) (sub_nonneg.mpr hone)]
    exact ⟨div_nonneg hnum.le hden.le, hratio'.trans hC⟩
  have hbound : ∀ i : ℕ, ‖t (K + i + 1)‖ ≤ C * ‖s (K + i)‖ := by
    intro i
    let j := K + i
    have hj : K ≤ j := Nat.le_add_right _ _
    rcases hratio j hj with ⟨hrnonneg, hrle⟩
    have hjone := hKone.trans hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjone
    have hβj := hβpos j hjone (lt_of_lt_of_le hNθ (by exact_mod_cast hKNθ.trans hj))
    have hrewrite : t (j + 1) =
        (((j + 1 : ℕ) : ℝ) * β (j + 1) / ((j : ℝ) * β j)) * s j := by
      dsimp [t, s]
      field_simp [ne_of_gt hjr, ne_of_gt hβj]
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
  simpa [t, g] using ht
