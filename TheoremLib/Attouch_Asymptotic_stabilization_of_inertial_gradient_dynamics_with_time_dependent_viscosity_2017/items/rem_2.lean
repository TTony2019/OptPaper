import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_3

/-- Remark 3.14 discusses the damping assumptions. -/
theorem rem_2 (t₀ c : ℝ) (γ p Γ : ℝ → ℝ) (hc : 0 ≤ c ∧ c < 1)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀)) (hpos : ∀ t ≥ t₀, 0 < γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (h : ∀ t ≥ t₀, derivWithin γ (Set.Ici t₀) t / γ t ^ 2 ≥ -c) :
    MeasureTheory.IntegrableOn (fun t => (p t)⁻¹) (Set.Ici t₀) ∧
    (c ≤ 1 / 3 → ∃ t₁ ≥ t₀, ∀ t ≥ t₁, γ t * Γ t ≤ 3 / 2) ∧
    (c < 1 / 3 → ∃ t₁ ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ t₁, γ t * Γ t ≤ m) := by
  have hpos' : ∀ t ≥ t₀, 0 < γ t ∧ 0 < p t := by
    intro t ht
    refine ⟨hpos t ht, ?_⟩
    rw [hp t]
    exact Real.exp_pos _
  let a := t₀ + 1
  have ha₀ : t₀ < a := lt_add_one t₀
  have hderiv : ∀ t ≥ a, deriv γ t / γ t ^ 2 ≥ -c := by
    intro t ht
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (ha₀.trans_le ht))]
    exact h t (ha₀.le.trans ht)
  obtain ⟨_, _, _, _, _, hpInv, hΓbound, _⟩ :=
    prop_3 t₀ a c γ Γ p hc ha₀.le hpos' hγdiff hp hΓ hderiv
  have hden : 0 < 1 - c := sub_pos.mpr hc.2
  have hbound : ∀ t ≥ a, γ t * Γ t ≤ 1 / (1 - c) := by
    intro t ht
    have hγpos := hpos t (ha₀.le.trans ht)
    calc
      γ t * Γ t ≤ γ t * (1 / ((1 - c) * γ t)) :=
        mul_le_mul_of_nonneg_left (hΓbound t ht) hγpos.le
      _ = 1 / (1 - c) := by field_simp [hγpos.ne', hden.ne']
  refine ⟨hpInv, ?_, ?_⟩
  · intro hcThird
    exact ⟨a, ha₀.le, fun t ht => (hbound t ht).trans
      ((div_le_iff₀ hden).2 (by linarith))⟩
  · intro hcThird
    exact ⟨a, ha₀.le, 1 / (1 - c), (div_lt_iff₀ hden).2 (by linarith), hbound⟩
