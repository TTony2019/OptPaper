import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.cor_2

private theorem not_integrableOn_Ici_const_pos (a c : ℝ) (hc : 0 < c) :
    ¬ MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Set.Ici a) := by
  intro hInt
  rcases ((MeasureTheory.integrableOn_const_iff).mp hInt) with hzero | hfinite
  · exact (ne_of_gt hc) (by simpa using hzero)
  · simp at hfinite

/-- Remark 3.7: a positive upper bound on `γ` gives the lower bound `Γ ≥ 1 / m`. -/
theorem rem_1_Gamma_lower_bound (t₀ m : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hm : 0 < m) (hbound : ∀ t ≥ t₀, γ t ≤ m) :
    ∀ t ≥ t₀, 1 / m ≤ Γ t :=
  cor_2_upper_bound t₀ m γ p Γ hγ hγnonneg hp h₀ hΓ hm hbound

/-- A consequence of the lower bound in Remark 3.7 is nonintegrability of `Γ`. -/
theorem rem_1_h2 (t₀ m : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hm : 0 < m) (hbound : ∀ t ≥ t₀, γ t ≤ m) :
    ¬ MeasureTheory.IntegrableOn Γ (Set.Ici t₀) := by
  intro hInt
  let c : ℝ := 1 / m
  have hc : 0 < c := by
    dsimp [c]
    exact one_div_pos.mpr hm
  have hc0 : 0 ≤ c := hc.le
  have hlower : ∀ t, t ∈ Set.Ici t₀ → c ≤ Γ t := by
    intro t ht
    dsimp [c]
    exact rem_1_Gamma_lower_bound t₀ m γ p Γ hγ hγnonneg hp h₀ hΓ hm hbound t ht
  have hΓ0 : ∀ t, t ∈ Set.Ici t₀ → 0 ≤ Γ t := by
    intro t ht
    exact hc0.trans (hlower t ht)
  have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => c) (Set.Ici t₀) := by
    refine hInt.mono' MeasureTheory.aestronglyMeasurable_const ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ici] with t ht
    simpa [Real.norm_of_nonneg hc0, Real.norm_of_nonneg (hΓ0 t ht)] using hlower t ht
  exact not_integrableOn_Ici_const_pos t₀ c hc hconst
