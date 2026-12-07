import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2

/-- Corollary 2.3, nonincreasing case: `γ > 0`, `Γ ≥ 1 / γ`, and `Γ` is nondecreasing. -/
theorem cor_1_nonincreasing (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hγmono : AntitoneOn γ (Set.Ici t₀)) :
    (∀ t ≥ t₀, 0 < γ t) ∧ (∀ t ≥ t₀, 1 / γ t ≤ Γ t) ∧ MonotoneOn Γ (Set.Ici t₀) := by
  have hγpos (t : ℝ) (ht : t₀ ≤ t) : 0 < γ t := by
    by_contra! hzero
    have hvanish (s : ℝ) (hs : t ≤ s) : γ s = 0 :=
      le_antisymm ((hγmono ht (ht.trans hs) hs).trans hzero) (hγnonneg s (ht.trans hs))
    have hconst (s : ℝ) (hs : t ≤ s) : p s = p t := by
      rw [hp s (ht.trans hs), hp t ht]
      have hγab (a b : ℝ) (ha : t₀ ≤ a) (hab : a ≤ b) :
          IntervalIntegrable γ MeasureTheory.volume a b :=
        (hγ.mono (fun u (hu : u ∈ Set.Icc a b) => ha.trans hu.1)).intervalIntegrable_of_Icc hab
      have hzeroInt : (∫ u in t..s, γ u) = 0 := by
        have heq : (∫ u in t..s, γ u) = ∫ _u in t..s, (0 : ℝ) :=
          intervalIntegral.integral_congr (by
            intro u hu
            rw [Set.uIcc_of_le hs] at hu
            exact hvanish u hu.1)
        simpa using heq
      rw [← intervalIntegral.integral_add_adjacent_intervals (hγab _ _ le_rfl ht)
        (hγab _ _ ht hs), hzeroInt, add_zero]
    have htail := (h₀.mono_set (Set.Ici_subset_Ici.mpr ht)).congr_fun
      (fun s hs => congrArg Inv.inv (hconst s hs)) measurableSet_Ici
    have hne : (p t)⁻¹ ≠ 0 := inv_ne_zero (hp t ht ▸ (Real.exp_pos _).ne')
    simpa [MeasureTheory.integrableOn_const_iff, hne, Real.volume_Ici] using htail
  have hΓderivWithin : ∀ t, t₀ ≤ t →
      HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t := by
    exact (prop_1 t₀ γ p Γ hγ hγnonneg hp h₀ hΓ).1
  have hbound : ∀ t ≥ t₀, 1 / γ t ≤ Γ t := by
    exact (prop_2 t₀ γ γ p Γ hγ hγnonneg hγpos hp h₀ hΓ).1
      ⟨hγmono, fun _ _ => le_rfl⟩
  have hΓcont : ContinuousOn Γ (Set.Ici t₀) := by
    intro u hu
    exact (hΓderivWithin u hu).continuousWithinAt
  have hΓdiff : DifferentiableOn ℝ Γ (interior (Set.Ici t₀)) := by
    intro u hu
    rw [interior_Ici] at hu
    exact ((hΓderivWithin u hu.le).hasDerivAt (Ici_mem_nhds hu)).differentiableAt.differentiableWithinAt
  have hderiv_nonneg : ∀ u ∈ interior (Set.Ici t₀), 0 ≤ deriv Γ u := by
    intro u hu
    rw [interior_Ici] at hu
    have hderivAt := (hΓderivWithin u hu.le).hasDerivAt (Ici_mem_nhds hu)
    rw [hderivAt.deriv]
    have hone : 1 = γ u * (1 / γ u) := by
      field_simp [ne_of_gt (hγpos u hu.le)]
    have hmul : γ u * (1 / γ u) ≤ γ u * Γ u :=
      mul_le_mul_of_nonneg_left (hbound u hu.le) (hγpos u hu.le).le
    linarith
  have hmono : MonotoneOn Γ (Set.Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) hΓcont hΓdiff hderiv_nonneg
  exact ⟨hγpos, hbound, hmono⟩

/-- Corollary 2.3, nondecreasing case. The product bound also covers zero damping. -/
theorem cor_1_nondecreasing (t₀ : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hγmono : MonotoneOn γ (Set.Ici t₀)) :
    (∀ t ≥ t₀, γ t * Γ t ≤ 1) ∧ AntitoneOn Γ (Set.Ici t₀) := by
  have hΓderivWithin : ∀ t, t₀ ≤ t →
      HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici t₀) t := by
    exact (prop_1 t₀ γ p Γ hγ hγnonneg hp h₀ hΓ).1
  have hbound (t : ℝ) (ht : t₀ ≤ t) : γ t * Γ t ≤ 1 := by
    rcases (hγnonneg t ht).eq_or_lt with hz | hpos
    · simp [← hz]
    let P : ℝ → ℝ := fun s => p s / p t
    have hpt : p t ≠ 0 := hp t ht ▸ (Real.exp_pos _).ne'
    have hP (s : ℝ) (hs : t ≤ s) : P s = Real.exp (∫ u in t..s, γ u) := by
      have hi (a b : ℝ) (ha : t₀ ≤ a) (hab : a ≤ b) :
          IntervalIntegrable γ MeasureTheory.volume a b :=
        (hγ.mono (fun u (hu : u ∈ Set.Icc a b) => ha.trans hu.1)).intervalIntegrable_of_Icc hab
      dsimp [P]
      rw [hp s (ht.trans hs), hp t ht, ← Real.exp_sub,
        ← intervalIntegral.integral_add_adjacent_intervals (hi _ _ le_rfl ht) (hi _ _ ht hs)]
      congr 1
      ring
    have hPinv (s : ℝ) : (P s)⁻¹ = p t * (p s)⁻¹ := by
      simp [P, div_eq_mul_inv, mul_inv_rev]
    have hPint : MeasureTheory.IntegrableOn (fun s => (P s)⁻¹) (Set.Ici t) := by
      simpa only [hPinv] using (h₀.mono_set (Set.Ici_subset_Ici.mpr ht)).const_mul (p t)
    have hG (u : ℝ) (hu : t ≤ u) :
        Γ u = P u * ∫ s, if u ≤ s then (P s)⁻¹ else 0 := by
      rw [hΓ u (ht.trans hu)]
      have heq : (fun s => if u ≤ s then (P s)⁻¹ else 0) =
          fun s => p t * (if u ≤ s then (p s)⁻¹ else 0) := by
        funext s
        split_ifs <;> simp [hPinv]
      rw [heq, MeasureTheory.integral_const_mul]
      dsimp [P]
      field_simp
    have hb := (prop_2 t γ γ P Γ (hγ.mono (Set.Ici_subset_Ici.mpr ht))
      (fun s hs => hγnonneg s (ht.trans hs))
      (fun s hs => hpos.trans_le (hγmono ht (ht.trans hs) hs))
      hP hPint hG).2 ⟨hγmono.mono (Set.Ici_subset_Ici.mpr ht), fun _ _ => le_rfl⟩ t le_rfl
    simpa [mul_comm] using (le_div_iff₀ hpos).mp hb
  have hΓcont : ContinuousOn Γ (Set.Ici t₀) := by
    intro u hu
    exact (hΓderivWithin u hu).continuousWithinAt
  have hΓdiff : DifferentiableOn ℝ Γ (interior (Set.Ici t₀)) := by
    intro u hu
    rw [interior_Ici] at hu
    exact ((hΓderivWithin u hu.le).hasDerivAt (Ici_mem_nhds hu)).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ u ∈ interior (Set.Ici t₀), deriv Γ u ≤ 0 := by
    intro u hu
    rw [interior_Ici] at hu
    have hderivAt := (hΓderivWithin u hu.le).hasDerivAt (Ici_mem_nhds hu)
    rw [hderivAt.deriv]
    exact sub_nonpos.mpr (hbound u hu.le)
  have hanti : AntitoneOn Γ (Set.Ici t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀) hΓcont hΓdiff hderiv_nonpos
  exact ⟨hbound, hanti⟩
