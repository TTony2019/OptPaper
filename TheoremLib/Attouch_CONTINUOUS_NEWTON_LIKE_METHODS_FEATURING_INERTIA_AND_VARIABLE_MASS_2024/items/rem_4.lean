import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lem_3
import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.ext_def_5

namespace AttouchContinuousNewton

set_option linter.unusedVariables false in
/-- Remark 4.6 records the polynomial family of decay functions cited as
examples for Assumption 5. -/
noncomputable def PolynomialDecayExample (ε₀ α₀ : ℝ) (a b : ℕ) (ha : 0 < a) : ℝ → ℝ × ℝ :=
  fun t => (ε₀ / (t + 1)^a, α₀ / (t + 1)^b)

private lemma polynomial_reciprocal_integrable (C : ℝ) (n : ℕ) (hn : 1 < n) :
    MeasureTheory.IntegrableOn (fun t : ℝ => C / (t + 1) ^ n) (Set.Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hpow : MeasureTheory.IntegrableOn (fun t : ℝ => (t + 1) ^ (-(n : ℤ) : ℝ)) (Set.Ioi 0) := by
    apply integrableOn_add_rpow_Ioi_of_lt
    · exact_mod_cast (show -(n : ℤ) < -1 by omega)
    · norm_num
  have hpow' : MeasureTheory.IntegrableOn
      (fun t : ℝ => (t + 1) ^ (-(n : ℤ))) (Set.Ioi 0) := by
    apply MeasureTheory.IntegrableOn.congr_fun hpow _ measurableSet_Ioi
    intro t ht
    change (t + 1) ^ (-(n : ℤ) : ℝ) = (t + 1) ^ (-(n : ℤ))
    convert Real.rpow_intCast (t + 1) (-(n : ℤ)) using 1; norm_num
  have hmul : MeasureTheory.IntegrableOn
      (fun t : ℝ => C * (t + 1) ^ (-(n : ℤ))) (Set.Ioi 0) :=
    (show MeasureTheory.Integrable (fun t : ℝ => (t + 1) ^ (-(n : ℤ)))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) from hpow').const_mul C
  apply MeasureTheory.IntegrableOn.congr_fun hmul _ measurableSet_Ioi
  intro t ht
  change C * (t + 1) ^ (-(n : ℤ)) = C / (t + 1) ^ n
  rw [zpow_neg, zpow_natCast]
  simp [div_eq_mul_inv]

private lemma polynomial_deriv_on (c : ℝ) (n : ℕ) {t : ℝ} (ht : -1 < t) :
    deriv (fun u : ℝ => c / (u + 1) ^ n) t =
      (-c * n) / (t + 1) ^ (n + 1) := by
  have hne : (t + 1) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have h := (hasDerivAt_const t c).div
    (((hasDerivAt_id t).add_const 1).pow n) hne
  cases n with
  | zero => simp
  | succ n =>
    convert h.deriv using 1; simp [pow_succ]; field_simp

/-- The polynomial decay family from Remark 4.6 satisfies Assumption 5. -/
theorem polynomial_decay_satisfies_assumption5 (ε₀ α₀ : ℝ) (a b : ℕ) (ha : 0 < a) :
    Assumption5 (fun t => α₀ / (t + 1)^b) (fun t => ε₀ / (t + 1)^a) ∧
      (∃ ε₀ a : ℝ, ¬ MeasureTheory.IntegrableOn (fun t => ε₀ / (t + 1)^a) (Set.Ici 0)) ∧
      (∃ α₀ : ℝ, (fun _ : ℝ => α₀) = fun t => α₀ / (t + 1)^(0 : ℕ)) := by
  have deriv1 (c : ℝ) (n : ℕ) {t : ℝ} (ht : -1 < t) :
      deriv (fun u : ℝ => c / (u + 1) ^ n) t =
        (-c * n) / (t + 1) ^ (n + 1) :=
    polynomial_deriv_on c n ht
  have deriv2 (c : ℝ) (n : ℕ) {t : ℝ} (ht : -1 < t) :
      deriv (deriv (fun u : ℝ => c / (u + 1) ^ n)) t =
        (-(-c * n) * (n + 1)) / (t + 1) ^ (n + 1 + 1) := by
    have hloc : deriv (fun u : ℝ => c / (u + 1) ^ n) =ᶠ[nhds t]
        fun u => (-c * n) / (u + 1) ^ (n + 1) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      exact deriv1 c n hu
    rw [hloc.deriv_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using deriv1 (-c * n) (n + 1) ht
  have deriv3 (c : ℝ) (n : ℕ) {t : ℝ} (ht : -1 < t) :
      deriv (deriv (deriv (fun u : ℝ => c / (u + 1) ^ n))) t =
        (-(-(-c * n) * (n + 1)) * (n + 1 + 1)) / (t + 1) ^ (n + 1 + 1 + 1) := by
    have hloc : deriv (deriv (fun u : ℝ => c / (u + 1) ^ n)) =ᶠ[nhds t]
        fun u => (-(-c * n) * (n + 1)) / (u + 1) ^ (n + 1 + 1) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      exact deriv2 c n hu
    rw [hloc.deriv_eq]
    simpa only [Nat.cast_add, Nat.cast_one] using
      deriv1 (-(-c * n) * (n + 1)) (n + 1 + 1) ht
  have hderiv1 (c : ℝ) (n : ℕ) :
      MeasureTheory.IntegrableOn (deriv (fun t : ℝ => c / (t + 1) ^ n)) (Set.Ici 0) := by
    cases n with
    | zero => simp
    | succ n =>
      apply (polynomial_reciprocal_integrable (-c * (n + 1)) (n + 1 + 1) (by omega)).congr_fun
        _ measurableSet_Ici
      intro t ht
      change 0 ≤ t at ht
      simpa only [Nat.cast_add, Nat.cast_one] using (deriv1 c (n + 1) (by linarith)).symm
  have hderiv2 (c : ℝ) (n : ℕ) :
      MeasureTheory.IntegrableOn (deriv (deriv (fun t : ℝ => c / (t + 1) ^ n))) (Set.Ici 0) := by
    apply (polynomial_reciprocal_integrable (-(-c * n) * (n + 1)) (n + 1 + 1) (by omega)).congr_fun
      _ measurableSet_Ici
    intro t ht
    change 0 ≤ t at ht
    exact (deriv2 c n (by linarith)).symm
  have hderiv3 (c : ℝ) (n : ℕ) :
      MeasureTheory.IntegrableOn (deriv (deriv (deriv (fun t : ℝ => c / (t + 1) ^ n)))) (Set.Ici 0) := by
    apply (polynomial_reciprocal_integrable (-(-(-c * n) * (n + 1)) * (n + 1 + 1))
      (n + 1 + 1 + 1) (by omega)).congr_fun _ measurableSet_Ici
    intro t ht
    change 0 ≤ t at ht
    exact (deriv3 c n (by linarith)).symm
  refine ⟨{
    epsilon_deriv_integrable := hderiv1 ε₀ a
    epsilon_second_deriv_integrable := hderiv2 ε₀ a
    epsilon_third_deriv_integrable := hderiv3 ε₀ a
    alpha_deriv_integrable := hderiv1 α₀ b
    alpha_second_deriv_integrable := hderiv2 α₀ b
    alpha_third_deriv_integrable := hderiv3 α₀ b
    epsilon_tends_to_zero := ?_
    square_deriv_over_epsilon_integrable := ?_
  }, ?_, ?_⟩
  · have hshift : Filter.Tendsto (fun t : ℝ => t + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id
    have hpow : Filter.Tendsto (fun t : ℝ => t ^ (-(a : ℤ))) Filter.atTop (nhds 0) :=
      tendsto_zpow_atTop_zero (by omega)
    have heq : (fun t : ℝ => ε₀ / (t + 1) ^ a) =
        fun t => ε₀ * (t + 1) ^ (-(a : ℤ)) := by
      funext t
      rw [zpow_neg, zpow_natCast]
      simp [div_eq_mul_inv]
    rw [heq]
    simpa using (hpow.comp hshift).const_mul ε₀
  · by_cases hε : ε₀ = 0
    · subst ε₀
      simp
    · apply (polynomial_reciprocal_integrable (ε₀ * (a : ℝ) ^ 2) (a + 1 + 1)
        (by omega)).congr_fun _ measurableSet_Ici
      intro t ht
      change 0 ≤ t at ht
      change ε₀ * (a : ℝ) ^ 2 / (t + 1) ^ (a + 1 + 1) =
        (deriv (fun t : ℝ => ε₀ / (t + 1) ^ a) t) ^ 2 / (ε₀ / (t + 1) ^ a)
      rw [deriv1 ε₀ a (by linarith)]
      have htne : t + 1 ≠ 0 := by linarith
      field_simp [hε, htne, pow_ne_zero]
      ring
  · refine ⟨1, 1, ?_⟩
    intro h
    apply not_integrableOn_Ici_inv
    have hpre : (fun t : ℝ => t + 1) ⁻¹' Set.Ici 1 = Set.Ici 0 := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Ici]
      constructor <;> intro ht <;> linarith
    have hcomp : MeasureTheory.IntegrableOn
        ((fun u : ℝ => u⁻¹) ∘ fun t : ℝ => t + 1) (Set.Ici 0) := by
      simpa [Function.comp_def, Real.rpow_one] using h
    have htransport := (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (1 : ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.addRight (1 : ℝ)).measurableEmbedding (f := fun u : ℝ => u⁻¹) (s := Set.Ici 1)
    rw [hpre] at htransport
    exact htransport.mp hcomp
  · exact ⟨α₀, by funext t; simp⟩

end AttouchContinuousNewton
