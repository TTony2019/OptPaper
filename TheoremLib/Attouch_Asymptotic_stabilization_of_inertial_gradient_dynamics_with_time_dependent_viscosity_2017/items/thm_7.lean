import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.cor_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_8
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_4
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.thm_5

private theorem thm_7_strict_h1plus {c : ℝ} (hc : 0 ≤ c ∧ c < 1 / 3) :
    ∃ m : ℝ, m < 3 / 2 ∧ 1 / (1 - c) ≤ m := by
  let m : ℝ := (1 / (1 - c) + 3 / 2) / 2
  have hden : 0 < 1 - c := by linarith [hc.2]
  have hlt : 1 / (1 - c) < 3 / 2 := by
    apply (div_lt_iff₀ hden).2
    nlinarith [hc.2]
  refine ⟨m, ?_, ?_⟩ <;> dsimp [m] <;> linarith

private theorem thm_7_integrableOn_Ici_of_prefix_tail {f : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₁ : t₀ ≤ t₁) (hprefix : MeasureTheory.IntegrableOn f (Set.Icc t₀ t₁))
    (htail : MeasureTheory.IntegrableOn f (Set.Ici t₁)) :
    MeasureTheory.IntegrableOn f (Set.Ici t₀) := by
  have hset : Set.Icc t₀ t₁ ∪ Set.Ici t₁ = Set.Ici t₀ := by
    ext t
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    constructor
    · rintro (ht | ht) <;> linarith
    · intro ht
      by_cases h : t ≤ t₁
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (le_of_not_ge h)
  rw [← hset]
  exact hprefix.union htail

private theorem thm_7_tendsto_of_integrable_velocity {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (t₀ : ℝ) (x : ℝ → H)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hvelocity : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ici t₀)) :
    ∃ xstar, Filter.Tendsto x Filter.atTop (nhds xstar) := by
  have hderivCont : ContinuousOn (deriv x) (Set.Ioi t₀) :=
    (hx.mono Set.Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hderivMeas : MeasureTheory.AEStronglyMeasurable (deriv x)
      (MeasureTheory.volume.restrict (Set.Ioi t₀)) :=
    hderivCont.aestronglyMeasurable measurableSet_Ioi
  have hvelocity' : MeasureTheory.IntegrableOn (fun t => ‖deriv x t‖) (Set.Ioi t₀) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity
  have hderivInt : MeasureTheory.IntegrableOn (deriv x) (Set.Ioi t₀) :=
    (MeasureTheory.integrable_norm_iff hderivMeas).mp hvelocity'
  have hderiv : ∀ t ∈ Set.Ioi t₀, HasDerivAt x (deriv x t) t := by
    intro t ht
    exact (hx.contDiffAt (Ici_mem_nhds ht)).differentiableAt (by norm_num) |>.hasDerivAt
  exact ⟨Filter.atTop.limUnder x,
    MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv hderivInt⟩

private theorem thm_7_integrable_of_bounded_nonneg_partials {f : ℝ → ℝ} {a C : ℝ}
    (hfcont : ContinuousOn f (Set.Ici a)) (hf_nonneg : ∀ t ≥ a, 0 ≤ f t)
    (hpartial : ∀ T ≥ a, (∫ t in a..T, f t) ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  have hlocal : ∀ T : ℝ, MeasureTheory.IntegrableOn f (Set.Ioc a T) := by
    intro T
    by_cases hT : a ≤ T
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      apply ContinuousOn.intervalIntegrable
      exact hfcont.mono (by
        intro t ht
        simpa [min_eq_left hT] using ht.1)
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hT)]
      exact MeasureTheory.integrableOn_empty
  have hIoi : MeasureTheory.IntegrableOn f (Set.Ioi a) := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal
      Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop a] with T hT
    calc
      ∫ t in a..T, ‖f t‖ = ∫ t in a..T, f t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        have hta : a ≤ t := by
          rw [Set.uIoc_of_le hT] at ht
          exact ht.1.le
        exact Real.norm_of_nonneg (hf_nonneg t hta)
      _ ≤ C := hpartial T hT
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi

/-- Theorem 4.1. The eventual differential bound on the damping yields the
decay, integrability, and convergence estimates. -/
theorem thm_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ c : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (xbar : H) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hx : IsInertialGradientTrajectory t₀ γ Phi x)
    (hc : 0 ≤ c ∧ c ≤ 1 / 3)
    (hγdiff : DifferentiableOn ℝ γ (Set.Ici t₀)) (hγpos : ∀ t ≥ t₀, 0 < γ t)
    (hγbound : ∃ t₁ ≥ t₀, ∀ t ≥ t₁, -c ≤ derivWithin γ (Set.Ici t₀) t / γ t ^ 2)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hΓformula : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    (∃ C a, t₀ ≤ a ∧ ∀ t ≥ a, Phi (x t) - Phi xbar ≤ C / Γ t ^ 2) ∧
    (BddAbove ((fun t => ‖x t - xbar‖) '' Set.Ici t₀) →
      ∃ C a, t₀ ≤ a ∧ ∀ t ≥ a, ‖derivWithin x (Set.Ici t₀) t‖ ≤ C / Γ t) ∧
    (c < 1 / 3 →
      (MeasureTheory.IntegrableOn (fun t => Γ t * (Phi (x t) - Phi xbar)) (Set.Ici t₀) ∧
       MeasureTheory.IntegrableOn
         (fun t => γ t * (∫ s in t₀..t, Γ s) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2)
         (Set.Ici t₀) ∧
       ((Filter.Tendsto (fun t => ∫ s in t₀..t, Γ s) Filter.atTop Filter.atTop) →
         (Filter.Tendsto
            (fun t => (Phi (x t) - Phi xbar) * (∫ s in t₀..t, Γ s))
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto
            (fun t => ‖derivWithin x (Set.Ici t₀) t‖ *
              Real.sqrt (∫ s in t₀..t, Γ s)) Filter.atTop (nhds 0) ∧
          ∃ xstar ∈ Optimization.argminSet Phi,
            (∀ f : H →L[ℝ] ℝ,
              Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f xstar))) ∧
            (((interior (Optimization.argminSet Phi)).Nonempty ∨
               (∀ z : H, Phi (-z) = Phi z)) →
              Filter.Tendsto x Filter.atTop (nhds xstar)))))) := by
  let I := Set.Ici t₀
  let v := derivWithin x I
  let gap := fun t => Phi (x t) - Phi xbar
  let W := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + gap t
  let E := fun t => Γ t ^ 2 * gap t +
    (1 / 2 : ℝ) * ‖x t - xbar + Γ t • v t‖ ^ 2
  have hx' : ContDiffOn ℝ 2 x I ∧
      ∀ t ∈ I, DifferentiableAt ℝ Phi (x t) ∧
        derivWithin v I t + γ t • v t + gradient Phi (x t) = 0 := by
    simpa [IsInertialGradientTrajectory, I, v] using hx
  have hγcont := hγdiff.continuousOn
  have hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t := fun t ht => (hγpos t ht).le
  obtain ⟨t₁, _, hbound⟩ := hγbound
  let a := max t₁ (t₀ + 1)
  have ha' : t₀ < a := lt_of_lt_of_le (by linarith) (le_max_right t₁ (t₀ + 1))
  have ha := ha'.le
  have hbound' (t : ℝ) (ht : a ≤ t) : -c ≤ deriv γ t / γ t ^ 2 := by
    have hb := hbound t ((le_max_left t₁ (t₀ + 1)).trans ht)
    rwa [derivWithin_of_mem_nhds (Ici_mem_nhds (ha'.trans_le ht))] at hb
  -- Proposition 2.5 uses the exponential representative on all of ℝ.
  let pExp : ℝ → ℝ := fun t => Real.exp (∫ s in t₀..t, γ s)
  have hpExp (t : ℝ) (ht : t₀ ≤ t) : p t = pExp t := hp t ht
  have hΓExp (t : ℝ) (ht : t₀ ≤ t) :
      Γ t = pExp t * ∫ s, if t ≤ s then (pExp s)⁻¹ else 0 := by
    rw [hΓformula t ht, hpExp t ht]
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with s
    by_cases hs : t ≤ s
    · simp [hs, hpExp s (ht.trans hs)]
    · simp [hs]
  have hden : 0 < 1 - c := by linarith [hc.2]
  have hprop := prop_3 t₀ a c γ Γ pExp ⟨hc.1, by linarith⟩ ha
    (fun t ht => ⟨hγpos t ht, Real.exp_pos _⟩) hγdiff (fun _ => rfl) hΓExp hbound'
  have h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) I := by
    apply hprop.2.2.2.2.2.1.congr_fun _ measurableSet_Ici
    intro t ht
    exact congrArg Inv.inv (hpExp t ht).symm
  have hproduct (t : ℝ) (ht : a ≤ t) : γ t * Γ t ≤ 1 / (1 - c) := by
    have hγt := hγpos t (ha.trans ht)
    calc
      γ t * Γ t ≤ γ t * (1 / ((1 - c) * γ t)) :=
        mul_le_mul_of_nonneg_left (hprop.2.2.2.2.2.2.1 t ht) hγt.le
      _ = 1 / (1 - c) := by field_simp
  have hsmall (t : ℝ) (ht : a ≤ t) : γ t * Γ t ≤ 3 / 2 :=
    (hproduct t ht).trans ((div_le_iff₀ hden).2 (by linarith [hc.2]))
  have hcor := cor_3 t₀ γ p Γ x xbar Phi hconvex hxbar hPhi hx'
    hp hγcont hγnonneg h₀ hΓformula
  obtain ⟨hvalueBound, hvelocityBound⟩ := hcor.1 a ha hsmall
  have hBigOValue : ∃ C a, t₀ ≤ a ∧
      ∀ t ≥ a, Phi (x t) - Phi xbar ≤ C / Γ t ^ 2 := by
    refine ⟨E a, a, ha, ?_⟩
    intro t ht
    simpa [E, gap, v, I] using hvalueBound t ht
  have hBigOVelocity : BddAbove ((fun t => ‖x t - xbar‖) '' I) →
      ∃ C a, t₀ ≤ a ∧ ∀ t ≥ a, ‖v t‖ ≤ C / Γ t := by
    intro hbounded
    refine ⟨Real.sqrt (2 * E a) + sSup ((fun s => ‖x s - xbar‖) '' I), a, ha, ?_⟩
    intro t ht
    simpa [E, gap, v, I] using hvelocityBound hbounded t ht
  refine ⟨hBigOValue, hBigOVelocity, ?_⟩
  intro hcStrict
  obtain ⟨m, hm, hcm⟩ := thm_7_strict_h1plus ⟨hc.1, hcStrict⟩
  have hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m :=
    ⟨a, ha, m, hm, fun t ht => (hproduct t ht).trans hcm⟩
  have hP8 := prop_8 t₀ γ p Γ x Phi xbar hPhi hconvex hxbar hx'
    hγcont hγnonneg hp h₀ hΓformula hstrict
  have hWInt : MeasureTheory.IntegrableOn (fun t => Γ t * W t) I := by
    simpa [I, W, gap, v] using hP8.2.1
  have hVInt : MeasureTheory.IntegrableOn (fun t => Γ t * ‖v t‖ ^ 2) I := by
    simpa [I, v] using hP8.1
  have hGapInt : MeasureTheory.IntegrableOn (fun t => Γ t * gap t) I := by
    have hsub := hWInt.sub (hVInt.const_mul (1 / 2 : ℝ))
    apply hsub.congr_fun
    · intro t ht
      change Γ t * ((1 / 2 : ℝ) * ‖v t‖ ^ 2 + (Phi (x t) - Phi xbar)) -
          (1 / 2 : ℝ) * (Γ t * ‖v t‖ ^ 2) = Γ t * (Phi (x t) - Phi xbar)
      ring
    · exact measurableSet_Ici
  have hWeightedInt : MeasureTheory.IntegrableOn
      (fun t => γ t * (∫ s in t₀..t, Γ s) * ‖v t‖ ^ 2) I := by
    simpa [I, v] using hP8.2.2
  have hRatesAndWeak (hH2 : Filter.Tendsto
      (fun t => ∫ s in t₀..t, Γ s) Filter.atTop Filter.atTop) :
      Filter.Tendsto (fun t => gap t * (∫ s in t₀..t, Γ s))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => ‖v t‖ * Real.sqrt (∫ s in t₀..t, Γ s))
        Filter.atTop (nhds 0) ∧
      ∃ xstar ∈ Optimization.argminSet Phi, ∀ f : H →L[ℝ] ℝ,
        Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (f xstar)) := by
    have hthm2 := thm_2 t₀ γ p Γ x Phi xbar hPhi hconvex hxbar hx
      hγcont hγnonneg hp h₀ hΓformula hstrict hH2
    have hweak := thm_3 t₀ γ p Γ x Phi hPhi hconvex ⟨xbar, hxbar⟩ hx
      hγcont hγnonneg hp h₀ hΓformula hstrict hH2
    rcases hthm2 with ⟨hgapRate, hvelocityRate, _, _⟩
    exact ⟨by simpa [gap] using hgapRate, by simpa [v] using hvelocityRate, hweak⟩
  have hStrong (hcondition :
      (interior (Optimization.argminSet Phi)).Nonempty ∨
        (∀ z : H, Phi (-z) = Phi z)) :
      ∃ xstar, Filter.Tendsto x Filter.atTop (nhds xstar) ∧
        (Filter.Tendsto (fun t => ∫ s in t₀..t, Γ s) Filter.atTop Filter.atTop →
          xstar ∈ Optimization.argminSet Phi) := by
    rcases hcondition with hInterior | hEven
    · obtain ⟨_, xstar, hxstar, hmin⟩ :=
        thm_4 t₀ γ p Γ x Phi hPhi hconvex hInterior hx hγcont hγnonneg
          hp h₀ hΓformula hstrict
      exact ⟨xstar, hxstar, hmin⟩
    · obtain ⟨xstar, hxstar, hmin⟩ :=
        thm_5 t₀ γ p Γ x Phi hPhi hconvex hEven hx hγcont hγnonneg
          hp h₀ hΓformula hstrict
      exact ⟨xstar, hxstar, hmin⟩
  refine ⟨hGapInt, hWeightedInt, ?_⟩
  intro hH2
  obtain ⟨hGapRate, hVelocityRate, xWeak, hxWeak, hWeak⟩ := hRatesAndWeak hH2
  refine ⟨hGapRate, hVelocityRate, ?_⟩
  by_cases hcondition : (interior (Optimization.argminSet Phi)).Nonempty ∨
      (∀ z : H, Phi (-z) = Phi z)
  · obtain ⟨xStrong, hStrongLimit, hxStrong⟩ := hStrong hcondition
    exact ⟨xStrong, hxStrong hH2,
      fun f => (f.continuous.tendsto xStrong).comp hStrongLimit, fun _ => hStrongLimit⟩
  · exact ⟨xWeak, hxWeak, hWeak, fun h => (hcondition h).elim⟩
