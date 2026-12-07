import TheoremLib.Attouch_CONTINUOUS_NEWTON_LIKE_METHODS_FEATURING_INERTIA_AND_VARIABLE_MASS_2024.items.lg_support

set_option maxHeartbeats 3000000
namespace AttouchContinuousNewton

/-- A normalized LG mode and its companion variable. The companion records the
actual derivative, so the approximation error cannot be chosen arbitrarily. -/
def LGNormalizedMode (r φ : ℝ → ℝ) (σ : ℝ) (Y V : ℝ → ℝ) : Prop :=
  Continuous Y ∧ Continuous V ∧
    (∀ t, 0 ≤ t → HasDerivAt Y (Real.sqrt (r t) * V t) t) ∧
    (∀ t, 0 ≤ t → HasDerivAt V
      (φ t * Y t - 2 * σ * Real.sqrt (r t) * V t) t)

noncomputable def LGMode (r : ℝ → ℝ) (σ : ℝ) (Y : ℝ → ℝ) : ℝ → ℝ :=
  fun t => (r t)^(-1/4:ℝ) *
    Real.exp (σ * ∫ s in (0:ℝ)..t, Real.sqrt (r s)) * Y t

/-- Corrected Liouville--Green approximation. Both relative errors are
existentially constructed. The terminal error bound has a positive exponent.
Equations are classical at positive times; the modes extend continuously to
zero. The ray, rather than a finite interval, supplies the coefficient data
needed for the optional infinite-interval conclusion. -/
theorem liouville_green_approximation
    (r φ : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hr : ∀ t, 0 ≤ t → 0 < r t) (hrC : ContDiff ℝ 2 r)
    (hφc : ContinuousOn φ (Set.Ici 0))
    (hφ : ∀ t, 0 < t → φ t =
      (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) / (16 * (r t)^(5/2:ℝ))) :
    ∃ Y₁ V₁ Y₂ V₂ : ℝ → ℝ,
      LGNormalizedMode r φ 1 Y₁ V₁ ∧ LGNormalizedMode r φ (-1) Y₂ V₂ ∧
      (∀ t, 0 ≤ t → |Y₁ t - 1| ≤ Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) - 1) ∧
      (∀ t ∈ Set.Icc 0 T, |Y₂ t - 1| ≤ Real.exp ((∫ s in t..T, |φ s|) / 2) - 1) ∧
      (∀ t, 0 < t → HasDerivAt (deriv (LGMode r 1 Y₁)) (r t * LGMode r 1 Y₁ t) t) ∧
      (∀ t, 0 < t → HasDerivAt (deriv (LGMode r (-1) Y₂)) (r t * LGMode r (-1) Y₂ t) t) ∧
      (MeasureTheory.IntegrableOn (fun s => |φ s|) (Set.Ici 0) →
        ∃ Yinf Vinf : ℝ → ℝ, LGNormalizedMode r φ (-1) Yinf Vinf ∧
          (∀ t, 0 ≤ t → |Yinf t - 1| ≤ Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1) ∧
          ∀ t, 0 < t → HasDerivAt (deriv (LGMode r (-1) Yinf)) (r t * LGMode r (-1) Yinf t) t) := by
  let ae := fun t => Real.sqrt (r (max t 0))
  let pe := fun t => φ (max t 0)
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have ha : Continuous ae := Real.continuous_sqrt.comp (hrC.continuous.comp hmax)
  have hp : Continuous pe := hφc.comp_continuous hmax (fun t => le_max_right t 0)
  have hap : ∀ t, 0 ≤ ae t := fun t => Real.sqrt_nonneg _
  obtain ⟨q, hq0, hqc, hqd⟩ := linear_plane_entire_solution ae (fun _ => 0)
    (fun t => -2 * ae t) pe ha continuous_const (continuous_const.mul ha) hp (1, 0)
  let Y₁ := fun t => (q t).1
  let V₁ := fun t => (q t).2
  have hY₁c : Continuous Y₁ := continuous_fst.comp hqc
  have hV₁c : Continuous V₁ := continuous_snd.comp hqc
  have hY₁d : ∀ t, HasDerivAt Y₁ (ae t * V₁ t) t := by
    intro t
    simpa only [zero_mul, add_zero] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hqd t)
  have hV₁d : ∀ t, HasDerivAt V₁ (pe t * Y₁ t - 2 * ae t * V₁ t) t := by
    intro t
    convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hqd t) using 1 <;>
      dsimp [V₁, Y₁] <;> ring
  have h₁ : LGNormalizedMode r φ 1 Y₁ V₁ := by
    refine ⟨hY₁c, hV₁c, ?_, ?_⟩
    · intro t ht; simpa [ae, max_eq_left ht] using hY₁d t
    · intro t ht; simpa [ae, pe, max_eq_left ht] using hV₁d t
  have he₁ := stable_normalized_lg_error ae pe Y₁ V₁ ha hp hY₁c hV₁c
    (fun t ht => hap t) (congrArg Prod.fst hq0) (congrArg Prod.snd hq0)
    (fun t ht => hY₁d t) (fun t ht => hV₁d t)
  obtain ⟨Y₂, V₂, hY₂c, hV₂c, hY₂T, hV₂T, hY₂d, hV₂d, he₂⟩ :=
    terminal_normalized_lg_solution ae pe ha hp hap T
  have h₂ : LGNormalizedMode r φ (-1) Y₂ V₂ := by
    refine ⟨hY₂c, hV₂c, ?_, ?_⟩
    · intro t ht; simpa [ae, max_eq_left ht] using hY₂d t
    · intro t ht; simpa [ae, pe, max_eq_left ht] using hV₂d t
  have hode : ∀ σ Y V, σ^2 = 1 → LGNormalizedMode r φ σ Y V →
      ∀ t, 0 < t → HasDerivAt (deriv (LGMode r σ Y)) (r t * LGMode r σ Y t) t := by
    intro σ Y V hσ hM t ht
    exact (normalized_lg_to_scalar_ode r φ Y V σ hσ hr (fun t ht => hrC.contDiffAt)
      (fun t ht => hM.2.2.1 t ht.le) (fun t ht => hM.2.2.2 t ht.le) hφ hrC.continuous.continuousOn t ht).2
  refine ⟨Y₁, V₁, Y₂, V₂, h₁, h₂, ?_, ?_, hode 1 Y₁ V₁ (by norm_num) h₁,
    hode (-1) Y₂ V₂ (by norm_num) h₂, ?_⟩
  · intro t ht
    have hh := (he₁ t ht).1
    have hi : (∫ s in (0:ℝ)..t, |pe s|) = ∫ s in (0:ℝ)..t, |φ s| := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      simp only [pe, max_eq_left hs.1]
    rwa [hi] at hh
  · intro t ht
    have hh := (he₂ t ht.2).1
    have hi : (∫ s in t..T, |pe s|) = ∫ s in t..T, |φ s| := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht.2] at hs
      simp only [pe, max_eq_left (ht.1.trans hs.1)]
    rwa [hi] at hh
  · intro hi
    have hpe : MeasureTheory.IntegrableOn (fun s => |pe s|) (Set.Ici 0) := by
      apply hi.congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      change 0 ≤ t at ht
      simp only [pe, max_eq_left ht]
    obtain ⟨Yinf, Vinf, hYc, hVc, hYd, hVd, he⟩ := infinite_normalized_lg_solution ae pe ha hp hap hpe
    have hM : LGNormalizedMode r φ (-1) Yinf Vinf := by
      refine ⟨hYc, hVc, ?_, ?_⟩
      · intro t ht; simpa [ae, max_eq_left ht] using hYd t
      · intro t ht; simpa [ae, pe, max_eq_left ht] using hVd t
    refine ⟨Yinf, Vinf, hM, ?_, hode (-1) Yinf Vinf (by norm_num) hM⟩
    intro t ht
    have hh := (he t ht).1
    have hi : (∫ s in Set.Ici t, |pe s|) = ∫ s in Set.Ici t, |φ s| := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ici
      intro s hs
      simp [pe, max_eq_left (ht.trans hs)]
    rwa [hi] at hh
/-- LG modes have continuous position and velocity up to the initial endpoint. -/
theorem lg_mode_ray_regularity
    (r φ Y V : ℝ → ℝ) (σ : ℝ) (hrC : ContDiff ℝ 2 r)
    (hr : ∀ t, 0 ≤ t → 0 < r t) (hM : LGNormalizedMode r φ σ Y V) :
    ContinuousOn (LGMode r σ Y) (Set.Ici 0) ∧
      ContinuousOn (deriv (LGMode r σ Y)) (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivAt (LGMode r σ Y) (deriv (LGMode r σ Y) t) t := by
  let P := fun t => ∫ s in (0:ℝ)..t, Real.sqrt (r s)
  let b := fun t => (r t)^(-1/4:ℝ) * Real.exp (σ * P t)
  let c := fun t => -(deriv r t) / (4 * r t)
  let D := fun t => b t * ((c t + σ * Real.sqrt (r t)) * Y t + Real.sqrt (r t) * V t)
  have hs : Continuous (fun t => Real.sqrt (r t)) := Real.continuous_sqrt.comp hrC.continuous
  have hP : ∀ t, HasDerivAt P (Real.sqrt (r t)) t := fun t =>
    (hs.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 (fun t => (hP t).continuousAt)
  have hbc : ContinuousOn b (Set.Ici 0) :=
    (hrC.continuous.continuousOn.rpow_const (fun t ht => Or.inl (hr t ht).ne')).mul
      ((hPc.const_mul σ).rexp.continuousOn)
  have hcc : ContinuousOn c (Set.Ici 0) :=
    ((hrC.continuous_deriv (by norm_num)).neg.continuousOn).div
      (hrC.continuous.continuousOn.const_mul 4) (fun t ht => by have hh := hr t ht; positivity)
  have hDc : ContinuousOn D (Set.Ici 0) :=
    hbc.mul (((hcc.add (hs.continuousOn.const_mul σ)).mul hM.1.continuousOn).add
      (hs.continuousOn.mul hM.2.1.continuousOn))
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt (LGMode r σ Y) (D t) t := by
    intro t ht
    have hp := (hrC.differentiable (by norm_num) t).hasDerivAt
    have hb := (hp.rpow_const (p := (-1/4:ℝ)) (Or.inl (hr t ht).ne')).mul
      ((hP t).const_mul σ).exp
    have he : (r t)^(-1/4-1:ℝ) = (r t)^(-1/4:ℝ) / r t := by
      rw [Real.rpow_sub (hr t ht), Real.rpow_one]
    convert hb.mul (hM.2.2.1 t ht) using 1
    dsimp [LGMode, b, c, D, P]
    rw [he]
    ring
  refine ⟨hbc.mul hM.1.continuousOn, hDc.congr ?_, ?_⟩
  · intro t ht
    exact (hderiv t ht).deriv
  · intro t ht
    simpa only [(hderiv t ht).deriv] using hderiv t ht
/-- The actual derivative of an LG mode, including at the initial point. -/
theorem lg_mode_derivative_formula
    (r φ Y V : ℝ → ℝ) (σ : ℝ) (hrC : ContDiff ℝ 2 r)
    (hr : ∀ t, 0 ≤ t → 0 < r t) (hM : LGNormalizedMode r φ σ Y V)
    (t : ℝ) (ht : 0 ≤ t) :
    deriv (LGMode r σ Y) t = (r t)^(-1/4:ℝ) *
      Real.exp (σ * ∫ s in (0:ℝ)..t, Real.sqrt (r s)) *
      ((-(deriv r t) / (4 * r t) + σ * Real.sqrt (r t)) * Y t + Real.sqrt (r t) * V t) := by
  have hp := (hrC.differentiable (by norm_num) t).hasDerivAt
  have hI := ((Real.continuous_sqrt.comp hrC.continuous).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hh := ((hp.rpow_const (p := (-1/4:ℝ)) (Or.inl (hr t ht).ne')).mul
    (hI.const_mul σ).exp).mul (hM.2.2.1 t ht)
  have he : (r t)^(-1/4-1:ℝ) = (r t)^(-1/4:ℝ) / r t := by
    rw [Real.rpow_sub (hr t ht), Real.rpow_one]
  convert hh.deriv using 1
  dsimp only [Function.comp_def, Pi.mul_apply]
  rw [he]
  ring

/-- A genuine LG basis. The growing companion is chosen as either zero or one
to ensure independence. Its bound therefore contains an explicit initialization
allowance `C ≤ 1/2`; the recessive tail bound is unchanged. No Wronskian or
representation is assumed. -/
theorem liouville_green_basis
    (r φ : ℝ → ℝ) (hr : ∀ t, 0 ≤ t → 0 < r t) (hrC : ContDiff ℝ 2 r)
    (hφc : ContinuousOn φ (Set.Ici 0))
    (hφ : ∀ t, 0 < t → φ t =
      (4 * r t * deriv (deriv r) t - 5 * (deriv r t)^2) / (16 * (r t)^(5/2:ℝ)))
    (hi : MeasureTheory.IntegrableOn (fun t => |φ t|) (Set.Ici 0)) :
    ∃ Y₁ V₁ Y₂ V₂ : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ C ≤ 1/2 ∧
      LGNormalizedMode r φ 1 Y₁ V₁ ∧ LGNormalizedMode r φ (-1) Y₂ V₂ ∧
      (∀ t, 0 ≤ t → |Y₁ t - 1| ≤ (1+C) * Real.exp ((∫ s in (0:ℝ)..t, |φ s|) / 2) - 1) ∧
      (∀ t, 0 ≤ t → |Y₂ t - 1| ≤ Real.exp ((∫ s in Set.Ici t, |φ s|) / 2) - 1) ∧
      LGMode r 1 Y₁ 0 * deriv (LGMode r (-1) Y₂) 0 -
        deriv (LGMode r 1 Y₁) 0 * LGMode r (-1) Y₂ 0 ≠ 0 := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hinf⟩ :=
    liouville_green_approximation r φ 1 (by norm_num) hr hrC hφc hφ
  obtain ⟨Y₂, V₂, hM₂, he₂, _⟩ := hinf hi
  let ae := fun t => Real.sqrt (r (max t 0))
  let pe := fun t => φ (max t 0)
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have ha : Continuous ae := Real.continuous_sqrt.comp (hrC.continuous.comp hmax)
  have hp : Continuous pe := hφc.comp_continuous hmax (fun t => le_max_right t 0)
  have hpe : MeasureTheory.IntegrableOn (fun s => |pe s|) (Set.Ici 0) := by
    apply hi.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    change 0 ≤ t at ht
    simp only [pe, max_eq_left ht]
  have hne : Y₂ 0 ≠ 0 ∨ V₂ 0 ≠ 0 := by
    apply normalized_recessive_initial_nonzero ae pe Y₂ V₂ ha hp hpe
    · intro t ht; simpa [ae, max_eq_left ht] using hM₂.2.2.1 t ht
    · intro t ht; simpa [ae, pe, max_eq_left ht] using hM₂.2.2.2 t ht
    · intro t ht
      have hh := he₂ t ht
      have heq : (∫ s in Set.Ici t, |pe s|) = ∫ s in Set.Ici t, |φ s| := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ici
        intro s hs
        simp only [pe, max_eq_left (ht.trans hs)]
      rwa [heq]
  let ξ : ℝ := if V₂ 0 - 2 * Y₂ 0 ≠ 0 then 0 else 1
  have hξ : |ξ| ≤ 1 := by dsimp [ξ]; split_ifs <;> norm_num
  have hdet : V₂ 0 - 2 * Y₂ 0 - ξ * Y₂ 0 ≠ 0 := by
    by_cases h : V₂ 0 - 2 * Y₂ 0 ≠ 0
    · have hξ0 : ξ = 0 := if_pos h
      simpa only [hξ0, zero_mul, sub_zero] using h
    · have hξ1 : ξ = 1 := if_neg h
      rw [hξ1, one_mul]
      have heq : V₂ 0 - 2 * Y₂ 0 = 0 := not_ne_iff.1 h
      intro hh
      rcases hne with hy | hv
      · apply hy; linarith
      · apply hv; linarith
  obtain ⟨q, hq0, hqc, hqd⟩ := linear_plane_entire_solution ae (fun _ => 0)
    (fun t => -2 * ae t) pe ha continuous_const (continuous_const.mul ha) hp (1, ξ)
  let Y₁ := fun t => (q t).1
  let V₁ := fun t => (q t).2
  have hY₁c : Continuous Y₁ := continuous_fst.comp hqc
  have hV₁c : Continuous V₁ := continuous_snd.comp hqc
  have hY₁d : ∀ t, HasDerivAt Y₁ (ae t * V₁ t) t := by
    intro t
    simpa only [zero_mul, add_zero] using
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hqd t)
  have hV₁d : ∀ t, HasDerivAt V₁ (pe t * Y₁ t - 2 * ae t * V₁ t) t := by
    intro t
    convert (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hqd t) using 1 <;> dsimp [Y₁, V₁] <;> ring
  have hM₁ : LGNormalizedMode r φ 1 Y₁ V₁ := by
    refine ⟨hY₁c, hV₁c, ?_, ?_⟩
    · intro t ht; simpa [ae, max_eq_left ht] using hY₁d t
    · intro t ht; simpa [ae, pe, max_eq_left ht] using hV₁d t
  have hY₁0 : Y₁ 0 = 1 := congrArg Prod.fst hq0
  have hV₁0 : V₁ 0 = ξ := congrArg Prod.snd hq0
  refine ⟨Y₁, V₁, Y₂, V₂, |ξ|/2, by positivity,
    (div_le_div_of_nonneg_right hξ (by norm_num)), hM₁, hM₂, ?_, he₂, ?_⟩
  · intro t ht
    have hh := stable_lg_error_with_initial_companion ae pe Y₁ V₁ ha hp hY₁c hV₁c
      (fun t ht => Real.sqrt_nonneg _) hY₁0 (fun t ht => hY₁d t) (fun t ht => hV₁d t) t ht
    rw [hV₁0] at hh
    have heq : (∫ s in (0:ℝ)..t, |pe s|) = ∫ s in (0:ℝ)..t, |φ s| := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      simp only [pe, max_eq_left hs.1]
    rwa [heq] at hh
  · rw [lg_mode_derivative_formula r φ Y₁ V₁ 1 hrC hr hM₁ 0 le_rfl,
      lg_mode_derivative_formula r φ Y₂ V₂ (-1) hrC hr hM₂ 0 le_rfl]
    simp only [LGMode, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one,
      hY₁0, hV₁0, one_mul, neg_one_mul]
    have hb : (r 0)^(-1/4:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hr 0 le_rfl) _).ne'
    have ha0 : Real.sqrt (r 0) ≠ 0 := (Real.sqrt_pos.2 (hr 0 le_rfl)).ne'
    have hfact :
        (r 0)^(-1/4:ℝ) * ((r 0)^(-1/4:ℝ) *
          ((-deriv r 0 / (4*r 0) - Real.sqrt (r 0)) * Y₂ 0 + Real.sqrt (r 0)*V₂ 0)) -
        ((r 0)^(-1/4:ℝ) * ((-deriv r 0/(4*r 0) + Real.sqrt (r 0)) + Real.sqrt (r 0)*ξ)) *
          ((r 0)^(-1/4:ℝ)*Y₂ 0) =
        ((r 0)^(-1/4:ℝ))^2 * Real.sqrt (r 0) * (V₂ 0 - 2*Y₂ 0 - ξ*Y₂ 0) := by ring
    simp only [← sub_eq_add_neg]
    rw [hfact]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hb) ha0) hdet

end AttouchContinuousNewton
