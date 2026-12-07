import Mathlib

open scoped Topology BigOperators

namespace AttouchChbaniRiahi2019

/-- The integrating factor in equation (6). -/
noncomputable def p (t0 : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ u in t0..t, γ u)

/-- The paper's half-line domain for the integrating factor. -/
abbrev TimeDomain (t0 : ℝ) := Set.Ici t0

/-- The integrating factor regarded on its stated domain `[t0, +infinity)`. -/
noncomputable def pOn (t0 : ℝ) (γ : ℝ → ℝ) : TimeDomain t0 → ℝ :=
  fun t => Real.exp (∫ u in t0..t, γ u)

/-- The tail factor `Γ` in equation (7). -/
noncomputable def Gamma (t0 : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t0 γ t * ∫ u in Set.Ici t, (p t0 γ u)⁻¹

/-- The tail factor regarded on its stated domain `[t0, +infinity)`. -/
noncomputable def GammaOn (t0 : ℝ) (γ : ℝ → ℝ) : TimeDomain t0 → ℝ :=
  fun t => pOn t0 γ t * ∫ u in Set.Ici (t : ℝ), (p t0 γ u)⁻¹

/-- Hypothesis `(H)_0`. -/
def H0 (t0 : ℝ) (γ : ℝ → ℝ) : Prop :=
  MeasureTheory.IntegrableOn (fun u => (p t0 γ u)⁻¹) (Set.Ici t0)

/-- The tail factor takes nonnegative values on its time domain. -/
theorem GammaOn_nonneg (t0 : ℝ) (γ : ℝ → ℝ) (t : TimeDomain t0) :
    0 ≤ GammaOn t0 γ t := by
  apply mul_nonneg (Real.exp_pos _).le
  exact MeasureTheory.integral_nonneg fun _ => inv_nonneg.mpr (Real.exp_pos _).le

/-- Changing the normalization of the integrating factor cancels out in the tail factor. -/
theorem Gamma_origin_independent (a b : ℝ) (γ : ℝ → ℝ) (t : ℝ) (_hat : a ≤ t) (_hbt : b ≤ t)
    (hab : IntervalIntegrable γ MeasureTheory.volume a b)
    (hbu : ∀ u ≥ t, IntervalIntegrable γ MeasureTheory.volume b u) :
    Gamma a γ t = Gamma b γ t := by
  let C := Real.exp (∫ u in a..b, γ u)
  have hC : C ≠ 0 := (Real.exp_pos _).ne'
  have hp : ∀ u ≥ t, p a γ u = C * p b γ u := by
    intro u hu
    unfold p C
    rw [← Real.exp_add, intervalIntegral.integral_add_adjacent_intervals hab (hbu u hu)]
  unfold Gamma
  rw [hp t le_rfl]
  have htail : (∫ u in Set.Ici t, (p a γ u)⁻¹) =
      ∫ u in Set.Ici t, C⁻¹ * (p b γ u)⁻¹ := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ici
    intro u hu
    change (p a γ u)⁻¹ = C⁻¹ * (p b γ u)⁻¹
    rw [hp u hu, mul_inv]
  rw [htail, MeasureTheory.integral_const_mul]
  field_simp

/-- A trajectory solving the inertial gradient system. -/
def SolvesIGS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (gradΦ : H → H) (x v : ℝ → H) : Prop :=
  (∀ t ≥ t0, deriv x t = v t) ∧
    ∀ t ≥ t0, deriv v t + γ t • v t + β t • gradΦ (x t) = 0

/-- A trajectory solving the forced inertial gradient system. -/
def SolvesPerturbedIGS {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (gradΦ : H → H) (g x v : ℝ → H) : Prop :=
  (∀ t ≥ t0, deriv x t = v t) ∧
    ∀ t ≥ t0, deriv v t + γ t • v t + β t • gradΦ (x t) = g t

/-- Equation (8), differentiated within the paper's time half-line. -/
theorem Gamma_hasDerivWithinAt (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) :
    ∀ t ≥ t0, HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t := by
  have hp_ne : ∀ t, t0 ≤ t → p t0 γ t ≠ 0 := by
    intro t ht
    simp [p]
  have hp_deriv : ∀ t, t0 ≤ t →
      HasDerivWithinAt (p t0 γ) (γ t * p t0 γ t) (Set.Ici t0) t := by
    intro t ht
    have hInt : IntervalIntegrable γ MeasureTheory.volume t0 t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht]
      exact hγ.mono fun u hu => hu.1
    have hprim : HasDerivWithinAt (fun u => ∫ τ in t0..u, γ τ) (γ t)
        (Set.Ici t0) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
          (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ τ in t0..t, γ τ)).comp_hasDerivWithinAt t hprim
    have hpexp : HasDerivWithinAt (fun u => Real.exp (∫ τ in t0..u, γ τ))
        (Real.exp (∫ τ in t0..t, γ τ) * γ t) (Set.Ici t0) t := by
      simpa only [Function.comp_apply] using hexp
    convert hpexp using 1
    all_goals simp [p]
    all_goals ring
  have hp_cont : ContinuousOn (p t0 γ) (Set.Ici t0) := by
    intro t ht
    exact (hp_deriv t ht).continuousWithinAt
  intro t ht
  let f : ℝ → ℝ := fun s => (p t0 γ s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hf_cont : ContinuousOn f (Set.Ici t0) := by
    intro u hu
    exact (hp_cont u hu).inv₀ (hp_ne u hu)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      hH0.mono_set (by intro x hx; exact le_trans ht (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      hH0.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
      (Set.Ici t0) t := by
    have hInt : IntervalIntegrable f MeasureTheory.volume t t := by simp
    have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
        (Set.Ici t0) t := by
      rcases ht.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hf_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hf_cont.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hf_cont.aestronglyMeasurable measurableSet_Ici⟩
          (hf_cont.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    exact hderiv.const_sub (F t)
  have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t0) t := by
    apply hprim.congr_of_eventuallyEq hlocal
    simp [T, hTF]
  have hprod := (hp_deriv t ht).mul hT
  have hGamma_local : Gamma t0 γ =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => p t0 γ u * T u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change p t0 γ u * ∫ s in Set.Ici u, (p t0 γ s)⁻¹ = p t0 γ u * T u
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF u).symm
  have hGamma_t : Gamma t0 γ t = p t0 γ t * T t := by
    change p t0 γ t * ∫ s in Set.Ici t, (p t0 γ s)⁻¹ = p t0 γ t * T t
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF t).symm
  have hder := hprod.congr_of_eventuallyEq hGamma_local hGamma_t
  change HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t
  convert hder using 1
  dsimp [f]
  field_simp [hp_ne t ht]
  rw [hGamma_t]
  ring

/-- Equation (8) for an ambient continuous damping coefficient. -/
theorem Gamma_deriv (t0 : ℝ) (γ : ℝ → ℝ) (hγ : Continuous γ) (hH0 : H0 t0 γ) :
    ∀ t ≥ t0, HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t :=
  Gamma_hasDerivWithinAt t0 γ hγ.continuousOn hH0

/-- Ordinary-derivative form of equation (8) at interior times. -/
theorem Gamma_derivAt (t0 : ℝ) (γ : ℝ → ℝ) (hγ : Continuous γ) (hH0 : H0 t0 γ) :
    ∀ t > t0, deriv (Gamma t0 γ) t = γ t * Gamma t0 γ t - 1 := by
  intro t ht
  exact (Gamma_deriv t0 γ hγ hH0 t ht.le).hasDerivAt (Ici_mem_nhds ht) |>.deriv

/-- The algebraic energy expression for an explicitly supplied velocity and minimum. -/
noncomputable def W {H : Type*} [NormedAddCommGroup H] (β : ℝ → ℝ) (Φ : H → ℝ)
    (m : ℝ) (x v : ℝ → H) (t : ℝ) : ℝ :=
  (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m)

/-- The anchor function used in equation (10). -/
noncomputable def h {H : Type*} [NormedAddCommGroup H] (x : ℝ → H) (z : H) (t : ℝ) : ℝ :=
  (1 / 2) * ‖x t - z‖ ^ 2

/-- The ambient energy expression used with differentiable extensions of the trajectory. -/
noncomputable def energy {H : Type*} [NormedAddCommGroup H] (t0 : ℝ) (γ β : ℝ → ℝ)
    (Φ : H → ℝ) (m : ℝ) (x v : ℝ → H) (z : H) (t : ℝ) : ℝ :=
  Gamma t0 γ t ^ 2 * W β Φ m x v t + h x z t + Gamma t0 γ t * deriv (h x z) t

/-- The algebraic completed-square identity for the ambient energy expression. -/
theorem energy_completed_square_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (m : ℝ) (x v : ℝ → H) (z : H) (t : ℝ)
    (hh : deriv (h x z) t = inner ℝ (v t) (x t - z)) :
    energy t0 γ β Φ m x v z t =
      Gamma t0 γ t ^ 2 * β t * (Φ (x t) - m) +
        (1 / 2) * ‖x t - z + Gamma t0 γ t • v t‖ ^ 2 := by
  unfold energy W
  rw [hh, norm_add_sq_real]
  unfold h
  simp only [real_inner_comm, real_inner_smul_left, norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

/-- The ambient identity together with nonnegativity, for callers using both facts. -/
theorem energy_completed_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (m : ℝ) (x v : ℝ → H) (z : H) (t : ℝ)
    (hH0 : H0 t0 γ) (hmin : ∀ y, Φ z ≤ Φ y) (hm : m = Φ z) (hβ : 0 ≤ β t)
    (ht : t0 ≤ t) (hh : deriv (h x z) t = inner ℝ (v t) (x t - z)) :
    energy t0 γ β Φ m x v z t =
      Gamma t0 γ t ^ 2 * β t * (Φ (x t) - m) +
        (1 / 2) * ‖x t - z + Gamma t0 γ t • v t‖ ^ 2 ∧
      0 ≤ energy t0 γ β Φ m x v z t := by
  have _ := hH0
  have _ := ht
  have hsq := energy_completed_square_eq t0 γ β Φ m x v z t hh
  constructor
  · exact hsq
  · rw [hsq]
    have hgap : 0 ≤ Φ (x t) - m := by
      apply sub_nonneg.mpr
      rw [hm]
      exact hmin _
    have hpot : 0 ≤ Gamma t0 γ t ^ 2 * β t * (Φ (x t) - m) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hβ) hgap
    have hnorm : 0 ≤ (1 / 2 : ℝ) * ‖x t - z + Gamma t0 γ t • v t‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    exact add_nonneg hpot hnorm

/-- Equation (9) on the time ray, using the ray derivative and the value at a minimizer. -/
noncomputable def WOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 : ℝ) (β : ℝ → ℝ) (Φ : H → ℝ) (x : ℝ → H) (z : H) (t : TimeDomain t0) : ℝ :=
  W β Φ (Φ z) x (derivWithin x (Set.Ici t0)) t

/-- Equation (10) on the time ray, including its initial endpoint. -/
noncomputable def energyOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (x : ℝ → H) (z : H) (t : TimeDomain t0) : ℝ :=
  GammaOn t0 γ t ^ 2 * WOn t0 β Φ x z t + h x z t +
    GammaOn t0 γ t * derivWithin (h x z) (Set.Ici t0) t

/-- The anchor derivative on the time ray is the velocity paired with the displacement. -/
theorem anchor_hasDerivWithinAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t0 : ℝ) (x : ℝ → H) (z v : H) (t : ℝ)
    (hx : HasDerivWithinAt x v (Set.Ici t0) t) :
    HasDerivWithinAt (h x z) (inner ℝ v (x t - z)) (Set.Ici t0) t := by
  have hnorm := (hx.sub_const z).norm_sq.const_mul (1 / 2)
  convert hnorm using 1
  simp [real_inner_comm]

/-- Equation (11) on the full time ray. -/
theorem energyOn_completed_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (x : ℝ → H) (z : H) (t : TimeDomain t0)
    (hx : DifferentiableWithinAt ℝ x (Set.Ici t0) t) :
    energyOn t0 γ β Φ x z t =
      GammaOn t0 γ t ^ 2 * β t * (Φ (x t) - Φ z) +
        (1 / 2) * ‖x t - z + GammaOn t0 γ t • derivWithin x (Set.Ici t0) t‖ ^ 2 := by
  have hu : UniqueDiffWithinAt ℝ (Set.Ici t0) (t : ℝ) :=
    uniqueDiffOn_Ici t0 (t : ℝ) t.property
  have hh := (anchor_hasDerivWithinAt t0 x z _ t hx.hasDerivWithinAt).derivWithin hu
  unfold energyOn WOn W
  rw [hh, norm_add_sq_real]
  unfold h
  rw [real_inner_smul_right, real_inner_comm (x t - z)]
  simp only [norm_smul, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring

/-- The energy is nonnegative at a minimizer anchor when the time scale is nonnegative. -/
theorem energyOn_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (x : ℝ → H) (z : H) (t : TimeDomain t0)
    (hmin : ∀ y, Φ z ≤ Φ y) (hβ : 0 ≤ β t)
    (hx : DifferentiableWithinAt ℝ x (Set.Ici t0) t) :
    0 ≤ energyOn t0 γ β Φ x z t := by
  rw [energyOn_completed_square t0 γ β Φ x z t hx]
  exact add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hβ) (sub_nonneg.mpr (hmin _)))
    (mul_nonneg (by norm_num) (sq_nonneg _))

end AttouchChbaniRiahi2019
