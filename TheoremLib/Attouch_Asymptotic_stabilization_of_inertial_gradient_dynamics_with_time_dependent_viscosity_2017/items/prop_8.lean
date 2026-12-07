import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.cor_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

private theorem prop_8_integrable_of_bounded_nonneg_partials {f : ℝ → ℝ} {a C : ℝ}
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

private theorem prop_8_primitive {a t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (ht : a ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in a..u, f s) (f t) (Set.Ici a) t := by
  have hi : IntervalIntegrable f MeasureTheory.volume a t :=
    (hf.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rcases ht.eq_or_lt with rfl | hlt
  · apply intervalIntegral.integral_hasDerivWithinAt_right hi (s := Set.Ici a) (t := Set.Ioi a)
    · exact ⟨Set.Ioi a, self_mem_nhdsWithin,
        (hf.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    · exact (hf.continuousWithinAt Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  · exact (intervalIntegral.integral_hasDerivAt_right hi
      ⟨Set.Ici a, Ici_mem_nhds hlt, hf.aestronglyMeasurable measurableSet_Ici⟩
      (hf.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

private theorem prop_8_kernel_derivative (a : ℝ) (γ p Γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici a))
    (hp : ∀ t ≥ a, p t = Real.exp (∫ s in a..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici a))
    (hΓ : ∀ t ≥ a, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    ∀ t ≥ a, HasDerivWithinAt Γ (γ t * Γ t - 1) (Set.Ici a) t := by
  have hp_ne (t : ℝ) (ht : a ≤ t) : p t ≠ 0 := hp t ht ▸ Real.exp_ne_zero _
  have hpD (t : ℝ) (ht : a ≤ t) :
      HasDerivWithinAt p (γ t * p t) (Set.Ici a) t := by
    have h := (prop_8_primitive hγ ht).exp
    rw [← hp t ht, mul_comm] at h
    exact h.congr (fun u hu => hp u hu) (hp t ht)
  let f := fun s => (p s)⁻¹
  let P := fun u => ∫ s in a..u, f s
  let T := fun u => ∫ s in Set.Ioi u, f s
  have hf : ContinuousOn f (Set.Ici a) := by
    intro u hu
    exact (hpD u hu).continuousWithinAt.inv₀ (hp_ne u hu)
  have htail (u : ℝ) (hu : a ≤ u) : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
    h₀.mono_set (fun _ hx => hu.trans hx.le)
  have hsplit (u : ℝ) (hu : a ≤ u) : T u = T a - P u := by
    have h := intervalIntegral.integral_Ioi_sub_Ioi (htail a le_rfl) hu
    change T a - T u = P u at h
    linarith
  have hformula (u : ℝ) (hu : a ≤ u) : Γ u = p u * T u := by
    rw [hΓ u hu]
    change p u * (∫ s, if u ≤ s then f s else 0) = p u * (∫ s in Set.Ioi u, f s)
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      ext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  intro t ht
  have hTD : HasDerivWithinAt T (-f t) (Set.Ici a) t :=
    ((prop_8_primitive hf ht).const_sub (T a)).congr (fun u hu => hsplit u hu) (hsplit t ht)
  have hprod := ((hpD t ht).mul hTD).congr (fun u hu => hformula u hu) (hformula t ht)
  convert hprod using 1
  rw [hformula t ht]
  dsimp [f]
  field_simp [hp_ne t ht]
  ring

private theorem prop_8_integrable_from_tail {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Ici a)) (h : MeasureTheory.IntegrableOn f (Set.Ici b)) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  rw [← Set.Icc_union_Ioi_eq_Ici hab]
  exact (hf.mono Set.Icc_subset_Ici_self).integrableOn_Icc.union
    (h.mono_set Set.Ioi_subset_Ici_self)

private theorem prop_8_integrable_from_deriv {a : ℝ} {f g E : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hf₀ : ∀ t ≥ a, 0 ≤ f t)
    (hg : ContinuousOn g (Set.Ici a)) (hg₀ : ∀ t ≥ a, 0 ≤ g t)
    (hgint : MeasureTheory.IntegrableOn g (Set.Ici a))
    (hE₀ : ∀ t ≥ a, 0 ≤ E t)
    (hE : ∀ t ≥ a, ∃ d ≤ g t - f t, HasDerivWithinAt E d (Set.Ici a) t) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  let J := fun t => E t + (∫ s in a..t, f s) - ∫ s in a..t, g s
  have hJ (t : ℝ) (ht : a ≤ t) :
      ∃ d ≤ 0, HasDerivWithinAt J d (Set.Ici a) t := by
    obtain ⟨d, hd, hderiv⟩ := hE t ht
    exact ⟨d + f t - g t, by linarith,
      (hderiv.add (prop_8_primitive hf ht)).sub (prop_8_primitive hg ht)⟩
  have hanti : AntitoneOn J (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun t ht => (hJ t ht).choose_spec.2.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact ((hJ t ht.le).choose_spec.2.hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      obtain ⟨d, hd, h⟩ := hJ t ht.le
      rwa [(h.hasDerivAt (Ici_mem_nhds ht)).deriv]
  apply prop_8_integrable_of_bounded_nonneg_partials (C := E a + ∫ s in Set.Ici a, g s) hf hf₀
  intro T hT
  have hm := hanti (Set.self_mem_Ici : a ∈ Set.Ici a) (Set.mem_Ici.mpr hT) hT
  have hbound : (∫ s in a..T, g s) ≤ ∫ s in Set.Ici a, g s := by
    rw [intervalIntegral.integral_of_le hT]
    apply MeasureTheory.setIntegral_mono_set hgint
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
      exact hg₀ s hs
    · exact MeasureTheory.ae_of_all _ (fun _ hs => hs.1.le)
  dsimp [J] at hm
  simp only [intervalIntegral.integral_same, add_zero, sub_zero] at hm
  linarith [hE₀ T hT]

/-- Proposition 3.5 on weighted integrability for the unforced forward trajectory. -/
theorem prop_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (Phi : H → ℝ) (xbar : H)
    (hPhi : ContDiff ℝ 1 Phi) (hconvex : ConvexOn ℝ Set.univ Phi)
    (hxbar : xbar ∈ Optimization.argminSet Phi)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t ∈ Set.Ici t₀, DifferentiableAt ℝ Phi (x t) ∧
        derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
          γ t • derivWithin x (Set.Ici t₀) t + gradient Phi (x t) = 0)
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγ₀ : ∀ t ≥ t₀, 0 ≤ γ t)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0)
    (hstrict : ∃ a ≥ t₀, ∃ m < 3 / 2, ∀ t ≥ a, γ t * Γ t ≤ m) :
    let I := Set.Ici t₀
    let v := derivWithin x I
    let W := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + (Phi (x t) - Phi xbar)
    MeasureTheory.IntegrableOn (fun t => Γ t * ‖v t‖ ^ 2) I ∧
    MeasureTheory.IntegrableOn (fun t => Γ t * W t) I ∧
    MeasureTheory.IntegrableOn (fun t => γ t * (∫ s in t₀..t, Γ s) * ‖v t‖ ^ 2) I := by
  intro I v W
  obtain ⟨a, ha, m, hm, hsmall⟩ := hstrict
  let gap := fun t => Phi (x t) - Phi xbar
  let L := fun t => ∫ s in t₀..t, Γ s
  have hv := hx.1.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hΓD := prop_8_kernel_derivative t₀ γ p Γ hγcont hp h₀ hΓ
  have hΓcont : ContinuousOn Γ I := fun t ht => (hΓD t ht).continuousWithinAt
  have hΓ₀ (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Γ t := by
    rw [hΓ t ht]
    apply mul_nonneg (hp t ht ▸ (Real.exp_pos _).le)
    apply MeasureTheory.integral_nonneg
    intro s
    change 0 ≤ if t ≤ s then (p s)⁻¹ else 0
    split_ifs with hs
    · rw [hp s (ht.trans hs)]
      positivity
    · exact le_rfl
  have hgap₀ (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hxbar (x t))
  have hW₀ (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ W t := by
    dsimp [W]
    exact add_nonneg (by positivity) (hgap₀ t)
  have hWD (t : ℝ) (ht : t₀ ≤ t) :
      HasDerivWithinAt W (-γ t * ‖v t‖ ^ 2) I t := by
    have hxD := (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hvD := (hv.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    have hpD := ((hx.2 t ht).1.hasFDerivAt.comp_hasDerivWithinAt t hxD).sub_const (Phi xbar)
    have hkin := ((hasDerivWithinAt_const t I (1 / 2 : ℝ)).mul hvD.norm_sq)
    have h := hkin.add hpD
    have heq := congrArg (fun z : H => inner ℝ (v t) z) (hx.2 t ht).2
    change inner ℝ (v t) (derivWithin v I t + γ t • v t + gradient Phi (x t)) =
      inner ℝ (v t) 0 at heq
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at heq
    rw [real_inner_comm (gradient Phi (x t)) (v t), inner_gradient_left (hx.2 t ht).1] at heq
    convert h using 1
    dsimp [v] at heq ⊢
    linarith
  have hWcont : ContinuousOn W I := fun t ht => (hWD t ht).continuousWithinAt
  have hLcont : ContinuousOn L I := fun t ht => (prop_8_primitive hΓcont ht).continuousWithinAt
  have hgapcont : ContinuousOn gap I :=
    (hPhi.continuous.comp_continuousOn hx.1.continuousOn).sub continuousOn_const
  have hvelcont : ContinuousOn (fun t => Γ t * ‖v t‖ ^ 2) I :=
    hΓcont.mul (hv.continuousOn.norm.pow 2)
  have hgapint : MeasureTheory.IntegrableOn (fun t => Γ t * gap t) (Set.Ici a) :=
    ((cor_3 t₀ γ p Γ x xbar Phi hconvex hxbar hPhi hx hp hγcont hγ₀ h₀ hΓ).2
      a ha m hm hsmall).2
  have hsub : Set.Ici a ⊆ I := Set.Ici_subset_Ici.mpr ha
  have hveltail : MeasureTheory.IntegrableOn (fun t => Γ t * ‖v t‖ ^ 2) (Set.Ici a) := by
    apply prop_8_integrable_from_deriv (E := fun t => Γ t ^ 2 * W t)
      (hvelcont.mono hsub) (fun t ht => mul_nonneg (hΓ₀ t (ha.trans ht)) (sq_nonneg _))
      ((hΓcont.mul hgapcont).mono hsub)
      (fun t ht => mul_nonneg (hΓ₀ t (ha.trans ht)) (hgap₀ t)) hgapint
      (fun t ht => mul_nonneg (sq_nonneg _) (hW₀ t (ha.trans ht)))
    intro t ht
    have ht₀ := ha.trans ht
    have hd := (((hΓD t ht₀).pow 2).mul (hWD t ht₀)).mono hsub
    refine ⟨_, ?_, hd⟩
    have hc : 2 * (γ t * Γ t - 1) ≤ 1 := by linarith [hsmall t ht]
    have hb := mul_le_mul_of_nonneg_right hc (mul_nonneg (hΓ₀ t ht₀) (hgap₀ t))
    change (↑(2 : ℕ) : ℝ) * Γ t ^ (2 - 1) * (γ t * Γ t - 1) * W t +
      Γ t ^ 2 * (-γ t * ‖v t‖ ^ 2) ≤ Γ t * gap t - Γ t * ‖v t‖ ^ 2
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    dsimp [W, gap] at *
    nlinarith only [hb]
  have hvel := prop_8_integrable_from_tail ha hvelcont hveltail
  have henergy : MeasureTheory.IntegrableOn (fun t => Γ t * W t) I := by
    have hgap := prop_8_integrable_from_tail ha (hΓcont.mul hgapcont) hgapint
    have hsplit : (fun t => Γ t * W t) =
        (fun t => (1 / 2 : ℝ) * (Γ t * ‖v t‖ ^ 2)) + (fun t => Γ t * gap t) := by
      funext t
      change Γ t * W t = (1 / 2 : ℝ) * (Γ t * ‖v t‖ ^ 2) + Γ t * gap t
      dsimp [W, gap]
      ring
    rw [hsplit]
    exact (hvel.const_mul (1 / 2 : ℝ)).add hgap
  refine ⟨hvel, henergy, ?_⟩
  have hL₀ (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ L t :=
    intervalIntegral.integral_nonneg ht (fun s hs => hΓ₀ s hs.1)
  apply prop_8_integrable_from_deriv (E := fun t => L t * W t)
    ((hγcont.mul hLcont).mul (hv.continuousOn.norm.pow 2))
    (fun t ht => mul_nonneg (mul_nonneg (hγ₀ t ht) (hL₀ t ht)) (sq_nonneg _))
    (hΓcont.mul hWcont) (fun t ht => mul_nonneg (hΓ₀ t ht) (hW₀ t ht)) henergy
    (fun t ht => mul_nonneg (hL₀ t ht) (hW₀ t ht))
  intro t ht
  refine ⟨_, ?_, (prop_8_primitive hΓcont ht).mul (hWD t ht)⟩
  change Γ t * W t + L t * (-γ t * ‖v t‖ ^ 2) ≤ Γ t * W t - γ t * L t * ‖v t‖ ^ 2
  exact le_of_eq (by ring)
