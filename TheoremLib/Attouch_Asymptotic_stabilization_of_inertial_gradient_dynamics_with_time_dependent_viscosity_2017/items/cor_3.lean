import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_7
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

private theorem cor_3_energy_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ minimum : ℝ) (Γ E : ℝ → ℝ) (x : ℝ → H) (xbar : H) (Phi : H → ℝ)
    (hgap : ∀ t ≥ t₀, 0 ≤ Phi (x t) - minimum)
    (hE : ∀ t ≥ t₀, E t = Γ t ^ 2 * (Phi (x t) - minimum) +
      (1 / 2 : ℝ) * ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2) :
    ∀ t ≥ t₀, 0 ≤ E t := by
  intro t ht
  rw [hE t ht]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap t ht))
    (mul_nonneg (by norm_num) (sq_nonneg _))

private theorem cor_3_integrable_of_bounded_nonneg_partials {f : ℝ → ℝ} {a C : ℝ}
    (hfcont : ContinuousOn f (Set.Ici a)) (hf_nonneg : ∀ t ≥ a, 0 ≤ f t)
    (hpartial : ∀ T ≥ a, (∫ t in a..T, f t) ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) ∧ (∫ t in Set.Ici a, f t) ≤ C := by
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
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal Filter.tendsto_id ?_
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
  have hbound : (∫ t in Set.Ioi a, f t) ≤ C := by
    apply le_of_tendsto_of_tendsto
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi a hIoi Filter.tendsto_id)
      tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop a] with T hT
    exact hpartial T hT
  exact ⟨(integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi, by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact hbound⟩

/-- Corollary 3.4, with separate thresholds for the two estimates. -/
theorem cor_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (γ p Γ : ℝ → ℝ) (x : ℝ → H) (xbar : H) (Phi : H → ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hxbar : xbar ∈ Optimization.argminSet Phi)
    (_hPhi : ContDiff ℝ 1 Phi)
    (htraj : ContDiffOn ℝ 2 x (Set.Ici t₀) ∧
      ∀ t ∈ Set.Ici t₀, DifferentiableAt ℝ Phi (x t) ∧
        derivWithin (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) t +
          γ t • derivWithin x (Set.Ici t₀) t + gradient Phi (x t) = 0)
    (hp : ∀ t ≥ t₀, p t = Real.exp (∫ s in t₀..t, γ s))
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (h₀ : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓformula : ∀ t ≥ t₀, Γ t = p t * ∫ s, if t ≤ s then (p s)⁻¹ else 0) :
    let gap := fun t => Phi (x t) - Phi xbar
    let v := derivWithin x (Set.Ici t₀)
    let E := fun t => Γ t ^ 2 * gap t + (1 / 2 : ℝ) * ‖x t - xbar + Γ t • v t‖ ^ 2
    (∀ t₁ ≥ t₀, (∀ t ≥ t₁, γ t * Γ t ≤ 3 / 2) →
      (∀ t ≥ t₁, gap t ≤ E t₁ / Γ t ^ 2) ∧
      (BddAbove ((fun t => ‖x t - xbar‖) '' Set.Ici t₀) → ∀ t ≥ t₁,
        ‖v t‖ ≤ (Real.sqrt (2 * E t₁) + sSup ((fun s => ‖x s - xbar‖) '' Set.Ici t₀)) / Γ t)) ∧
    (∀ t₁ ≥ t₀, ∀ m < 3 / 2, (∀ t ≥ t₁, γ t * Γ t ≤ m) →
      (∫ t in Set.Ici t₁, Γ t * gap t) ≤ E t₁ / (3 - 2 * m) ∧
      MeasureTheory.IntegrableOn (fun t => Γ t * gap t) (Set.Ici t₁)) := by
  intro gap v E
  let minimum := Phi xbar
  have hgap_nonneg (t : ℝ) (_ : t₀ ≤ t) : 0 ≤ Phi (x t) - minimum :=
    sub_nonneg.mpr (hxbar (x t))
  have hE (t : ℝ) (_ : t₀ ≤ t) :
      E t = Γ t ^ 2 * (Phi (x t) - minimum) +
        (1 / 2 : ℝ) * ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 := rfl
  have hpPos (t : ℝ) (ht : t₀ ≤ t) : 0 < p t := hp t ht ▸ Real.exp_pos _
  have hpCont : ContinuousOn p (Set.Ici t₀) := by
    intro t ht
    have hγIoi := hγcont.mono Set.Ioi_subset_Ici_self
    have hfun : p =ᶠ[nhdsWithin t (Set.Ici t₀)] (fun u => Real.exp (∫ s in t₀..u, γ s)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hp u hu
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hfun (hp t ht)
    · rcases (show t₀ ≤ t from ht).eq_or_lt with rfl | ht'
      · exact (intervalIntegral.integral_hasDerivWithinAt_right
          (s := Set.Ici t₀) (t := Set.Ioi t₀)
          (show IntervalIntegrable γ MeasureTheory.volume t₀ t₀ by simp)
          ⟨Set.Ioi t₀, self_mem_nhdsWithin, hγIoi.aestronglyMeasurable measurableSet_Ioi⟩
          ((hγcont t₀ Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self)).exp.continuousWithinAt
      · have hi : IntervalIntegrable γ MeasureTheory.volume t₀ t :=
          (hγcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht'.le
        exact (intervalIntegral.integral_hasDerivAt_right hi
          (hγIoi.stronglyMeasurableAtFilter isOpen_Ioi t ht')
          (hγIoi.continuousAt (Ioi_mem_nhds ht'))).exp.continuousAt.continuousWithinAt

  let q : ℝ → ℝ := fun t => (p t)⁻¹
  have hrepr (t : ℝ) (ht : t₀ ≤ t) : Γ t = p t * ∫ s in Set.Ioi t, q s := by
    rw [hΓformula t ht]
    change p t * (∫ s, if t ≤ s then q s else 0) = _
    rw [show (fun s => if t ≤ s then q s else 0) = (Set.Ici t).indicator q by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hΓcont : ContinuousOn Γ (Set.Ici t₀) := by
    apply (hpCont.mul (((integrableOn_Ici_iff_integrableOn_Ioi).mp h₀).continuousOn_Ici_primitive_Ioi)).congr
    intro t ht
    exact hrepr t ht
  have hΓbase (t : ℝ) (ht : t₀ ≤ t) : 0 < Γ t := by
    rw [hrepr t ht]
    apply mul_pos (hpPos t ht)
    have hb : t ≤ t + 1 := by linarith
    have hqCont : ContinuousOn q (Set.Icc t (t + 1)) :=
      (hpCont.mono (fun _ (hs : _ ∈ Set.Icc t (t + 1)) => ht.trans hs.1)).inv₀ (fun s hs => ne_of_gt (hpPos s (ht.trans hs.1)))
    have hcompact : 0 < ∫ s in t..t + 1, q s := by
      apply intervalIntegral.integral_pos (show t < t + 1 by linarith) hqCont
      · exact fun s hs => inv_nonneg.mpr (hpPos s (ht.trans hs.1.le)).le
      · exact ⟨t, ⟨le_rfl, hb⟩, inv_pos.mpr (hpPos t ht)⟩
    apply hcompact.trans_le
    rw [intervalIntegral.integral_of_le hb]
    have hi := ((integrableOn_Ici_iff_integrableOn_Ioi).mp h₀).mono_set (Set.Ioi_subset_Ioi ht)
    apply MeasureTheory.setIntegral_mono_set hi
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      exact inv_nonneg.mpr (hpPos s (ht.trans hs.le)).le
    · exact Filter.Eventually.of_forall fun _ hs => hs.1
  have hgapCont : ContinuousOn gap (Set.Ici t₀) := by
    intro t ht
    exact ((htraj.2 t ht).1.continuousAt.comp_continuousWithinAt (htraj.1.continuousOn t ht)).sub
      continuousWithinAt_const
  have hbound := (prop_7 t₀ γ p Γ x xbar Phi hconvex hxbar htraj hp hγcont hγnonneg h₀ hΓformula).1
  have hEcont : ContinuousOn E (Set.Ici t₀) := by
    intro t ht
    obtain ⟨D, hd, _⟩ := hbound t ht
    exact hd.continuousWithinAt
  have hEmonotone (a : ℝ) (ha : t₀ ≤ a) (h₁ : ∀ t ≥ a, γ t * Γ t ≤ 3 / 2) :
      AntitoneOn E (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (hEcont.mono (Set.Ici_subset_Ici.mpr ha))
    · intro t ht
      rw [interior_Ici] at ht
      have ht₀ := lt_of_le_of_lt ha ht
      obtain ⟨D, hd, _⟩ := hbound t ht₀.le
      exact (hd.hasDerivAt (Ici_mem_nhds ht₀)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht₀ := lt_of_le_of_lt ha ht
      obtain ⟨D, hd, hle⟩ := hbound t ht₀.le
      rw [(hd.hasDerivAt (Ici_mem_nhds ht₀)).deriv]
      exact hle.trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hΓbase t ht₀.le).le)
          (by linarith [h₁ t ht.le])) (hgap_nonneg t ht₀.le))
  constructor
  · intro t₁ ht₁ h₁
    have ht0 (t : ℝ) (ht : t₁ ≤ t) := ht₁.trans ht
    have hΓ (t : ℝ) (ht : t₁ ≤ t) := hΓbase t (ht0 t ht)
    have hEmono (t : ℝ) (ht : t₁ ≤ t) := hEmonotone t₁ ht₁ h₁ Set.self_mem_Ici ht ht
    let B := sSup ((fun s => ‖x s - xbar‖) '' Set.Ici t₀)
    have hvalue : ∀ t ≥ t₁, Phi (x t) - minimum ≤ E t₁ / Γ t ^ 2 := by
      intro t ht
      have hsqpos : 0 < Γ t ^ 2 := sq_pos_of_pos (hΓ t ht)
      apply (le_div_iff₀ hsqpos).2
      have hkin : 0 ≤ (1 / 2 : ℝ) * ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 :=
        mul_nonneg (by norm_num) (sq_nonneg _)
      have hterm : Γ t ^ 2 * (Phi (x t) - minimum) ≤ E t := by
        rw [hE t (ht0 t ht)]
        linarith
      calc
        (Phi (x t) - minimum) * Γ t ^ 2 = Γ t ^ 2 * (Phi (x t) - minimum) := by ring
        _ ≤ E t := hterm
        _ ≤ E t₁ := hEmono t ht
    have hvelocity : BddAbove ((fun s => ‖x s - xbar‖) '' Set.Ici t₀) → ∀ t ≥ t₁,
        ‖derivWithin x (Set.Ici t₀) t‖ ≤ (Real.sqrt (2 * E t₁) + B) / Γ t := by
      intro hbounded t ht
      have hkin : (1 / 2 : ℝ) * ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 ≤ E t₁ := by
        have hmono := hEmono t ht
        rw [hE t (ht0 t ht)] at hmono
        nlinarith [hmono,
          mul_nonneg (sq_nonneg (Γ t)) (hgap_nonneg t (ht0 t ht))]
      have hsq : ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 ≤ 2 * E t₁ := by
        nlinarith
      have hroot : ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ ≤ Real.sqrt (2 * E t₁) := by
        simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          Real.sqrt_le_sqrt hsq
      apply (le_div_iff₀ (hΓ t ht)).2
      have htri : ‖Γ t • derivWithin x (Set.Ici t₀) t‖ ≤ ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ + ‖x t - xbar‖ := by
        calc
          ‖Γ t • derivWithin x (Set.Ici t₀) t‖ = ‖(x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t) - (x t - xbar)‖ := by
            congr 1
            abel
          _ ≤ ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ + ‖x t - xbar‖ := norm_sub_le _ _
      calc
        ‖derivWithin x (Set.Ici t₀) t‖ * Γ t = ‖Γ t • derivWithin x (Set.Ici t₀) t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hΓ t ht)]
          ring
        _ ≤ ‖x t - xbar + Γ t • derivWithin x (Set.Ici t₀) t‖ + ‖x t - xbar‖ := htri
        _ ≤ Real.sqrt (2 * E t₁) + B := add_le_add hroot (le_csSup hbounded ⟨t, ht0 t ht, rfl⟩)
        _ = (Real.sqrt (2 * E t₁) + B) := rfl
    exact ⟨hvalue, hvelocity⟩
  · intro t₁ ht₁ m hm h₁plus
    let g : ℝ → ℝ := fun t => Γ t * gap t
    let density : ℝ → ℝ := fun t => Γ t * (3 - 2 * γ t * Γ t) * gap t
    have ht0 (t : ℝ) (ht : t₁ ≤ t) := ht₁.trans ht
    have hEnonneg (t : ℝ) (ht : t₁ ≤ t) :=
      cor_3_energy_nonneg t₀ minimum Γ E x xbar Phi hgap_nonneg hE t (ht0 t ht)
    have hgap_g_nonneg (t : ℝ) (ht : t₁ ≤ t) : 0 ≤ g t :=
      mul_nonneg (hΓbase t (ht0 t ht)).le (hgap_nonneg t (ht0 t ht))
    have hcont : ContinuousOn g (Set.Ici t₁) :=
      (hΓcont.mul hgapCont).mono (Set.Ici_subset_Ici.mpr ht₁)
    have hDissCont : ContinuousOn density (Set.Ici t₁) :=
      ((hΓcont.mul ((continuousOn_const : ContinuousOn (fun _ : ℝ => (3 : ℝ))
        (Set.Ici t₀)).sub ((hγcont.mul hΓcont).const_mul 2))).mul hgapCont).mono
        (Set.Ici_subset_Ici.mpr ht₁) |>.congr (by intro t ht; dsimp [density]; ring)
    have hDissipation (T : ℝ) (hT : t₁ ≤ T) :
        E T + (∫ s in t₁..T, density s) ≤ E t₁ := by
      let F : ℝ → ℝ := fun t => ∫ s in t₁..t, density s
      have hlocal (b : ℝ) (hb : t₁ ≤ b) : IntervalIntegrable density MeasureTheory.volume t₁ b :=
        (hDissCont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb
      have hFcont : ContinuousOn F (Set.Icc t₁ T) := by
        simpa [F, Set.uIcc_of_le hT] using
          intervalIntegral.continuousOn_primitive_interval' (hlocal T hT)
            (show t₁ ∈ Set.uIcc t₁ T by rw [Set.uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
      have hEcont' : ContinuousOn E (Set.Icc t₁ T) := hEcont.mono (fun s (hs : s ∈ Set.Icc t₁ T) => ht₁.trans hs.1)
      have hanti : AntitoneOn (fun t => E t + F t) (Set.Icc t₁ T) := by
        have hD (t : ℝ) (ht : t ∈ interior (Set.Icc t₁ T)) :
            ∃ D ≤ 0, HasDerivAt (fun t => E t + F t) D t := by
          rw [interior_Icc] at ht
          have ht₀ := lt_of_le_of_lt ht₁ ht.1
          obtain ⟨D, hED, hle⟩ := hbound t ht₀.le
          have hc := hDissCont.mono Set.Ioi_subset_Ici_self
          have hFD : HasDerivAt F (density t) t :=
            intervalIntegral.integral_hasDerivAt_right (hlocal t ht.1.le)
              (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht.1)
              (hc.continuousAt (Ioi_mem_nhds ht.1))
          refine ⟨D + density t, ?_, (hED.hasDerivAt (Ici_mem_nhds ht₀)).add hFD⟩
          dsimp [density] at *
          linarith
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hEcont'.add hFcont)
        · intro t ht
          obtain ⟨D, _, hd⟩ := hD t ht
          exact hd.differentiableAt.differentiableWithinAt
        · intro t ht
          obtain ⟨D, hD, hd⟩ := hD t ht
          change deriv (fun t => E t + F t) t ≤ 0
          rw [hd.deriv]
          exact hD
      have h := hanti (show t₁ ∈ Set.Icc t₁ T from ⟨le_rfl, hT⟩)
        (show T ∈ Set.Icc t₁ T from ⟨hT, le_rfl⟩) hT
      simpa [F] using h
    have hgcont := hcont
    have hcoefpos : 0 < 3 - 2 * m := by nlinarith
    have hpartial : ∀ T ≥ t₁, (∫ t in t₁..T, g t) ≤ E t₁ / (3 - 2 * m) := by
      intro T hT
      have hcoeff_nonneg : ∀ s ∈ Set.uIcc t₁ T,
          0 ≤ Γ s * (Phi (x s) - minimum) * (3 - 2 * γ s * Γ s) := by
        intro s hs
        have hs' : t₁ ≤ s := by
          rcases Set.mem_uIcc.mp hs with hs | hs <;> linarith
        have hc : 0 ≤ 3 - 2 * γ s * Γ s := by nlinarith [h₁plus s hs']
        exact mul_nonneg (hgap_g_nonneg s hs') hc
      have hcomp : ∀ s ∈ Set.uIcc t₁ T,
          (3 - 2 * m) * g s ≤ Γ s * (3 - 2 * γ s * Γ s) * (Phi (x s) - minimum) := by
        intro s hs
        have hs' : t₁ ≤ s := by
          rcases Set.mem_uIcc.mp hs with hs | hs <;> linarith
        have hc : 3 - 2 * m ≤ 3 - 2 * γ s * Γ s := by nlinarith [h₁plus s hs']
        have := mul_le_mul_of_nonneg_left hc (hgap_g_nonneg s hs')
        dsimp [g, gap] at this ⊢
        nlinarith
      have hleft : (3 - 2 * m) * (∫ s in t₁..T, g s) ≤
          ∫ s in t₁..T, Γ s * (3 - 2 * γ s * Γ s) * (Phi (x s) - minimum) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on hT
        · apply ContinuousOn.intervalIntegrable
          apply (hgcont.const_mul _).mono
          intro s hs
          rw [Set.uIcc_of_le hT] at hs
          exact hs.1
        · apply ContinuousOn.intervalIntegrable
          apply hDissCont.mono
          intro s hs
          rw [Set.uIcc_of_le hT] at hs
          exact hs.1
        · intro s hs
          apply hcomp s
          rw [Set.uIcc_of_le hT]
          exact hs
      have hright := hDissipation T hT
      apply (le_div_iff₀ hcoefpos).2
      nlinarith [hEnonneg T hT]
    have hint := cor_3_integrable_of_bounded_nonneg_partials
      (f := g) (a := t₁) (C := E t₁ / (3 - 2 * m)) (by simpa [g, gap] using hcont)
      hgap_g_nonneg hpartial
    exact ⟨hint.2, hint.1⟩
