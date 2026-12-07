import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.def_1

namespace AttouchSvaiter2011

open Set Filter Function MeasureTheory
open scoped Topology NNReal

/-- The norm of the forcing term at the initial state is integrable. -/
theorem caratheodory_initial_norm_integrable
    {H : Type*} [NormedAddCommGroup H]
    (b : ℝ) (F : ℝ → H → H) (z0 : H)
    (hFint : ∀ z, MeasureTheory.IntegrableOn (fun t => F t z) (Set.Icc 0 b)) :
    MeasureTheory.IntegrableOn (fun t => ‖F t z0‖) (Set.Icc 0 b) :=
  (hFint z0).norm

/-- A continuous curve can be substituted into a Carathéodory field on the
physical time interval. -/
theorem caratheodory_comp_aestronglyMeasurable
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (b : ℝ) (F : ℝ → H → H)
    (hFmeas : ∀ z, Measurable (fun t => F t z))
    (hFcont : ∀ t, 0 ≤ t → t ≤ b → Continuous (F t))
    (u : ℝ → H) (hu : ContinuousOn u (Set.Icc 0 b)) :
    MeasureTheory.AEStronglyMeasurable (fun t => F t (u t))
      (MeasureTheory.volume.restrict (Set.Icc 0 b)) := by
  let G : ℝ → H → H := fun t z => if t ∈ Set.Icc 0 b then F t z else 0
  have hGmeas : ∀ z, Measurable (fun t => G t z) := by
    intro z
    exact Measurable.ite measurableSet_Icc (hFmeas z) measurable_const
  have hGcont : ∀ t, Continuous (G t) := by
    intro t
    by_cases ht : t ∈ Set.Icc 0 b
    · simp only [G, ht, ↓reduceIte]
      exact hFcont t ht.1 ht.2
    · simp only [G, ht, ↓reduceIte]
      fun_prop
  have hG : Measurable (Function.uncurry fun z t => G t z) :=
    MeasureTheory.measurable_uncurry_of_continuous_of_measurable hGcont hGmeas
  have hu' : AEMeasurable u (MeasureTheory.volume.restrict (Set.Icc 0 b)) :=
    hu.aemeasurable measurableSet_Icc
  have hp : AEMeasurable (fun t : ℝ => (u t, t))
      (MeasureTheory.volume.restrict (Set.Icc 0 b)) :=
    hu'.prodMk measurable_id.aemeasurable
  have hcomp : MeasureTheory.AEStronglyMeasurable (fun t => G t (u t))
      (MeasureTheory.volume.restrict (Set.Icc 0 b)) := by
    simpa [Function.comp_def] using (hG.comp_aemeasurable hp).aestronglyMeasurable
  apply hcomp.congr
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc] with t ht
  dsimp [G]
  rw [if_pos ht]

/-- Along a continuous curve, a Carathéodory field is integrable on the
physical time interval. -/
private theorem caratheodory_integrable_comp
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (b : ℝ) (F : ℝ → H → H) (z0 : H) (hb : 0 ≤ b)
    (hFmeas : ∀ z, Measurable (fun t => F t z))
    (hFint : ∀ z, MeasureTheory.IntegrableOn (fun t => F t z) (Set.Icc 0 b))
    (hFcont : ∀ t, 0 ≤ t → t ≤ b → Continuous (F t))
    (l : ℝ → ℝ) (hlint : MeasureTheory.IntegrableOn l (Set.Icc 0 b))
    (hl_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ l t)
    (hLip : ∀ t, t ∈ Set.Icc 0 b → ∀ x y,
      ‖F t x - F t y‖ ≤ l t * ‖x - y‖)
    (u : ℝ → H) (hu : ContinuousOn u (Set.Icc 0 b)) :
    MeasureTheory.IntegrableOn (fun t => F t (u t)) (Set.Icc 0 b) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t => F t (u t))
      (MeasureTheory.volume.restrict (Set.Icc 0 b)) :=
    caratheodory_comp_aestronglyMeasurable b F hFmeas hFcont u hu
  have hcompact : IsCompact (Set.Icc (0 : ℝ) b) := isCompact_Icc
  have hcont : ContinuousOn (fun t => u t - z0) (Set.Icc 0 b) :=
    hu.sub continuousOn_const
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ (fun t => u t - z0) '' Set.Icc 0 b, ‖x‖ ≤ C :=
    Bornology.IsBounded.exists_norm_le (hcompact.image_of_continuousOn hcont).isBounded
  have hCnonneg : 0 ≤ C := by
    have hzero : (0 : ℝ) ∈ Set.Icc 0 b := ⟨le_rfl, hb⟩
    exact le_trans (norm_nonneg _) (hC _ ⟨0, hzero, rfl⟩)
  have hCbound : ∀ t ∈ Set.Icc 0 b, ‖u t - z0‖ ≤ C := by
    intro t ht
    exact hC _ ⟨t, ht, rfl⟩
  have hdom : MeasureTheory.IntegrableOn (fun t => C * l t + ‖F t z0‖)
      (Set.Icc 0 b) :=
    (hlint.const_mul C).add (caratheodory_initial_norm_integrable b F z0 hFint)
  apply MeasureTheory.Integrable.mono' hdom hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc] with t ht
  calc
    ‖F t (u t)‖ = ‖(F t (u t) - F t z0) + F t z0‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖F t (u t) - F t z0‖ + ‖F t z0‖ := norm_add_le _ _
    _ ≤ l t * ‖u t - z0‖ + ‖F t z0‖ := by gcongr; exact hLip t ht (u t) z0
    _ ≤ C * l t + ‖F t z0‖ := by
      apply add_le_add
      · calc
          l t * ‖u t - z0‖ ≤ l t * C :=
            mul_le_mul_of_nonneg_left (hCbound t ht) (hl_nonneg t ht)
          _ = C * l t := mul_comm _ _
      · rfl

/-- The Bochner primitive of an integrable function is absolutely continuous on an interval.
This is the vector-valued counterpart of Mathlib's scalar primitive theorem. -/
private theorem caratheodory_primitive_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {a b c : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, g v) a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) ↦ ⋃ i ∈ Finset.range E.1, Set.uIoc (E.2 i).1 (E.2 i).2
  have hzero : Filter.Tendsto
      (fun i ↦ ∫⁻ (x : ℝ) in s i, ‖g x‖ₑ ∂MeasureTheory.volume.restrict (Set.uIoc a b))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) :=
    MeasureTheory.tendsto_setLIntegral_zero
      (ne_of_lt <| intervalIntegrable_iff.mp hg |>.hasFiniteIntegral)
      (AbsolutelyContinuousOnInterval.tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have hzero' := ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hzero
  refine squeeze_zero' ?_ ?_ hzero'
  · filter_upwards with (n, I)
    exact Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)
  simp only [Function.comp_apply, s]
  have hmem : ∀ᶠ E : ℕ × (ℕ → ℝ × ℝ) in
      AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b),
      E ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    Filter.eventually_inf_principal.mpr (by simp)
  filter_upwards [hmem] with (n, I) hnI
  obtain ⟨hnI1, hnI2⟩ := Set.mem_setOf_eq ▸ hnI
  simp only
  rw [← MeasureTheory.integral_norm_eq_lintegral_enorm
        (hg.aestronglyMeasurable_restrict_uIoc.restrict),
      MeasureTheory.integral_biUnion_finset _ (by simp +contextual [Set.uIoc]) hnI2]
  · refine Finset.sum_le_sum (fun i hi ↦ ?_)
    rw [dist_eq_norm,
        intervalIntegral.integral_interval_sub_left
          (by apply IntervalIntegrable.mono_set' hg; grind [Set.uIoc, Set.uIcc])
          (by apply IntervalIntegrable.mono_set' hg; grind [Set.uIoc, Set.uIcc]),
        MeasureTheory.Measure.restrict_restrict_of_subset
          (AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hnI
            (Finset.mem_range.mp hi)),
        intervalIntegral.integral_symm, norm_neg]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  · intro i hi
    unfold MeasureTheory.IntegrableOn
    have hsubset := AbsolutelyContinuousOnInterval.uIoc_subset_of_mem_disjWithin hnI
      (Finset.mem_range.mp hi)
    rw [MeasureTheory.Measure.restrict_restrict_of_subset hsubset]
    exact MeasureTheory.IntegrableOn.mono_set hg.def'.norm hsubset |>.integrable

/-- The primitive of an integrable curve satisfies the trajectory notion used in
this development. -/
private theorem caratheodory_sum_primitive_le_integral_union_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (g : ℝ → E) (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 b))
    {n : ℕ} (a d : Fin n → ℝ)
    (hendpoints : ∀ i, a i ∈ Set.Icc 0 b ∧ d i ∈ Set.Icc 0 b ∧ a i ≤ d i)
    (hdis : ∀ i j, i ≠ j → Disjoint (Set.Ioo (a i) (d i)) (Set.Ioo (a j) (d j))) :
    (∑ i, ‖(∫ s in Set.Icc 0 (d i), g s) - ∫ s in Set.Icc 0 (a i), g s‖) ≤
      ∫ s in ⋃ i, Set.Ioo (a i) (d i), ‖g s‖ := by
  have hpoint : ∀ i, ‖(∫ s in Set.Icc 0 (d i), g s) -
      ∫ s in Set.Icc 0 (a i), g s‖ ≤ ∫ s in Set.Ioo (a i) (d i), ‖g s‖ := by
    intro i
    have hb : 0 ≤ b := le_trans (hendpoints i).1.1 (hendpoints i).1.2
    have h0d : IntervalIntegrable g MeasureTheory.volume 0 (d i) := by
      apply (hg.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le (le_trans (hendpoints i).1.1 (hendpoints i).2.2)]
      rintro x ⟨hx, hxd⟩
      exact ⟨hx, le_trans hxd (hendpoints i).2.1.2⟩
    have h0a : IntervalIntegrable g MeasureTheory.volume 0 (a i) := by
      apply (hg.mono_set ?_).intervalIntegrable
      rw [Set.uIcc_of_le (hendpoints i).1.1]
      rintro x ⟨hx, hxa⟩
      exact ⟨hx, le_trans hxa (hendpoints i).1.2⟩
    have hdiff : (∫ s in Set.Icc 0 (d i), g s) - ∫ s in Set.Icc 0 (a i), g s =
        ∫ s in a i..d i, g s := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        (intervalIntegral.integral_of_le (hendpoints i).2.1.1).symm,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        (intervalIntegral.integral_of_le (hendpoints i).1.1).symm]
      exact intervalIntegral.integral_interval_sub_left h0d h0a
    rw [hdiff, ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    simpa only [Set.uIoc_of_le (hendpoints i).2.2] using
      (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g) (a := a i) (b := d i))
  calc
    ∑ i, ‖(∫ s in Set.Icc 0 (d i), g s) - ∫ s in Set.Icc 0 (a i), g s‖ ≤
        ∑ i, ∫ s in Set.Ioo (a i) (d i), ‖g s‖ := Finset.sum_le_sum fun i _ => hpoint i
    _ = ∫ s in ⋃ i, Set.Ioo (a i) (d i), ‖g s‖ := by
      symm
      apply MeasureTheory.integral_iUnion_fintype
      · exact fun _ => measurableSet_Ioo
      · intro i j hij
        exact hdis i j hij
      · intro i
        apply MeasureTheory.IntegrableOn.mono_set hg.norm
        rintro x ⟨hax, hxd⟩
        exact ⟨le_trans (hendpoints i).1.1 hax.le,
          le_trans hxd.le (hendpoints i).2.1.2⟩

/-- Absolute continuity of the norm integral, specialized to the compact time
interval used by the Carathéodory construction. -/
private theorem caratheodory_restrict_norm_integral_small
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (g : ℝ → E) (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 b)) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ S : Set ℝ, MeasurableSet S →
      S ⊆ Set.Icc 0 b → MeasureTheory.volume S < ENNReal.ofReal η →
        (∫ s in S, ‖g s‖) < ε := by
  intro ε hε
  let I : Set ℝ := Set.Icc 0 b
  let μ : Measure ℝ := MeasureTheory.volume.restrict I
  have hgμ : MeasureTheory.Integrable g μ := by
    simpa only [μ, I, MeasureTheory.IntegrableOn] using hg
  have hfinite : (∫⁻ s, ‖g s‖ₑ ∂μ) ≠ ⊤ := by
    apply lt_top_iff_ne_top.mp
    simpa using (hasFiniteIntegral_iff_enorm.mp hgμ.norm.hasFiniteIntegral)
  obtain ⟨δ, hδpos, hδ⟩ :=
    MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt hfinite
      (ENNReal.ofReal_ne_zero_iff.mpr hε)
  let δ' : ENNReal := min δ 1
  have hδ'pos : 0 < δ' := lt_min hδpos (by norm_num)
  have hδ'top : δ' ≠ ⊤ := by
    simp only [δ', ne_eq, min_eq_top]
    norm_num
  have hδ'realpos : 0 < δ'.toReal := ENNReal.toReal_pos hδ'pos.ne' hδ'top
  refine ⟨δ'.toReal / 2, half_pos hδ'realpos, ?_⟩
  intro S hSmeas hSI hSsmall
  have hμS : μ S < δ := by
    have hμSeq : μ S = MeasureTheory.volume S := by
      dsimp [μ]
      rw [MeasureTheory.Measure.restrict_apply hSmeas]
      rw [Set.inter_eq_left.mpr hSI]
    rw [hμSeq]
    calc
      MeasureTheory.volume S < ENNReal.ofReal (δ'.toReal / 2) := hSsmall
      _ < δ' := by
        calc
          ENNReal.ofReal (δ'.toReal / 2) < ENNReal.ofReal δ'.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hδ'realpos).mpr (half_lt_self hδ'realpos)
          _ = δ' := ENNReal.ofReal_toReal hδ'top
      _ ≤ δ := min_le_left _ _
  have hlin : ∫⁻ s in S, ‖g s‖ₑ ∂μ < ENNReal.ofReal ε := hδ S hμS
  have hrestrict : μ.restrict S = MeasureTheory.volume.restrict S := by
    dsimp [μ]
    exact MeasureTheory.Measure.restrict_restrict_of_subset hSI
  have hlin' : ENNReal.ofReal (∫ s, ‖g s‖ ∂(μ.restrict S)) < ENNReal.ofReal ε := by
    rw [MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hgμ.restrict)]
    exact hlin
  rw [hrestrict] at hlin'
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlin'

private theorem caratheodory_primitive_absolutelyContinuousTrajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (hb : 0 ≤ b) (g : ℝ → E)
    (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 b)) (c : E) :
    AbsolutelyContinuousTrajectory b (fun t => c + ∫ s in Set.Icc 0 t, g s) := by
  let p : ℝ → E := fun t => ∫ v in 0..t, g v
  have h0I : (0 : ℝ) ∈ Set.uIcc 0 b := by simp [hb]
  have hg' : MeasureTheory.IntegrableOn g (Set.uIcc 0 b) := by
    simpa only [Set.uIcc_of_le hb] using hg
  have hp : AbsolutelyContinuousOnInterval p 0 b :=
    caratheodory_primitive_absolutelyContinuousOnInterval g hg'.intervalIntegrable h0I
  have hrewrite : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 b →
      (∫ s in Set.Icc 0 t, g s) = p t := by
    intro t ht
    dsimp [p]
    calc
      (∫ s in Set.Icc 0 t, g s) = ∫ s in Set.Ioc 0 t, g s :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ s in 0..t, g s := (intervalIntegral.integral_of_le ht.1).symm
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t => c + p t) (Set.Icc 0 b) := by
      apply (continuousOn_const.add hp.continuousOn).mono
      simpa only [Set.uIcc_of_le hb] using (fun ⦃x⦄ hx => hx)
    apply ContinuousOn.congr hcont
    intro t ht
    change c + ∫ s in Set.Icc 0 t, g s = c + p t
    rw [hrewrite ht]
  · -- The remaining estimate is the only point where the local `Ioo`-based
    -- trajectory predicate differs from Mathlib's `uIoc` formulation.
    intro ε hε
    obtain ⟨η, hηpos, hη⟩ := caratheodory_restrict_norm_integral_small b g hg ε hε
    refine ⟨η / 2, half_pos hηpos, ?_⟩
    intro n a d hendpoints hdis hlength
    let S : Set ℝ := ⋃ i : Fin n, Set.Ioo (a i) (d i)
    have hSmeas : MeasurableSet S := by
      exact MeasurableSet.iUnion fun i => measurableSet_Ioo
    have hSI : S ⊆ Set.Icc 0 b := by
      apply Set.iUnion_subset
      intro i x hx
      exact ⟨le_trans (hendpoints i).1.1 hx.1.le,
        le_trans hx.2.le (hendpoints i).2.1.2⟩
    have hmeasure : MeasureTheory.volume S < ENNReal.ofReal η := by
      calc
        MeasureTheory.volume S ≤ ∑ i : Fin n, MeasureTheory.volume (Set.Ioo (a i) (d i)) := by
          exact MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume
            (fun i : Fin n => Set.Ioo (a i) (d i))
        _ = ∑ i : Fin n, ENNReal.ofReal (d i - a i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Real.volume_Ioo]
        _ = ENNReal.ofReal (∑ i : Fin n, |d i - a i|) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            apply Finset.sum_congr rfl
            intro i _
            exact (abs_of_nonneg (sub_nonneg.mpr (hendpoints i).2.2)).symm
          · intro i _
            exact sub_nonneg.mpr (hendpoints i).2.2
        _ < ENNReal.ofReal η := by
          calc
            ENNReal.ofReal (∑ i : Fin n, |d i - a i|) ≤ ENNReal.ofReal (η / 2) :=
              ENNReal.ofReal_le_ofReal hlength
            _ < ENNReal.ofReal η :=
              (ENNReal.ofReal_lt_ofReal_iff hηpos).mpr (half_lt_self hηpos)
    have hsmall : ∫ s in S, ‖g s‖ < ε := hη S hSmeas hSI hmeasure
    refine le_of_lt ?_
    calc
      ∑ i, ‖(c + ∫ s in Set.Icc 0 (d i), g s) -
          (c + ∫ s in Set.Icc 0 (a i), g s)‖ =
          ∑ i, ‖(∫ s in Set.Icc 0 (d i), g s) - ∫ s in Set.Icc 0 (a i), g s‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [add_sub_add_left_eq_sub]
      _ ≤ ∫ s in S, ‖g s‖ := by
        exact caratheodory_sum_primitive_le_integral_union_Ioo b g hg a d hendpoints hdis
      _ < ε := hsmall
/-
  let p : ℝ → E := fun t => ∫ s in 0..t, g s
  have h0I : (0 : ℝ) ∈ Set.uIcc 0 b := by simp [hb]
  have hg' : MeasureTheory.IntegrableOn g (Set.uIcc 0 b) := by
    simpa only [Set.uIcc_of_le hb] using hg
  have hp : AbsolutelyContinuousOnInterval p 0 b :=
    caratheodory_primitive_absolutelyContinuousOnInterval g hg'.intervalIntegrable h0I
  have hrewrite : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 b →
    (∫ s in Set.Icc 0 t, g s) = p t := by
    intro t ht
    dsimp [p]
    calc
      (∫ s in Set.Icc 0 t, g s) = ∫ s in Set.Ioc 0 t, g s :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ s in 0..t, g s := (intervalIntegral.integral_of_le ht.1).symm
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t => c + p t) (Set.Icc 0 b) := by
      apply (continuousOn_const.add hp.continuousOn).mono
      simpa only [Set.uIcc_of_le hb] using (fun ⦃x⦄ hx => hx)
    apply ContinuousOn.congr hcont
    intro t ht
    change c + ∫ s in Set.Icc 0 t, g s = c + p t
    rw [hrewrite ht]
  · intro ε hε
    obtain ⟨δ, hδ, hδprop⟩ :=
      (absolutelyContinuousOnInterval_iff p 0 b).mp hp ε hε
    refine ⟨δ / 2, by linarith, ?_⟩
    intro n a d hendpoints hinteriors hlength
    let E : ℕ × (ℕ → ℝ × ℝ) :=
      (n, fun i => if hi : i < n then (a ⟨i, hi⟩, d ⟨i, hi⟩) else (0, 0))
    have hE_apply (i : ℕ) (hi : i < n) :
        E.2 i = (a ⟨i, hi⟩, d ⟨i, hi⟩) := by
      intro i hi
      simp only [E, dif_pos hi]
    have hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 b := by
      simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_setOf_eq,
        E, Finset.mem_range]
      constructor
      · intro i hi
        rcases hendpoints ⟨i, hi⟩ with ⟨hai, hdi, _⟩
        rw [hE_apply i hi]
        simpa only [Set.uIcc_of_le hb] using ⟨hai, hdi⟩
      · intro i hi j hj hij
        have hai := (hendpoints ⟨i, hi⟩).1
        have hdi := (hendpoints ⟨i, hi⟩).2.1
        have hordered_i := (hendpoints ⟨i, hi⟩).2.2
        have haj := (hendpoints ⟨j, hj⟩).1
        have hdj := (hendpoints ⟨j, hj⟩).2.1
        have hordered_j := (hendpoints ⟨j, hj⟩).2.2
        rw [hE_apply i hi, hE_apply j hj, Set.uIoc_of_le hordered_i,
          Set.uIoc_of_le hordered_j]
        rw [Set.disjoint_left]
        intro x hxi hxj
        rcases hxi with ⟨hxi, hix⟩
        rcases hxj with ⟨hxj, hjx⟩
        by_cases hle : d ⟨i, hi⟩ ≤ a ⟨j, hj⟩
        · linarith
        by_cases hle' : d ⟨j, hj⟩ ≤ a ⟨i, hi⟩
        · linarith
        have hxi' : x ∈ Set.Ioo (a ⟨i, hi⟩) (d ⟨i, hi⟩) :=
          ⟨lt_of_le_of_lt hai.1 hxi, lt_of_le_of_lt hix hdi⟩
        have hxj' : x ∈ Set.Ioo (a ⟨j, hj⟩) (d ⟨j, hj⟩) :=
          ⟨lt_of_le_of_lt haj.1 hxj, lt_of_le_of_lt hjx hdj⟩
        exact (Set.disjoint_left.mp
          (hinteriors ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hij)) hxi' hxj')
    have hlength' : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ := by
      rw [show E.1 = n by rfl]
      rw [Finset.sum_fin_eq_sum_range]
      calc
        ∑ i ∈ Finset.range n, dist (E.2 i).1 (E.2 i).2 =
            ∑ i ∈ Finset.range n, |d ⟨i, Finset.mem_range.mp ‹i ∈ Finset.range n›⟩ -
              a ⟨i, Finset.mem_range.mp ‹i ∈ Finset.range n›⟩| := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hE_apply i (Finset.mem_range.mp hi)]
          simp only [Real.dist_eq]
        _ = ∑ i, |d i - a i| := by
          rw [← Finset.sum_fin_eq_sum_range]
        _ < δ := by linarith
    have hbound := hδprop E hE hlength'
    rw [show E.1 = n by rfl] at hbound
    have hbound' : ∑ i : Fin n, dist (p (a i)) (p (d i)) < ε := by
      rw [← Finset.sum_fin_eq_sum_range]
      apply lt_of_eq_of_lt ?_ hbound
      apply Finset.sum_congr rfl
      intro i hi
      rw [hE_apply i (Finset.mem_range.mp hi)]
    refine le_of_lt ?_
    calc
      ∑ i, ‖(c + ∫ s in Set.Icc 0 (d i), g s) -
          (c + ∫ s in Set.Icc 0 (a i), g s)‖ =
          ∑ i, dist (p (d i)) (p (a i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hrewrite (hendpoints i).2.1, hrewrite (hendpoints i).1]
            simp only [dist_eq_norm]
      _ = ∑ i, dist (p (a i)) (p (d i)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [dist_comm]
      _ < ε := hbound'
-/

/-- Caratheodory Cauchy--Lipschitz existence and uniqueness on a bounded interval. -/
private theorem caratheodory_exp_comp_absolutelyContinuous {a b : ℝ} (f : ℝ → ℝ)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (2 * f t)) a b := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hMnonneg : 0 ≤ M := by
    have ha : a ∈ Set.uIcc a b := by simp
    exact le_trans (norm_nonneg (f a)) (hM a ha)
  let K : ℝ≥0 := ⟨2 * Real.exp (2 * M), by positivity⟩
  have hK : (K : ℝ) = 2 * Real.exp (2 * M) := by
    rfl
  have hKpos : (0 : ℝ) < K := by
    rw [hK]
    positivity
  have hLip : LipschitzOnWith K (fun x : ℝ => Real.exp (2 * x))
      (Set.Icc (-M) M) := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc (-M) M)
    · intro x hx
      have hx' : HasDerivAt (fun y : ℝ => Real.exp (2 * y))
          (2 * Real.exp (2 * x)) x := by
        convert (Real.hasDerivAt_exp (2 * x)).comp x
          ((hasDerivAt_id x).const_mul 2) using 1 <;> ring
      exact hx'.hasDerivWithinAt
    · intro x hx
      have hreal : 2 * Real.exp (2 * x) ≤ (K : ℝ) := by
        rw [hK]
        have hxm : x ≤ M := hx.2
        have hexp : Real.exp (2 * x) ≤ Real.exp (2 * M) :=
          Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (2 * x)]
      apply NNReal.coe_le_coe.mp
      simpa using hreal
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ :=
    (absolutelyContinuousOnInterval_iff f a b).mp hf (ε / (K + 1))
      (by positivity)
  refine ⟨δ, hδpos, ?_⟩
  intro E hE hlen
  have hsmall := hδ E hE hlen
  have hmem : ∀ x ∈ Set.uIcc a b, f x ∈ Set.Icc (-M) M := by
    intro x hx
    have hxM : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    exact (abs_le.mp hxM)
  calc
    ∑ i ∈ Finset.range E.1,
        dist (Real.exp (2 * f (E.2 i).1)) (Real.exp (2 * f (E.2 i).2)) ≤
        ∑ i ∈ Finset.range E.1, K * dist (f (E.2 i).1) (f (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hLip.dist_le_mul _ (hmem _ (hE.1 i hi).1) _ (hmem _ (hE.1 i hi).2)
    _ = K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
      rw [Finset.mul_sum]
    _ < (K + 1) * (ε / (K + 1)) := by
      calc
        K * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) <
            K * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_left hsmall hKpos
        _ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = ε := by
      field_simp

/-- The exponential integrating factor associated to an integrable scalar
Lipschitz modulus. -/
private theorem caratheodory_exp_weight_integral
    (b : ℝ) (hb : 0 ≤ b) (l : ℝ → ℝ)
    (hlint : MeasureTheory.IntegrableOn l (Set.Icc 0 b))
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) :
    (∫ s in Set.Icc 0 t,
        l s * Real.exp (2 * (∫ r in Set.Icc 0 s, l r))) =
      (Real.exp (2 * (∫ r in Set.Icc 0 t, l r)) - 1) / 2 := by
  let A0 : ℝ → ℝ := fun x => ∫ r in 0..x, l r
  let E : ℝ → ℝ := fun x => Real.exp (2 * A0 x)
  have hlin : IntervalIntegrable l MeasureTheory.volume 0 b := by
    have hlint' : MeasureTheory.IntegrableOn l (Set.uIcc 0 b) := by
      simpa only [Set.uIcc_of_le hb] using hlint
    exact hlint'.intervalIntegrable
  have hA0 : AbsolutelyContinuousOnInterval A0 0 b := by
    exact caratheodory_primitive_absolutelyContinuousOnInterval l hlin (by simp [hb])
  have hE : AbsolutelyContinuousOnInterval E 0 b := by
    exact caratheodory_exp_comp_absolutelyContinuous A0 hA0
  have hderiv : ∀ᵐ s ∂MeasureTheory.volume,
      s ∈ Set.uIcc 0 b → deriv E s = 2 * (l s * E s) := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hlin] with s hs
    intro hsI
    have hA : HasDerivAt A0 (l s) s := by simpa [A0] using hs hsI 0 (by simp)
    have h2A : HasDerivAt (fun x => 2 * A0 x) (2 * l s) s := by
      convert hA.const_mul 2 using 1 <;> ring
    have hE' : HasDerivAt E (Real.exp (2 * A0 s) * (2 * l s)) s := by
      simpa [E] using h2A.exp
    rw [hE'.deriv]
    ring
  have hEt : AbsolutelyContinuousOnInterval E 0 t := by
    apply hE.mono
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hb]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have hfund : ∫ s in 0..t, deriv E s = E t - E 0 :=
    AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hEt
  have hfund' : ∫ s in 0..t, 2 * (l s * E s) = E t - E 0 := by
    rw [← hfund]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with s hs hst
    exact (hs (by
      rw [Set.uIoc_of_le ht.1] at hst
      rw [Set.uIcc_of_le hb]
      exact ⟨le_of_lt hst.1, le_trans hst.2 ht.2⟩)).symm
  have hE0 : E 0 = 1 := by simp [E, A0]
  have hweight : ∫ s in 0..t, l s * E s = (E t - 1) / 2 := by
    rw [intervalIntegral.integral_const_mul] at hfund'
    rw [hE0] at hfund'
    linarith
  have hset_interval (x : ℝ) (hx : 0 ≤ x) :
      (∫ r in Set.Icc 0 x, l r) = ∫ r in 0..x, l r := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      (intervalIntegral.integral_of_le hx).symm]
  rw [hset_interval t ht.1]
  have houter :
      (∫ s in Set.Icc 0 t, l s * Real.exp (2 * (∫ r in Set.Icc 0 s, l r))) =
        ∫ s in 0..t, l s * E s := by
    calc
      (∫ s in Set.Icc 0 t, l s * Real.exp (2 * (∫ r in Set.Icc 0 s, l r))) =
          ∫ s in Set.Ioc 0 t, l s * Real.exp (2 * (∫ r in Set.Icc 0 s, l r)) :=
        MeasureTheory.integral_Icc_eq_integral_Ioc
      _ = ∫ s in Set.Ioc 0 t, l s * E s := by
        apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        simp only [E]
        rw [hset_interval s (le_of_lt hs.1)]
      _ = ∫ s in 0..t, l s * E s := (intervalIntegral.integral_of_le ht.1).symm
  rw [houter, hweight]

/-- A nonnegative modulus has a nonnegative primitive on every initial
subinterval. -/
theorem caratheodory_nonneg_integral
    (b : ℝ) (l : ℝ → ℝ) (hl_nonneg : ∀ s ∈ Set.Icc 0 b, 0 ≤ l s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 b) : 0 ≤ ∫ s in Set.Icc 0 t, l s := by
  apply MeasureTheory.setIntegral_nonneg measurableSet_Icc
  intro s hs
  exact hl_nonneg s ⟨hs.1, le_trans hs.2 ht.2⟩

/-- Caratheodory Cauchy--Lipschitz existence and uniqueness on a bounded interval. -/
theorem caratheodory_cauchy_lipschitz
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (b : ℝ) (F : ℝ → H → H) (z0 : H)
    (hb : 0 ≤ b)
    (hFmeas : ∀ z, Measurable (fun t => F t z))
    (hFint : ∀ z, MeasureTheory.IntegrableOn (fun t => F t z) (Set.Icc 0 b))
    (hFcont : ∀ t, 0 ≤ t → t ≤ b → Continuous (F t))
    (l : ℝ → ℝ) (hlint : MeasureTheory.IntegrableOn l (Set.Icc 0 b))
    (hl_nonneg : ∀ t ∈ Set.Icc 0 b, 0 ≤ l t)
    (hLip : ∀ t, t ∈ Set.Icc 0 b → ∀ x y, ‖F t x - F t y‖ ≤ l t * ‖x - y‖) :
    ∃ z : ℝ → H,
      (AbsolutelyContinuousTrajectory b z ∧ z 0 = z0 ∧
        (∀ t ∈ Set.Icc 0 b, z t = z0 + ∫ s in Set.Icc 0 t, F s (z s))) ∧
      ∀ w : ℝ → H,
        (AbsolutelyContinuousTrajectory b w ∧ w 0 = z0 ∧
          (∀ t ∈ Set.Icc 0 b, w t = z0 + ∫ s in Set.Icc 0 t, F s (w s))) →
        ∀ t ∈ Set.Icc 0 b, w t = z t := by
  have h_initial_norm :
      MeasureTheory.IntegrableOn (fun t => ‖F t z0‖) (Set.Icc 0 b) :=
    caratheodory_initial_norm_integrable b F z0 hFint
  classical
  -- Work on the compact time subtype.  The clamped extension below is used so
  -- that every continuous map on this subtype can be fed to the already
  -- proved Carathéodory integrability lemma.
  let I : Set ℝ := Set.Icc 0 b
  let κ : ℝ → ℝ := fun t => min (max t 0) b
  have hκ_mem : ∀ t : ℝ, κ t ∈ I := by
    intro t
    dsimp [κ, I]
    exact ⟨le_min (le_max_right _ _) hb, min_le_right _ _⟩
  have hκ_eq : ∀ ⦃t : ℝ⦄, t ∈ I → κ t = t := by
    intro t ht
    dsimp [κ, I] at ht ⊢
    rw [max_eq_left ht.1, min_eq_left ht.2]
  let clamp : ℝ → I := fun t => ⟨κ t, hκ_mem t⟩
  have hclamp_cont : Continuous clamp := by
    apply Continuous.subtype_mk
    · exact continuous_min.comp
        ((continuous_max.comp (Continuous.prodMk continuous_id continuous_const)).prodMk
          continuous_const)
  let extend : C(I, H) → ℝ → H := fun u t => u (clamp t)
  have hextend_eq (u : C(I, H)) {t : ℝ} (ht : t ∈ I) : extend u t = u ⟨t, ht⟩ := by
    dsimp [extend, clamp]
    apply congrArg u
    apply Subtype.ext
    exact hκ_eq ht
  have hextend_cont (u : C(I, H)) : Continuous (extend u) := by
    exact u.continuous.comp hclamp_cont
  have hextend_contOn (u : C(I, H)) : ContinuousOn (extend u) I :=
    (hextend_cont u).continuousOn
  let G : C(I, H) → ℝ → H := fun u s => F s (extend u s)
  have hGint (u : C(I, H)) : MeasureTheory.IntegrableOn (G u) I := by
    dsimp [G, I]
    exact caratheodory_integrable_comp b F z0 hb hFmeas hFint hFcont l hlint
      hl_nonneg hLip (extend u) (hextend_contOn u)
  let primitive : C(I, H) → ℝ → H := fun u t =>
    z0 + ∫ s in Set.Icc 0 t, G u s
  have hprimitive_contOn (u : C(I, H)) : ContinuousOn (primitive u) I := by
    dsimp [primitive, I]
    exact (caratheodory_primitive_absolutelyContinuousTrajectory b hb (G u)
      (hGint u) z0).1
  let P : C(I, H) → C(I, H) := fun u =>
    ⟨fun x => primitive u x, (hprimitive_contOn u).restrict⟩
  have hP_eval (u : C(I, H)) {t : ℝ} (ht : t ∈ I) :
      P u ⟨t, ht⟩ = z0 + ∫ s in Set.Icc 0 t, F s (extend u s) := by
    rfl
  -- The scalar primitive is continuous on the compact subtype, so the two
  -- exponential pointwise changes of coordinates are honest continuous maps.
  let A : I → ℝ := fun t => ∫ s in Set.Icc 0 t.1, l s
  have hA_contOn : ContinuousOn (fun t : ℝ => ∫ s in Set.Icc 0 t, l s) I := by
    simpa [I] using
      (caratheodory_primitive_absolutelyContinuousTrajectory b hb l hlint (0 : ℝ)).1
  have hA_cont : Continuous A := by
    exact hA_contOn.restrict
  let W : C(I, H) → C(I, H) := fun u =>
    ⟨fun x => Real.exp (-2 * A x) • u x,
      (Real.continuous_exp.comp (hA_cont.const_mul (-2))).smul u.continuous⟩
  let Winv : C(I, H) → C(I, H) := fun u =>
    ⟨fun x => Real.exp (2 * A x) • u x,
      (Real.continuous_exp.comp (hA_cont.const_mul 2)).smul u.continuous⟩
  have hWinv_W (u : C(I, H)) : Winv (W u) = u := by
    apply ContinuousMap.ext
    intro x
    dsimp [Winv, W]
    rw [smul_smul, ← Real.exp_add]
    have hexp : 2 * A x + -2 * A x = 0 := by ring
    rw [hexp, Real.exp_zero, one_smul]
  have hW_Winv (u : C(I, H)) : W (Winv u) = u := by
    apply ContinuousMap.ext
    intro x
    dsimp [Winv, W]
    rw [smul_smul, ← Real.exp_add]
    have hexp : -2 * A x + 2 * A x = 0 := by ring
    rw [hexp, Real.exp_zero, one_smul]
  -- The remaining Picard step needs the variable exponential weight.  The
  -- map above gives the exact integral formula needed for that estimate.
  have hA_nonneg (t : I) : 0 ≤ A t := by
    dsimp [A]
    apply caratheodory_nonneg_integral b l hl_nonneg
    exact t.2
  have hW_pos (t : I) : 0 < Real.exp (-2 * A t) := Real.exp_pos _
  have hW_le_one (t : I) : Real.exp (-2 * A t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [hA_nonneg t]
  have hA_weight (t : I) :
      (∫ s in Set.Icc 0 t.1,
          l s * Real.exp (2 * (∫ r in Set.Icc 0 s, l r))) =
        (Real.exp (2 * A t) - 1) / 2 := by
    simpa [A] using caratheodory_exp_weight_integral b hb l hlint t.2
  have hWinv_bound (q r : C(I, H)) (s : I) :
      ‖Winv q s - Winv r s‖ ≤ Real.exp (2 * A s) * ‖q - r‖ := by
    have hsup : ‖q s - r s‖ ≤ ‖q - r‖ := by
      simpa using ContinuousMap.norm_coe_le_norm (q - r) s
    calc
      ‖Winv q s - Winv r s‖ =
          ‖Real.exp (2 * A s) • (q s - r s)‖ := by
            dsimp [Winv]
            rw [smul_sub]
      _ = Real.exp (2 * A s) * ‖q s - r s‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (2 * A s) * ‖q - r‖ :=
            mul_le_mul_of_nonneg_left hsup (Real.exp_nonneg _)
  have hP_bound (q r : C(I, H)) (t : I) :
      ‖P (Winv q) t - P (Winv r) t‖ ≤
        ‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2) := by
    let S : Set ℝ := Set.Icc 0 t.1
    have hSu : MeasureTheory.IntegrableOn (G (Winv q)) S := by
      apply (hGint (Winv q)).mono_set
      intro s hs
      exact ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hSv : MeasureTheory.IntegrableOn (G (Winv r)) S := by
      apply (hGint (Winv r)).mono_set
      intro s hs
      exact ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hsub : P (Winv q) t - P (Winv r) t =
        ∫ s in S, (F s (extend (Winv q) s) - F s (extend (Winv r) s)) := by
      rw [show S = Set.Icc 0 t.1 by rfl, hP_eval (Winv q) t.2,
        hP_eval (Winv r) t.2]
      rw [add_sub_add_left_eq_sub, ← MeasureTheory.integral_sub hSu hSv]
    have hExp_cont : ContinuousOn
        (fun s : ℝ => Real.exp (2 * (∫ u in Set.Icc 0 s, l u))) S := by
      apply Real.continuous_exp.comp_continuousOn
      apply (hA_contOn.mono ?_).const_mul 2
      intro s hs
      exact ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hR : MeasureTheory.IntegrableOn
        (fun s : ℝ => l s * Real.exp (2 * (∫ u in Set.Icc 0 s, l u))) S := by
      have hlS : MeasureTheory.IntegrableOn l S :=
        hlint.mono_set fun s hs => ⟨hs.1, le_trans hs.2 t.2.2⟩
      have hR' : MeasureTheory.IntegrableOn
          (fun s : ℝ => Real.exp (2 * (∫ u in Set.Icc 0 s, l u)) * l s) S :=
        MeasureTheory.IntegrableOn.continuousOn_mul hExp_cont hlS isCompact_Icc
      simpa [mul_comm] using hR'
    have hRD : MeasureTheory.IntegrableOn
        (fun s : ℝ => l s * (Real.exp (2 * (∫ u in Set.Icc 0 s, l u)) * ‖q - r‖)) S := by
      simpa [mul_assoc] using hR.mul_const ‖q - r‖
    calc
      ‖P (Winv q) t - P (Winv r) t‖ =
          ‖∫ s in S, (F s (extend (Winv q) s) - F s (extend (Winv r) s))‖ := by rw [hsub]
      _ ≤ ∫ s in S, ‖F s (extend (Winv q) s) - F s (extend (Winv r) s)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s in S, l s * (Real.exp (2 * (∫ u in Set.Icc 0 s, l u)) * ‖q - r‖) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun s => norm_nonneg _) hRD ?_
          filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Icc] with s hs
          let ss : I := ⟨s, ⟨hs.1, le_trans hs.2 t.2.2⟩⟩
          rw [hextend_eq (Winv q) ss.2, hextend_eq (Winv r) ss.2]
          calc
            ‖F s (Winv q ss) - F s (Winv r ss)‖ ≤
                l s * ‖Winv q ss - Winv r ss‖ := hLip s ss.2 _ _
            _ ≤ l s * (Real.exp (2 * A ss) * ‖q - r‖) :=
                mul_le_mul_of_nonneg_left (hWinv_bound q r ss) (hl_nonneg s ss.2)
            _ = l s * (Real.exp (2 * (∫ u in Set.Icc 0 s, l u)) * ‖q - r‖) := by rfl
      _ = ‖q - r‖ * (∫ s in Set.Icc 0 t.1,
          l s * Real.exp (2 * (∫ u in Set.Icc 0 s, l u))) := by
          rw [show S = Set.Icc 0 t.1 by rfl, ← MeasureTheory.integral_const_mul]
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
          intro s hs
          ring
      _ = ‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2) := by rw [hA_weight]
  let Q : C(I, H) → C(I, H) := fun q => W (P (Winv q))
  have hpoint (q r : C(I, H)) (t : I) :
      ‖Q q t - Q r t‖ ≤ (1 / 2 : ℝ) * ‖q - r‖ := by
    have hcoeff : Real.exp (-2 * A t) * Real.exp (2 * A t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    have hnonneg : 0 ≤ 1 - Real.exp (-2 * A t) := by linarith [hW_le_one t]
    have hD : 0 ≤ ‖q - r‖ := norm_nonneg _
    calc
      ‖Q q t - Q r t‖ = Real.exp (-2 * A t) *
          ‖P (Winv q) t - P (Winv r) t‖ := by
            dsimp [Q, W]
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hW_pos t)]
      _ ≤ Real.exp (-2 * A t) *
          (‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2)) :=
            mul_le_mul_of_nonneg_left (hP_bound q r t) (le_of_lt (hW_pos t))
      _ = ‖q - r‖ * (1 - Real.exp (-2 * A t)) / 2 := by
            calc
              Real.exp (-2 * A t) *
                  (‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2)) =
                    (‖q - r‖ / 2) *
                      (Real.exp (-2 * A t) * Real.exp (2 * A t) - Real.exp (-2 * A t)) := by ring
              _ = ‖q - r‖ * (1 - Real.exp (-2 * A t)) / 2 := by rw [hcoeff]; ring
      _ ≤ ‖q - r‖ / 2 := by
            apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
            nlinarith [mul_nonneg hD (le_of_lt (hW_pos t))]
      _ = (1 / 2 : ℝ) * ‖q - r‖ := by ring
  have hQ : ContractingWith (1 / 2 : ℝ≥0) Q := by
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro q r
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le (Q q - Q r) (by positivity)).mpr
    intro t
    simpa using hpoint q r t
  let qStar : C(I, H) := hQ.fixedPoint Q
  let zC : C(I, H) := Winv qStar
  have hPz : P zC = zC := by
    have hfixed : Q qStar = qStar := hQ.fixedPoint_isFixedPt
    have := congrArg Winv hfixed
    rw [show Q qStar = W (P (Winv qStar)) by rfl, hWinv_W] at this
    exact this
  let z : ℝ → H := extend zC
  have hp : AbsolutelyContinuousTrajectory b (fun t => z0 + ∫ s in Set.Icc 0 t, G zC s) :=
    caratheodory_primitive_absolutelyContinuousTrajectory b hb (G zC) (hGint zC) z0
  have hz_eq_primitive (t : ℝ) (ht : t ∈ I) :
      z t = z0 + ∫ s in Set.Icc 0 t, G zC s := by
    calc
      z t = zC ⟨t, ht⟩ := hextend_eq zC ht
      _ = P zC ⟨t, ht⟩ := congrArg (fun u : C(I, H) => u ⟨t, ht⟩) hPz.symm
      _ = z0 + ∫ s in Set.Icc 0 t, G zC s := by simpa [G] using hP_eval zC ht
  have hztraj : AbsolutelyContinuousTrajectory b z := by
    constructor
    · exact hp.1.congr fun t ht => hz_eq_primitive t ht
    · intro ε hε
      obtain ⟨δ, hδ, hpδ⟩ := hp.2 ε hε
      exact ⟨δ, hδ, fun n a c hend hdis hlen => by
        calc
          ∑ i, ‖z (c i) - z (a i)‖ =
              ∑ i, ‖(z0 + ∫ s in Set.Icc 0 (c i), G zC s) -
                (z0 + ∫ s in Set.Icc 0 (a i), G zC s)‖ := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [hz_eq_primitive (c i) (hend i).2.1,
                    hz_eq_primitive (a i) (hend i).1]
          _ ≤ ε := hpδ n a c hend hdis hlen⟩
  refine ⟨z, ⟨hztraj, ?_, ?_⟩, ?_⟩
  · have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, hb⟩
    rw [hz_eq_primitive 0 h0]
    simp [G]
  · intro t ht
    rw [hz_eq_primitive t ht]
  · intro w hw t ht
    let wC : C(I, H) := ⟨fun x => w x, hw.1.1.restrict⟩
    have hPw : P wC = wC := by
      apply ContinuousMap.ext
      intro x
      calc
        P wC x = z0 + ∫ s in Set.Icc 0 x.1, F s (extend wC s) := hP_eval wC x.2
        _ = z0 + ∫ s in Set.Icc 0 x.1, F s (w s) := by
          apply congrArg (fun y => z0 + y)
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
          intro s hs
          have hsI : s ∈ I := ⟨hs.1, le_trans hs.2 x.2.2⟩
          change F s (extend wC s) = F s (w s)
          rw [hextend_eq wC hsI]
          rfl
        _ = w x := (hw.2.2 x x.2).symm
        _ = wC x := rfl
    let qw : C(I, H) := W wC
    have hqw : Q qw = qw := by
      dsimp [Q, qw]
      rw [hWinv_W, hPw]
    have hq : qw = qStar := hQ.fixedPoint_unique hqw
    have hwz : wC = zC := by
      have := congrArg Winv hq
      rw [show qw = W wC by rfl, hWinv_W] at this
      exact this
    have := congrArg (fun u : C(I, H) => u ⟨t, ht⟩) hwz
    simpa [wC, z, hextend_eq zC ht] using this

end AttouchSvaiter2011
