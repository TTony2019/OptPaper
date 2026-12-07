import Mathlib

/- Inlined from `TheoremLib.Attouch_Newton_Like_Dynamics_and_Forward_Backward_Methods_for_Structured_Monotone_Inclusions_in_Hilbert_Spaces_2014.items.def_1`. -/
section
open scoped Interval
open MeasureTheory

namespace AttouchNewton2014

/-- Absolute continuity on `[0,b]`, in the integral form of Definition 3.1. -/
def AbsolutelyContinuousOnInterval {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (b : ℝ) (hb : 0 < b) (f : Set.Icc (0 : ℝ) b → H) : Prop :=
  ∃ g : Set.Icc (0 : ℝ) b → H,
    IntegrableOn (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) b then g ⟨s, hs⟩ else 0) (Set.Icc 0 b) ∧
    ∀ t : Set.Icc 0 b, f t = f ⟨0, le_rfl, le_of_lt hb⟩ +
      ∫ s in 0..(t : ℝ), if hs : s ∈ Set.Icc (0 : ℝ) b then g ⟨s, hs⟩ else 0

/-- Local absolute continuity for trajectories defined on the half-line. -/
def LocallyAbsolutelyContinuous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Set.Ici (0 : ℝ) → H) : Prop :=
    ∀ b, ∀ hb : 0 < b, ∃ g : ℝ → H, IntegrableOn g (Set.Icc 0 b) ∧
    ∀ t, ∀ ht : t ∈ Set.Icc 0 b, f ⟨t, ht.1⟩ =
      f ⟨0, Set.mem_Ici.mpr le_rfl⟩ + ∫ s in 0..t, g s

end AttouchNewton2014
end

/- Inlined from `TheoremLib.Attouch_Newton_Like_Dynamics_and_Forward_Backward_Methods_for_Structured_Monotone_Inclusions_in_Hilbert_Spaces_2014.items.ext_thm_1`. -/
section
open MeasureTheory
open scoped Topology NNReal

namespace AttouchNewton2014

/-- An a.e. Lipschitz estimate remains valid after replacing its (possibly
signed) scalar bound by its absolute value.  This normalization is useful for
the integral estimates in the Carathéodory construction. -/
theorem caratheodory_abs_lipschitz_ae {H : Type*} [NormedAddCommGroup H]
    (T : ℝ) (F : ℝ → H → H) (L : ℝ → ℝ)
    (hlip : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖F t z - F t w‖ ≤ L t * ‖z - w‖) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖F t z - F t w‖ ≤ |L t| * ‖z - w‖ := by
  filter_upwards [hlip] with t ht
  intro z w
  calc
    ‖F t z - F t w‖ ≤ L t * ‖z - w‖ := ht z w
    _ ≤ |L t| * ‖z - w‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-- The Bochner primitive of an integrable curve is continuous on the
underlying compact time interval. -/
private theorem caratheodory_primitive_continuousOn {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ} (hT : 0 ≤ T)
    (g : ℝ → H) (hg : IntegrableOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in 0..t, g s) (Set.Icc 0 T) := by
  have hg' : IntegrableOn g (Set.uIcc (0 : ℝ) T) := by
    simpa only [Set.uIcc_of_le hT] using hg
  simpa only [Set.uIcc_of_le hT] using
    (intervalIntegral.continuousOn_primitive_interval hg')

/-- A nonnegative Lipschitz modulus has a nonnegative primitive on every
initial subinterval.  Keeping this elementary estimate local makes the later
exponential-weight argument independent of any pointwise regularity of the
modulus. -/
private theorem caratheodory_weight_nonneg {T : ℝ} (_hT : 0 ≤ T)
    (ell : ℝ → ℝ) (hEll_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ ell s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    0 ≤ ∫ s in 0..t, ell s := by
  rw [intervalIntegral.integral_of_le ht.1,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  apply MeasureTheory.setIntegral_nonneg measurableSet_Icc
  intro s hs
  exact hEll_nonneg s ⟨hs.1, le_trans hs.2 ht.2⟩

/-- A Carathéodory field is strongly measurable along a continuous curve.
The proof uses simple-function approximations of the curve.  At the a.e.
points where the Lipschitz bound holds, the corresponding time section is
continuous, so composition commutes with the pointwise simple approximation. -/
private theorem caratheodory_comp_aestronglyMeasurable {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}
    (F : ℝ → H → H)
    (hmeas : ∀ z, AEStronglyMeasurable (fun t ↦ F t z)
      (volume.restrict (Set.Icc 0 T)))
    (ell : ℝ → ℝ) (hell : ∀ t, 0 ≤ ell t)
    (hLip : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖F t z - F t w‖ ≤ ell t * ‖z - w‖)
    (u : ℝ → H) (hu : ContinuousOn u (Set.Icc 0 T)) :
    AEStronglyMeasurable (fun t ↦ F t (u t))
      (volume.restrict (Set.Icc 0 T)) := by
  let μ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hu_meas : AEStronglyMeasurable u μ :=
    hu.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  obtain ⟨v, hv, huv⟩ := hu_meas
  let p : ℕ → SimpleFunc ℝ H := fun n => hv.approx n
  have hp_meas (n : ℕ) : AEStronglyMeasurable (fun t ↦ F t (p n t)) μ := by
    let S := (p n).range
    have hsum : AEStronglyMeasurable
        (∑ z ∈ S, ((p n : ℝ → H) ⁻¹' {z}).indicator (fun t ↦ F t z)) μ := by
      exact Finset.aestronglyMeasurable_sum S fun z _ ↦
        (hmeas z).indicator ((p n).measurableSet_fiber z)
    apply hsum.congr
    filter_upwards with t
    classical
    change (∑ z ∈ S, ((p n : ℝ → H) ⁻¹' {z}).indicator (fun t ↦ F t z)) t = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (p n t)]
    · simp
    · intro z hz hzne
      by_cases h : (p n) t = z
      · exact False.elim (hzne h.symm)
      · simp [h]
    · intro h
      exact False.elim (h ((p n).mem_range.mpr ⟨t, rfl⟩))
  apply aestronglyMeasurable_of_tendsto_ae Filter.atTop hp_meas
  filter_upwards [hLip, huv] with t ht htu
  have hcont : Continuous (F t) := by
    apply LipschitzWith.continuous
    apply LipschitzWith.of_dist_le_mul (K := ⟨ell t, hell t⟩)
    intro z w
    simpa only [dist_eq_norm] using ht z w
  simpa [p, htu] using (hcont.tendsto (v t)).comp (hv.tendsto_approx t)

/-- The integral equation associated to an integrable right-hand side has a
continuous left-hand side on the physical interval. -/
private theorem caratheodory_integral_solution_continuous {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ} (hT : 0 ≤ T)
    (g : ℝ → H) (hg : IntegrableOn g (Set.Icc 0 T)) (z₀ : H) :
    ContinuousOn (fun t : ℝ ↦ z₀ + ∫ s in 0..t, g s) (Set.Icc 0 T) :=
  continuousOn_const.add (caratheodory_primitive_continuousOn hT g hg)

/-- Once measurability along a continuous curve is available, the usual
Carathéodory estimate upgrades it to integrability.  The separate
measurability lemma is the only genuinely nontrivial part of this reduction. -/
private theorem caratheodory_integrable_comp_of_aestronglyMeasurable {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℝ) (F : ℝ → H → H) (z₀ : H)
    (hint : ∀ z, IntegrableOn (fun t ↦ F t z) (Set.Icc 0 T))
    (ell : ℝ → ℝ) (hEll : IntegrableOn ell (Set.Icc 0 T))
    (hEll_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ ell t)
    (hLip : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖F t z - F t w‖ ≤ ell t * ‖z - w‖)
    (u : ℝ → H) (hu : ContinuousOn u (Set.Icc 0 T))
    (humeas : AEStronglyMeasurable (fun t ↦ F t (u t))
      (volume.restrict (Set.Icc 0 T))) :
    IntegrableOn (fun t ↦ F t (u t)) (Set.Icc 0 T) := by
  by_cases hTneg : T < 0
  · rw [Set.Icc_eq_empty_of_lt hTneg]
    simp
  have hcompact : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hcont : ContinuousOn (fun t => u t - z₀) (Set.Icc 0 T) :=
    hu.sub continuousOn_const
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ (fun t => u t - z₀) '' Set.Icc 0 T, ‖x‖ ≤ C :=
    Bornology.IsBounded.exists_norm_le (hcompact.image_of_continuousOn hcont).isBounded
  have hCnonneg : 0 ≤ C := by
    have hzero : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, le_of_not_gt hTneg⟩
    exact le_trans (norm_nonneg _) (hC _ ⟨0, hzero, rfl⟩)
  have hCbound : ∀ t ∈ Set.Icc 0 T, ‖u t - z₀‖ ≤ C := by
    intro t ht
    exact hC _ ⟨t, ht, rfl⟩
  have hdom : IntegrableOn (fun t => C * ell t + ‖F t z₀‖) (Set.Icc 0 T) :=
    (hEll.const_mul C).add (hint z₀).norm
  apply Integrable.mono' hdom humeas
  filter_upwards [hLip, self_mem_ae_restrict measurableSet_Icc] with t ht hmem
  calc
    ‖F t (u t)‖ = ‖(F t (u t) - F t z₀) + F t z₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖F t (u t) - F t z₀‖ + ‖F t z₀‖ := norm_add_le _ _
    _ ≤ ell t * ‖u t - z₀‖ + ‖F t z₀‖ := by gcongr; exact ht _ _
    _ ≤ C * ell t + ‖F t z₀‖ := by
      apply add_le_add
      · calc
          ell t * ‖u t - z₀‖ ≤ ell t * C :=
            mul_le_mul_of_nonneg_left (hCbound t hmem) (hEll_nonneg t hmem)
          _ = C * ell t := mul_comm _ _
      · rfl

/-- The interval primitive of an integrable curve is absolutely continuous. -/
private theorem caratheodory_primitive_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {a b c : ℝ}
    (hg : IntervalIntegrable g volume a b) (hc : c ∈ Set.uIcc a b) :
    _root_.AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, g v) a b := by
  let s := fun E : ℕ × (ℕ → ℝ × ℝ) ↦
    ⋃ i ∈ Finset.range E.1, Set.uIoc (E.2 i).1 (E.2 i).2
  have hzero : Filter.Tendsto
      (fun i ↦ ∫⁻ (x : ℝ) in s i, ‖g x‖ₑ ∂volume.restrict (Set.uIoc a b))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) :=
    MeasureTheory.tendsto_setLIntegral_zero
      (ne_of_lt <| intervalIntegrable_iff.mp hg |>.hasFiniteIntegral)
      (AbsolutelyContinuousOnInterval.tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have hzero' := ENNReal.toReal_zero ▸
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hzero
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

/-- Exponential composition preserves absolute continuity on a compact interval. -/
private theorem caratheodory_exp_comp_absolutelyContinuous {a b : ℝ} (f : ℝ → ℝ)
    (hf : _root_.AbsolutelyContinuousOnInterval f a b) :
    _root_.AbsolutelyContinuousOnInterval (fun t => Real.exp (2 * f t)) a b := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hMnonneg : 0 ≤ M := by
    have ha : a ∈ Set.uIcc a b := by simp
    exact le_trans (norm_nonneg (f a)) (hM a ha)
  let K : ℝ≥0 := ⟨2 * Real.exp (2 * M), by positivity⟩
  have hK : (K : ℝ) = 2 * Real.exp (2 * M) := rfl
  have hKpos : (0 : ℝ) < K := by rw [hK]; positivity
  have hLip : LipschitzOnWith K (fun x : ℝ => Real.exp (2 * x)) (Set.Icc (-M) M) := by
    apply Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc (-M) M)
    · intro x hx
      have hx' : HasDerivAt (fun y : ℝ => Real.exp (2 * y))
          (2 * Real.exp (2 * x)) x := by
        convert (Real.hasDerivAt_exp (2 * x)).comp x
          ((hasDerivAt_id x).const_mul 2) using 1
        ring
      exact hx'.hasDerivWithinAt
    · intro x hx
      have hreal : 2 * Real.exp (2 * x) ≤ (K : ℝ) := by
        rw [hK]
        have hexp : Real.exp (2 * x) ≤ Real.exp (2 * M) :=
          Real.exp_le_exp.mpr (by linarith [hx.2])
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
    exact abs_le.mp hxM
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
            K * (ε / (K + 1)) := mul_lt_mul_of_pos_left hsmall hKpos
        _ < (K + 1) * (ε / (K + 1)) :=
          mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = ε := by field_simp

/-- The exponential integrating factor associated to an integrable modulus. -/
private theorem caratheodory_exp_weight_integral
    (T : ℝ) (hT : 0 ≤ T) (ell : ℝ → ℝ) (hEll : IntegrableOn ell (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∫ s in 0..t, ell s * Real.exp (2 * (∫ r in 0..s, ell r))) =
      (Real.exp (2 * (∫ r in 0..t, ell r)) - 1) / 2 := by
  let A0 : ℝ → ℝ := fun x => ∫ r in 0..x, ell r
  let E : ℝ → ℝ := fun x => Real.exp (2 * A0 x)
  have hlin : IntervalIntegrable ell volume 0 T := by
    have hEll' : IntegrableOn ell (Set.uIcc 0 T) := by
      simpa only [Set.uIcc_of_le hT] using hEll
    exact hEll'.intervalIntegrable
  have hA0 : _root_.AbsolutelyContinuousOnInterval A0 0 T :=
    caratheodory_primitive_absolutelyContinuousOnInterval ell hlin (by simp [hT])
  have hE : _root_.AbsolutelyContinuousOnInterval E 0 T :=
    caratheodory_exp_comp_absolutelyContinuous A0 hA0
  have hderiv : ∀ᵐ s ∂volume, s ∈ Set.uIcc 0 T → deriv E s = 2 * (ell s * E s) := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hlin] with s hs
    intro hsI
    have hA : HasDerivAt A0 (ell s) s := by simpa [A0] using hs hsI 0 (by simp)
    have h2A : HasDerivAt (fun x => 2 * A0 x) (2 * ell s) s := by
      convert hA.const_mul 2 using 1
    have hE' : HasDerivAt E (Real.exp (2 * A0 s) * (2 * ell s)) s := by
      simpa [E] using h2A.exp
    rw [hE'.deriv]
    ring
  have hEt : _root_.AbsolutelyContinuousOnInterval E 0 t := by
    apply hE.mono
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc le_rfl ht.2
  have hfund : ∫ s in 0..t, deriv E s = E t - E 0 :=
    AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hEt
  have hfund' : ∫ s in 0..t, 2 * (ell s * E s) = E t - E 0 := by
    rw [← hfund]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderiv] with s hs hst
    exact (hs (by
      rw [Set.uIoc_of_le ht.1] at hst
      rw [Set.uIcc_of_le hT]
      exact ⟨le_of_lt hst.1, le_trans hst.2 ht.2⟩)).symm
  have hE0 : E 0 = 1 := by simp [E, A0]
  have hweight : ∫ s in 0..t, ell s * E s = (E t - 1) / 2 := by
    rw [intervalIntegral.integral_const_mul] at hfund'
    rw [hE0] at hfund'
    linarith
  simpa [E, A0] using hweight

/-- Carathéodory Cauchy--Lipschitz theorem in the form used for (23). -/
theorem caratheodory_cauchy_lipschitz {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H]
    (T : ℝ) (hT : 0 < T) (F : ℝ → H → H)
    (hmeas : ∀ z, AEStronglyMeasurable (fun t ↦ F t z) (volume.restrict (Set.Icc 0 T)))
    (hint : ∀ z, IntegrableOn (fun t ↦ F t z) (Set.Icc 0 T))
    (L : ℝ → ℝ) (hL : IntegrableOn L (Set.Icc 0 T))
    (hlip : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ z w, ‖F t z - F t w‖ ≤ L t * ‖z - w‖)
    (z₀ : H) : ∃! z : Set.Icc (0 : ℝ) T → H,
      AbsolutelyContinuousOnInterval T hT z ∧ z ⟨0, le_rfl, le_of_lt hT⟩ = z₀ ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        z t = z₀ + ∫ s in 0..(t : ℝ),
          if hs : s ∈ Set.Icc (0 : ℝ) T then F s (z ⟨s, hs⟩) else 0 := by
  classical
  let ell : ℝ → ℝ := fun t => |L t|
  have hEll : IntegrableOn ell (Set.Icc 0 T) := by
    simpa [ell] using hL.norm
  have hLipEll : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖F t z - F t w‖ ≤ ell t * ‖z - w‖ := by
    simpa [ell] using caratheodory_abs_lipschitz_ae T F L hlip
  have hEll_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ell t := by
    intro t _
    exact abs_nonneg _
  have hT0 : 0 ≤ T := le_of_lt hT
  -- Work on the compact time subtype.  The clamp makes a continuous curve on
  -- the interval available as a curve on all of `ℝ`, which is the form used by
  -- the measurable-composition and integral-primitive lemmas above.
  let I : Set ℝ := Set.Icc 0 T
  let κ : ℝ → ℝ := fun t => min (max t 0) T
  have hκ_mem : ∀ t : ℝ, κ t ∈ I := by
    intro t
    dsimp [κ, I]
    exact ⟨le_min (le_max_right _ _) hT0, min_le_right _ _⟩
  have hκ_eq : ∀ ⦃t : ℝ⦄, t ∈ I → κ t = t := by
    intro t ht
    dsimp [κ, I] at ht ⊢
    rw [max_eq_left ht.1, min_eq_left ht.2]
  let clamp : ℝ → I := fun t => ⟨κ t, hκ_mem t⟩
  have hclamp_cont : Continuous clamp := by
    apply Continuous.subtype_mk
    exact continuous_min.comp
      ((continuous_max.comp (Continuous.prodMk continuous_id continuous_const)).prodMk
        continuous_const)
  let extend : C(I, H) → ℝ → H := fun u t => u (clamp t)
  have hextend_eq (u : C(I, H)) {t : ℝ} (ht : t ∈ I) :
      extend u t = u ⟨t, ht⟩ := by
    dsimp [extend, clamp]
    apply congrArg u
    apply Subtype.ext
    exact hκ_eq ht
  have hextend_cont (u : C(I, H)) : Continuous (extend u) :=
    u.continuous.comp hclamp_cont
  let G : C(I, H) → ℝ → H := fun u s => F s (extend u s)
  have hGint (u : C(I, H)) : IntegrableOn (G u) I := by
    apply caratheodory_integrable_comp_of_aestronglyMeasurable T F z₀ hint ell hEll
      hEll_nonneg hLipEll (extend u) (hextend_cont u).continuousOn
    exact caratheodory_comp_aestronglyMeasurable F hmeas ell (fun t => abs_nonneg _)
      hLipEll (extend u) (hextend_cont u).continuousOn
  let primitive : C(I, H) → ℝ → H := fun u t =>
    z₀ + ∫ s in 0..t, G u s
  have hprimitive_contOn (u : C(I, H)) : ContinuousOn (primitive u) I := by
    dsimp [primitive]
    exact caratheodory_integral_solution_continuous hT0 (G u) (hGint u) z₀
  let P : C(I, H) → C(I, H) := fun u =>
    ⟨fun x => primitive u x, (hprimitive_contOn u).restrict⟩
  have hP_eval (u : C(I, H)) {t : ℝ} (ht : t ∈ I) :
      P u ⟨t, ht⟩ = z₀ + ∫ s in 0..t, F s (extend u s) := by
    rfl
  -- The scalar primitive already has the continuity needed to define the
  -- two weighted coordinate changes.  The remaining proof establishes their
  -- contraction estimate from the exponential primitive identity.
  let A : I → ℝ := fun t => ∫ s in 0..(t : ℝ), ell s
  have hA_cont : Continuous A := by
    apply (caratheodory_primitive_continuousOn hT0 ell hEll).restrict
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
    have : 2 * A x + -2 * A x = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hW_Winv (u : C(I, H)) : W (Winv u) = u := by
    apply ContinuousMap.ext
    intro x
    dsimp [Winv, W]
    rw [smul_smul, ← Real.exp_add]
    have : -2 * A x + 2 * A x = 0 := by ring
    rw [this, Real.exp_zero, one_smul]
  have hA_nonneg (t : I) : 0 ≤ A t := by
    dsimp [A]
    exact caratheodory_weight_nonneg hT0 ell hEll_nonneg t.2
  have hW_pos (t : I) : 0 < Real.exp (-2 * A t) := Real.exp_pos _
  have hW_le_one (t : I) : Real.exp (-2 * A t) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [hA_nonneg t]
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
  have hA_weight (t : I) :
      (∫ s in 0..(t : ℝ), ell s * Real.exp (2 * (∫ r in 0..s, ell r))) =
        (Real.exp (2 * A t) - 1) / 2 := by
    simpa [A] using caratheodory_exp_weight_integral T hT0 ell hEll t.2
  have hP_eval_set (u : C(I, H)) {t : ℝ} (ht : t ∈ I) :
      P u ⟨t, ht⟩ = z₀ + ∫ s in Set.Icc 0 t, F s (extend u s) := by
    rw [hP_eval u ht, MeasureTheory.integral_Icc_eq_integral_Ioc,
      (intervalIntegral.integral_of_le ht.1).symm]
  have hP_bound (q r : C(I, H)) (t : I) :
      ‖P (Winv q) t - P (Winv r) t‖ ≤
        ‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2) := by
    let S : Set ℝ := Set.Icc 0 t.1
    have hSu : IntegrableOn (G (Winv q)) S := by
      apply (hGint (Winv q)).mono_set
      intro s hs
      exact ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hSv : IntegrableOn (G (Winv r)) S := by
      apply (hGint (Winv r)).mono_set
      intro s hs
      exact ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hsub : P (Winv q) t - P (Winv r) t =
        ∫ s in S, (F s (extend (Winv q) s) - F s (extend (Winv r) s)) := by
      rw [show S = Set.Icc 0 t.1 by rfl, hP_eval_set (Winv q) t.2,
        hP_eval_set (Winv r) t.2]
      rw [add_sub_add_left_eq_sub, ← MeasureTheory.integral_sub hSu hSv]
    have hExp_cont : ContinuousOn
        (fun s : ℝ => Real.exp (2 * (∫ u in 0..s, ell u))) S := by
      apply Real.continuous_exp.comp_continuousOn
      apply ((caratheodory_primitive_continuousOn hT0 ell hEll).mono ?_).const_mul 2
      intro s hs
      exact ⟨hs.1, le_trans hs.2 t.2.2⟩
    have hR : IntegrableOn
        (fun s : ℝ => ell s * Real.exp (2 * (∫ u in 0..s, ell u))) S := by
      have hEllS : IntegrableOn ell S :=
        hEll.mono_set fun s hs => ⟨hs.1, le_trans hs.2 t.2.2⟩
      have hR' : IntegrableOn
          (fun s : ℝ => Real.exp (2 * (∫ u in 0..s, ell u)) * ell s) S :=
        IntegrableOn.continuousOn_mul hExp_cont hEllS isCompact_Icc
      simpa [mul_comm] using hR'
    have hRD : IntegrableOn
        (fun s : ℝ => ell s * (Real.exp (2 * (∫ u in 0..s, ell u)) * ‖q - r‖)) S := by
      simpa [mul_assoc] using hR.mul_const ‖q - r‖
    have hLipS : ∀ᵐ s ∂(volume.restrict S),
        ∀ z w, ‖F s z - F s w‖ ≤ ell s * ‖z - w‖ := by
      apply ae_restrict_of_ae_restrict_of_subset (show S ⊆ Set.Icc 0 T by
        intro s hs
        exact ⟨hs.1, le_trans hs.2 t.2.2⟩)
      exact hLipEll
    calc
      ‖P (Winv q) t - P (Winv r) t‖ =
          ‖∫ s in S, (F s (extend (Winv q) s) - F s (extend (Winv r) s))‖ := by rw [hsub]
      _ ≤ ∫ s in S, ‖F s (extend (Winv q) s) - F s (extend (Winv r) s)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ s in S, ell s * (Real.exp (2 * (∫ u in 0..s, ell u)) * ‖q - r‖) := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun s => norm_nonneg _) hRD ?_
          filter_upwards [hLipS, self_mem_ae_restrict measurableSet_Icc] with s hsLip hs
          let ss : I := ⟨s, ⟨hs.1, le_trans hs.2 t.2.2⟩⟩
          rw [hextend_eq (Winv q) ss.2, hextend_eq (Winv r) ss.2]
          calc
            ‖F s (Winv q ss) - F s (Winv r ss)‖ ≤
                ell s * ‖Winv q ss - Winv r ss‖ := hsLip _ _
            _ ≤ ell s * (Real.exp (2 * A ss) * ‖q - r‖) :=
                mul_le_mul_of_nonneg_left (hWinv_bound q r ss) (hEll_nonneg s ss.2)
            _ = ell s * (Real.exp (2 * (∫ u in 0..s, ell u)) * ‖q - r‖) := by rfl
      _ = ‖q - r‖ * (∫ s in 0..t.1,
          ell s * Real.exp (2 * (∫ u in 0..s, ell u))) := by
          rw [show S = Set.Icc 0 t.1 by rfl, MeasureTheory.integral_Icc_eq_integral_Ioc,
            (intervalIntegral.integral_of_le t.2.1).symm, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro s hs
          ring
      _ = ‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2) := by rw [hA_weight]
  let Q : C(I, H) → C(I, H) := fun q => W (P (Winv q))
  have hpoint (q r : C(I, H)) (t : I) :
      ‖Q q t - Q r t‖ ≤ (1 / 2 : ℝ) * ‖q - r‖ := by
    have hcoeff : Real.exp (-2 * A t) * Real.exp (2 * A t) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1
      ring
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
              Real.exp (-2 * A t) * (‖q - r‖ * ((Real.exp (2 * A t) - 1) / 2)) =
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
    have hfixed' := congrArg Winv hfixed
    rw [show Q qStar = W (P (Winv qStar)) by rfl, hWinv_W] at hfixed'
    exact hfixed'
  have hz_field (t : I) :
      zC t = z₀ + ∫ s in 0..(t : ℝ),
        if hs : s ∈ I then F s (zC ⟨s, hs⟩) else 0 := by
    calc
      zC t = P zC t := congrArg (fun u : C(I, H) => u t) hPz.symm
      _ = z₀ + ∫ s in 0..(t : ℝ), F s (extend zC s) := hP_eval zC t.2
      _ = z₀ + ∫ s in 0..(t : ℝ), if hs : s ∈ I then F s (zC ⟨s, hs⟩) else 0 := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le t.2.1] at hs
        have hsI : s ∈ I := ⟨hs.1, le_trans hs.2 t.2.2⟩
        change F s (extend zC s) = if hs : s ∈ I then F s (zC ⟨s, hs⟩) else 0
        rw [hextend_eq zC hsI, dif_pos hsI]
  have hz_integrable : IntegrableOn
      (fun s ↦ if hs : s ∈ I then F s (zC ⟨s, hs⟩) else 0) I := by
    apply (hGint zC).congr_fun
    · intro s hs
      change F s (extend zC s) = if hs : s ∈ I then F s (zC ⟨s, hs⟩) else 0
      rw [hextend_eq zC hs, dif_pos hs]
    · exact measurableSet_Icc
  have hz0 : zC ⟨0, le_rfl, le_of_lt hT⟩ = z₀ := by
    have hzero : (0 : ℝ) ∈ I := ⟨le_rfl, le_of_lt hT⟩
    rw [hz_field ⟨0, hzero⟩]
    simp
  refine ⟨zC, ?_, ?_⟩
  · refine ⟨?_, hz0, ?_⟩
    · refine ⟨fun x : I => F (x : ℝ) (zC x), ?_, ?_⟩
      · simpa [I] using hz_integrable
      · intro t
        rw [hz0]
        simpa [I] using hz_field t
    · intro t
      simpa [I] using hz_field t
  · intro w hw
    rcases hw.1 with ⟨gw, hgw, hgw_primitive⟩
    let gw' : ℝ → H := fun s =>
      if hs : s ∈ Set.Icc (0 : ℝ) T then gw ⟨s, hs⟩ else 0
    have hprim : ContinuousOn (fun t : ℝ => z₀ + ∫ s in 0..t, gw' s) (Set.Icc 0 T) :=
      caratheodory_integral_solution_continuous hT0 gw' (by simpa [gw'] using hgw) z₀
    let wPrim : C(Set.Icc (0 : ℝ) T, H) :=
      ⟨fun x => z₀ + ∫ s in 0..(x : ℝ), gw' s, hprim.restrict⟩
    have hw_eq : w = wPrim := by
      funext x
      rw [hgw_primitive x, hw.2.1]
      rfl
    have hw_cont : Continuous w := by rw [hw_eq]; exact wPrim.continuous
    let wC : C(I, H) := ⟨fun x => w ⟨x, by simp [I]⟩, by
      simpa [I] using hw_cont⟩
    have hPw : P wC = wC := by
      apply ContinuousMap.ext
      intro x
      calc
        P wC x = z₀ + ∫ s in 0..(x : ℝ), F s (extend wC s) := hP_eval wC x.2
        _ = z₀ + ∫ s in 0..(x : ℝ),
            if hs : s ∈ I then F s (wC ⟨s, hs⟩) else 0 := by
              congr 1
              apply intervalIntegral.integral_congr
              intro s hs
              rw [Set.uIcc_of_le x.2.1] at hs
              have hsI : s ∈ I := ⟨hs.1, le_trans hs.2 x.2.2⟩
              change F s (extend wC s) = if hs : s ∈ I then F s (wC ⟨s, hs⟩) else 0
              rw [hextend_eq wC hsI, dif_pos hsI]
        _ = w x := (hw.2.2 x).symm
        _ = wC x := rfl
    let qw : C(I, H) := W wC
    have hqw : Q qw = qw := by
      dsimp [Q, qw]
      rw [hWinv_W, hPw]
    have hq : qw = qStar := hQ.fixedPoint_unique hqw
    have hwz : wC = zC := by
      have h := congrArg Winv hq
      rw [show qw = W wC by rfl, hWinv_W] at h
      exact h
    apply funext
    intro t
    have ht := congrArg (fun u : C(I, H) => u t) hwz
    simpa [wC] using ht

end AttouchNewton2014
end

namespace AttouchChbaniRiahi2019

open MeasureTheory
open scoped Topology

set_option maxHeartbeats 800000

/-- The linear-growth majorant is nonnegative almost everywhere on the time
domain.  This is the bound needed when estimating integral primitives. -/
private theorem caratheodory_nonneg_growth_ae
    {X : Type*} [NormedAddCommGroup X]
    (P : ℝ → ℝ) (F : ℝ → X → X) (t0 : ℝ)
    (hgrow : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      ∀ x, ‖F t x‖ ≤ P t * (1 + ‖x‖)) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), 0 ≤ P t := by
  filter_upwards [hgrow] with t ht
  have hzero := ht (0 : X)
  simpa using le_trans (norm_nonneg (F t 0)) hzero

/-- Replacing a local Lipschitz modulus by its positive part preserves local
integrability.  This lets subsequent norm estimates multiply inequalities by
the modulus without requiring a separate sign hypothesis on `K`. -/
private theorem caratheodory_kplus_integrable
    (K : ℝ → ℝ → ℝ) (t0 r R : ℝ) (hr : 0 ≤ r)
    (hK : ∀ r ≥ 0, ∀ R,
      MeasureTheory.IntegrableOn (fun t => K t r)
        (Set.Ici t0 ∩ Set.Icc (-R) R)) :
    MeasureTheory.IntegrableOn (fun t => max 0 (K t r))
      (Set.Ici t0 ∩ Set.Icc (-R) R) := by
  have h := ((hK r hr R).add (hK r hr R).norm).const_mul (1 / 2)
  have hfun : (fun t : ℝ => max 0 (K t r)) =
      fun t => (1 / 2) * (K t r + |K t r|) := by
    funext t
    by_cases ht : 0 ≤ K t r
    · rw [max_eq_right ht, abs_of_nonneg ht]
      ring
    · have ht' : K t r ≤ 0 := le_of_not_ge ht
      rw [max_eq_left ht', abs_of_nonpos ht']
      ring
  rw [hfun]
  simpa [Pi.add_apply, Real.norm_eq_abs] using h

/-- On a fixed ball, a monotone radius-dependent modulus gives the uniform
Lipschitz bound required by the finite-interval Caratheodory theorem. -/
private theorem caratheodory_local_lipschitz_of_monotone
    {X : Type*} [NormedAddCommGroup X]
    (t0 R : ℝ) (F : ℝ → X → X) (K : ℝ → ℝ → ℝ)
    (hmono : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), Monotone (K t))
    (hlip : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      ∀ x y, ‖F t x - F t y‖ ≤ K t (‖x‖ + ‖y‖) * ‖x - y‖) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖F t x - F t y‖ ≤ K t (2 * R) * ‖x - y‖ := by
  filter_upwards [hmono, hlip] with t htmono htlip
  intro x y hx hy
  calc
    ‖F t x - F t y‖ ≤ K t (‖x‖ + ‖y‖) * ‖x - y‖ := htlip x y
    _ ≤ K t (2 * R) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (htmono (by linarith [hx, hy])) (norm_nonneg _)

/-- Radial clipping maps every vector into the closed ball of radius `R`. -/
private theorem caratheodory_radial_retraction_ball
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (hR : 0 < R) (z : X) :
    ‖(min 1 (R / ‖z‖)) • z‖ ≤ R := by
  by_cases hz : z = 0
  · simp [hz, hR.le]
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hcoeff : 0 ≤ min 1 (R / ‖z‖) :=
    le_min zero_le_one (div_nonneg hR.le (norm_nonneg _))
  calc
    ‖(min 1 (R / ‖z‖)) • z‖ = min 1 (R / ‖z‖) * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
    _ ≤ (R / ‖z‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ = R := div_mul_cancel₀ R hnorm

/-- Radial clipping fixes points already in the closed radius-`R` ball. -/
private theorem caratheodory_radial_retraction_eq_self
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (z : X) (hz : ‖z‖ ≤ R) :
    (min 1 (R / ‖z‖)) • z = z := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hnorm : 0 < ‖z‖ := (norm_pos_iff.mpr hz0)
  have hdiv : 1 ≤ R / ‖z‖ := (le_div_iff₀ hnorm).mpr (by simpa using hz)
  rw [min_eq_left hdiv, one_smul]

/-- Radial clipping never increases the norm.  This is the estimate needed
to remove the clipping from the linear-growth bound once a finite trajectory
has been constructed. -/
private theorem caratheodory_radial_retraction_norm_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (hR : 0 ≤ R) (z : X) :
    ‖(min 1 (R / ‖z‖)) • z‖ ≤ ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hquot : 0 ≤ R / ‖z‖ := div_nonneg hR hnorm.le
  have hcoeff : 0 ≤ min 1 (R / ‖z‖) := le_min zero_le_one hquot
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
  nlinarith [norm_nonneg z, min_le_left 1 (R / ‖z‖)]

/-- Finite Cauchy--Lipschitz trajectories with a common initial value agree
on the overlap of their time intervals.  This keeps the subtype bookkeeping
needed by the half-line patch local to this item. -/
private theorem caratheodory_finite_solution_restrict_eq
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : ℝ → H → H} {z0 : H} {S T : ℝ}
    (hS : 0 < S) (hT : 0 < T) (hST : S ≤ T)
    (zS : Set.Icc (0 : ℝ) S → H) (zT : Set.Icc (0 : ℝ) T → H)
    (hzT : AttouchNewton2014.AbsolutelyContinuousOnInterval T hT zT ∧
      zT ⟨0, le_rfl, le_of_lt hT⟩ = z0 ∧
      ∀ t : Set.Icc (0 : ℝ) T,
        zT t = z0 + ∫ r in 0..(t : ℝ),
          if hr : r ∈ Set.Icc (0 : ℝ) T then F r (zT ⟨r, hr⟩) else 0)
    (huniqS : ∀ q : Set.Icc (0 : ℝ) S → H,
      AttouchNewton2014.AbsolutelyContinuousOnInterval S hS q ∧
        q ⟨0, le_rfl, le_of_lt hS⟩ = z0 ∧
        (∀ t : Set.Icc (0 : ℝ) S,
          q t = z0 + ∫ r in 0..(t : ℝ),
            if hr : r ∈ Set.Icc (0 : ℝ) S then F r (q ⟨r, hr⟩) else 0) →
      q = zS) :
    ∀ t (ht : t ∈ Set.Icc (0 : ℝ) S),
      zT ⟨t, ⟨ht.1, ht.2.trans hST⟩⟩ = zS ⟨t, ht⟩ := by
  let q : Set.Icc (0 : ℝ) S → H := fun r =>
    zT ⟨r, ⟨r.2.1, r.2.2.trans hST⟩⟩
  rcases hzT.1 with ⟨gT, hgT, hrepT⟩
  let gS : Set.Icc (0 : ℝ) S → H := fun r =>
    gT ⟨r, ⟨r.2.1, r.2.2.trans hST⟩⟩
  have hsub : Set.Icc (0 : ℝ) S ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc le_rfl hST
  have hgS : MeasureTheory.IntegrableOn
      (fun r => if hr : r ∈ Set.Icc (0 : ℝ) S then gS ⟨r, hr⟩ else 0)
      (Set.Icc 0 S) := by
    apply hgT.mono_set hsub |>.congr_fun _ measurableSet_Icc
    intro r hr
    simp only [Set.mem_Icc] at hr
    have hrT : r ∈ Set.Icc (0 : ℝ) T := hsub ⟨hr.1, hr.2⟩
    simp [gS, hr.1, hr.2, hrT]
  have hq_ac : AttouchNewton2014.AbsolutelyContinuousOnInterval S hS q := by
    refine ⟨gS, hgS, ?_⟩
    intro t
    have htT : (t : ℝ) ∈ Set.Icc (0 : ℝ) T := hsub t.2
    have hTrep := hrepT ⟨t, htT⟩
    have hint : (∫ r in 0..(t : ℝ),
        if hr : r ∈ Set.Icc (0 : ℝ) T then gT ⟨r, hr⟩ else 0) =
        ∫ r in 0..(t : ℝ),
          if hr : r ∈ Set.Icc (0 : ℝ) S then gS ⟨r, hr⟩ else 0 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le t.2.1]
      intro r hr
      have hrS : r ∈ Set.Icc (0 : ℝ) S := ⟨hr.1, hr.2.trans t.2.2⟩
      have hrT : r ∈ Set.Icc (0 : ℝ) T := hsub hrS
      simp [gS, hrS, hrT]
    change zT ⟨(t : ℝ), ⟨t.2.1, t.2.2.trans hST⟩⟩ =
      zT ⟨0, le_rfl, le_of_lt hT⟩ + ∫ r in 0..(t : ℝ),
        if hr : r ∈ Set.Icc (0 : ℝ) S then gS ⟨r, hr⟩ else 0
    exact hTrep.trans (congrArg (fun u => zT ⟨0, le_rfl, le_of_lt hT⟩ + u) hint)
  have hq_zero : q ⟨0, le_rfl, le_of_lt hS⟩ = z0 := by
    simpa [q] using hzT.2.1
  have hq_eq : ∀ t : Set.Icc (0 : ℝ) S,
      q t = z0 + ∫ r in 0..(t : ℝ),
        if hr : r ∈ Set.Icc (0 : ℝ) S then F r (q ⟨r, hr⟩) else 0 := by
    intro t
    have htT : (t : ℝ) ∈ Set.Icc (0 : ℝ) T := hsub t.2
    have hT_eq := hzT.2.2 ⟨t, htT⟩
    have hint : (∫ r in 0..(t : ℝ),
        if hr : r ∈ Set.Icc (0 : ℝ) T then F r (zT ⟨r, hr⟩) else 0) =
        ∫ r in 0..(t : ℝ),
          if hr : r ∈ Set.Icc (0 : ℝ) S then F r (q ⟨r, hr⟩) else 0 := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le t.2.1]
      intro r hr
      have hrS : r ∈ Set.Icc (0 : ℝ) S := ⟨hr.1, hr.2.trans t.2.2⟩
      have hrT : r ∈ Set.Icc (0 : ℝ) T := hsub hrS
      simp [q, hrS, hrT]
    change zT ⟨(t : ℝ), ⟨t.2.1, t.2.2.trans hST⟩⟩ =
      z0 + ∫ r in 0..(t : ℝ),
        if hr : r ∈ Set.Icc (0 : ℝ) S then F r (q ⟨r, hr⟩) else 0
    exact hT_eq.trans (congrArg (fun u => z0 + u) hint)
  have hq : q = zS := huniqS q ⟨hq_ac, hq_zero, hq_eq⟩
  intro t ht
  simpa [q] using congrFun hq ⟨t, ht⟩

/-- Radial clipping is globally two-Lipschitz in every real normed space. -/
private theorem caratheodory_radial_retraction_lipschitz
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : ℝ) (hR : 0 < R) (z w : X) :
    ‖(min 1 (R / ‖z‖)) • z - (min 1 (R / ‖w‖)) • w‖ ≤ 2 * ‖z - w‖ := by
  by_cases hz : ‖z‖ ≤ R
  · by_cases hw : ‖w‖ ≤ R
    · rw [caratheodory_radial_retraction_eq_self R z hz,
        caratheodory_radial_retraction_eq_self R w hw]
      nlinarith [norm_nonneg (z - w)]
    · have hw' : R < ‖w‖ := lt_of_not_ge hw
      have hw0 : ‖w‖ ≠ 0 := ne_of_gt (lt_trans hR hw')
      have hq : R / ‖w‖ ≤ 1 := (div_le_one₀ (lt_trans hR hw')).mpr hw'.le
      rw [caratheodory_radial_retraction_eq_self R z hz,
        min_eq_right hq]
      rw [norm_sub_rev]
      calc
        ‖(R / ‖w‖) • w - z‖ = ‖(R / ‖w‖) • (w - z) + ((R / ‖w‖) • z - z)‖ := by
          congr 1
          module
        _ ≤ ‖(R / ‖w‖) • (w - z)‖ + ‖(R / ‖w‖) • z - z‖ := norm_add_le _ _
        _ ≤ ‖w - z‖ + ‖w - z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          apply add_le_add
          · nlinarith [norm_nonneg (w - z)]
          · calc
              ‖(R / ‖w‖) • z - z‖ = ‖(R / ‖w‖ - 1) • z‖ := by rw [sub_smul, one_smul]
              _ = (1 - R / ‖w‖) * ‖z‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hq), neg_sub]
              _ ≤ ‖w‖ - R := by
                have hcoef : 0 ≤ 1 - R / ‖w‖ := by
                  exact sub_nonneg.mpr hq
                calc
                  (1 - R / ‖w‖) * ‖z‖ ≤ (1 - R / ‖w‖) * R :=
                    mul_le_mul_of_nonneg_left hz hcoef
                  _ ≤ (1 - R / ‖w‖) * ‖w‖ :=
                    mul_le_mul_of_nonneg_left hw'.le hcoef
                  _ = ‖w‖ - R := by field_simp [hw0]
              _ ≤ ‖w - z‖ := by
                have htri := norm_le_norm_add_norm_sub z w
                rw [norm_sub_rev] at htri
                linarith
        _ = 2 * ‖z - w‖ := by rw [norm_sub_rev]; ring
  · have hz' : R < ‖z‖ := lt_of_not_ge hz
    have hz0 : ‖z‖ ≠ 0 := ne_of_gt (lt_trans hR hz')
    by_cases hw : ‖w‖ ≤ R
    · rw [caratheodory_radial_retraction_eq_self R w hw,
        min_eq_right ((div_le_one₀ (lt_trans hR hz')).mpr hz'.le)]
      have hq : R / ‖z‖ ≤ 1 := (div_le_one₀ (lt_trans hR hz')).mpr hz'.le
      calc
        ‖(R / ‖z‖) • z - w‖ = ‖(R / ‖z‖) • (z - w) + ((R / ‖z‖) • w - w)‖ := by
          congr 1
          module
        _ ≤ ‖(R / ‖z‖) • (z - w)‖ + ‖(R / ‖z‖) • w - w‖ := norm_add_le _ _
        _ ≤ ‖z - w‖ + ‖z - w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          apply add_le_add
          · nlinarith [norm_nonneg (z - w)]
          · calc
              ‖(R / ‖z‖) • w - w‖ = ‖(R / ‖z‖ - 1) • w‖ := by rw [sub_smul, one_smul]
              _ = (1 - R / ‖z‖) * ‖w‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hq), neg_sub]
              _ ≤ ‖z‖ - R := by
                have hcoef : 0 ≤ 1 - R / ‖z‖ := by
                  exact sub_nonneg.mpr hq
                calc
                  (1 - R / ‖z‖) * ‖w‖ ≤ (1 - R / ‖z‖) * R :=
                    mul_le_mul_of_nonneg_left hw hcoef
                  _ ≤ (1 - R / ‖z‖) * ‖z‖ :=
                    mul_le_mul_of_nonneg_left hz'.le hcoef
                  _ = ‖z‖ - R := by field_simp [hz0]
              _ ≤ ‖z - w‖ := by
                have htri := norm_le_norm_add_norm_sub w z
                rw [norm_sub_rev] at htri
                linarith
        _ = 2 * ‖z - w‖ := by ring

    · have hw' : R < ‖w‖ := lt_of_not_ge hw
      have hw0 : ‖w‖ ≠ 0 := ne_of_gt (lt_trans hR hw')
      have hq : R / ‖z‖ ≤ 1 := (div_le_one₀ (lt_trans hR hz')).mpr hz'.le
      rw [min_eq_right hq,
        min_eq_right ((div_le_one₀ (lt_trans hR hw')).mpr hw'.le)]
      calc
        ‖(R / ‖z‖) • z - (R / ‖w‖) • w‖ =
            ‖(R / ‖z‖) • (z - w) + (R / ‖z‖ - R / ‖w‖) • w‖ := by
          congr 1
          module
        _ ≤ ‖(R / ‖z‖) • (z - w)‖ + ‖(R / ‖z‖ - R / ‖w‖) • w‖ := norm_add_le _ _
        _ ≤ ‖z - w‖ + ‖z - w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          apply add_le_add
          · nlinarith [norm_nonneg (z - w)]
          · rw [norm_smul, Real.norm_eq_abs]
            have hrewrite : |R / ‖z‖ - R / ‖w‖| * ‖w‖ =
                (R / ‖z‖) * |‖w‖ - ‖z‖| := by
              calc
                |R / ‖z‖ - R / ‖w‖| * ‖w‖ =
                    |(R / ‖z‖ - R / ‖w‖) * ‖w‖| := by
                      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
                _ = |(R / ‖z‖) * (‖w‖ - ‖z‖)| := by
                      congr 1
                      field_simp [hz0, hw0]
                _ = (R / ‖z‖) * |‖w‖ - ‖z‖| := by
                      rw [abs_mul, abs_of_nonneg (by positivity)]
            rw [hrewrite]
            calc
              (R / ‖z‖) * |‖w‖ - ‖z‖| ≤ |‖w‖ - ‖z‖| := by
                nlinarith [abs_nonneg (‖w‖ - ‖z‖)]
              _ ≤ ‖w - z‖ := abs_norm_sub_norm_le _ _
              _ = ‖z - w‖ := norm_sub_rev _ _
        _ = 2 * ‖z - w‖ := by ring

/-- Radial clipping turns a radius-local Caratheodory modulus into a global
Lipschitz modulus. -/
private theorem caratheodory_truncated_lipschitz_ae
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t0 R : ℝ) (hR : 0 < R) (F : ℝ → X → X) (K : ℝ → ℝ → ℝ)
    (hmono : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), Monotone (K t))
    (hlip : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      ∀ x y, ‖F t x - F t y‖ ≤ K t (‖x‖ + ‖y‖) * ‖x - y‖) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∀ z w,
      ‖F t ((min 1 (R / ‖z‖)) • z) - F t ((min 1 (R / ‖w‖)) • w)‖ ≤
        (2 * max 0 (K t (2 * R))) * ‖z - w‖ := by
  filter_upwards [hmono, hlip] with t htmono htlip
  intro z w
  let rz : X := (min 1 (R / ‖z‖)) • z
  let rw : X := (min 1 (R / ‖w‖)) • w
  have hrz : ‖rz‖ ≤ R := caratheodory_radial_retraction_ball R hR z
  have hrw : ‖rw‖ ≤ R := caratheodory_radial_retraction_ball R hR w
  have hsum : ‖rz‖ + ‖rw‖ ≤ 2 * R := by linarith
  have hcoeff : K t (‖rz‖ + ‖rw‖) ≤ K t (2 * R) := htmono hsum
  have hplus : K t (2 * R) ≤ max 0 (K t (2 * R)) := le_max_right _ _
  have hclip : ‖rz - rw‖ ≤ 2 * ‖z - w‖ :=
    caratheodory_radial_retraction_lipschitz R hR z w
  have hKplus : 0 ≤ max 0 (K t (2 * R)) := le_max_left _ _
  change ‖F t rz - F t rw‖ ≤ (2 * max 0 (K t (2 * R))) * ‖z - w‖
  calc
    ‖F t rz - F t rw‖ ≤ K t (‖rz‖ + ‖rw‖) * ‖rz - rw‖ := htlip rz rw
    _ ≤ K t (2 * R) * ‖rz - rw‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
    _ ≤ max 0 (K t (2 * R)) * ‖rz - rw‖ :=
      mul_le_mul_of_nonneg_right hplus (norm_nonneg _)
    _ ≤ max 0 (K t (2 * R)) * (2 * ‖z - w‖) :=
      mul_le_mul_of_nonneg_left hclip hKplus
    _ = (2 * max 0 (K t (2 * R))) * ‖z - w‖ := by ring

/-- Translation preserves the compact-interval integrability hypotheses used
by the finite Cauchy--Lipschitz solver. -/
private theorem caratheodory_shift_integrableOn
    {E : Type*} [NormedAddCommGroup E]
    (t0 a T M : ℝ) (f : ℝ → E) (ha : t0 ≤ a) (_hT : 0 ≤ T)
    (hM : |a| + T ≤ M)
    (hf : MeasureTheory.IntegrableOn f (Set.Ici t0 ∩ Set.Icc (-M) M)) :
    MeasureTheory.IntegrableOn (fun q => f (a + q)) (Set.Icc 0 T) := by
  let e : ℝ → ℝ := fun q => a + q
  have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_left MeasureTheory.volume a
  have hemb : MeasurableEmbedding e := (MeasurableEquiv.addLeft a).measurableEmbedding
  have htranslated : MeasureTheory.IntegrableOn (f ∘ e)
      (e ⁻¹' (Set.Ici t0 ∩ Set.Icc (-M) M)) := by
    exact (he.integrableOn_comp_preimage hemb).mpr hf
  apply htranslated.mono_set
  intro q hq
  change a + q ∈ Set.Ici t0 ∩ Set.Icc (-M) M
  constructor
  · exact le_trans ha (by linarith [hq.1])
  · rw [Set.mem_Icc]
    have habs : |a + q| ≤ |a| + T := by
      calc
        |a + q| ≤ |a| + |q| := abs_add_le _ _
        _ = |a| + q := by rw [abs_of_nonneg hq.1]
        _ ≤ |a| + T := by linarith [hq.2]
    exact (abs_le.mp (le_trans habs hM))

/-- The same translation transports almost-everywhere hypotheses from the
forward half-line to a bounded shifted interval. -/
private theorem caratheodory_shift_ae
    (t0 a T M : ℝ) (ha : t0 ≤ a) (_hT : 0 ≤ T)
    (hM : |a| + T ≤ M) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), p t) :
    ∀ᵐ q ∂MeasureTheory.volume.restrict (Set.Icc 0 T), p (a + q) := by
  let e : ℝ → ℝ := fun q => a + q
  let S : Set ℝ := Set.Ici t0 ∩ Set.Icc (-M) M
  have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_left MeasureTheory.volume a
  have hemb : MeasurableEmbedding e := (MeasurableEquiv.addLeft a).measurableEmbedding
  have hpS : ∀ᵐ t ∂MeasureTheory.volume.restrict S, p t := by
    apply MeasureTheory.ae_restrict_of_ae_restrict_of_subset
      (show S ⊆ Set.Ici t0 by exact Set.inter_subset_left)
    exact hp
  have hptranslated : ∀ᵐ q ∂MeasureTheory.volume.restrict (e ⁻¹' S), p (e q) := by
    exact (he.restrict_preimage_emb hemb S).quasiMeasurePreserving.tendsto_ae.eventually hpS
  refine MeasureTheory.ae_restrict_of_ae_restrict_of_subset ?_ hptranslated
  intro q hq
  change a + q ∈ Set.Ici t0 ∩ Set.Icc (-M) M
  constructor
  · exact le_trans ha (by linarith [hq.1])
  · rw [Set.mem_Icc]
    have habs : |a + q| ≤ |a| + T := by
      calc
        |a + q| ≤ |a| + |q| := abs_add_le _ _
        _ = |a| + q := by rw [abs_of_nonneg hq.1]
        _ ≤ |a| + T := by linarith [hq.2]
    exact abs_le.mp (le_trans habs hM)

/-- Fixed-state Caratheodory data remains measurable and integrable after a
bounded forward time shift. -/
private theorem caratheodory_shift_fixed_state
    {X : Type*} [NormedAddCommGroup X]
    (t0 a T M : ℝ) (F : ℝ → X → X) (x : X) (ha : t0 ≤ a) (hT : 0 ≤ T)
    (hM : |a| + T ≤ M)
    (hFx : ∀ x R, MeasureTheory.IntegrableOn (fun t => F t x)
      (Set.Ici t0 ∩ Set.Icc (-R) R)) :
    MeasureTheory.AEStronglyMeasurable (fun q => F (a + q) x)
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
    MeasureTheory.IntegrableOn (fun q => F (a + q) x) (Set.Icc 0 T) := by
  have hInt := caratheodory_shift_integrableOn t0 a T M (fun t => F t x)
    ha hT hM (hFx x M)
  exact ⟨hInt.aestronglyMeasurable, hInt⟩

/-- Banach-valued version of the absolute-continuity theorem for interval
primitives.  Mathlib's directly named variant is scalar-valued. -/
private theorem caratheodory_interval_integral_ac_vector
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b c : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b) (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ v in c..x, g v) a b := by
  let S := fun E : ℕ × (ℕ → ℝ × ℝ) ↦
    ⋃ i ∈ Finset.range E.1, Set.uIoc (E.2 i).1 (E.2 i).2
  have hzero : Filter.Tendsto
      (fun i ↦ ∫⁻ x in S i, ‖g x‖ₑ ∂MeasureTheory.volume.restrict (Set.uIoc a b))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        Filter.principal (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) :=
    MeasureTheory.tendsto_setLIntegral_zero
      (ne_of_lt <| intervalIntegrable_iff.mp hg |>.hasFiniteIntegral)
      (AbsolutelyContinuousOnInterval.tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have hzero' := ENNReal.toReal_zero ▸
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hzero
  refine squeeze_zero' ?_ ?_ hzero'
  · filter_upwards with (n, I)
    exact Finset.sum_nonneg (fun _ _ ↦ dist_nonneg)
  simp only [Function.comp_apply, S]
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

/-- Local vector-valued Lebesgue differentiation for interval primitives. -/
private theorem caratheodory_locallyIntegrable_ae_hasDerivAt_integral_vector
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {g : ℝ → H} (hg : MeasureTheory.LocallyIntegrable g MeasureTheory.volume) :
    ∀ᵐ x, ∀ c, HasDerivAt (fun z ↦ ∫ t in c..z, g t) (g x) x := by
  have hg_interval (x y : ℝ) : IntervalIntegrable g MeasureTheory.volume x y :=
    intervalIntegrable_iff.mpr <|
      (hg.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc
  have hLDT := (IsUnifLocDoublingMeasure.vitaliFamily MeasureTheory.volume 1).ae_tendsto_average hg
  have hIcc {x y : ℝ} : ∫ t in Set.Ioc x y, g t = ∫ t in Set.Icc x y, g t :=
    (MeasureTheory.integral_Icc_eq_integral_Ioc (x := x) (y := y) (X := ℝ)).symm
  filter_upwards [hLDT] with x hx
  intro c
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≤ x := by grind
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hg_interval,
      intervalIntegral.integral_of_ge, hy', hIcc]
    rw [← neg_smul, ← inv_neg]
    congr 1
    ring
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : x ≤ y := by grind
    simp [slope, average, intervalIntegral.integral_interval_sub_left, hg_interval,
      intervalIntegral.integral_of_le, hy', hIcc]

/-- A finite Banach-valued interval primitive has the expected derivative at
almost every interior point. -/
private theorem caratheodory_interval_integral_ae_hasDerivAt_vector
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) {g : ℝ → H}
    (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 T)) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), t ∈ Set.Ioo 0 T →
      HasDerivAt (fun u ↦ ∫ s in 0..u, g s) (g t) t := by
  have hinterval : IntervalIntegrable g MeasureTheory.volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact hg
  have hderivGlobal' : ∀ᵐ t, t ∈ Set.uIcc 0 T → ∀ c ∈ Set.uIcc 0 T,
      HasDerivAt (fun u ↦ ∫ s in c..u, g s) (g t) t := by
    rw [Set.uIcc_of_le hT.le]
    let g' : ℝ → H := fun x ↦ if x ∈ Set.Ioc 0 T then g x else 0
    have hg' : MeasureTheory.LocallyIntegrable g' MeasureTheory.volume :=
      MeasureTheory.integrableOn_congr_fun (by grind [Set.EqOn]) (by simp) |>.mpr hinterval.1
        |>.integrable_of_forall_notMem_eq_zero (by grind) |>.locallyIntegrable
    have hleft : ∀ᵐ x : ℝ, x ≠ 0 := by simp [MeasureTheory.ae_iff]
    have hright : ∀ᵐ x : ℝ, x ≠ T := by simp [MeasureTheory.ae_iff]
    filter_upwards [caratheodory_locallyIntegrable_ae_hasDerivAt_integral_vector hg', hleft, hright]
      with x hx _ _ _
    intro c hc
    refine HasDerivWithinAt.hasDerivAt (s := Set.Ioo 0 T) ?_
      (Ioo_mem_nhds (by grind) (by grind))
    rw [show g x = g' x by grind]
    refine (hx c).hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
    · exact intervalIntegral.integral_congr_ae' (μ := MeasureTheory.volume) (a := c) (b := y)
        (f := g) (g := g') (Filter.Eventually.of_forall fun z hz ↦ by
          simp only [g']; rw [if_pos]; constructor <;> grind)
        (Filter.Eventually.of_forall fun z hz ↦ by simp only [g']; rw [if_pos]; constructor <;> grind)
    · exact intervalIntegral.integral_congr_ae' (μ := MeasureTheory.volume) (a := c) (b := x)
        (f := g) (g := g') (Filter.Eventually.of_forall fun z hz ↦ by
          simp only [g']; rw [if_pos]; constructor <;> grind)
        (Filter.Eventually.of_forall fun z hz ↦ by simp only [g']; rw [if_pos]; constructor <;> grind)
  have hderivGlobal : ∀ᵐ t, t ∈ Set.Icc 0 T → ∀ c ∈ Set.Icc 0 T,
      HasDerivAt (fun u ↦ ∫ s in c..u, g s) (g t) t := by
    simpa [Set.uIcc_of_le hT.le] using hderivGlobal'
  have hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T),
      ∀ c ∈ Set.Icc 0 T, HasDerivAt (fun u ↦ ∫ s in c..u, g s) (g t) t := by
    apply (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hderivGlobal] with t ht htIcc
    exact ht htIcc
  filter_upwards [hderiv] with t ht hti
  exact ht 0 ⟨le_rfl, hT.le⟩

/-- A Caratheodory field with an a.e. nonnegative Lipschitz modulus is
strongly measurable along a continuous finite trajectory.  This is kept
local because it is the measurable bridge for the clipped finite solver. -/
private theorem caratheodory_comp_aestronglyMeasurable_local
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}
    (G : ℝ → H → H)
    (hmeas : ∀ z, MeasureTheory.AEStronglyMeasurable (fun t ↦ G t z)
      (MeasureTheory.volume.restrict (Set.Icc 0 T)))
    (ell : ℝ → ℝ) (hell : ∀ t, 0 ≤ ell t)
    (hLip : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖G t z - G t w‖ ≤ ell t * ‖z - w‖)
    (u : ℝ → H) (hu : ContinuousOn u (Set.Icc 0 T)) :
    MeasureTheory.AEStronglyMeasurable (fun t ↦ G t (u t))
      (MeasureTheory.volume.restrict (Set.Icc 0 T)) := by
  let μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T)
  have hu_meas : MeasureTheory.AEStronglyMeasurable u μ :=
    hu.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  obtain ⟨v, hv, huv⟩ := hu_meas
  let p : ℕ → SimpleFunc ℝ H := fun n => hv.approx n
  have hp_meas (n : ℕ) : MeasureTheory.AEStronglyMeasurable
      (fun t ↦ G t (p n t)) μ := by
    let S := (p n).range
    have hsum : MeasureTheory.AEStronglyMeasurable
        (∑ z ∈ S, ((p n : ℝ → H) ⁻¹' {z}).indicator (fun t ↦ G t z)) μ := by
      exact Finset.aestronglyMeasurable_sum S fun z _ ↦
        (hmeas z).indicator ((p n).measurableSet_fiber z)
    apply hsum.congr
    filter_upwards with t
    classical
    change (∑ z ∈ S, ((p n : ℝ → H) ⁻¹' {z}).indicator (fun t ↦ G t z)) t = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (p n t)]
    · simp
    · intro z hz hzne
      by_cases h : (p n) t = z
      · exact False.elim (hzne h.symm)
      · simp [h]
    · intro h
      exact False.elim (h ((p n).mem_range.mpr ⟨t, rfl⟩))
  apply aestronglyMeasurable_of_tendsto_ae Filter.atTop hp_meas
  filter_upwards [hLip, huv] with t ht htu
  have hcont : Continuous (G t) := by
    apply LipschitzWith.continuous
    apply LipschitzWith.of_dist_le_mul (K := ⟨ell t, hell t⟩)
    intro z w
    simpa only [dist_eq_norm] using ht z w
  simpa [p, htu] using (hcont.tendsto (v t)).comp (hv.tendsto_approx t)

/-- Measurability along a continuous finite trajectory upgrades to
integrability under the standard Caratheodory estimate. -/
private theorem caratheodory_integrable_comp_local
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℝ) (G : ℝ → H → H) (z₀ : H)
    (hint : ∀ z, MeasureTheory.IntegrableOn (fun t ↦ G t z) (Set.Icc 0 T))
    (ell : ℝ → ℝ) (hEll : MeasureTheory.IntegrableOn ell (Set.Icc 0 T))
    (hEll_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ ell t)
    (hLip : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
      ∀ z w, ‖G t z - G t w‖ ≤ ell t * ‖z - w‖)
    (u : ℝ → H) (hu : ContinuousOn u (Set.Icc 0 T))
    (humeas : MeasureTheory.AEStronglyMeasurable (fun t ↦ G t (u t))
      (MeasureTheory.volume.restrict (Set.Icc 0 T))) :
    MeasureTheory.IntegrableOn (fun t ↦ G t (u t)) (Set.Icc 0 T) := by
  by_cases hTneg : T < 0
  · rw [Set.Icc_eq_empty_of_lt hTneg]
    simp
  have hcompact : IsCompact (Set.Icc (0 : ℝ) T) := isCompact_Icc
  have hcont : ContinuousOn (fun t => u t - z₀) (Set.Icc 0 T) :=
    hu.sub continuousOn_const
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ (fun t => u t - z₀) '' Set.Icc 0 T, ‖x‖ ≤ C :=
    Bornology.IsBounded.exists_norm_le (hcompact.image_of_continuousOn hcont).isBounded
  have hCbound : ∀ t ∈ Set.Icc 0 T, ‖u t - z₀‖ ≤ C := by
    intro t ht
    exact hC _ ⟨t, ht, rfl⟩
  have hdom : MeasureTheory.IntegrableOn (fun t => C * ell t + ‖G t z₀‖)
      (Set.Icc 0 T) :=
    (hEll.const_mul C).add (hint z₀).norm
  apply MeasureTheory.Integrable.mono' hdom humeas
  filter_upwards [hLip, self_mem_ae_restrict measurableSet_Icc] with t ht hmem
  calc
    ‖G t (u t)‖ = ‖(G t (u t) - G t z₀) + G t z₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖G t (u t) - G t z₀‖ + ‖G t z₀‖ := norm_add_le _ _
    _ ≤ ell t * ‖u t - z₀‖ + ‖G t z₀‖ := by gcongr; exact ht _ _
    _ ≤ C * ell t + ‖G t z₀‖ := by
      apply add_le_add
      · calc
          ell t * ‖u t - z₀‖ ≤ ell t * C :=
            mul_le_mul_of_nonneg_left (hCbound t hmem) (hEll_nonneg t hmem)
          _ = C * ell t := mul_comm _ _
      · rfl

/-- A positive scalar comparison function for a locally integrable growth bound. -/
private theorem caratheodory_growth_barrier (T : ℝ) (hT : 0 < T)
    (P : ℝ → ℝ) (hP : IntegrableOn P (Set.Icc 0 T)) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 1 ≤ w t) ∧
      ∀ t ∈ Set.Icc 0 T, (∫ r in 0..t, |P r| * w r) = (w t - 1) / 2 := by
  let L : ℝ → ℝ := fun t => 2 * |P t|
  let G : ℝ → ℝ → ℝ := fun t z => L t * max 1 z
  have hL : IntegrableOn L (Set.Icc 0 T) := by
    simpa [L, Real.norm_eq_abs] using hP.norm.const_mul (2 : ℝ)
  have hG (z : ℝ) : IntegrableOn (fun t => G t z) (Set.Icc 0 T) := by
    simpa only [G, mul_comm] using hL.const_mul (max 1 z)
  have hLip : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ∀ z z', ‖G t z - G t z'‖ ≤ L t * ‖z - z'‖ := by
    filter_upwards with t
    intro z z'
    have hmax := (LipschitzWith.id.const_max (1 : ℝ)).dist_le_mul z z'
    have hL0 : 0 ≤ L t := by dsimp [L]; positivity
    rw [show G t z - G t z' = L t * (max 1 z - max 1 z') by dsimp [G]; ring,
      norm_mul, Real.norm_eq_abs (L t), abs_of_nonneg hL0]
    apply mul_le_mul_of_nonneg_left _ hL0
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hmax
  obtain ⟨z, ⟨⟨a, ha, hrep⟩, hz0, hz⟩, _⟩ :=
    AttouchNewton2014.caratheodory_cauchy_lipschitz T hT G
      (fun z => (hG z).aestronglyMeasurable) hG L hL hLip 1
  let a₀ : ℝ → ℝ := fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then a ⟨r, hr⟩ else 0
  let w : ℝ → ℝ := fun t => 1 + ∫ r in 0..t, a₀ r
  have ha' : IntegrableOn a₀ (Set.uIcc 0 T) := by
    simpa only [Set.uIcc_of_le hT.le] using ha
  have hw : ContinuousOn w (Set.Icc 0 T) := by
    apply continuousOn_const.add
    simpa only [Set.uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval ha'
  have hzw (t : Set.Icc (0 : ℝ) T) : z t = w t := by
    simpa only [hz0, w, a₀] using hrep t
  have hweq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
      w t = 1 + ∫ r in 0..t, L r * max 1 (w r) := by
    rw [← hzw ⟨t, ht⟩, hz ⟨t, ht⟩]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht.1]
    intro r hr
    have hrT : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans ht.2⟩
    simp only [dif_pos hrT, G, hzw ⟨r, hrT⟩]
  have hw1 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : 1 ≤ w t := by
    rw [hweq t ht]
    apply le_add_of_nonneg_right
    apply intervalIntegral.integral_nonneg_of_forall ht.1
    intro r
    dsimp [L]
    exact mul_nonneg (by positivity) (zero_le_one.trans (le_max_left _ _))
  refine ⟨w, hw, hw1, fun t ht => ?_⟩
  have he := hweq t ht
  rw [show (∫ r in 0..t, L r * max 1 (w r)) = ∫ r in 0..t, 2 * (|P r| * w r) by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht.1]
    intro r hr
    change L r * max 1 (w r) = 2 * (|P r| * w r)
    rw [max_eq_right (hw1 r ⟨hr.1, hr.2.trans ht.2⟩)]
    simp only [L, mul_assoc], intervalIntegral.integral_const_mul] at he
  linarith

/-- The growth bound controls a finite integral solution uniformly in the clipping radius. -/
private theorem caratheodory_finite_growth_bound
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : ℝ) (hT : 0 < T) (P : ℝ → ℝ) (w : ℝ → ℝ)
    (hP : IntegrableOn P (Set.Icc 0 T)) (hw : ContinuousOn w (Set.Icc 0 T))
    (hw1 : ∀ t ∈ Set.Icc 0 T, 1 ≤ w t)
    (hwint : ∀ t ∈ Set.Icc 0 T, (∫ r in 0..t, |P r| * w r) = (w t - 1) / 2)
    (x0 : X) (u g : ℝ → X) (hg : IntegrableOn g (Set.Icc 0 T))
    (hu : ∀ t ∈ Set.Icc 0 T, u t = x0 + ∫ r in 0..t, g r)
    (hgrow : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ‖g t‖ ≤ |P t| * (1 + ‖u t‖)) :
    ∀ t ∈ Set.Icc 0 T, 1 + ‖u t‖ ≤ 2 * (1 + ‖x0‖) * w t := by
  let f : ℝ → ℝ := fun t => (1 + ‖u t‖) / w t
  have huCont : ContinuousOn u (Set.Icc 0 T) := by
    have hg' : IntegrableOn g (Set.uIcc 0 T) := by
      simpa only [Set.uIcc_of_le hT.le] using hg
    apply ContinuousOn.congr (f := fun t => x0 + ∫ r in 0..t, g r) _ hu
    apply continuousOn_const.add
    simpa only [Set.uIcc_of_le hT.le] using
      intervalIntegral.continuousOn_primitive_interval hg'
  have hf : ContinuousOn f (Set.Icc 0 T) :=
    (continuousOn_const.add huCont.norm).div hw fun t ht => by linarith [hw1 t ht]
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) T).Nonempty from ⟨0, le_rfl, hT.le⟩) hf
  let M := f m
  have hbound (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 1 + ‖u t‖ ≤ M * w t :=
    (div_le_iff₀ (by linarith [hw1 t ht] : 0 < w t)).mp (hmax ht)
  have hM0 : 0 ≤ M := by
    dsimp [M, f]
    exact div_nonneg (by positivity) (by linarith [hw1 m hm])
  have hPm : IntervalIntegrable (fun t => |P t|) volume 0 m :=
    by
      have hPm' : IntegrableOn P (Set.uIcc 0 m) := by
        rw [Set.uIcc_of_le hm.1]
        exact hP.mono_set (Set.Icc_subset_Icc le_rfl hm.2)
      simpa only [Real.norm_eq_abs] using hPm'.intervalIntegrable.norm
  have hwI : ContinuousOn (fun t => w t * M) (Set.uIcc 0 m) := by
    rw [Set.uIcc_of_le hm.1]
    exact (hw.mono (Set.Icc_subset_Icc le_rfl hm.2)).mul continuousOn_const
  have hdom := hPm.mul_continuousOn hwI
  have hgm : IntervalIntegrable (fun t => ‖g t‖) volume 0 m :=
    by
      have hgm' : IntegrableOn g (Set.uIcc 0 m) := by
        rw [Set.uIcc_of_le hm.1]
        exact hg.mono_set (Set.Icc_subset_Icc le_rfl hm.2)
      exact hgm'.intervalIntegrable.norm
  have hintegral : (∫ r in 0..m, ‖g r‖) ≤ ∫ r in 0..m, |P r| * (w r * M) := by
    apply intervalIntegral.integral_mono_ae_restrict hm.1 hgm hdom
    have hh := ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc le_rfl hm.2) hgrow
    filter_upwards [hh, self_mem_ae_restrict measurableSet_Icc] with r hr hrI
    exact hr.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mul_comm (w r)] using hbound r ⟨hrI.1, hrI.2.trans hm.2⟩)
      (abs_nonneg _))
  have hMbound : M ≤ 2 * (1 + ‖x0‖) := by
    have hval : M * w m = 1 + ‖u m‖ := by
      dsimp [M, f]
      exact div_mul_cancel₀ _ (by linarith [hw1 m hm])
    have hnorm := norm_add_le x0 (∫ r in 0..m, g r)
    have hnormInt := intervalIntegral.norm_integral_le_integral_norm (f := g)
      (μ := volume) hm.1
    rw [show (∫ r in 0..m, |P r| * (w r * M)) =
        (∫ r in 0..m, |P r| * w r) * M by
      simp_rw [← mul_assoc, intervalIntegral.integral_mul_const], hwint m hm] at hintegral
    rw [hu m hm] at hval
    have hh : M * w m ≤ (1 + ‖x0‖) + (w m - 1) / 2 * M := by linarith
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr (hw1 m hm))]
  intro t ht
  exact (hbound t ht).trans
    (mul_le_mul_of_nonneg_right hMbound (by linarith [hw1 t ht]))

/-- Forward integral solutions on the ray starting at the initial time. -/
private theorem caratheodory_forward_integral_solution
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (t0 : ℝ) (F : ℝ → X → X) (s : ℝ) (x0 : X)
    (hFx : ∀ x R, MeasureTheory.IntegrableOn (fun t => F t x) (Set.Ici t0 ∩ Set.Icc (-R) R))
    (hLip : ∃ K : ℝ → ℝ → ℝ, (∀ r ≥ 0, ∀ R, MeasureTheory.IntegrableOn (fun t => K t r) (Set.Ici t0 ∩ Set.Icc (-R) R)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), Monotone (K t)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
        ∀ x y, ‖F t x - F t y‖ ≤ K t (‖x‖ + ‖y‖) * ‖x - y‖))
    (hGrowth : ∃ P : ℝ → ℝ, (∀ R, MeasureTheory.IntegrableOn P (Set.Ici t0 ∩ Set.Icc (-R) R)) ∧
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∀ x, ‖F t x‖ ≤ P t * (1 + ‖x‖))
    (hs : t0 ≤ s) :
    ∃! u : ℝ → X, u s = x0 ∧
      (∀ R ≥ s, IntegrableOn (fun t => F t (u t)) (Set.Icc s R)) ∧
      (∀ t ≥ s, u t = x0 + ∫ r in s..t, F r (u r)) ∧
      (∀ t < s, u t = 0) := by
  rcases hLip with ⟨K, hKint, hKmono, hKlip⟩
  rcases hGrowth with ⟨P, hPint, hPgrow⟩
  have hlocal : ∀ R ≥ 0,
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
        ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
          ‖F t x - F t y‖ ≤ K t (2 * R) * ‖x - y‖ := by
    intro R hR
    exact caratheodory_local_lipschitz_of_monotone t0 R F K hKmono hKlip
  have hPnonneg : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), 0 ≤ P t :=
    caratheodory_nonneg_growth_ae P F t0 hPgrow
  have hKplusint : ∀ r ≥ 0, ∀ R,
      MeasureTheory.IntegrableOn (fun t => max 0 (K t r))
        (Set.Ici t0 ∩ Set.Icc (-R) R) := by
    intro r hr R
    exact caratheodory_kplus_integrable K t0 r R hr hKint
  have htruncated : ∀ R > 0,
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∀ z w,
        ‖F t ((min 1 (R / ‖z‖)) • z) - F t ((min 1 (R / ‖w‖)) • w)‖ ≤
          (2 * max 0 (K t (2 * R))) * ‖z - w‖ := by
    intro R hR
    exact caratheodory_truncated_lipschitz_ae t0 R hR F K hKmono hKlip
  -- On every finite shifted interval, radial clipping turns the local
  -- modulus into the global modulus required by Cauchy--Lipschitz.
  have hfinite_clipped : ∀ (T R : ℝ) (hT : 0 < T) (hR : 0 < R),
      ∃! z : Set.Icc (0 : ℝ) T → X,
        AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
          z ⟨0, le_rfl, le_of_lt hT⟩ = x0 ∧
          ∀ q : Set.Icc (0 : ℝ) T,
            z q = x0 + ∫ r in 0..(q : ℝ),
              if hr : r ∈ Set.Icc (0 : ℝ) T then
                F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
              else 0 := by
    intro T R hT hR
    let ρ : X → X := fun z => (min 1 (R / ‖z‖)) • z
    let G : ℝ → X → X := fun q z => F (s + q) (ρ z)
    let L : ℝ → ℝ := fun q => 2 * max 0 (K (s + q) (2 * R))
    have hGdata : ∀ z,
        MeasureTheory.AEStronglyMeasurable (fun q => G q z)
          (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
        MeasureTheory.IntegrableOn (fun q => G q z) (Set.Icc 0 T) := by
      intro z
      simpa [G, ρ] using
        (caratheodory_shift_fixed_state t0 s T (|s| + T) F (ρ z) hs hT.le
          (by rfl) hFx)
    have hLint : MeasureTheory.IntegrableOn L (Set.Icc 0 T) := by
      simpa [L, mul_comm] using
        (caratheodory_shift_integrableOn t0 s T (|s| + T)
          (fun t => 2 * max 0 (K t (2 * R))) hs hT.le (by rfl)
          ((hKplusint (2 * R) (by positivity) (|s| + T)).const_mul 2))
    have hGlip : ∀ᵐ q ∂MeasureTheory.volume.restrict (Set.Icc 0 T), ∀ z w,
        ‖G q z - G q w‖ ≤ L q * ‖z - w‖ := by
      simpa [G, L, ρ] using
        (caratheodory_shift_ae t0 s T (|s| + T) hs hT.le (by rfl)
          (htruncated R hR))
    simpa [G, ρ] using
      AttouchNewton2014.caratheodory_cauchy_lipschitz T hT G
        (fun z => (hGdata z).1) (fun z => (hGdata z).2) L hLint hGlip x0
  -- The finite solver packages an auxiliary integrand in its AC witness.
  -- This separate result proves integrability of the displayed clipped field,
  -- which is what the primitive and derivative arguments below require.
  have hfinite_clipped_integrable : ∀ (T R : ℝ) (hT : 0 < T) (hR : 0 < R)
      (z : Set.Icc (0 : ℝ) T → X),
      (AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
        z ⟨0, le_rfl, le_of_lt hT⟩ = x0 ∧
        ∀ q : Set.Icc (0 : ℝ) T,
          z q = x0 + ∫ r in 0..(q : ℝ),
            if hr : r ∈ Set.Icc (0 : ℝ) T then
              F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
            else 0) →
      MeasureTheory.IntegrableOn
        (fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then
          F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩) else 0)
        (Set.Icc 0 T) := by
    intro T R hT hR z hz
    let ρ : X → X := fun w => (min 1 (R / ‖w‖)) • w
    let G : ℝ → X → X := fun q w => F (s + q) (ρ w)
    let L : ℝ → ℝ := fun q => 2 * max 0 (K (s + q) (2 * R))
    have hGdata : ∀ w,
        MeasureTheory.AEStronglyMeasurable (fun q => G q w)
          (MeasureTheory.volume.restrict (Set.Icc 0 T)) ∧
        MeasureTheory.IntegrableOn (fun q => G q w) (Set.Icc 0 T) := by
      intro w
      simpa [G, ρ] using
        (caratheodory_shift_fixed_state t0 s T (|s| + T) F (ρ w) hs hT.le
          (by rfl) hFx)
    have hLint : MeasureTheory.IntegrableOn L (Set.Icc 0 T) := by
      simpa [L, mul_comm] using
        (caratheodory_shift_integrableOn t0 s T (|s| + T)
          (fun t => 2 * max 0 (K t (2 * R))) hs hT.le (by rfl)
          ((hKplusint (2 * R) (by positivity) (|s| + T)).const_mul 2))
    have hGlip : ∀ᵐ q ∂MeasureTheory.volume.restrict (Set.Icc 0 T), ∀ w v,
        ‖G q w - G q v‖ ≤ L q * ‖w - v‖ := by
      simpa [G, L, ρ] using
        (caratheodory_shift_ae t0 s T (|s| + T) hs hT.le (by rfl)
          (htruncated R hR))
    rcases hz.1 with ⟨a, ha, hrep⟩
    let u : ℝ → X := fun q => if hq : q ∈ Set.Icc (0 : ℝ) T then z ⟨q, hq⟩ else 0
    have hprim : ContinuousOn (fun q => x0 + ∫ r in 0..q,
        if hr : r ∈ Set.Icc (0 : ℝ) T then a ⟨r, hr⟩ else 0) (Set.Icc 0 T) := by
      have ha_uIcc : MeasureTheory.IntegrableOn
          (fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then a ⟨r, hr⟩ else 0)
          (Set.uIcc 0 T) := by
        simpa only [Set.uIcc_of_le hT.le] using ha
      apply continuousOn_const.add
      simpa only [Set.uIcc_of_le hT.le] using
        (intervalIntegral.continuousOn_primitive_interval ha_uIcc)
    have hu : ContinuousOn u (Set.Icc 0 T) := by
      apply hprim.congr
      intro q hq
      simp only [u, dif_pos hq]
      rw [hrep ⟨q, hq⟩, hz.2.1]
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun q => G q (u q))
        (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
      caratheodory_comp_aestronglyMeasurable_local G (fun w => (hGdata w).1) L
        (fun q => by dsimp [L]; positivity) hGlip u hu
    have hint : MeasureTheory.IntegrableOn (fun q => G q (u q)) (Set.Icc 0 T) :=
      caratheodory_integrable_comp_local T G x0 (fun w => (hGdata w).2) L hLint
        (fun q _ => by dsimp [L]; positivity) hGlip u hu hmeas
    apply hint.congr_fun _ measurableSet_Icc
    intro q hq
    simp only [G, ρ, u, dif_pos hq]
  -- The displayed field can now be used directly as an interval primitive;
  -- this is the finite-horizon regularity input for removing the clipping.
  have hfinite_clipped_primitive_ac : ∀ (T R : ℝ) (hT : 0 < T) (hR : 0 < R)
      (z : Set.Icc (0 : ℝ) T → X),
      (AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
        z ⟨0, le_rfl, le_of_lt hT⟩ = x0 ∧
        ∀ q : Set.Icc (0 : ℝ) T,
          z q = x0 + ∫ r in 0..(q : ℝ),
            if hr : r ∈ Set.Icc (0 : ℝ) T then
              F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
            else 0) →
      AbsolutelyContinuousOnInterval (fun q => ∫ r in 0..q,
        if hr : r ∈ Set.Icc (0 : ℝ) T then
          F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
        else 0) 0 T := by
    intro T R hT hR z hz
    let g : ℝ → X := fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then
      F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩) else 0
    have hg : MeasureTheory.IntegrableOn g (Set.Icc 0 T) := by
      simpa only [g] using hfinite_clipped_integrable T R hT hR z hz
    have hg_interval : IntervalIntegrable g MeasureTheory.volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact hg
    simpa only [g] using
      (caratheodory_interval_integral_ac_vector hg_interval (by simp [hT.le]))
  have hfinite_clipped_primitive_deriv : ∀ (T R : ℝ) (hT : 0 < T) (hR : 0 < R)
      (z : Set.Icc (0 : ℝ) T → X),
      (AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
        z ⟨0, le_rfl, le_of_lt hT⟩ = x0 ∧
        ∀ q : Set.Icc (0 : ℝ) T,
          z q = x0 + ∫ r in 0..(q : ℝ),
            if hr : r ∈ Set.Icc (0 : ℝ) T then
              F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
            else 0) →
      ∀ᵐ q ∂MeasureTheory.volume.restrict (Set.Icc 0 T), q ∈ Set.Ioo 0 T →
        HasDerivAt (fun v => ∫ r in 0..v,
          if hr : r ∈ Set.Icc (0 : ℝ) T then
            F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
          else 0)
          (if hq : q ∈ Set.Icc (0 : ℝ) T then
            F (s + q) ((min 1 (R / ‖z ⟨q, hq⟩‖)) • z ⟨q, hq⟩)
          else 0) q := by
    intro T R hT hR z hz
    let g : ℝ → X := fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then
      F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩) else 0
    have hg : MeasureTheory.IntegrableOn g (Set.Icc 0 T) := by
      simpa only [g] using hfinite_clipped_integrable T R hT hR z hz
    simpa only [g] using caratheodory_interval_integral_ae_hasDerivAt_vector hT hg
  -- A clipped finite solution is already a solution of the original integral
  -- equation as soon as its range stays in the clipping ball.
  have hfinite_clipped_unclip : ∀ (T R : ℝ) (hT : 0 < T) (hR : 0 < R)
      (z : Set.Icc (0 : ℝ) T → X),
      (AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
        z ⟨0, le_rfl, le_of_lt hT⟩ = x0 ∧
        ∀ q : Set.Icc (0 : ℝ) T,
          z q = x0 + ∫ r in 0..(q : ℝ),
            if hr : r ∈ Set.Icc (0 : ℝ) T then
              F (s + r) ((min 1 (R / ‖z ⟨r, hr⟩‖)) • z ⟨r, hr⟩)
            else 0) →
      (∀ q : Set.Icc (0 : ℝ) T, ‖z q‖ ≤ R) →
      ∀ q : Set.Icc (0 : ℝ) T,
        z q = x0 + ∫ r in 0..(q : ℝ),
          if hr : r ∈ Set.Icc (0 : ℝ) T then F (s + r) (z ⟨r, hr⟩) else 0 := by
    intro T R hT hR z hz hbound q
    rw [hz.2.2 q]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le q.2.1]
    intro r hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) T := ⟨hr.1, hr.2.trans q.2.2⟩
    simp only [dif_pos hrIcc]
    rw [caratheodory_radial_retraction_eq_self R (z ⟨r, hrIcc⟩) (hbound _)]
  -- The clipping does not worsen the linear-growth estimate.  This is the
  -- input needed to bound the finite clipped trajectories before un-clipping.
  have hclipped_growth : ∀ R ≥ 0,
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∀ z,
        ‖F t ((min 1 (R / ‖z‖)) • z)‖ ≤ P t * (1 + ‖z‖) := by
    intro R hR
    filter_upwards [hPgrow, hPnonneg] with t ht hPt
    intro z
    calc
      ‖F t ((min 1 (R / ‖z‖)) • z)‖ ≤
          P t * (1 + ‖(min 1 (R / ‖z‖)) • z‖) := ht _
      _ ≤ P t * (1 + ‖z‖) := by
        gcongr
        exact caratheodory_radial_retraction_norm_le R hR z
  -- The scalar bound depends on the horizon and the initial value only.
  -- Choose the clipping radius after constructing that bound.
  have hfinite_original_exists : ∀ T : ℝ, ∀ hT : 0 < T,
      ∃ z : Set.Icc (0 : ℝ) T → X,
        AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
          z ⟨0, le_rfl, hT.le⟩ = x0 ∧
          (∀ q : Set.Icc (0 : ℝ) T,
            z q = x0 + ∫ r in 0..(q : ℝ),
              if hr : r ∈ Set.Icc (0 : ℝ) T then F (s + r) (z ⟨r, hr⟩) else 0) ∧
          IntegrableOn (fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then
            F (s + r) (z ⟨r, hr⟩) else 0) (Set.Icc 0 T) := by
    intro T hT
    let Q : ℝ → ℝ := fun q => P (s + q)
    have hQ : IntegrableOn Q (Set.Icc 0 T) :=
      caratheodory_shift_integrableOn t0 s T (|s| + T) P hs hT.le le_rfl
        (hPint (|s| + T))
    obtain ⟨w, hw, hw1, hwint⟩ := caratheodory_growth_barrier T hT Q hQ
    obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ w '' Set.Icc 0 T, ‖y‖ ≤ C :=
      Bornology.IsBounded.exists_norm_le
        (isCompact_Icc.image_of_continuousOn hw).isBounded
    have hC0 : 0 ≤ C :=
      (norm_nonneg (w 0)).trans (hC (w 0) ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
    let R := 2 * (1 + ‖x0‖) * C + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨z, hz, _⟩ := hfinite_clipped T R hT hR
    let u : ℝ → X := fun q => if hq : q ∈ Set.Icc (0 : ℝ) T then z ⟨q, hq⟩ else 0
    let g : ℝ → X := fun q => if hq : q ∈ Set.Icc (0 : ℝ) T then
      F (s + q) ((min 1 (R / ‖z ⟨q, hq⟩‖)) • z ⟨q, hq⟩) else 0
    have hg : IntegrableOn g (Set.Icc 0 T) :=
      hfinite_clipped_integrable T R hT hR z hz
    have hrep (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) T) :
        u q = x0 + ∫ r in 0..q, g r := by
      simpa only [u, dif_pos hq, g] using hz.2.2 ⟨q, hq⟩
    have hQg : ∀ᵐ q ∂volume.restrict (Set.Icc 0 T), ‖g q‖ ≤ |Q q| * (1 + ‖u q‖) := by
      have hshift := caratheodory_shift_ae t0 s T (|s| + T) hs hT.le le_rfl
        (hclipped_growth R hR.le)
      filter_upwards [hshift, self_mem_ae_restrict measurableSet_Icc] with q hq hqI
      simp only [g, u, dif_pos hqI, Q]
      exact (hq _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hbound := caratheodory_finite_growth_bound T hT Q w hQ hw hw1 hwint
      x0 u g hg hrep hQg
    have hzbound (q : Set.Icc (0 : ℝ) T) : ‖z q‖ ≤ R := by
      have hu := hbound q q.2
      rw [show u q = z q by simp only [u, dif_pos q.2]] at hu
      have hwC := (le_abs_self (w q)).trans
        (by simpa only [Real.norm_eq_abs] using hC (w q) ⟨q, q.2, rfl⟩)
      have hmul := mul_le_mul_of_nonneg_left hwC
        (show 0 ≤ 2 * (1 + ‖x0‖) by positivity)
      dsimp [R]
      linarith
    refine ⟨z, hz.1, hz.2.1, hfinite_clipped_unclip T R hT hR z hz hzbound, ?_⟩
    apply hg.congr_fun _ measurableSet_Icc
    intro q hq
    simp only [g, dif_pos hq, caratheodory_radial_retraction_eq_self R (z ⟨q, hq⟩) (hzbound _)]
  have hfinite_original : ∀ T : ℝ, ∀ hT : 0 < T,
      ∃ z : Set.Icc (0 : ℝ) T → X,
        (AttouchNewton2014.AbsolutelyContinuousOnInterval T hT z ∧
          z ⟨0, le_rfl, hT.le⟩ = x0 ∧
          (∀ q : Set.Icc (0 : ℝ) T,
            z q = x0 + ∫ r in 0..(q : ℝ),
              if hr : r ∈ Set.Icc (0 : ℝ) T then F (s + r) (z ⟨r, hr⟩) else 0)) ∧
        IntegrableOn (fun r => if hr : r ∈ Set.Icc (0 : ℝ) T then
          F (s + r) (z ⟨r, hr⟩) else 0) (Set.Icc 0 T) ∧
        ∀ v : Set.Icc (0 : ℝ) T → X,
          (AttouchNewton2014.AbsolutelyContinuousOnInterval T hT v ∧
            v ⟨0, le_rfl, hT.le⟩ = x0 ∧
            ∀ q : Set.Icc (0 : ℝ) T,
              v q = x0 + ∫ r in 0..(q : ℝ),
                if hr : r ∈ Set.Icc (0 : ℝ) T then F (s + r) (v ⟨r, hr⟩) else 0) → v = z := by
    intro T hT
    obtain ⟨z, hzAC, hz0, hz, hzInt⟩ := hfinite_original_exists T hT
    refine ⟨z, ⟨hzAC, hz0, hz⟩, hzInt, ?_⟩
    intro v hv
    have bounded : ∀ w : Set.Icc (0 : ℝ) T → X,
        AttouchNewton2014.AbsolutelyContinuousOnInterval T hT w →
        ∃ C, ∀ t : Set.Icc (0 : ℝ) T, ‖w t‖ ≤ C := by
      intro w ⟨a, ha, hrep⟩
      let g : ℝ → X := fun t => if ht : t ∈ Set.Icc (0 : ℝ) T then a ⟨t, ht⟩ else 0
      let U : ℝ → X := fun t => w ⟨0, le_rfl, hT.le⟩ + ∫ r in 0..t, g r
      have hg : IntegrableOn g (Set.uIcc 0 T) := by
        simpa only [Set.uIcc_of_le hT.le] using ha
      have hU : ContinuousOn U (Set.Icc 0 T) := by
        apply continuousOn_const.add
        simpa only [Set.uIcc_of_le hT.le] using
          intervalIntegral.continuousOn_primitive_interval hg
      obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ U '' Set.Icc 0 T, ‖z‖ ≤ C :=
        Bornology.IsBounded.exists_norm_le
          (isCompact_Icc.image_of_continuousOn hU).isBounded
      refine ⟨C, fun t => ?_⟩
      have he : w t = U t := hrep t
      rw [he]
      exact hC (U t) ⟨t, t.2, rfl⟩
    obtain ⟨Cz, hCz⟩ := bounded z hzAC
    obtain ⟨Cv, hCv⟩ := bounded v hv.1
    let R : ℝ := max 1 (max Cz Cv)
    have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨w, _, huniq⟩ := hfinite_clipped T R hT hR
    have eq_w (u : Set.Icc (0 : ℝ) T → X)
        (huAC : AttouchNewton2014.AbsolutelyContinuousOnInterval T hT u)
        (hu0 : u ⟨0, le_rfl, hT.le⟩ = x0)
        (hu : ∀ q : Set.Icc (0 : ℝ) T,
          u q = x0 + ∫ r in 0..(q : ℝ),
            if hr : r ∈ Set.Icc (0 : ℝ) T then F (s + r) (u ⟨r, hr⟩) else 0)
        (hB : ∀ q, ‖u q‖ ≤ R) : u = w := by
      apply huniq u
      refine ⟨huAC, hu0, fun q => ?_⟩
      rw [hu q]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      by_cases hrT : r ∈ Set.Icc (0 : ℝ) T
      · simp only [dif_pos hrT, caratheodory_radial_retraction_eq_self R (u ⟨r, hrT⟩) (hB _)]
      · simp only [dif_neg hrT]
    exact (eq_w v hv.1 hv.2.1 hv.2.2 (fun q =>
      (hCv q).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans
      (eq_w z hzAC hz0 hz (fun q =>
        (hCz q).trans ((le_max_left _ _).trans (le_max_right _ _)))).symm
  -- Choose compatible solutions of the original integral equation on the
  -- exhausting horizons `n + 1`.
  classical
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT : ∀ n : ℕ, 0 < T n := by
    intro n
    dsimp [T]
    positivity
  choose zFin hzFin hIntFin huniqFin using
    fun n : ℕ => hfinite_original (T n) (hT n)
  have hzFin_compatible : ∀ {m n : ℕ}, ∀ hmn : m ≤ n,
      ∀ q : Set.Icc (0 : ℝ) (T m),
        zFin n ⟨q, ⟨q.2.1, q.2.2.trans (by
          dsimp [T]
          exact_mod_cast Nat.succ_le_succ hmn)⟩⟩ = zFin m q := by
    intro m n hmn q
    have hmnT : T m ≤ T n := by
      dsimp [T]
      exact_mod_cast Nat.succ_le_succ hmn
    apply caratheodory_finite_solution_restrict_eq
      (F := fun r z => F (s + r) z)
      (hT m) (hT n) hmnT (zFin m) (zFin n) (by simpa using hzFin n)
    intro w hw
    exact huniqFin m w hw
  have hzFin_compatible_symm : ∀ {m n : ℕ}, ∀ hmn : m ≤ n,
      ∀ q : Set.Icc (0 : ℝ) (T m),
        zFin m q = zFin n ⟨q, ⟨q.2.1, q.2.2.trans (by
          dsimp [T]
          exact_mod_cast Nat.succ_le_succ hmn)⟩⟩ := by
    intro m n hmn q
    exact (hzFin_compatible hmn q).symm
  -- Patch the compatible finite trajectories using a horizon which contains
  -- the translated time strictly in its interior.
  let U : ℝ → X := fun q => if hq : 0 ≤ q then
    zFin (Nat.ceil q + 1) ⟨q, by
      constructor
      · exact hq
      · dsimp [T]
        have hceil : q ≤ (Nat.ceil q : ℝ) := Nat.le_ceil _
        have hsucc : (Nat.ceil q : ℝ) < ((Nat.ceil q + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_succ_self (Nat.ceil q)
        linarith⟩
    else 0
  let u : ℝ → X := fun t => U (t - s)
  have hupast : ∀ t < s, u t = 0 := by
    intro t ht
    simp only [u, U, dif_neg (not_le.mpr (sub_neg.mpr ht))]
  have hpatch (n : ℕ) (q : Set.Icc (0 : ℝ) (T n)) : u (s + q) = zFin n q := by
    change U (s + (q : ℝ) - s) = zFin n q
    rw [add_sub_cancel_left]
    simp only [U, dif_pos q.2.1]
    let m : ℕ := Nat.ceil (q : ℝ) + 1
    have hqm : (q : ℝ) ∈ Set.Icc (0 : ℝ) (T m) := by
      refine ⟨q.2.1, (Nat.le_ceil (q : ℝ)).trans ?_⟩
      dsimp [T, m]
      push_cast
      linarith
    change zFin m ⟨q, hqm⟩ = zFin n q
    rcases le_total m n with hmn | hnm
    · exact hzFin_compatible_symm hmn ⟨q, hqm⟩
    · exact hzFin_compatible hnm q
  have hu0 : u s = x0 := by
    simpa only [add_zero] using
      (hpatch 0 ⟨0, le_rfl, (hT 0).le⟩).trans (hzFin 0).2.1
  have hshifted (n : ℕ) :
      IntegrableOn (fun q => F (s + q) (u (s + q))) (Set.Icc 0 (T n)) := by
    apply (hIntFin n).congr_fun _ measurableSet_Icc
    intro q hq
    simp only [dif_pos hq, hpatch n ⟨q, hq⟩]
  have htranslate : MeasurePreserving (fun q : ℝ => s + q) volume volume :=
    measurePreserving_add_left volume s
  have hemb : MeasurableEmbedding (fun q : ℝ => s + q) :=
    (MeasurableEquiv.addLeft s).measurableEmbedding
  have hpre (n : ℕ) : (fun q : ℝ => s + q) ⁻¹' Set.Icc s (s + T n) = Set.Icc 0 (T n) := by
    ext q
    simp
  have hint (R : ℝ) (hR : s ≤ R) :
      IntegrableOn (fun t => F t (u t)) (Set.Icc s R) := by
    let n := Nat.ceil (R - s)
    have hn : R ≤ s + T n := by
      have hh := Nat.le_ceil (R - s)
      dsimp [T, n]
      linarith
    apply IntegrableOn.mono_set _ (Set.Icc_subset_Icc le_rfl hn)
    apply (htranslate.integrableOn_comp_preimage hemb).mp
    rw [hpre n]
    exact hshifted n
  have hrep (t : ℝ) (ht : s ≤ t) : u t = x0 + ∫ r in s..t, F r (u r) := by
    let n := Nat.ceil (t - s)
    let q : Set.Icc (0 : ℝ) (T n) := ⟨t - s, by
      refine ⟨sub_nonneg.mpr ht, ?_⟩
      have hh := Nat.le_ceil (t - s)
      dsimp [T, n]
      linarith⟩
    have hst : s + (q : ℝ) = t := by dsimp [q]; ring
    have hz := (hpatch n q).trans ((hzFin n).2.2 q)
    rw [hst] at hz
    rw [hz]
    congr 1
    have hshift : (∫ r in 0..(q : ℝ), F (s + r) (u (s + r))) =
        ∫ r in s..s + (q : ℝ), F r (u r) := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := 0) (b := (q : ℝ))
          (fun r => F r (u r)) s)
    rw [← hst, ← hshift]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le q.2.1]
    intro r hr
    have hrT : r ∈ Set.Icc (0 : ℝ) (T n) := ⟨hr.1, hr.2.trans q.2.2⟩
    simp only [dif_pos hrT, hpatch n ⟨r, hrT⟩]
  refine ⟨u, ⟨hu0, hint, hrep, hupast⟩, ?_⟩
  intro v ⟨hv0, hvint, hvrep, hvpast⟩
  funext t
  by_cases ht : s ≤ t
  · let n := Nat.ceil (t - s)
    have hq : t - s ∈ Set.Icc (0 : ℝ) (T n) := by
      refine ⟨sub_nonneg.mpr ht, ?_⟩
      have hh := Nat.le_ceil (t - s)
      dsimp [T, n]
      linarith
    let vFin : Set.Icc (0 : ℝ) (T n) → X := fun q => v (s + q)
    let a : Set.Icc (0 : ℝ) (T n) → X := fun q => F (s + q) (vFin q)
    have hvFin0 : vFin ⟨0, le_rfl, (hT n).le⟩ = x0 := by simpa [vFin] using hv0
    have hrepFin (q : Set.Icc (0 : ℝ) (T n)) :
        vFin q = x0 + ∫ r in 0..(q : ℝ), if hr : r ∈ Set.Icc (0 : ℝ) (T n) then
          a ⟨r, hr⟩ else 0 := by
      change v (s + q) = _
      rw [hvrep _ (by linarith [q.2.1])]
      congr 1
      have hshift : (∫ r in 0..(q : ℝ), F (s + r) (v (s + r))) =
          ∫ r in s..s + (q : ℝ), F r (v r) := by
        simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left (a := 0) (b := (q : ℝ))
            (fun r => F r (v r)) s)
      rw [← hshift]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le q.2.1]
      intro r hr
      have hrT : r ∈ Set.Icc (0 : ℝ) (T n) := ⟨hr.1, hr.2.trans q.2.2⟩
      simp only [dif_pos hrT, a, vFin]
    have ha : IntegrableOn
        (fun r => if hr : r ∈ Set.Icc (0 : ℝ) (T n) then a ⟨r, hr⟩ else 0)
        (Set.Icc 0 (T n)) := by
      have hh := (htranslate.integrableOn_comp_preimage hemb).mpr
        (hvint (s + T n) (by linarith [(hT n).le]))
      rw [hpre n] at hh
      apply hh.congr_fun _ measurableSet_Icc
      intro r hr
      simp only [Function.comp_apply, dif_pos hr, a, vFin]
    have hvFinAC : AttouchNewton2014.AbsolutelyContinuousOnInterval (T n) (hT n) vFin :=
      ⟨a, ha, by rw [hvFin0]; exact hrepFin⟩
    have he := huniqFin n vFin ⟨hvFinAC, hvFin0, hrepFin⟩
    have heq := congrFun he ⟨t - s, hq⟩
    exact (by simpa [vFin] using heq : v t = zFin n ⟨t - s, hq⟩).trans
      (by simpa using (hpatch n ⟨t - s, hq⟩).symm)
  · rw [hvpast t (lt_of_not_ge ht), hupast t (lt_of_not_ge ht)]

private theorem caratheodory_integrable_indicator_preimage
    {E : Type*} [NormedAddCommGroup E] {e : ℝ → ℝ} {I J : Set ℝ}
    (hme : MeasurePreserving e volume volume) (hemb : MeasurableEmbedding e)
    (hpre : e ⁻¹' J = I) (hI : MeasurableSet I) (f : ℝ → E)
    (hf : IntegrableOn f J) : Integrable (I.indicator (f ∘ e)) := by
  apply (integrable_indicator_iff hI).mpr
  rw [← hpre]
  exact (hme.integrableOn_comp_preimage hemb).mpr hf

/-- The Carathéodory Cauchy problem on the full time ray, with an integrable
local Lipschitz modulus on each bounded ball supplied by the monotone modulus.
The solution is its continuous, locally Bochner-integral representative. -/
theorem caratheodory_existence_uniqueness
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (t0 : ℝ) (F : ℝ → X → X) (s : ℝ) (x0 : X)
    (hFx : ∀ x R, IntegrableOn (fun t => F t x) (Set.Ici t0 ∩ Set.Icc (-R) R))
    (hLip : ∃ K : ℝ → ℝ → ℝ,
      (∀ r ≥ 0, ∀ R, IntegrableOn (fun t => K t r) (Set.Ici t0 ∩ Set.Icc (-R) R)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici t0), Monotone (K t)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici t0),
        ∀ x y, ‖F t x - F t y‖ ≤ K t (‖x‖ + ‖y‖) * ‖x - y‖))
    (hGrowth : ∃ P : ℝ → ℝ,
      (∀ R, IntegrableOn P (Set.Ici t0 ∩ Set.Icc (-R) R)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici t0), ∀ x, ‖F t x‖ ≤ P t * (1 + ‖x‖)))
    (hs : t0 ≤ s) :
    ∃! u : ℝ → X, u s = x0 ∧
      (∀ R ≥ t0, IntegrableOn (fun t => F t (u t)) (Set.Icc t0 R)) ∧
      (∀ t ≥ t0, u t = x0 + ∫ r in s..t, F r (u r)) ∧
      (∀ t < t0, u t = 0) := by
  obtain ⟨uForward, ⟨hForward0, hForwardint, hForwardeq, _⟩, hForwarduniq⟩ :=
    caratheodory_forward_integral_solution t0 F s x0 hFx hLip hGrowth hs
  obtain ⟨K, hKint, hKmono, hKlip⟩ := hLip
  obtain ⟨P, hPint, hPgrow⟩ := hGrowth
  let L := s - t0
  let I := Set.Icc (0 : ℝ) L
  let e : ℝ → ℝ := fun q => s - q
  have hL : 0 ≤ L := sub_nonneg.mpr hs
  have hI : MeasurableSet I := measurableSet_Icc
  have hpre : e ⁻¹' Set.Icc t0 s = I := by
    ext q
    change (t0 ≤ s - q ∧ s - q ≤ s) ↔ (0 ≤ q ∧ q ≤ s - t0)
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
  have hme : MeasurePreserving e volume volume := by
    have hneg : MeasurePreserving (fun q : ℝ => -q) volume volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
    simpa only [e, sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume s).comp hneg
  have hemb : MeasurableEmbedding e := (MeasurableEquiv.subLeft s).measurableEmbedding
  have hsub : Set.Icc t0 s ⊆ Set.Ici t0 ∩ Set.Icc (-(|t0| + |s|)) (|t0| + |s|) := by
    intro t ht
    refine ⟨ht.1, ?_, ?_⟩
    · linarith [neg_abs_le t0, abs_nonneg s, ht.1]
    · linarith [le_abs_self s, abs_nonneg t0, ht.2]
  have hae {p : ℝ → Prop} (hp : ∀ᵐ t ∂volume.restrict (Set.Ici t0), p t) :
      ∀ᵐ q ∂volume, q ∈ I → p (e q) := by
    have hp' : ∀ᵐ t ∂volume.restrict (Set.Icc t0 s), p t :=
      ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) hp
    have hq := (hme.restrict_preimage_emb hemb (Set.Icc t0 s)).quasiMeasurePreserving.tendsto_ae.eventually hp'
    rw [hpre] at hq
    exact (ae_restrict_iff' hI).mp hq
  let G : ℝ → X → X := fun q x => I.indicator (fun r => -F (e r) x) q
  let J : ℝ → ℝ → ℝ := fun q r => I.indicator ((fun t => K t r) ∘ e) q
  let Q : ℝ → ℝ := I.indicator (P ∘ e)
  have hGx : ∀ x R, IntegrableOn (fun q => G q x) (Set.Ici 0 ∩ Set.Icc (-R) R) := by
    intro x R
    exact (caratheodory_integrable_indicator_preimage hme hemb hpre hI
      (fun t => -F t x) ((hFx x (|t0| + |s|)).mono_set hsub).neg).integrableOn
  have hJint : ∀ r ≥ 0, ∀ R, IntegrableOn (fun q => J q r) (Set.Ici 0 ∩ Set.Icc (-R) R) := by
    intro r hr R
    exact (caratheodory_integrable_indicator_preimage hme hemb hpre hI
      (fun t => K t r) ((hKint r hr (|t0| + |s|)).mono_set hsub)).integrableOn
  have hJmono : ∀ᵐ q ∂volume.restrict (Set.Ici 0), Monotone (J q) := by
    filter_upwards [(hae hKmono).filter_mono (ae_mono Measure.restrict_le_self)] with q hq
    intro a b hab
    by_cases hqi : q ∈ I
    · simpa only [J, Set.indicator_of_mem hqi, Function.comp_apply] using hq hqi hab
    · simp [J, hqi]
  have hJlip : ∀ᵐ q ∂volume.restrict (Set.Ici 0),
      ∀ x y, ‖G q x - G q y‖ ≤ J q (‖x‖ + ‖y‖) * ‖x - y‖ := by
    filter_upwards [(hae hKlip).filter_mono (ae_mono Measure.restrict_le_self)] with q hq
    intro x y
    by_cases hqi : q ∈ I
    · simp only [G, J, Set.indicator_of_mem hqi, Function.comp_apply]
      rw [show -F (e q) x - -F (e q) y = -(F (e q) x - F (e q) y) by abel, norm_neg]
      exact hq hqi x y
    · simp [G, J, hqi]
  have hQint : ∀ R, IntegrableOn Q (Set.Ici 0 ∩ Set.Icc (-R) R) :=
    fun _ => (caratheodory_integrable_indicator_preimage hme hemb hpre hI P
      ((hPint (|t0| + |s|)).mono_set hsub)).integrableOn
  have hQgrow : ∀ᵐ q ∂volume.restrict (Set.Ici 0), ∀ x, ‖G q x‖ ≤ Q q * (1 + ‖x‖) := by
    filter_upwards [(hae hPgrow).filter_mono (ae_mono Measure.restrict_le_self)] with q hq
    intro x
    by_cases hqi : q ∈ I
    · simpa only [G, Q, Set.indicator_of_mem hqi, Function.comp_apply, norm_neg] using hq hqi x
    · simp [G, Q, hqi]
  obtain ⟨uBackward, ⟨hBackward0, hBackwardint, hBackwardeq, _⟩, hBackwarduniq⟩ :=
    caratheodory_forward_integral_solution 0 G 0 x0 hGx ⟨J, hJint, hJmono, hJlip⟩
      ⟨Q, hQint, hQgrow⟩ le_rfl
  have hbackIntegral (v w : ℝ → X) (hvw : ∀ q ∈ I, w q = v (e q))
      (r : ℝ) (hr : r ∈ I) :
      (∫ q in 0..r, G q (w q)) = ∫ t in s..e r, F t (v t) := by
    calc
      _ = ∫ q in 0..r, -(F (s - q) (v (s - q))) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hr.1]
        intro q hq
        have hqi : q ∈ I := ⟨hq.1, hq.2.trans hr.2⟩
        simp only [G, Set.indicator_of_mem hqi, hvw q hqi, e]
      _ = -∫ t in (s - r)..s, F t (v t) := by
        rw [intervalIntegral.integral_neg]
        congr 1
        simpa only [sub_zero] using (intervalIntegral.integral_comp_sub_left
          (a := 0) (b := r) (fun t => F t (v t)) s)
      _ = _ := (intervalIntegral.integral_symm (f := fun t => F t (v t)) (s - r) s).symm
  let u : ℝ → X := fun t => if s ≤ t then uForward t else if t0 ≤ t then uBackward (e t) else 0
  have huRight : ∀ t ≥ s, u t = uForward t := fun t ht => if_pos ht
  have huLeft : ∀ q ∈ I, uBackward q = u (e q) := by
    intro q hq
    have heq0 : t0 ≤ e q := by
      have hh : q ≤ s - t0 := hq.2
      dsimp [e]
      linarith
    by_cases hq0 : q = 0
    · subst q
      simpa [e, huRight s le_rfl, hForward0] using hBackward0
    · have hlt : ¬ s ≤ e q := by
        have hpos := lt_of_le_of_ne hq.1 (Ne.symm hq0)
        show ¬ s ≤ s - q
        linarith
      simp only [u, if_neg hlt, if_pos heq0, e]
      congr 1
      ring
  have huIntLeft : IntegrableOn (fun t => F t (u t)) (Set.Icc t0 s) := by
    apply (hme.integrableOn_comp_preimage hemb).mp
    rw [hpre]
    apply (hBackwardint L hL).neg.congr_fun _ hI
    intro q hq
    have hG : G q (uBackward q) = -F (e q) (uBackward q) :=
      Set.indicator_of_mem hq _
    change -(G q (uBackward q)) = F (e q) (u (e q))
    rw [hG, neg_neg, huLeft q hq]
  have huInt (R : ℝ) (hR : t0 ≤ R) :
      IntegrableOn (fun t => F t (u t)) (Set.Icc t0 R) := by
    by_cases hsR : s ≤ R
    · have hRight : IntegrableOn (fun t => F t (u t)) (Set.Icc s R) := by
        apply (hForwardint R hsR).congr_fun _ measurableSet_Icc
        intro t ht
        change F t (uForward t) = F t (u t)
        rw [huRight t ht.1]
      rw [← Set.Icc_union_Icc_eq_Icc hs hsR, integrableOn_union]
      exact ⟨huIntLeft, hRight⟩
    · exact huIntLeft.mono_set (Set.Icc_subset_Icc le_rfl (le_of_not_ge hsR))
  have huEq (t : ℝ) (ht : t0 ≤ t) : u t = x0 + ∫ r in s..t, F r (u r) := by
    by_cases hst : s ≤ t
    · rw [huRight t hst, hForwardeq t hst]
      congr 1
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hst]
      intro r hr
      change F r (uForward r) = F r (u r)
      rw [huRight r hr.1]
    · have hi : e t ∈ I := by
        change 0 ≤ s - t ∧ s - t ≤ s - t0
        exact ⟨by linarith, by linarith⟩
      have he : e (e t) = t := by dsimp [e]; ring
      have eqn := (huLeft (e t) hi).symm.trans (hBackwardeq (e t) hi.1)
      rw [hbackIntegral u uBackward huLeft (e t) hi, he] at eqn
      exact eqn
  have huPast (t : ℝ) (ht : t < t0) : u t = 0 := by
    simp [u, not_le_of_gt ht, not_le_of_gt (ht.trans_le hs)]
  refine ⟨u, ⟨(huRight s le_rfl).trans hForward0, huInt, huEq, huPast⟩, ?_⟩
  intro v ⟨hv0, hvInt, hvEq, hvPast⟩
  let vForward : ℝ → X := fun t => if s ≤ t then v t else 0
  have hForwardCandidate : vForward = uForward := by
    apply hForwarduniq
    refine ⟨by simp [vForward, hv0], ?_, ?_, ?_⟩
    · intro R hR
      apply ((hvInt R (hs.trans hR)).mono_set (Set.Icc_subset_Icc hs le_rfl)).congr_fun
        _ measurableSet_Icc
      intro t ht
      simp only [vForward, if_pos ht.1]
    · intro t ht
      rw [show vForward t = v t from if_pos ht, hvEq t (hs.trans ht)]
      congr 1
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le ht]
      intro r hr
      simp only [vForward, if_pos hr.1]
    · intro t ht
      exact if_neg (not_le_of_gt ht)
  let vBackward : ℝ → X := fun q => if 0 ≤ q then v (e (min q L)) else 0
  have hBackwardCandidateI (q : ℝ) (hq : q ∈ I) : vBackward q = v (e q) := by
    simp only [vBackward, if_pos hq.1, min_eq_left hq.2]
  have hBackwardCandidatedata : Integrable (fun q => G q (vBackward q)) := by
    have hh := caratheodory_integrable_indicator_preimage hme hemb hpre hI
      (fun t => -F t (v t)) (hvInt s hs).neg
    apply hh.congr
    filter_upwards with q
    by_cases hqi : q ∈ I
    · simp only [G, hBackwardCandidateI q hqi, Set.indicator_of_mem hqi, Function.comp_apply]
    · simp [G, hqi]
  have hBackwardCandidate : vBackward = uBackward := by
    apply hBackwarduniq
    refine ⟨by simp [vBackward, e, min_eq_left hL, hv0], fun _ _ => hBackwardCandidatedata.integrableOn, ?_, ?_⟩
    · intro r hr
      let a := min r L
      have ha : a ∈ I := ⟨le_min hr hL, min_le_right _ _⟩
      have he : t0 ≤ e a := by
        have h := ha.2
        dsimp [L] at h
        dsimp [e]
        linarith
      have htail : (∫ q in a..r, G q (vBackward q)) = 0 := by
        by_cases hrL : r ≤ L
        · simp [a, min_eq_left hrL]
        · have hLr := le_of_not_ge hrL
          dsimp [a]
          rw [min_eq_right hLr]
          have hzero : (∫ q in L..r, G q (vBackward q)) = ∫ q in L..r, (0 : X) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with q hq
            rw [Set.uIoc_of_le hLr] at hq
            have hqi : q ∉ I := fun hi => (not_le_of_gt hq.1) hi.2
            simp [G, hqi]
          simpa using hzero
      have hsum := intervalIntegral.integral_add_adjacent_intervals
        (hBackwardCandidatedata.intervalIntegrable (a := 0) (b := a))
        (hBackwardCandidatedata.intervalIntegrable (a := a) (b := r))
      rw [htail, add_zero, hbackIntegral v vBackward hBackwardCandidateI a ha] at hsum
      rw [show vBackward r = v (e a) from if_pos hr, hvEq _ he, hsum]
    · intro r hr
      exact if_neg (not_le_of_gt hr)
  funext t
  by_cases hst : s ≤ t
  · rw [huRight t hst, ← hForwardCandidate]
    exact (if_pos hst).symm
  · by_cases ht : t0 ≤ t
    · have hi : e t ∈ I := by
        change 0 ≤ s - t ∧ s - t ≤ s - t0
        exact ⟨by linarith, by linarith⟩
      have he : e (e t) = t := by dsimp [e]; ring
      rw [show u t = uBackward (e t) by simp only [u, if_neg hst, if_pos ht],
        ← hBackwardCandidate, hBackwardCandidateI (e t) hi, he]
    · rw [hvPast t (lt_of_not_ge ht), huPast t (lt_of_not_ge ht)]

/-- The locally Bochner-integral representative satisfies the actual ODE almost everywhere. -/
theorem caratheodory_integral_solution_ae_hasDerivAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (t0 s : ℝ) (F : ℝ → X → X) (u : ℝ → X) (x0 : X) (hs : t0 ≤ s)
    (hint : ∀ R ≥ t0, IntegrableOn (fun t => F t (u t)) (Set.Icc t0 R))
    (hrep : ∀ t ≥ t0, u t = x0 + ∫ r in s..t, F r (u r)) :
    ∀ᵐ t ∂volume.restrict (Set.Ici t0), HasDerivAt u (F t (u t)) t := by
  let g := (Set.Ici t0).indicator (fun t => F t (u t))
  have hg : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    rw [show g = _ from rfl, integrableOn_indicator_iff measurableSet_Ici]
    apply (hint (max t0 M) (le_max_left _ _)).mono_set
    intro t ht
    refine ⟨ht.1, ?_⟩
    have hnorm := hM t ht.2
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self t).trans (hnorm.trans (le_max_right _ _))
  have hderiv := caratheodory_locallyIntegrable_ae_hasDerivAt_integral_vector hg
  have hne : ∀ᵐ t ∂volume, t ≠ t0 := by
    rw [ae_iff]
    simp
  filter_upwards [hderiv.filter_mono (ae_mono Measure.restrict_le_self),
    hne.filter_mono (ae_mono Measure.restrict_le_self),
    self_mem_ae_restrict measurableSet_Ici] with t ht htne htr
  have hlocal : u =ᶠ[nhds t] fun v => x0 + ∫ r in s..v, g r := by
    filter_upwards [Ici_mem_nhds (lt_of_le_of_ne htr (Ne.symm htne))] with v hv
    rw [hrep v hv]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Set.Ici t0 := (le_min hs hv).trans hr.1
    simp only [g, Set.indicator_of_mem hr']
  have h := ((ht s).const_add x0).congr_of_eventuallyEq hlocal
  simpa only [g, Set.indicator_of_mem htr] using h

/-- The exact-radius bound in the excerpt, without local uniformity in the radius,
can hold even when the Cauchy problem has two smooth trajectories. For the
autonomous field below, each fixed-state field, each fixed-radius modulus,
and the constant growth majorant are locally integrable in time. -/
theorem caratheodory_exact_radius_counterexample :
    ∃ (F : ℝ → ℝ) (K : ℝ → ℝ),
      Continuous F ∧
      (∀ x y, |F x - F y| ≤ K (|x| + |y|) * |x - y|) ∧
      (∀ x, |F x| ≤ 1 + |x|) ∧
      ∃ u v : ℝ → ℝ, u 0 = 1 ∧ v 0 = 1 ∧ u 1 ≠ v 1 ∧
        ∀ t ≥ 0, HasDerivAt u (F (u t)) t ∧ HasDerivAt v (F (v t)) t := by
  let F : ℝ → ℝ := fun x => Real.sqrt |x - 1|
  let K : ℝ → ℝ := fun r => 1 + (Real.sqrt |r - 2|)⁻¹
  refine ⟨F, K, by fun_prop, ?_, ?_, ?_⟩
  · intro x y
    let r := |x| + |y|
    let D := F x + F y
    have hx : 0 ≤ F x := Real.sqrt_nonneg _
    have hy : 0 ≤ F y := Real.sqrt_nonneg _
    have hD : 0 ≤ D := add_nonneg hx hy
    have hx2 : F x ^ 2 = |x - 1| := Real.sq_sqrt (abs_nonneg _)
    have hy2 : F y ^ 2 = |y - 1| := Real.sq_sqrt (abs_nonneg _)
    have hdiff : |F x - F y| * D ≤ |x - y| := by
      rw [show D = |D| from (abs_of_nonneg hD).symm, ← abs_mul]
      rw [show (F x - F y) * D = F x ^ 2 - F y ^ 2 by dsimp [D]; ring, hx2, hy2]
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h := abs_sub_le y x (1 : ℝ)
        rw [abs_sub_comm y x] at h
        linarith
      · linarith [abs_sub_le x y (1 : ℝ)]
    have hk : 1 ≤ K r := by
      dsimp [K]
      exact le_add_of_nonneg_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    change |F x - F y| ≤ K r * |x - y|
    by_cases hxn : x < 0
    · have hD1 : 1 ≤ D := by
        rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)] at hx2
        dsimp [D]
        nlinarith
      calc
        |F x - F y| = |F x - F y| * 1 := by ring
        _ ≤ |F x - F y| * D := mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)
        _ ≤ |x - y| := hdiff
        _ ≤ K r * |x - y| := by simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg (x - y))
    · by_cases hyn : y < 0
      · have hD1 : 1 ≤ D := by
          rw [abs_of_nonpos (by linarith : y - 1 ≤ 0)] at hy2
          dsimp [D]
          nlinarith
        calc
          |F x - F y| = |F x - F y| * 1 := by ring
          _ ≤ |F x - F y| * D := mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)
          _ ≤ |x - y| := hdiff
          _ ≤ K r * |x - y| := by simpa using mul_le_mul_of_nonneg_right hk (abs_nonneg (x - y))
      · have hr : r = x + y := by
          simp [r, abs_of_nonneg (le_of_not_gt hxn), abs_of_nonneg (le_of_not_gt hyn)]
        by_cases hr2 : r = 2
        · have heq : x - 1 = -(y - 1) := by linarith
          have hh : F x = F y := by simp only [F, heq, abs_neg]
          rw [hh, sub_self, abs_zero]
          exact mul_nonneg (zero_le_one.trans hk) (abs_nonneg _)
        · have hs : 0 < Real.sqrt |r - 2| := Real.sqrt_pos.2 (abs_pos.mpr (sub_ne_zero.mpr hr2))
          have hsum : |r - 2| ≤ |x - 1| + |y - 1| := by
            rw [hr, show x + y - 2 = (x - 1) + (y - 1) by ring]
            exact abs_add_le _ _
          have hD' : Real.sqrt |r - 2| ≤ D := by
            have hs2 := Real.sq_sqrt (abs_nonneg (r - 2))
            dsimp [D]
            nlinarith [mul_nonneg hx hy]
          have hmul : |F x - F y| * Real.sqrt |r - 2| ≤ |x - y| :=
            (mul_le_mul_of_nonneg_left hD' (abs_nonneg _)).trans hdiff
          calc
            |F x - F y| ≤ |x - y| / Real.sqrt |r - 2| := (le_div_iff₀ hs).mpr hmul
            _ ≤ K r * |x - y| := by
              rw [div_eq_inv_mul]
              apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
              dsimp [K]
              linarith
  · intro x
    have hx := Real.sq_sqrt (abs_nonneg (x - 1))
    have hx' : 0 ≤ F x := Real.sqrt_nonneg _
    change F x ^ 2 = |x - 1| at hx
    have htri : |x - 1| ≤ |x| + 1 := by simpa using abs_sub (x : ℝ) 1
    rw [abs_of_nonneg hx']
    nlinarith [sq_nonneg |x|, abs_nonneg x]
  · refine ⟨fun _ => 1, fun t => 1 + (t / 2) ^ 2, by norm_num, by norm_num, by norm_num,
      ?_⟩
    intro t ht
    constructor
    · simpa [F] using (hasDerivAt_const t (1 : ℝ))
    · have hF : F (1 + (t / 2) ^ 2) = t / 2 := by
        dsimp [F]
        rw [show 1 + (t / 2) ^ 2 - 1 = (t / 2) ^ 2 by ring, abs_of_nonneg (sq_nonneg _),
          Real.sqrt_sq (by positivity)]
      rw [hF]
      convert (((hasDerivAt_id t).div_const 2).pow 2).const_add 1 using 1
      simp only [id_eq]
      ring

end AttouchChbaniRiahi2019
