import Mathlib

private lemma abs_le_regularized_sqrt {ε q w : ℝ} (hε : 0 < ε) (h : w ^ 2 ≤ q) :
    |w| ≤ Real.sqrt (ε + q) := by
  have hq : 0 < ε + q := by
    nlinarith [sq_nonneg w]
  have hsqrt : (Real.sqrt (ε + q)) ^ 2 = ε + q := by
    rw [Real.sq_sqrt hq.le]
  have habs : |w| ^ 2 = w ^ 2 := sq_abs w
  have hsqrt_nonneg : 0 ≤ Real.sqrt (ε + q) := Real.sqrt_nonneg _
  have habs_nonneg : 0 ≤ |w| := abs_nonneg _
  nlinarith

private lemma AbsolutelyContinuousOnInterval.comp_lipschitzOn
    {a b : ℝ} {f g : ℝ → ℝ} {K : NNReal}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : LipschitzOnWith K g (f '' Set.uIcc a b)) :
    AbsolutelyContinuousOnInterval (g ∘ f) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := hf (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ, hδ, fun (n, I) hnI hsum ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist ((g ∘ f) (I i).1) ((g ∘ f) (I i).2)
        ≤ ∑ i ∈ Finset.range n, (K : ℝ) * dist (f (I i).1) (f (I i).2) := by
          apply Finset.sum_le_sum
          intro i hi
          have h₁ : f (I i).1 ∈ f '' Set.uIcc a b :=
            ⟨(I i).1, (hnI.left i hi).left, rfl⟩
          have h₂ : f (I i).2 ∈ f '' Set.uIcc a b :=
            ⟨(I i).2, (hnI.left i hi).right, rfl⟩
          have h := hg h₁ h₂
          apply ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (edist_ne_top _ _)) at h
          simpa [Function.comp_apply, ENNReal.toReal_mul, ← dist_edist] using h
    _ = (K : ℝ) * ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) := by
          rw [Finset.mul_sum]
    _ ≤ ((K : ℝ) + 1) * ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2) := by
          gcongr
          linarith
    _ < ((K : ℝ) + 1) * (ε / ((K : ℝ) + 1)) := by
          gcongr
          exact hδ_bound _ hnI hsum
    _ = ε := by field

private theorem integral_gronwall_regularized (t₀ T c ε : ℝ) (m w : ℝ → ℝ)
    (hord : t₀ ≤ T) (hm : IntervalIntegrable m MeasureTheory.volume t₀ T)
    (hmw : IntervalIntegrable (fun s : ℝ => m s * w s) MeasureTheory.volume t₀ T)
    (hε : 0 < ε)
    (hm_nonneg : ∀ s, s ∈ Set.Icc t₀ T → 0 ≤ m s)
    (hineq2 : ∀ x, x ∈ Set.Icc t₀ T →
      w x ^ 2 ≤ c ^ 2 + 2 * ∫ s in t₀..x, m s * w s) :
    ∀ x, x ∈ Set.Icc t₀ T →
      Real.sqrt (ε + (c ^ 2 + 2 * ∫ s in t₀..x, m s * w s)) ≤
        Real.sqrt (c ^ 2 + ε) + ∫ s in t₀..x, m s := by
  let I : ℝ → ℝ := fun x => ∫ s in t₀..x, m s * w s
  let r : ℝ → ℝ := fun x => ε + (c ^ 2 + 2 * I x)
  let u : ℝ → ℝ := fun x => Real.sqrt (r x)
  have hI_ac : AbsolutelyContinuousOnInterval I t₀ T := by
    apply hmw.absolutelyContinuousOnInterval_intervalIntegral
    rw [Set.uIcc_of_le hord]
    exact ⟨le_rfl, hord⟩
  have hr_ac : AbsolutelyContinuousOnInterval r t₀ T := by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => ε + c ^ 2) t₀ T := by
      rw [absolutelyContinuousOnInterval_iff]
      intro δ hδ
      refine ⟨1, zero_lt_one, ?_⟩
      intro n hJ hsum
      simpa using hδ
    convert hconst.add (hI_ac.const_mul 2) using 1
    ext x
    dsimp [r]
    ring
  have hr_pos : ∀ x, x ∈ Set.Icc t₀ T → 0 < r x := by
    intro x hx
    have hq : 0 ≤ c ^ 2 + 2 * I x := le_trans (sq_nonneg (w x)) (hineq2 x hx)
    dsimp [r]
    linarith
  have hr_cont : ContinuousOn r (Set.Icc t₀ T) := by
    simpa [Set.uIcc_of_le hord] using hr_ac.continuousOn
  obtain ⟨B, -, hB⟩ := (isCompact_Icc.bddAbove_image hr_cont).exists_ge 0
  let B' : ℝ := max B ε
  have hr_range : r '' Set.uIcc t₀ T ⊆ Set.Icc ε B' := by
    rw [Set.uIcc_of_le hord]
    rintro y ⟨x, hx, rfl⟩
    constructor
    · have := hr_pos x hx
      dsimp [r] at this ⊢
      have hq : 0 ≤ c ^ 2 + 2 * I x := le_trans (sq_nonneg (w x)) (hineq2 x hx)
      linarith
    · exact (hB _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hsqrt : ContDiffOn ℝ 1 Real.sqrt (Set.Icc ε B') := by
    intro y hy
    exact (Real.contDiffAt_sqrt (by linarith [hε, hy.1])).contDiffWithinAt
  obtain ⟨K, hK⟩ := hsqrt.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hu_ac : AbsolutelyContinuousOnInterval u t₀ T := by
    simpa [u, Function.comp_def] using hr_ac.comp_lipschitzOn (hK.mono hr_range)
  intro x hx
  have hderiv : ∀ᵐ z : ℝ, z ∈ Set.uIcc t₀ T → deriv u z ≤ m z := by
    filter_upwards [hmw.ae_hasDerivAt_integral] with z hz
    intro hzmem
    have hz' : z ∈ Set.Icc t₀ T := by simpa [Set.uIcc_of_le hord] using hzmem
    have hI' := hz hzmem t₀ (by simpa [Set.uIcc_of_le hord])
    have hr' : HasDerivAt r (2 * (m z * w z)) z := by
      simpa [r, I, add_comm, add_left_comm, add_assoc] using
        (hI'.const_mul 2).const_add (ε + c ^ 2)
    have hrp : 0 < r z := hr_pos z hz'
    have hup : 0 < u z := by exact Real.sqrt_pos.2 hrp
    have hu' : HasDerivAt u (2 * (m z * w z) / (2 * u z)) z := by
      simpa [u] using hr'.sqrt (ne_of_gt hrp)
    have habs : |w z| ≤ u z := by
      simpa [u, r, I] using abs_le_regularized_sqrt hε (hineq2 z hz')
    have hwle : w z ≤ u z := (le_abs_self _).trans habs
    have hmul : m z * w z ≤ m z * u z :=
      mul_le_mul_of_nonneg_left hwle (hm_nonneg z hz')
    have hdiv : (m z * w z) / u z ≤ (m z * u z) / u z :=
      div_le_div_of_nonneg_right hmul hup.le
    have hcancel : (m z * u z) / u z = m z := by
      field_simp [ne_of_gt hup]
    have hcoef : 2 * (m z * w z) / (2 * u z) = (m z * w z) / u z := by
      field_simp [ne_of_gt hup]
    rw [hu'.deriv, hcoef]
    linarith
  have hmono : (∫ z in t₀..x, deriv u z) ≤ ∫ z in t₀..x, m z := by
    apply intervalIntegral.integral_mono_ae_restrict hx.1
    · exact (hu_ac.mono (by
        intro z hz
        rw [Set.uIcc_of_le hx.1] at hz
        simpa [Set.uIcc_of_le hord] using ⟨hz.1, hz.2.trans hx.2⟩)).intervalIntegrable_deriv
    · exact hm.mono (by
        intro z hz
        rw [Set.uIcc_of_le hx.1] at hz
        simpa [Set.uIcc_of_le hord] using ⟨hz.1, hz.2.trans hx.2⟩) le_rfl
    change ∀ᵐ z ∂MeasureTheory.volume.restrict (Set.Icc t₀ x), deriv u z ≤ m z
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hderiv] with z hz hzx
    apply hz
    simpa [Set.uIcc_of_le hord] using ⟨hzx.1, hzx.2.trans hx.2⟩
  have hftc : (∫ z in t₀..x, deriv u z) = u x - u t₀ := by
    exact (hu_ac.mono (by
      intro z hz
      rw [Set.uIcc_of_le hx.1] at hz
      simpa [Set.uIcc_of_le hord] using ⟨hz.1, hz.2.trans hx.2⟩)).integral_deriv_eq_sub
  have hu0 : u t₀ = Real.sqrt (c ^ 2 + ε) := by
    simp [u, r, I, intervalIntegral.integral_same, add_comm]
  rw [hftc, hu0] at hmono
  simpa [u, r, I] using (show u x ≤ Real.sqrt (c ^ 2 + ε) + ∫ z in t₀..x, m z by linarith)

/-- Lemma A.1: an integral Gronwall estimate. -/
theorem integral_gronwall_norm_bound (t₀ T c : ℝ) (m w : ℝ → ℝ)
    (hm : IntervalIntegrable m MeasureTheory.volume t₀ T) (hc : 0 < c)
    (hm_nonneg : ∀ s, s ∈ Set.Icc t₀ T → 0 ≤ m s)
    (hw : ContinuousOn w (Set.Icc t₀ T))
    (hineq : ∀ t, t ∈ Set.Icc t₀ T →
      (1 / 2 : ℝ) * w t ^ 2 ≤ (1 / 2 : ℝ) * c ^ 2 + ∫ s in t₀..t, m s * w s) :
    ∀ t, t ∈ Set.Icc t₀ T → |w t| ≤ c + ∫ s in t₀..t, m s := by
  intro t ht
  by_cases hord : t₀ ≤ T
  · have hw_uIcc : ContinuousOn w (Set.uIcc t₀ T) := by
      rwa [Set.uIcc_of_le hord]
    have hmw : IntervalIntegrable (fun s : ℝ => m s * w s) MeasureTheory.volume t₀ T :=
      hm.mul_continuousOn hw_uIcc
    have hineq2 : w t ^ 2 ≤ c ^ 2 + 2 * ∫ s in t₀..t, m s * w s := by
      have h := hineq t ht
      nlinarith
    have hregularized_pointwise (ε : ℝ) (hε : 0 < ε) :
        |w t| ≤ Real.sqrt (ε + (c ^ 2 + 2 * ∫ s in t₀..t, m s * w s)) := by
      exact abs_le_regularized_sqrt hε hineq2
    have hineq2_all : ∀ x, x ∈ Set.Icc t₀ T →
        w x ^ 2 ≤ c ^ 2 + 2 * ∫ s in t₀..x, m s * w s := by
      intro x hx
      have h := hineq x hx
      nlinarith
    apply le_of_forall_pos_le_add
    intro δ hδ
    let ε : ℝ := 2 * c * δ + δ ^ 2
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    have hpoint := hregularized_pointwise ε hε
    have hbound := integral_gronwall_regularized t₀ T c ε m w hord hm hmw hε hm_nonneg
      hineq2_all t ht
    have hsqrt : Real.sqrt (c ^ 2 + ε) = c + δ := by
      rw [show c ^ 2 + ε = (c + δ) ^ 2 by dsimp [ε]; ring,
        Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
    calc
      |w t| ≤ Real.sqrt (ε + (c ^ 2 + 2 * ∫ s in t₀..t, m s * w s)) := hpoint
      _ ≤ Real.sqrt (c ^ 2 + ε) + ∫ s in t₀..t, m s := hbound
      _ = c + (∫ s in t₀..t, m s) + δ := by rw [hsqrt]; ring
  · have hTt₀ : T < t₀ := lt_of_not_ge hord
    exact False.elim (not_le_of_gt hTt₀ (le_trans ht.1 ht.2))
