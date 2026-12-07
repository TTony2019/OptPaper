import Mathlib

namespace AttouchFadiliKungurtsevHessianDamping2023

private lemma deriv_sub_const_div_rpow (ψ dψ : ℝ → ℝ) (q L s : ℝ) (hs : 0 < s)
    (hψ : HasDerivAt ψ (dψ s) s) :
    HasDerivAt (fun x => (ψ x - L) / x ^ q)
      (dψ s / s ^ q - q * ((ψ s - L) / s ^ (q + 1))) s := by
  have hpow := Real.hasDerivAt_rpow_const (x := s) (p := q) (Or.inl hs.ne')
  have h := (hψ.sub_const L).div hpow (Real.rpow_pos_of_pos hs q).ne'
  convert h using 1
  all_goals rw [Real.rpow_add_one hs.ne' q, Real.rpow_sub_one hs.ne' q]
  all_goals field_simp [(Real.rpow_pos_of_pos hs q).ne']

private lemma deriv_dψ_div_rpow (dψ ddψ : ℝ → ℝ) (p s : ℝ) (hs : 0 < s)
    (hψ : HasDerivAt dψ (ddψ s) s) :
    HasDerivAt (fun x => dψ x / x ^ p)
      (ddψ s / s ^ p - p * (dψ s / s ^ (p + 1))) s := by
  have hpow := Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inl hs.ne')
  have h := hψ.div hpow (Real.rpow_pos_of_pos hs p).ne'
  convert h using 1
  all_goals rw [Real.rpow_add_one hs.ne' p, Real.rpow_sub_one hs.ne' p]
  all_goals field_simp [(Real.rpow_pos_of_pos hs p).ne']

private theorem weighted_first_integral_lower_bound (τ q : ℝ) (hτ : 0 < τ) (hq : 0 < q)
    (ψ dψ : ℝ → ℝ) (hdiff : ∀ t, τ ≤ t → HasDerivAt ψ (dψ t) t)
    (hdψcont : ContinuousOn dψ (Set.Ici τ))
    (hbounded : ∃ L, ∀ t, τ ≤ t → L ≤ ψ t) :
    ∃ B, ∀ t, τ < t → B ≤ ∫ s in τ..t, dψ s / s ^ q := by
  rcases hbounded with ⟨L, hL⟩
  let G : ℝ → ℝ := fun s => (ψ s - L) / s ^ q
  let f : ℝ → ℝ := fun s => dψ s / s ^ q
  let r : ℝ → ℝ := fun s => (ψ s - L) / s ^ (q + 1)
  refine ⟨-G τ, ?_⟩
  intro t ht
  have hG_nonneg : ∀ s, τ ≤ s → 0 ≤ G s := by
    intro s hs
    exact div_nonneg (sub_nonneg.mpr (hL s hs))
      (le_of_lt (Real.rpow_pos_of_pos (hτ.trans_le hs) q))
  have hr_nonneg : ∀ s, τ ≤ s → 0 ≤ r s := by
    intro s hs
    exact div_nonneg (sub_nonneg.mpr (hL s hs))
      (le_of_lt (Real.rpow_pos_of_pos (hτ.trans_le hs) (q + 1)))
  have hf_cont : ContinuousOn f (Set.Ici τ) := by
    apply ContinuousOn.div
    · exact hdψcont
    · exact continuousOn_id.rpow_const fun s hs => Or.inl (hτ.trans_le hs).ne'
    · intro s hs hzero
      exact (Real.rpow_pos_of_pos (hτ.trans_le hs) q).ne' hzero
  have hr_cont : ContinuousOn r (Set.Ici τ) := by
    apply ContinuousOn.div
    · exact fun s hs =>
        (hdiff s hs).continuousAt.continuousWithinAt.sub continuousWithinAt_const
    · exact continuousOn_id.rpow_const fun s hs => Or.inl (hτ.trans_le hs).ne'
    · intro s hs hzero
      exact (Real.rpow_pos_of_pos (hτ.trans_le hs) (q + 1)).ne' hzero
  have hG_cont : ContinuousOn G (Set.Ici τ) := by
    apply ContinuousOn.div
    · exact fun s hs =>
        (hdiff s hs).continuousAt.continuousWithinAt.sub continuousWithinAt_const
    · exact continuousOn_id.rpow_const fun s hs => Or.inl (hτ.trans_le hs).ne'
    · intro s hs hzero
      exact (Real.rpow_pos_of_pos (hτ.trans_le hs) q).ne' hzero
  have hfr_cont : ContinuousOn (fun s => f s - q * r s) (Set.Ici τ) :=
    hf_cont.sub (continuousOn_const.mul hr_cont)
  have hft : IntervalIntegrable f MeasureTheory.volume τ t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.le (hf_cont.mono Set.Icc_subset_Ici_self)
  have hrt : IntervalIntegrable r MeasureTheory.volume τ t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.le (hr_cont.mono Set.Icc_subset_Ici_self)
  have hfrt : IntervalIntegrable (fun s => f s - q * r s) MeasureTheory.volume τ t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.le (hfr_cont.mono Set.Icc_subset_Ici_self)
  have hFTC : ∫ s in τ..t, (f s - q * r s) = G t - G τ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      (hG_cont.mono Set.Icc_subset_Ici_self)
    · intro s hs
      have hsτ : τ ≤ s := le_of_lt hs.1
      simpa [G, f, r] using deriv_sub_const_div_rpow ψ dψ q L s
        (hτ.trans_le hsτ) (hdiff s hsτ)
    · exact hfrt
  rw [intervalIntegral.integral_sub hft (IntervalIntegrable.const_mul hrt q),
    intervalIntegral.integral_const_mul] at hFTC
  have hrt_nonneg : 0 ≤ ∫ s in τ..t, r s :=
    intervalIntegral.integral_nonneg ht.le fun s hs => hr_nonneg s hs.1
  have hqt_nonneg : 0 ≤ q * ∫ s in τ..t, r s := mul_nonneg (le_of_lt hq) hrt_nonneg
  have hGt_nonneg : 0 ≤ G t := hG_nonneg t ht.le
  linarith

/-- Lemma A.2, the weighted integration-by-parts lower-bound estimate. -/
theorem weighted_derivative_integrals_bounded_below (τ p : ℝ) (hτ : 0 < τ) (hp : 0 < p)
    (ψ dψ ddψ : ℝ → ℝ) (hdψcont : ContinuousOn dψ (Set.Ici τ))
    (hddψcont : ContinuousOn ddψ (Set.Ici τ))
    (hdiff : ∀ t, τ ≤ t → HasDerivAt ψ (dψ t) t)
    (hddiff : ∀ t, τ ≤ t → HasDerivAt dψ (ddψ t) t)
    (hbounded : ∃ L, ∀ t, τ ≤ t → L ≤ ψ t) :
    (∃ L, ∀ t, τ < t -> L ≤ ∫ s in τ..t, dψ s / s^p) ∧
    (∃ L, ∀ t, τ < t -> L ≤ (∫ s in τ..t, ddψ s / s^p) - dψ t / t^p) := by
  constructor
  · exact weighted_first_integral_lower_bound τ p hτ hp ψ dψ hdiff hdψcont hbounded
  · have hp1 : 0 < p + 1 := by linarith
    rcases weighted_first_integral_lower_bound τ (p + 1) hτ hp1 ψ dψ hdiff hdψcont hbounded with
      ⟨B, hB⟩
    let H : ℝ → ℝ := fun s => dψ s / s ^ p
    let f : ℝ → ℝ := fun s => ddψ s / s ^ p
    let g : ℝ → ℝ := fun s => dψ s / s ^ (p + 1)
    refine ⟨-H τ + p * B, ?_⟩
    intro t ht
    have hf_cont : ContinuousOn f (Set.Ici τ) := by
      apply ContinuousOn.div
      · exact hddψcont
      · exact continuousOn_id.rpow_const fun s hs => Or.inl (hτ.trans_le hs).ne'
      · intro s hs hzero
        exact (Real.rpow_pos_of_pos (hτ.trans_le hs) p).ne' hzero
    have hg_cont : ContinuousOn g (Set.Ici τ) := by
      apply ContinuousOn.div
      · exact hdψcont
      · exact continuousOn_id.rpow_const fun s hs => Or.inl (hτ.trans_le hs).ne'
      · intro s hs hzero
        exact (Real.rpow_pos_of_pos (hτ.trans_le hs) (p + 1)).ne' hzero
    have hH_cont : ContinuousOn H (Set.Ici τ) := by
      apply ContinuousOn.div
      · exact hdψcont
      · exact continuousOn_id.rpow_const fun s hs => Or.inl (hτ.trans_le hs).ne'
      · intro s hs hzero
        exact (Real.rpow_pos_of_pos (hτ.trans_le hs) p).ne' hzero
    have hfg_cont : ContinuousOn (fun s => f s - p * g s) (Set.Ici τ) :=
      hf_cont.sub (continuousOn_const.mul hg_cont)
    have hft : IntervalIntegrable f MeasureTheory.volume τ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.le (hf_cont.mono Set.Icc_subset_Ici_self)
    have hgt : IntervalIntegrable g MeasureTheory.volume τ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.le (hg_cont.mono Set.Icc_subset_Ici_self)
    have hfgt : IntervalIntegrable (fun s => f s - p * g s) MeasureTheory.volume τ t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.le (hfg_cont.mono Set.Icc_subset_Ici_self)
    have hFTC : ∫ s in τ..t, (f s - p * g s) = H t - H τ := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
        (hH_cont.mono Set.Icc_subset_Ici_self)
      · intro s hs
        have hsτ : τ ≤ s := le_of_lt hs.1
        simpa [H, f, g] using deriv_dψ_div_rpow dψ ddψ p s (hτ.trans_le hsτ)
          (hddiff s hsτ)
      · exact hfgt
    rw [intervalIntegral.integral_sub hft (IntervalIntegrable.const_mul hgt p),
      intervalIntegral.integral_const_mul] at hFTC
    have hpBg : p * B ≤ p * ∫ s in τ..t, g s :=
      mul_le_mul_of_nonneg_left (by simpa [g] using hB t ht) (le_of_lt hp)
    change -H τ + p * B ≤ (∫ s in τ..t, f s) - H t
    linarith

end AttouchFadiliKungurtsevHessianDamping2023
