import Mathlib
import Foundation.Differentiation.ODE

/-! Item `ext_thm_2`: the differential Gronwall inequality is supplied
  canonically by Foundation (`linear_gronwall_interval` in
  `Foundation.Differentiation.ODE`, instantiated with zero forcing term).  The
  paper's statement is the `c = 0` case (its `hFnonneg` hypothesis is unused);
  since `recall` cannot rename, this file keeps the paper's `ext_thm_2` as a
  thin wrapper proved from `linear_gronwall_interval`.  The former private
  helpers `ac_exp_neg_intervalIntegral` and `ac_nonincreasing_of_ae_deriv_nonpos`
  are already public in `Foundation.Differentiation.ODE` and are no longer
  duplicated here. -/

/-- Differential Gronwall inequality for a nonnegative absolutely continuous
  function: `F' ≤ δ · F` on `[a,b]` implies `F(t) ≤ F(a) · exp (∫_a^t δ)`. -/
theorem ext_thm_2 (a b : ℝ) (F δ : ℝ → ℝ) (hab : a ≤ b)
    (hF_ac : AbsolutelyContinuousOnInterval F a b)
    (hδ : MeasureTheory.IntegrableOn δ (Set.Icc a b))
    (hFnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ F t)
    (hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b), deriv F t ≤ δ t * F t) :
    ∀ t ∈ Set.Icc a b, F t ≤ F a * Real.exp (∫ s in a..t, δ s) := by
  intro t ht
  have hF_ac' : AbsolutelyContinuousOnInterval F a t := by
    exact hF_ac.mono (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]
      exact Set.Icc_subset_Icc le_rfl ht.2)
  have hδ' : MeasureTheory.IntegrableOn δ (Set.Icc a t) := by
    exact hδ.mono (Set.Icc_subset_Icc le_rfl ht.2) le_rfl
  have hderiv' : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Icc a t → deriv F s ≤ δ s * F s := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hderiv
    filter_upwards [hderiv] with s hs hst
    exact hs ⟨hst.1, hst.2.trans ht.2⟩
  simpa using (linear_gronwall_interval (z := F) (a := δ) (c := fun _ : ℝ => 0)
    (l := a) (u := t) ht.1 hF_ac' hδ'
    (by
      refine ⟨MeasureTheory.aestronglyMeasurable_const, ?_⟩
      simp)
    (by
      filter_upwards [hderiv'] with s hs hst
      simpa using hs hst))
