import Mathlib
import Foundation.Differentiation.ODE

open Filter MeasureTheory Set

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

private theorem locallyIntegrable_indicator_Ici (f : ℝ → ℝ)
    (hf : ∀ T ≥ 0, IntegrableOn f (Icc 0 T)) :
    LocallyIntegrable ((Ici (0 : ℝ)).indicator f) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨M, hM⟩ := hK.bddAbove
  rw [integrableOn_indicator_iff measurableSet_Ici]
  apply (hf (max M 0) (le_max_right M 0)).mono_set
  intro s hs
  exact ⟨hs.1, (hM hs.2).trans (le_max_left M 0)⟩

/-- Integral Grönwall inequality on the nonnegative half-line. -/
theorem gronwall_inequality (y a b : ℝ → ℝ) (hy : ∀ t ≥ 0, 0 ≤ y t)
    (hAC : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval y 0 T)
    (ha : ∀ T ≥ 0, IntegrableOn a (Icc 0 T))
    (hb : ∀ T ≥ 0, IntegrableOn b (Icc 0 T))
    (hineq : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), deriv y t ≤ a t * y t + b t) :
    ∀ t, 0 ≤ t → y t ≤ Real.exp (∫ s in Icc 0 t, a s) *
      (y 0 + ∫ s in Icc 0 t, Real.exp (-∫ q in Icc 0 s, a q) * b s) := by
  let y₀ : ℝ → ℝ := (Ici 0).indicator y
  let a₀ : ℝ → ℝ := (Ici 0).indicator a
  let b₀ : ℝ → ℝ := (Ici 0).indicator b
  have hsame (f : ℝ → ℝ) (t : ℝ) (ht : 0 ≤ t) : (Ici 0).indicator f t = f t :=
    indicator_of_mem ht _
  have hy₀ (t : ℝ) : 0 ≤ y₀ t := by
    by_cases ht : t ∈ Ici (0 : ℝ)
    · simpa [y₀, indicator_of_mem ht] using hy t ht
    · simp [y₀, indicator_of_notMem ht]
  have hAC₀ (T : ℝ) (hT : 0 < T) : AbsolutelyContinuousOnInterval y₀ 0 T := by
    apply (hAC T hT).congr'
    filter_upwards [show ∀ᶠ E in AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin 0 T),
        E ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T from
      (inf_le_right : _ ≤ 𝓟 (AbsolutelyContinuousOnInterval.disjWithin 0 T))
        (by simp)] with E hE
    apply Finset.sum_congr rfl
    intro i hi
    have hends := hE.1 i hi
    rw [uIcc_of_le hT.le] at hends
    change dist (y (E.2 i).1) (y (E.2 i).2) = dist (y₀ (E.2 i).1) (y₀ (E.2 i).2)
    simpa only [y₀, hsame y _ hends.1.1, hsame y _ hends.2.1]
  have hineq₀ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), deriv y₀ t ≤ a₀ t * y₀ t + b₀ t := by
    filter_upwards [hineq, ae_restrict_mem measurableSet_Ioi] with t ht htpos
    have heq : y₀ =ᶠ[nhds t] y :=
      mem_of_superset (Ioi_mem_nhds (show 0 < t from htpos))
        (fun s hs ↦ hsame y s (le_of_lt hs))
    rw [heq.deriv_eq, show a₀ t = a t from hsame a t (le_of_lt htpos),
      show y₀ t = y t from hsame y t (le_of_lt htpos),
      show b₀ t = b t from hsame b t (le_of_lt htpos)]
    exact ht
  have hint (s : ℝ) : (∫ q in Icc 0 s, a₀ q) = ∫ q in Icc 0 s, a q :=
    setIntegral_congr_fun measurableSet_Icc fun q hq ↦ hsame a q hq.1
  intro t ht
  have hbound := _root_.gronwall_inequality y₀ a₀ b₀ hy₀ hAC₀
    (locallyIntegrable_indicator_Ici a ha) (locallyIntegrable_indicator_Ici b hb) hineq₀ t ht
  rw [show y₀ t = y t from hsame y t ht, show y₀ 0 = y 0 from hsame y 0 le_rfl, hint] at hbound
  convert hbound using 3
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [hint, show b₀ s = b s from hsame b s hs.1]

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
