import Mathlib
import Foundation.Differentiation.ODE

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

open Set Filter
open scoped Topology

private def forwardInterval (T : WithTop ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ (t : WithTop ℝ) < T}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A classical solution with derivatives taken within its forward time interval. -/
def IsForwardClassicalSolution (F : X → X) (Y₀ : X) (T : WithTop ℝ) (Y : ℝ → X) :
    Prop :=
  0 < T ∧ Y 0 = Y₀ ∧
    ∀ t ∈ forwardInterval T, HasDerivWithinAt Y (F (Y t)) (forwardInterval T) t

/-- A solution is maximal if every agreeing forward extension has endpoint at most `T`. -/
def IsMaximalForwardClassicalSolution (F : X → X) (Y₀ : X) (T : WithTop ℝ)
    (Y : ℝ → X) : Prop :=
  IsForwardClassicalSolution F Y₀ T Y ∧
    ∀ (S : WithTop ℝ) (Z : ℝ → X), T ≤ S → IsForwardClassicalSolution F Y₀ S Z →
      EqOn Y Z (forwardInterval T) → S ≤ T

private theorem forwardInterval_mono {T S : WithTop ℝ} (h : T ≤ S) :
    forwardInterval T ⊆ forwardInterval S :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans_le h⟩

private theorem exists_real_le_endpoint {T : WithTop ℝ} {t : ℝ}
    (ht : (t : WithTop ℝ) < T) : ∃ b : ℝ, t < b ∧ (b : WithTop ℝ) ≤ T := by
  induction T using WithTop.recTopCoe with
  | top => exact ⟨t + 1, lt_add_one t, le_top⟩
  | coe b => exact ⟨b, WithTop.coe_lt_coe.mp ht, le_rfl⟩

/-- A left branch with the matching initial derivative gives a representative
with full derivatives on the forward interval. -/
private theorem full_deriv_of_forward {F : X → X} {Y₀ : X} {T : WithTop ℝ}
    {Y B : ℝ → X} (hY : IsForwardClassicalSolution F Y₀ T Y)
    (hB : HasDerivAt B (F Y₀) 0) (hB₀ : B 0 = Y₀) :
    _root_.IsClassicalSolutionOn F Y₀ (forwardInterval T)
      (fun t ↦ if 0 ≤ t then Y t else B t) := by
  let U : ℝ → X := fun t ↦ if 0 ≤ t then Y t else B t
  have hU : EqOn U Y (Ici 0) := fun t ht ↦ if_pos ht
  have hzero : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
  have hU₀ : U 0 = Y₀ := (hU hzero).trans hY.2.1
  refine ⟨⟨le_rfl, hY.1⟩, hU₀, ?_⟩
  intro t ht
  change HasDerivAt U (F (U t)) t
  rcases eq_or_lt_of_le ht.1 with rfl | htpos
  · have hright : HasDerivWithinAt U (F Y₀) (forwardInterval T) 0 := by
      have h := hY.2.2 0 ⟨le_rfl, hY.1⟩
      rw [hY.2.1] at h
      exact h.congr (fun s hs ↦ hU hs.1) (hU hzero)
    have hleft : HasDerivWithinAt U (F Y₀) (Iic 0) 0 :=
      hB.hasDerivWithinAt.congr (fun s hs ↦ by
        rcases eq_or_lt_of_le (Set.mem_Iic.mp hs) with rfl | hs'
        · exact hU₀.trans hB₀.symm
        · exact if_neg (not_le.mpr hs')) (hU₀.trans hB₀.symm)
    rw [hU₀]
    apply (hleft.union hright).hasDerivAt
    obtain ⟨b, hb₀, hbT⟩ := exists_real_le_endpoint (t := 0) hY.1
    refine mem_of_superset (Iio_mem_nhds hb₀) ?_
    intro s hs
    rcases le_or_gt s 0 with hs₀ | hs₀
    · exact Or.inl hs₀
    · exact Or.inr ⟨hs₀.le, (WithTop.coe_lt_coe.mpr hs).trans_le hbT⟩
  · rw [hU ht.1]
    apply ((hY.2.2 t ht).congr (fun s hs ↦ hU hs.1) (hU ht.1)).hasDerivAt
    obtain ⟨b, htb, hbT⟩ := exists_real_le_endpoint ht.2
    refine mem_of_superset (Ioo_mem_nhds htpos htb) ?_
    intro s hs
    exact ⟨hs.1.le, (WithTop.coe_lt_coe.mpr hs.2).trans_le hbT⟩

theorem cauchy_lipschitz_forward_continuation [CompleteSpace X] (F : X → X) (Y₀ : X)
    (hF : ∀ x, ∃ U ∈ nhds x, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖F y - F z‖ ≤ L * ‖y - z‖) :
    ∃ T : WithTop ℝ, ∃ Y : ℝ → X,
      IsMaximalForwardClassicalSolution F Y₀ T Y ∧
      (∀ S Z, IsMaximalForwardClassicalSolution F Y₀ S Z →
        S = T ∧ EqOn Z Y (forwardInterval T)) ∧
      (∀ t : ℝ, T = (t : WithTop ℝ) → ∀ l : X,
        Tendsto Y (nhdsWithin t (forwardInterval T)) (nhds l) →
        ∃ s : ℝ, t < s ∧ ∃ Z,
          IsForwardClassicalSolution F Y₀ (s : WithTop ℝ) Z ∧
          EqOn Z Y (forwardInterval T)) := by
  obtain ⟨T, Y, hmax, _, hcontinue⟩ := _root_.cauchy_lipschitz_continuation F Y₀ hF
  have hY : IsForwardClassicalSolution F Y₀ T Y :=
    ⟨hmax.1, hmax.2.1.2.1, fun t ht ↦ (hmax.2.1.2.2 t ht).hasDerivWithinAt⟩
  have hneg : ∀ x, ∃ U ∈ nhds x, ∃ L : ℝ, 0 ≤ L ∧
      ∀ y ∈ U, ∀ z ∈ U, ‖-F y - -F z‖ ≤ L * ‖y - z‖ := by
    intro x
    obtain ⟨U, hU, L, hL, hLip⟩ := hF x
    refine ⟨U, hU, L, hL, fun y hy z hz ↦ ?_⟩
    have hdiff : -F y - -F z = -(F y - F z) := by abel
    rw [hdiff, norm_neg]
    exact hLip y hy z hz
  obtain ⟨A, W, hW, _, _⟩ :=
    _root_.cauchy_lipschitz_continuation (fun x ↦ -F x) Y₀ hneg
  -- Use the same backward solution to apply uniqueness on an open interval through zero.
  let B : ℝ → X := fun t ↦ W (-t)
  have hB : ∀ t, -t ∈ forwardInterval A → HasDerivAt B (F (B t)) t := by
    intro t ht
    have h := (hW.2.1.2.2 (-t) ht).scomp t (hasDerivAt_neg t)
    simpa [B, Function.comp_def] using h
  have hB₀ : B 0 = Y₀ := by simpa [B] using hW.2.1.2.1
  have hBderiv : HasDerivAt B (F Y₀) 0 := by
    have h := hB 0 (by simpa [forwardInterval] using hW.1)
    simpa only [hB₀] using h
  have hforwardMax : IsMaximalForwardClassicalSolution F Y₀ T Y := by
    refine ⟨hY, fun S Z hTS hZ hEq ↦ ?_⟩
    have hfull := full_deriv_of_forward hZ hBderiv hB₀
    have hOrd : OrdConnected (forwardInterval S) := by
      refine ⟨fun a ha b hb u hu ↦ ?_⟩
      exact ⟨ha.1.trans hu.1, (WithTop.coe_le_coe.mpr hu.2).trans_lt hb.2⟩
    have hsub := hmax.2.2 (forwardInterval S) _ hOrd hfull.1 hfull
      (forwardInterval_mono hTS) (fun t ht htT ↦ by
        simpa only [if_pos ht] using hEq (show t ∈ forwardInterval T from ⟨ht, htT⟩))
    by_contra! hTS'
    induction T using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top) hTS'
    | coe t =>
      have ht₀ : 0 ≤ t := (WithTop.coe_lt_coe.mp hY.1).le
      exact (lt_irrefl (t : WithTop ℝ))
        (hsub (show t ∈ forwardInterval S ∩ Ici 0 from ⟨⟨ht₀, hTS'⟩, ht₀⟩)).2
  refine ⟨T, Y, hforwardMax, ?_, ?_⟩
  · intro S Z hZ
    have hYfull := full_deriv_of_forward hY hBderiv hB₀
    have hZfull := full_deriv_of_forward hZ.1 hBderiv hB₀
    have hEq : ∀ t ∈ forwardInterval T ∩ forwardInterval S, Z t = Y t := by
      intro t ht
      obtain ⟨d, hd, hdA⟩ := exists_real_le_endpoint (t := 0) hW.1
      obtain ⟨b, htb, hb⟩ := exists_real_le_endpoint (lt_min ht.1.2 ht.2.2)
      have hpiece {R : WithTop ℝ} {V : ℝ → X} (hbR : (b : WithTop ℝ) ≤ R)
          (hfull : _root_.IsClassicalSolutionOn F Y₀ (forwardInterval R)
            (fun u ↦ if 0 ≤ u then V u else B u)) :
          ∀ u ∈ Ioo (-d) b, HasDerivAt (fun w ↦ if 0 ≤ w then V w else B w)
            (F (if 0 ≤ u then V u else B u)) u := by
        intro u hu
        by_cases hu₀ : 0 ≤ u
        · exact hfull.2.2 u ⟨hu₀, (WithTop.coe_lt_coe.mpr hu.2).trans_le hbR⟩
        · have huNeg := lt_of_not_ge hu₀
          have hdu : -u < d := by linarith [hu.1]
          have h := hB u ⟨by linarith, (WithTop.coe_lt_coe.mpr hdu).trans_le hdA⟩
          rw [if_neg hu₀]
          apply h.congr_of_eventuallyEq
          filter_upwards [Iio_mem_nhds huNeg] with w hw
          exact if_neg (not_le.mpr hw)
      have h₀ : (0 : ℝ) ∈ Ioo (-d) b := ⟨by linarith, ht.1.1.trans_lt htb⟩
      have h := ode_eqOn_Ioo_of_locally_lipschitz F hF h₀ _ _
        (hpiece (hb.trans (min_le_right T S)) hZfull)
        (hpiece (hb.trans (min_le_left T S)) hYfull)
        (hZfull.2.1.trans hYfull.2.1.symm)
        (show t ∈ Ioo (-d) b from ⟨h₀.1.trans_le ht.1.1, htb⟩)
      simpa only [if_pos ht.1.1] using h
    have hST : S = T := by
      rcases le_total S T with hST | hTS
      · exact hST.antisymm (hZ.2 T Y hST hY
          (fun t ht ↦ hEq t ⟨forwardInterval_mono hST ht, ht⟩))
      · exact (hforwardMax.2 S Z hTS hZ.1
          (fun t ht ↦ (hEq t ⟨ht, forwardInterval_mono hTS ht⟩).symm)).antisymm hTS
    subst S
    exact ⟨rfl, fun t ht ↦ hEq t ⟨ht, ht⟩⟩
  · intro t hT l hl
    obtain ⟨s, hts, Z, hZ, hEq⟩ := hcontinue t hT l hl
    have ht₀ : 0 < t := WithTop.coe_lt_coe.mp (hT ▸ hY.1)
    have hZwithin : IsForwardClassicalSolution F Y₀ (s : WithTop ℝ) Z :=
      ⟨WithTop.coe_lt_coe.mpr (ht₀.trans hts), hZ.2.1, fun u hu ↦
        (hZ.2.2 u ⟨hu.1, WithTop.coe_lt_coe.mp hu.2⟩).hasDerivWithinAt⟩
    subst T
    exact ⟨s, hts, Z, hZwithin, fun u hu ↦ hEq u hu.1 (WithTop.coe_lt_coe.mp hu.2)⟩

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
