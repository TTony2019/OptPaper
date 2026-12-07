import Mathlib
import Foundation.Differentiation.ODE

namespace AttouchContinuousNewton

/-- Picard--Lindelof local existence for a non-autonomous scalar field on a
closed cylinder around the initial datum.  The `IsPicardLindelof` hypothesis is
the locally uniform continuity and Lipschitz condition required by the theorem. -/
theorem cauchy_lipschitz_global_of_bounded
    (G : ℝ → ℝ → ℝ) (t₀ z₀ ε : ℝ) (a L K : NNReal)
    (hε : 0 < ε)
    (hPL : IsPicardLindelof G
      (tmin := t₀ - ε) (tmax := t₀ + ε)
      ⟨t₀, by constructor <;> linarith⟩ z₀ a 0 L K) :
    ∃ z : ℝ → ℝ, z t₀ = z₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt z (G t (z t)) t := by
  obtain ⟨z, hz₀, hz⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨z, hz₀, fun t ht => (hz t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩
/-- Finite-dimensional continuation criterion: a continuous field, locally
uniformly Lipschitz in the state, has a unique forward global classical solution
when its finite-time solutions satisfy an a priori state bound. -/
theorem cauchy_lipschitz_global_of_apriori_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [FiniteDimensional ℝ H]
    (F : ℝ → H → H) (z₀ : H)
    (hc : Continuous (fun p : ℝ × H => F p.1 p.2))
    (hl : IsUniformLocallyLipschitzInState_nonautonomous F)
    (hb : ∀ T : ℝ, 0 < T → ∀ z : ℝ → H, z 0 = z₀ →
      (∀ t, 0 ≤ t → t < T → HasDerivAt z (F t (z t)) t) →
      ∃ R : ℝ, 0 < R ∧ ∀ t, 0 ≤ t → t < T → ‖z t‖ ≤ R) :
    ∃ z : ℝ → H, z 0 = z₀ ∧
      (∀ t, 0 ≤ t → HasDerivAt z (F t (z t)) t) ∧
      ∀ w : ℝ → H, w 0 = z₀ →
        (∀ t, 0 ≤ t → HasDerivAt w (F t (w t)) t) →
        ∀ t, 0 ≤ t → w t = z t := by
  obtain ⟨Tmax, z, hmax, huniq, hext⟩ :=
    locallyLipschitz_ode_continuation_nonautonomous F 0 z₀ hc hl
  have htop : Tmax = ⊤ := by
    by_contra htop
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 htop
    have hTpos : 0 < T := by simpa [← hT] using hmax.1
    have hz : ∀ t, 0 ≤ t → t < T → HasDerivAt z (F t (z t)) t := by
      intro t ht htT
      exact hmax.2.2.1 t ht (by simpa [← hT] using htT)
    obtain ⟨R, hR, hRbound⟩ := hb T hTpos z hmax.2.1 hz
    have hcompact : IsCompact (Set.Icc (0:ℝ) T ×ˢ Metric.closedBall (0:H) R) :=
      isCompact_Icc.prod (isCompact_closedBall 0 R)
    obtain ⟨M, hM, hMb⟩ := (hcompact.image hc).isBounded.exists_pos_norm_le
    have hFb : ∀ t, 0 ≤ t → t < T → ‖F t (z t)‖ ≤ M := by
      intro t ht htT
      apply hMb
      refine ⟨(t, z t), ⟨⟨ht, htT.le⟩, ?_⟩, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hRbound t ht htT
    obtain ⟨l, hl⟩ := tendsto_at_right_of_norm_deriv_le hTpos hM.le hz hFb
    have hlim : Filter.Tendsto z
        (nhdsWithin T {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tmax}) (nhds l) := by
      simpa only [← hT, WithTop.coe_lt_coe, ← Set.mem_Ico] using hl
    obtain ⟨S, hTS, w, hw, heq⟩ := hext T hT.symm l hlim
    have hsub := hmax.2.2.2 (Set.Ico 0 S) w Set.ordConnected_Ico
      (show (0:ℝ) ∈ Set.Ico 0 S from ⟨le_rfl, hTpos.trans hTS⟩)
      (fun t ht => hw t ht.1 ht.2)
      (fun t ht => ⟨ht.1, (show t < T by simpa [← hT] using ht.2).trans hTS⟩)
      (fun t ht htT => (heq t ht (by simpa [← hT] using htT)).symm)
    have hh := hsub (show T ∈ Set.Ico 0 S ∩ Set.Ici 0 from ⟨⟨hTpos.le, hTS⟩, hTpos.le⟩)
    have hbad : T < T := by simpa [← hT] using hh.2
    exact lt_irrefl T hbad
  refine ⟨z, hmax.2.1, fun t ht => hmax.2.2.1 t ht (by simp [htop]), ?_⟩
  intro w hw0 hw
  have hwm : IsMaximalClassicalSolution_nonautonomous F 0 z₀ ⊤ w := by
    refine ⟨by simp, hw0, fun t ht _ => hw t ht, ?_⟩
    intro I v hI hI0 hv hsub heq t ht
    exact ⟨ht.2, by simp⟩
  obtain ⟨_, heq⟩ := huniq ⊤ w hwm
  exact fun t ht => heq t ht (by simp [htop])

end AttouchContinuousNewton
