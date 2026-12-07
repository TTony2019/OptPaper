import Mathlib
import Foundation.Analysis.Integral

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- Barbalat's lemma for a nonnegative uniformly continuous function on the half-line. -/
theorem integrable_uniformly_continuous_tendsto_zero (g : ℝ → ℝ) (p : ℝ)
    (hg : ∀ t ≥ 0, 0 ≤ g t) (hp : 1 ≤ p)
    (huc : UniformContinuousOn g (Set.Ici 0))
    (hint : MeasureTheory.IntegrableOn (fun t ↦ (g t) ^ p) (Set.Ioi 0)) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  let g₀ : ℝ → ℝ := fun t ↦ g (max t 0)
  have hsame : ∀ t ∈ Set.Ici (0 : ℝ), g₀ t = g t := fun t ht ↦ by
    simp [g₀, max_eq_left (show 0 ≤ t from ht)]
  have hmax : UniformContinuous (fun t : ℝ ↦ max t 0) :=
    lipschitzWith_posPart.uniformContinuous
  have huc₀ : UniformContinuous g₀ :=
    uniformContinuousOn_univ.mp (huc.comp hmax.uniformContinuousOn (fun t _ ↦ le_max_right t 0))
  have hint₀ : MeasureTheory.IntegrableOn (fun t ↦ (g₀ t) ^ p) (Set.Ici 0) := by
    rw [MeasureTheory.IntegrableOn, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici]
    exact hint.congr_fun (fun t ht ↦ by
      rw [hsame t (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp ht)))]) measurableSet_Ioi
  have hlim := _root_.integrable_uniformly_continuous_tendsto_zero g₀ p
    (fun t ↦ hg _ (le_max_right t 0)) hp huc₀ hint₀
  exact hlim.congr' (Filter.eventually_atTop.2 ⟨0, hsame⟩)

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
