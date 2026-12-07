import Mathlib
import Foundation.Convex.NormalCone
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

open Set

/-! The normal cone is supplied canonically by `Foundation.Convex.NormalCone`; recall it here
for paper-local use. -/
recall Set.normalCone

private theorem convexEpigraph_indicator {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (hconvex : Convex ℝ C) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      Cᶜ.indicator (fun _ ↦ (⊤ : WithTop ℝ)) p.1 ≤ (p.2 : WithTop ℝ)} := by
  classical
  have hepi : {p : EuclideanSpace ℝ (Fin n) × ℝ |
      Cᶜ.indicator (fun _ ↦ (⊤ : WithTop ℝ)) p.1 ≤ (p.2 : WithTop ℝ)} =
      C ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, r⟩
    by_cases hx : x ∈ C <;> simp [hx, Set.indicator]
  rw [hepi]
  exact hconvex.prod (convex_Ici 0)

/-- The paper's presentation of the normal cone as the subdifferential of the indicator. -/
theorem normalCone_eq_subdifferential_indicator {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (_hclosed : IsClosed C) (hconvex : Convex ℝ C) :
    normalCone C = extendedSubdifferential (Cᶜ.indicator (fun _ ↦ (⊤ : WithTop ℝ)))
      (convexEpigraph_indicator C hconvex) := by
  classical
  ext x u
  rw [Set.mem_normalCone_iff_forall, extendedSubdifferential, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hu⟩
    refine ⟨by simp [Set.indicator, hx], ?_⟩
    intro y
    by_cases hy : y ∈ C
    · simpa [Set.indicator, hx, hy, real_inner_comm] using hu y hy
    · simp [Set.indicator, hx, hy]
  · rintro ⟨hfinite, hu⟩
    have hx : x ∈ C := by
      by_contra hx
      simpa [Set.indicator, hx] using hfinite
    refine ⟨hx, ?_⟩
    intro y hy
    simpa [Set.indicator, hx, hy, real_inner_comm] using hu y
