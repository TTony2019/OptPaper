import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_7
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_8
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_thm_4

local notation "Space" n:arg => EuclideanSpace ℝ (Fin n)

/-- Proposition 8: the three-point Bregman identity and its subdifferential-domain consequence. -/
theorem bregman_three_point_properties {n : ℕ}
    (C C0 : Set (Space n)) (g : Space n → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g) :
    (∀ z ∈ C, ∀ x ∈ C0, ∀ y ∈ C0,
      bregmanDistance g z x - bregmanDistance g z y - bregmanDistance g y x =
        inner ℝ (gradient (fun w ↦ (g w).untopD 0) x -
          gradient (fun w ↦ (g w).untopD 0) y) (y - z)) ∧
    ((IsZoneCoerciveBregmanFunction C C0 g hg ∨ IsBoundaryCoerciveBregmanFunction C C0 g hg) →
      ∀ y, (hy : y ∈ C0) → (bregmanPartialSubdifferential hg y hy).dom = C0) := by
  constructor
  · intro z hz x hx y hy
    simp only [bregmanDistance, inner_sub_left, inner_sub_right]
    ring
  · exact bregman_subdifferential_domain_external C C0 g hg
