import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6

/-- B6: the gradient on the Bregman zone is surjective. -/
def IsZoneCoerciveBregman {n : ℕ} (C0 : Set (EuclideanSpace ℝ (Fin n)))
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ y, ∃ x ∈ C0, grad x = y

/-- Zone coercivity for a Bregman function with zone `C0`. -/
def IsZoneCoerciveBregmanFunction {n : ℕ} (C C0 : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (_hg : IsBregmanFunction C C0 g) : Prop :=
  IsZoneCoerciveBregman C0 (gradient (fun x ↦ (g x).untopD 0))
