import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6

open Filter Topology

/-- B7: the gradient pairing tends to minus infinity on approach to the boundary of `C`. -/
def IsBoundaryCoerciveBregman {n : ℕ} (C C0 : Set (EuclideanSpace ℝ (Fin n)))
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x : ℕ → EuclideanSpace ℝ (Fin n), ∀ xbar,
    (∀ k, x k ∈ C0) → Tendsto x atTop (𝓝 xbar) → xbar ∈ frontier C →
    ∀ y ∈ C0, Tendsto (fun k ↦ inner ℝ (grad (x k)) (y - x k)) atTop (atBot : Filter ℝ)

/-- Boundary coercivity for a Bregman function with zone `C0`. -/
def IsBoundaryCoerciveBregmanFunction {n : ℕ} (C C0 : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ) (_hg : IsBregmanFunction C C0 g) : Prop :=
  IsBoundaryCoerciveBregman C C0 (gradient (fun x ↦ (g x).untopD 0))
