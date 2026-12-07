import Mathlib

/-!
# Viscosity solutions of a first-order Hamilton--Jacobi equation

The definitions below spell out the test-function formulation of
`v_t + H(Dv) = 0` on an open part of space-time.
-/

open Set
open scoped Topology

namespace OsherSethian1988

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous function is a viscosity subsolution of
`v_t + H(Dv) = 0` on `domain` if every smooth function touching it from above
at an interior point has spatial derivative `p` and time derivative `q`
satisfying `q + H p ≤ 0`. -/
def IsFirstOrderHJViscositySubsolution
    (domain : Set (E × ℝ)) (H : (E →L[ℝ] ℝ) → ℝ)
    (v : E × ℝ → ℝ) : Prop :=
  Continuous v ∧
    ∀ (x : E) (t : ℝ), (x, t) ∈ interior domain →
      ∀ (φ : E × ℝ → ℝ) (p : E →L[ℝ] ℝ) (q : ℝ),
        ContDiff ℝ ⊤ φ →
        v (x, t) = φ (x, t) →
        IsLocalMaxOn (fun z ↦ v z - φ z) domain (x, t) →
        HasFDerivAt (fun y ↦ φ (y, t)) p x →
        HasDerivAt (fun s ↦ φ (x, s)) q t →
        q + H p ≤ 0

/-- A continuous function is a viscosity supersolution of
`v_t + H(Dv) = 0` on `domain` if every smooth function touching it from below
at an interior point has spatial derivative `p` and time derivative `q`
satisfying `q + H p ≥ 0`. -/
def IsFirstOrderHJViscositySupersolution
    (domain : Set (E × ℝ)) (H : (E →L[ℝ] ℝ) → ℝ)
    (v : E × ℝ → ℝ) : Prop :=
  Continuous v ∧
    ∀ (x : E) (t : ℝ), (x, t) ∈ interior domain →
      ∀ (φ : E × ℝ → ℝ) (p : E →L[ℝ] ℝ) (q : ℝ),
        ContDiff ℝ ⊤ φ →
        v (x, t) = φ (x, t) →
        IsLocalMinOn (fun z ↦ v z - φ z) domain (x, t) →
        HasFDerivAt (fun y ↦ φ (y, t)) p x →
        HasDerivAt (fun s ↦ φ (x, s)) q t →
        0 ≤ q + H p

/-- A viscosity solution of the first-order Hamilton--Jacobi equation
`v_t + H(Dv) = 0` is both a viscosity subsolution and a viscosity
supersolution. -/
def IsFirstOrderHJViscositySolution
    (domain : Set (E × ℝ)) (H : (E →L[ℝ] ℝ) → ℝ)
    (v : E × ℝ → ℝ) : Prop :=
  IsFirstOrderHJViscositySubsolution domain H v ∧
    IsFirstOrderHJViscositySupersolution domain H v

end

end OsherSethian1988
