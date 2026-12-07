import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_2
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_4
import Mathlib.Algebra.GroupWithZero.Indicator

/-!
# Burnt-region entropy condition

The burnt region is the enclosed `interior` from `asm_1`. The paper's
indicator `phi(x,y,t)` is used directly as
`(c.interior t).indicator (fun _ => (1 : ℝ)) p`, with Mathlib's
`Set.indicator`; it is one inside the burnt region and zero elsewhere.
The condition below packages the stated unit-speed motion problem together
with the requirement that a burnt particle remains burnt at every later time.
It is an admissibility condition, not a claim that every moving curve obeys it.

This is a partial formalization of the remark. The supplied item and allowed
dependencies do not define ignition curves, corner traces, or what it means
for such curves to flow into a corner. Thus the equivalence attributed to
[31] cannot yet be stated as a mathematical theorem with these interfaces.
The numerical evidence attributed to [32] is not a proof of viscosity-limit
selection. No class of nonsmooth moving-curve solutions or topology of that
limit is specified here, so neither uniqueness nor convergence is asserted.
The motion/normal convention conflicts documented in `def_1` and `def_2`
also remain unresolved; this file does not assert existence of an admissible
motion or use the unproved arrival-time claims.

The authorized restricted target below characterizes the intrinsic
irreversibility rule for arbitrary Euclidean-plane region families by set
inclusion at nonnegative times. It is independent of the motion wrapper and
does not assert the cited equivalence with incoming ignition curves.
-/

namespace OsherSethian1988

/-- Once burnt, a fixed particle remains burnt at every later time.
This intrinsic condition requires no curve parametrization or motion law. -/
def BurntRegionPersistence
    (D : ℝ → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ (p : EuclideanSpace ℝ (Fin 2)) (tStar t : ℝ),
    0 ≤ tStar → tStar < t →
      (D tStar).indicator (fun _ => (1 : ℝ)) p = 1 →
      (D t).indicator (fun _ => (1 : ℝ)) p = 1

/-- Inventory `strict-to-nonstrict-nesting`: the equal-time case adds only
reflexive set inclusion to the strict-time nesting rule. -/
lemma burntRegions_nested_of_strict
    (D : ℝ → Set (EuclideanSpace ℝ (Fin 2)))
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → D a ⊆ D b) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → D a ⊆ D b := by
  intro a b ha hab
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    exact fun _ hp => hp
  · exact h a b ha hlt

/-- Intrinsic characterization of the burnt-region entropy rule.
Use `Set.indicator_eq_one_iff_mem ℝ` for the membership conversions and
`burntRegions_nested_of_strict` for the equal-time endpoint. This elementary
characterization is not the corner equivalence attributed to [31]. -/
theorem burntRegionPersistence_iff_nested
    (D : ℝ → Set (EuclideanSpace ℝ (Fin 2))) :
    BurntRegionPersistence D ↔
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → D a ⊆ D b := by
  constructor
  · intro h
    apply burntRegions_nested_of_strict D
    intro a b ha hab p hp
    apply (Set.indicator_eq_one_iff_mem ℝ).mp
    exact h p a b ha hab ((Set.indicator_eq_one_iff_mem ℝ).mpr hp)
  · intro h p a b ha hab hp
    apply (Set.indicator_eq_one_iff_mem ℝ).mpr
    exact h a b ha hab.le ((Set.indicator_eq_one_iff_mem ℝ).mp hp)

/-- The burnt-region entropy condition for the unit-speed problem (2.1).

The first two fields specify the motion problem to which the condition is
applied. The last field is exactly the proposed irreversibility rule, for
each fixed spatial particle and nonnegative initial time `tStar`.
The burnt region uses the dependency's interior, without adding a convention
for points on the front.
-/
structure BurntRegionEntropyCondition (c : PlanarMovingCurveSetting) : Prop where
  motion : PlanarCurveMotionEquations c
  unit_speed : ∀ k : ℝ, c.speed k = 1
  burnt_persists :
    ∀ (p : EuclideanSpace ℝ (Fin 2)) (tStar t : ℝ), 0 ≤ tStar → tStar < t →
      (c.interior tStar).indicator (fun _ => (1 : ℝ)) p = 1 →
      (c.interior t).indicator (fun _ => (1 : ℝ)) p = 1

/-- The wrapper's persistence field gives nested interiors. Only that field
is needed; no existence or compatibility of its motion fields is asserted. -/
theorem BurntRegionEntropyCondition.interiors_nested
    {c : PlanarMovingCurveSetting} (h : BurntRegionEntropyCondition c) :
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → c.interior a ⊆ c.interior b := by
  exact (burntRegionPersistence_iff_nested c.interior).mp h.burnt_persists

end OsherSethian1988
