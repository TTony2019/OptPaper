import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_def_2
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Polynomial-data nodal-interpolation restricted variant (ext_thm_3)

The supplied source does not define its ENO reconstruction or global domain.
Under the authorized round-2 revision, this file states a restricted variant
for polynomials of degree at most M and an explicit nodal Lagrange construction.
It is a mathematical deduction proposed by the plan, not an attributed
definition of the cited ENO operator. Nonpolynomial and nonsmooth inputs and
the source-specific selection/stability claims remain outside its scope.

The reconstruction is defined on all of ℝ, so its ordinary derivatives at
interval endpoints and stencil interfaces use that global function. Both
variations use the same closed bounded interval. See the round-2 revision
draft for the complete statement changes.
-/

open Set Filter
open scoped Topology Asymptotics

namespace OsherSethian1988

/-- Evaluate the nodal Lagrange interpolant on the stencil selected at `(h,x)`.
The nodes are `h*j`, with integer indices; no reconstruction equality or error
estimate is built into this definition. Stencil cardinality is a theorem
hypothesis, and the selection may vary with both `h` and `x`. -/
noncomputable def polynomialNodalReconstruction
    (p : Polynomial ℝ) (S : ℝ → ℝ → Finset ℤ) (h : ℝ) : ℝ → ℝ :=
  fun x =>
    (Lagrange.interpolate (S h x) (fun j : ℤ => h * (j : ℝ))
      (fun j : ℤ => p.eval (h * (j : ℝ)))).eval x

/-- Assembly bridge for the restricted variant: exact polynomial reproduction
makes arbitrary changes of the selected stencil immaterial. This is a helper
obligation, not an additional assumption of the public estimate. -/
lemma polynomialNodalReconstruction_eq
    (M : ℕ) (p : Polynomial ℝ) (S : ℝ → ℝ → Finset ℤ)
    (hp : p.degree < (M + 1 : ℕ)) (h : ℝ) (hh : 0 < h)
    (hS : ∀ x : ℝ, (S h x).card = M + 1) :
    polynomialNodalReconstruction p S h = fun x => p.eval x := by
  funext x
  have hinj : Set.InjOn (fun j : ℤ => h * (j : ℝ)) (S h x) := by
    intro i _ j _ hij
    exact Int.cast_injective (mul_left_cancel₀ (ne_of_gt hh) hij)
  have hdeg : p.degree < ((S h x).card : ℕ) := by
    rw [hS x]
    exact hp
  exact congrArg (fun q : Polynomial ℝ => q.eval x)
    (Lagrange.eq_interpolate hinj hdeg).symm

/-- The local derivative accuracy and global variation estimates for the
explicit polynomial-data restricted variant. This does not assert either
estimate for the unidentified general ENO reconstruction in the source. -/
theorem polynomialNodalInterpolation_accuracy_and_variation
    (M : ℕ) (p : Polynomial ℝ) (S : ℝ → ℝ → Finset ℤ)
    (hp : p.degree < (M + 1 : ℕ))
    (hS : ∀ h : ℝ, 0 < h → ∀ x : ℝ, (S h x).card = M + 1)
    (a b x₀ : ℝ) (hab : a < b) (hx₀ : x₀ ∈ Ioo a b)
    (hBV : boundedVariationOnInterval (deriv (fun x => p.eval x)) (Icc a b)) :
    (∀ ν : ℕ, ν ≤ M →
      (fun h : ℝ => iteratedDeriv ν (fun x => p.eval x) x₀ -
        iteratedDeriv ν (polynomialNodalReconstruction p S h) x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h : ℝ => h ^ (M - ν + 1))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      intervalTotalVariation (deriv (polynomialNodalReconstruction p S h)) (Icc a b) ≤
        intervalTotalVariation (deriv (fun x => p.eval x)) (Icc a b) +
          ENNReal.ofReal (C * h ^ M)) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  constructor
  · intro ν _
    rw [Asymptotics.isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [hpos] with h hh
    rw [polynomialNodalReconstruction_eq M p S hp h hh (hS h hh)]
    simp
  · refine ⟨0, le_rfl, ?_⟩
    filter_upwards [hpos] with h hh
    rw [polynomialNodalReconstruction_eq M p S hp h hh (hS h hh)]
    simp

end OsherSethian1988
