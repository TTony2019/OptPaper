import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import Foundation.Convex.MoreauEnvelope
import Foundation.Convex.ProximalOperator
import Foundation.Differentiation.MoreauGradient

/-! The Moreau envelope is supplied canonically by Foundation, in extended-real form
(`ERealFunction.moreauEnvelope`, notation `{}^[γ] f` for `γ ∈ Set.Ioi (0 : ℝ)`); real-valued
functions are lifted through the `CoeTC α EReal` instance and read back with `.toReal`. -/
recall ERealFunction.moreauEnvelope

open ERealFunction

/-! The proximal-point predicate is supplied canonically by Foundation
(`ERealFunction.IsProxPoint`). -/
recall ERealFunction.IsProxPoint

/-- The paper's proximal-map bundle.  The last conjunct states, via Foundation's
`IsProxPoint`, that `proxφ u` is a proximal point at `u` of the scaled function
`ξ ↦ ρ * φ ξ`: the paper's `ρ`-step proximal map of `φ` (kernel `(2ρ)⁻¹‖·‖²`) is the
unit proximal map of `ξ ↦ ρ * φ ξ` (kernel `(1/2)‖·‖²`), since rescaling the objective
by `ρ⁻¹ > 0` does not change its minimizers.  `Function.toEReal` provides the
`Set.Ioi (⊥ : EReal)`-valued lift required by `IsProxPoint`.  The paper's raw argmin
inequality is recovered by `isProximalMap_argmin`. -/
def IsProximalMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (ρ : ℝ) (proxφ : H → H) : Prop :=
  0 < ρ ∧ ConvexOn ℝ Set.univ φ ∧ Continuous φ ∧
    ∀ u, IsProxPoint (Function.toEReal (fun ξ : H => ρ * φ ξ)) u (proxφ u)

/-- Recover the paper's raw argmin inequality from the `IsProxPoint` conjunct of
`IsProximalMap`: `proxφ u` minimizes the `ρ`-step regularized objective
`y ↦ φ y + (2ρ)⁻¹‖u - y‖²`. -/
lemma isProximalMap_argmin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (ρ : ℝ) (proxφ : H → H) (hprox : IsProximalMap φ ρ proxφ) (u ξ : H) :
    φ (proxφ u) + (2 * ρ)⁻¹ * ‖u - proxφ u‖ ^ 2 ≤ φ ξ + (2 * ρ)⁻¹ * ‖u - ξ‖ ^ 2 := by
  have hρ : 0 < ρ := hprox.1
  have hp : IsProxPoint (Function.toEReal (fun ξ : H => ρ * φ ξ)) u (proxφ u) := by
    simpa using hprox.2.2.2 u
  have hmin : (ρ * φ (proxφ u) + (1 / 2) * ‖u - proxφ u‖ ^ 2 : ℝ) ≤
      ρ * φ ξ + (1 / 2) * ‖u - ξ‖ ^ 2 := by
    have hp' : IsMinOn (proximalObjective (Function.toEReal (fun ξ : H => ρ * φ ξ)) u)
        Set.univ (proxφ u) := by
      simpa [IsProxPoint, proximalPoints] using hp
    have hE : proximalObjective (Function.toEReal (fun ξ : H => ρ * φ ξ)) u (proxφ u) ≤
        proximalObjective (Function.toEReal (fun ξ : H => ρ * φ ξ)) u ξ :=
      (isMinOn_univ_iff.mp hp') ξ
    simp only [proximalObjective, Function.toEReal_apply] at hE
    rw [← EReal.coe_add] at hE
    exact EReal.coe_le_coe_iff.mp hE
  have h2 : (2 * ρ)⁻¹ = (1 / 2) * ρ⁻¹ := by
    rw [one_div, mul_inv_rev]
    ring
  have hmul := mul_le_mul_of_nonneg_left hmin (inv_nonneg.mpr hρ.le)
  calc
    φ (proxφ u) + (2 * ρ)⁻¹ * ‖u - proxφ u‖ ^ 2
        = ρ⁻¹ * (ρ * φ (proxφ u) + (1 / 2) * ‖u - proxφ u‖ ^ 2) := by
          field_simp [hρ.ne']
    _ ≤ ρ⁻¹ * (ρ * φ ξ + (1 / 2) * ‖u - ξ‖ ^ 2) := hmul
    _ = φ ξ + (2 * ρ)⁻¹ * ‖u - ξ‖ ^ 2 := by
          field_simp [hρ.ne']

/-- The Yosida approximation, written from a chosen proximal map.
NOTE: kept paper-local; Foundation's `SetValued.Yosida` is operator-based, so unifying
the two notions is a design decision for a future round, not a mechanical promotion. -/
noncomputable def yosidaApproximation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (proxφ : H → H) (ρ : ℝ) (_ : 0 < ρ) (u : H) : H :=
  ρ⁻¹ • (u - proxφ u)

/-! `IsExtendedProximalMap` (the extended-real proximal-map bundle) is dropped: its only
role was an EReal analog of `IsProximalMap`, and the EReal proximal behavior is now
supplied canonically by `ERealFunction.IsProxPoint` (with the `Function.toEReal` lift).
It had no users in this paper. -/

namespace Attouch_Bot_Csetnek_Closed_loop_damping_2023

/-- The Yosida approximation of the subdifferential of a proper lsc convex function. -/
noncomputable def subdifferentialYosida
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) (γ : PosReal) (u : H) : H :=
  (γ : ℝ)⁻¹ • (u - Prox[γ, φ, hφ] u)

/-- The scaled proximal point is the unique minimizer of the proximal objective.
It attains the Moreau envelope, whose gradient is the Yosida approximation. -/
theorem proximal_moreau_yosida
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) (γ : PosReal) (u : H) :
    let p := Prox[γ, φ, hφ] u
    IsProxPoint (γ • φ) u p ∧
      (∀ q, IsProxPoint (γ • φ) u q → q = p) ∧
      ({}^[γ] φ) u = (φ p : EReal) + (((‖u - p‖ ^ 2 / (2 * (γ : ℝ))) : ℝ) : EReal) ∧
      HasGradientAt (fun y : H ↦ (({}^[γ] φ) y).toReal)
        (subdifferentialYosida φ hφ γ u) u := by
  have hscaled := smul_mem_gammaZero φ hφ γ
  have hunique := hasUniqueProxPoint_of_mem_gammaZero hscaled
  exact ⟨proximityOperator_isProxPoint (γ • φ) hunique u,
    fun q hq ↦ eq_proximityOperator_of_isProxPoint (γ • φ) hunique hq,
    moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero φ γ hφ u,
    moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero φ γ hφ u⟩

end Attouch_Bot_Csetnek_Closed_loop_damping_2023
