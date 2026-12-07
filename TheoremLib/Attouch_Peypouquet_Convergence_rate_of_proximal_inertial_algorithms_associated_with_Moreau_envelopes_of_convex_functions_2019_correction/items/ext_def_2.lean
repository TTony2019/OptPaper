import Mathlib
import Foundation.SetValued.Basic
import Foundation.FixedPoint.Nonexpansive
import Foundation.Convex.Subdifferential
import Foundation.Differentiation.MoreauGradient
import Foundation.SetValued.Yosida

def IsERealConvex {H : Type*} [AddCommMonoid H] [Module ℝ H] (Φ : H → EReal) : Prop :=
  ∀ x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    Φ (a • x + b • y) ≤ (a : EReal) * Φ x + (b : EReal) * Φ y

/-- A Moreau envelope together with its proximal map and Yosida gradient. -/
structure MoreauData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → ℝ) (ell : ℝ) where
  proper : ERealFunction.IsProper (fun x : H => (Φ x : EReal))
  lower_semicontinuous : LowerSemicontinuous Φ
  convex : ConvexOn ℝ Set.univ Φ
  prox : H → H
  envelope : H → ℝ
  gradient : H → H
  parameter_pos : 0 < ell
  envelope_eq : ∀ x, envelope x = sInf (Set.range (fun ξ : H => Φ ξ + (2 * ell)⁻¹ * ‖x - ξ‖^2))
  prox_is_argmin : ∀ x ξ, Φ (prox x) + (2 * ell)⁻¹ * ‖x - prox x‖^2 ≤ Φ ξ + (2 * ell)⁻¹ * ‖x - ξ‖^2
  gradient_eq : ∀ x, gradient x = ell⁻¹ • (x - prox x)

/-- The extended-real Moreau data used by the paper for a proper lsc convex function. -/
structure ExtendedMoreauData (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → EReal) (ell : ℝ) where
  proper : ERealFunction.IsProper Φ
  lower_semicontinuous : LowerSemicontinuous Φ
  convex : IsERealConvex Φ
  parameter_pos : 0 < ell
  prox : H → H
  envelope : H → EReal
  envelope_eq : ∀ x, envelope x = sInf (Set.range (fun ξ : H => Φ ξ +
    (↑((2 * ell)⁻¹ * ‖x - ξ‖^2) : EReal)))
  prox_is_argmin : ∀ x ξ, Φ (prox x) + ↑((2 * ell)⁻¹ * ‖x - prox x‖^2) ≤
    Φ ξ + ↑((2 * ell)⁻¹ * ‖x - ξ‖^2)
  gradient : H → H
  gradient_eq : ∀ x, gradient x = ell⁻¹ • (x - prox x)

open ERealFunction
open scoped Gradient Pointwise

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem moreau_mem_gammaZero {Φ : H → EReal} (hproper : IsProper Φ)
    (hlsc : LowerSemicontinuous Φ) (hconv : IsERealConvex Φ) :
    properIoi Φ hproper ∈ Γ₀(H) := by
  apply properIoi_mem_gammaZero_of_mem_gamma hproper
  refine (mem_gamma_iff Φ).mpr ⟨?_, hlsc⟩
  intro x y a ha0 ha1
  exact hconv x y a (1 - a) ha0 (by linarith) (by ring)

private theorem argmin_eq_scaledProx {f : H → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(H)) (γ : PosReal) {x p : H}
    (hmin : ∀ y, (f p : EReal) + ↑((2 * (γ : ℝ))⁻¹ * ‖x - p‖ ^ 2) ≤
      (f y : EReal) + ↑((2 * (γ : ℝ))⁻¹ * ‖x - y‖ ^ 2)) :
    p = scaledProximityOperator f hf γ x := by
  have hvalue : moreauEnvelope f γ x =
      (f p : EReal) + ↑((2 * (γ : ℝ))⁻¹ * ‖x - p‖ ^ 2) := by
    rw [moreauEnvelope_apply, one_div]
    exact le_antisymm (iInf_le _ p) (le_iInf hmin)
  have hone : γ * (1 : PosReal) = γ := by
    ext
    simp
  have hscale : moreauEnvelope (γ • f) (1 : PosReal) x =
      (γ : EReal) * moreauEnvelope f γ x := by
    simpa [hone, smul_eq_mul] using
      congrArg (fun g : H → EReal => g x)
        (moreauEnvelope_smul_eq_smul_moreauEnvelope f γ (1 : PosReal))
  have hquad : (γ : ℝ) * ((2 * (γ : ℝ))⁻¹ * ‖x - p‖ ^ 2) =
      (1 / 2 : ℝ) * ‖x - p‖ ^ 2 := by
    have hne : (γ : ℝ) ≠ 0 := γ.2.ne'
    field_simp
  have hp : IsProxPoint (γ • f) x p := by
    apply (isProxPoint_iff_moreauEnvelope_eq (γ • f) x p).mpr
    change moreauEnvelope (γ • f) (1 : PosReal) x = _
    rw [hscale, hvalue, EReal.left_distrib_of_nonneg_of_ne_top (by exact_mod_cast γ.2.le)
      (EReal.coe_ne_top _), ← EReal.coe_mul, hquad]
    simp [Pi.smul_apply]
  exact eq_proximityOperator_of_isProxPoint (γ • f)
    (hasUniqueProxPoint_of_mem_gammaZero (smul_mem_gammaZero f hf γ)) hp

private theorem prox_yosida_of_argmin {Φ : H → EReal} {ell : ℝ}
    (hproper : IsProper Φ) (hlsc : LowerSemicontinuous Φ) (hconv : IsERealConvex Φ)
    (hell : 0 < ell) (prox gradient : H → H)
    (hmin : ∀ x y, Φ (prox x) + ↑((2 * ell)⁻¹ * ‖x - prox x‖ ^ 2) ≤
      Φ y + ↑((2 * ell)⁻¹ * ‖x - y‖ ^ 2))
    (hgrad : ∀ x, gradient x = ell⁻¹ • (x - prox x)) :
    ∃ hA : (subdifferential Φ).IsMaximalMonotone,
      prox = SetValuedOperator.resolventMap (subdifferential Φ) hA ell hell ∧
      gradient = SetValuedOperator.yosidaRegularization (subdifferential Φ) hA ell hell := by
  let f := properIoi Φ hproper
  let γ : PosReal := ⟨ell, hell⟩
  have hf : f ∈ Γ₀(H) := moreau_mem_gammaZero hproper hlsc hconv
  have hA : (subdifferential Φ).IsMaximalMonotone :=
    subdifferential_isMaximalMonotone_of_mem_gammaZero hf
  have hprox : prox = SetValuedOperator.resolventMap (subdifferential Φ) hA ell hell := by
    funext x
    have hp : prox x = scaledProximityOperator f hf γ x :=
      argmin_eq_scaledProx hf γ (hmin x)
    have hsub : ell⁻¹ • (x - prox x) ∈ subdifferential Φ (prox x) := by
      rw [hp]
      exact scaledProximityOperator_residual_mem hf γ x
    have hmem : prox x ∈ (ell • subdifferential Φ).resolvent x := by
      apply (SetValuedOperator.mem_resolvent_smul_iff _ _ _ _).mpr
      refine ⟨ell⁻¹ • (x - prox x), hsub, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hell.ne', one_smul, add_sub_cancel]
    exact SetValuedOperator.resolvent_unique_of_monotone hA.1 hell hmem
      (SetValuedOperator.resolventMap_mem _ hA ell hell x)
  refine ⟨hA, hprox, ?_⟩
  funext x
  rw [hgrad, hprox]
  rfl

/-- The proximal map is the resolvent of the subdifferential, and the gradient is its Yosida
approximation at the same parameter. -/
theorem ExtendedMoreauData.prox_yosida {Φ : H → EReal} {ell : ℝ}
    (D : ExtendedMoreauData H Φ ell) :
    ∃ hA : (subdifferential Φ).IsMaximalMonotone,
      D.prox = SetValuedOperator.resolventMap (subdifferential Φ) hA ell D.parameter_pos ∧
      D.gradient = SetValuedOperator.yosidaRegularization (subdifferential Φ) hA ell
        D.parameter_pos :=
  prox_yosida_of_argmin D.proper D.lower_semicontinuous D.convex D.parameter_pos
    D.prox D.gradient D.prox_is_argmin D.gradient_eq

/-- A proper lower-semicontinuous convex objective on a real Hilbert space has Moreau data
whose gradient field is the gradient of the real-valued envelope. -/
theorem ExtendedMoreauData.exists_on_hilbert {Φ : H → EReal} {ell : ℝ}
    (hproper : IsProper Φ) (hlsc : LowerSemicontinuous Φ) (hconv : IsERealConvex Φ)
    (hell : 0 < ell) :
    ∃ D : ExtendedMoreauData H Φ ell,
      ∀ x, HasGradientAt (fun y => (D.envelope y).toReal) (D.gradient x) x := by
  let f := properIoi Φ hproper
  let γ : PosReal := ⟨ell, hell⟩
  have hf : f ∈ Γ₀(H) := moreau_mem_gammaZero hproper hlsc hconv
  let prox := scaledProximityOperator f hf γ
  have henv (x : H) : moreauEnvelope f γ x =
      sInf (Set.range (fun y : H => Φ y + ↑((2 * ell)⁻¹ * ‖x - y‖ ^ 2))) := by
    rw [moreauEnvelope_apply, one_div]
    rfl
  have hmin (x ξ : H) : Φ (prox x) + ↑((2 * ell)⁻¹ * ‖x - prox x‖ ^ 2) ≤
      Φ ξ + ↑((2 * ell)⁻¹ * ‖x - ξ‖ ^ 2) := by
    have hvalue : moreauEnvelope f γ x =
        Φ (prox x) + ↑((2 * ell)⁻¹ * ‖x - prox x‖ ^ 2) := by
      simpa [prox, f, γ, div_eq_mul_inv, mul_comm] using
        moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero f γ hf x
    rw [← hvalue, henv]
    exact sInf_le (Set.mem_range_self ξ)
  refine ⟨⟨hproper, hlsc, hconv, hell, prox, moreauEnvelope f γ, henv, hmin,
    fun x => ell⁻¹ • (x - prox x), fun _ => rfl⟩, ?_⟩
  intro x
  exact moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero f γ hf x

/-- Resolvent and Yosida identities for the finite-valued objective. -/
theorem MoreauData.prox_yosida {Φ : H → ℝ} {ell : ℝ} (D : MoreauData H Φ ell) :
    ∃ hA : (subdifferential Φ).IsMaximalMonotone,
      D.prox = SetValuedOperator.resolventMap (subdifferential Φ) hA ell D.parameter_pos ∧
      D.gradient = SetValuedOperator.yosidaRegularization (subdifferential Φ) hA ell
        D.parameter_pos := by
  apply prox_yosida_of_argmin D.proper _ _ D.parameter_pos D.prox D.gradient _ D.gradient_eq
  · exact continuous_coe_real_ereal.comp_lowerSemicontinuous
      D.lower_semicontinuous EReal.coe_strictMono.monotone
  · intro x y a b ha hb hab
    simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, smul_eq_mul] using
      D.convex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  · intro x y
    simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using D.prox_is_argmin x y

end Hilbert
