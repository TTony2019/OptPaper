import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import Foundation.Convex.Subdifferential

open ERealFunction

private theorem subgradient_iff_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {p g r : H}
    (hconv : ConvexOn ℝ Set.univ φ) (hg : HasGradientAt φ g p) :
    r ∈ subdifferential φ p ↔ r = g := by
  rw [mem_subdifferential_iff]
  change (∀ y, (inner ℝ (y - p) r : EReal) + (φ p : EReal) ≤ (φ y : EReal)) ↔ _
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hg' : HasFDerivAt φ (innerSL ℝ g) p := hg.hasFDerivAt
  constructor
  · intro hr
    have hm : IsMinOn (fun y ↦ φ y - inner ℝ r y) Set.univ p := by
      rw [isMinOn_univ_iff]
      intro y
      have h := hr y
      rw [inner_sub_left, real_inner_comm r y, real_inner_comm r p] at h
      linarith
    have hz := hm.isLocalMin (by simp) |>.hasFDerivAt_eq_zero
      (hg'.sub (innerSL ℝ r).hasFDerivAt)
    have heq : innerSL ℝ g = innerSL ℝ r := sub_eq_zero.mp hz
    have hzero : inner ℝ (r - g) (r - g) = 0 := by
      rw [inner_sub_left, show inner ℝ g (r - g) = inner ℝ r (r - g) from
        congrArg (fun L : H →L[ℝ] ℝ ↦ L (r - g)) heq, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  · intro he y
    subst r
    let e : ℝ →ᵃ[ℝ] H := AffineMap.lineMap p y
    have he (t : ℝ) : e t = t • (y - p) + p := by
      dsimp [e]
      rw [AffineMap.lineMap_apply_module]
      module
    have hline : HasDerivAt e (y - p) 0 := by
      have he' : (e : ℝ → H) = fun t ↦ t • (y - p) + p := funext he
      rw [he']
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - p)).add_const p
    have hd : HasDerivAt (φ ∘ e) (inner ℝ (y - p) g) 0 := by
      have hh : HasFDerivAt φ (innerSL ℝ g) (e 0) := by simpa [he] using hg'
      simpa [Function.comp_def, real_inner_comm] using hh.comp_hasDerivAt 0 hline
    have hc : ConvexOn ℝ Set.univ (φ ∘ e) := by simpa using hconv.comp_affineMap e
    have hs := hc.le_slope_of_hasDerivAt (by simp : (0 : ℝ) ∈ Set.univ)
      (by simp : (1 : ℝ) ∈ Set.univ) zero_lt_one hd
    simp [slope, e] at hs
    linarith

private theorem real_mem_gammaZero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {φ : H → ℝ} (hcont : Continuous φ)
    (hconv : ConvexOn ℝ Set.univ φ) : φ.toEReal ∈ Γ₀(H) := by
  rw [mem_gammaZero_iff]
  refine ⟨(continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.effectiveDomain_toEReal]
    exact Set.univ_nonempty
  · rw [Function.effectiveDomain_toEReal]
  · intro x _ y _ a ha₀ ha₁
    have h : φ (a • x + (1 - a) • y) ≤ a * φ x + (1 - a) * φ y := by
      simpa [smul_eq_mul] using hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha₀.le
        (sub_nonneg.mpr ha₁.le) (show a + (1 - a) = 1 by ring)
    have hcast : ((φ (a • x + (1 - a) • y) : ℝ) : EReal) ≤
        ((a * φ x + (1 - a) * φ y : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr h
    simpa [Function.toEReal_apply, EReal.coe_mul, EReal.coe_add] using hcast

local notation "Euc" => EuclideanSpace ℝ

/-- One proximal-gradient inertial update from the temporal discretization of ADIGE-V. -/
noncomputable def proximalGradientUpdate {N : ℕ} (φ f : Euc (Fin N) → ℝ)
    (hφ : IsDampingPotential φ) (h : ℝ) (hh : 0 < h)
    (xₙ xₙ₁ : Euc (Fin N)) : Euc (Fin N) :=
  xₙ₁ + h • Prox[⟨h, hh⟩, φ.toEReal, real_mem_gammaZero hφ.1 hφ.2.1]
    (h⁻¹ • (xₙ₁ - xₙ) - h • gradient f xₙ₁)

/-- The implicit velocity equation and the proximal update agree wherever the gradients exist. -/
theorem proximalGradientUpdate_iff_velocity_equation {N : ℕ} (φ f : Euc (Fin N) → ℝ)
    (hφ : IsDampingPotential φ) (h : ℝ) (hh : 0 < h) (xₙ xₙ₁ xₙ₂ : Euc (Fin N))
    (_hf : DifferentiableAt ℝ f xₙ₁)
    (hφdiff : DifferentiableAt ℝ φ (h⁻¹ • (xₙ₂ - xₙ₁))) :
    let v₁ := h⁻¹ • (xₙ₁ - xₙ)
    let v₂ := h⁻¹ • (xₙ₂ - xₙ₁)
    v₂ - v₁ + h • gradient φ v₂ + h • gradient f xₙ₁ = 0 ↔
      xₙ₂ = proximalGradientUpdate φ f hφ h hh xₙ xₙ₁ := by
  intro v₁ v₂
  let u := v₁ - h • gradient f xₙ₁
  let hΓ := real_mem_gammaZero hφ.1 hφ.2.1
  let p := Prox[⟨h, hh⟩, φ.toEReal, hΓ] u
  have hp : h⁻¹ • (u - p) ∈ subdifferential φ p :=
    scaledProximityOperator_residual_mem hΓ ⟨h, hh⟩ u
  have hv₂ : h • v₂ = xₙ₂ - xₙ₁ := by
    simp [v₂, smul_smul, hh.ne']
  have hiff : v₂ = p ↔ xₙ₂ = proximalGradientUpdate φ f hφ h hh xₙ xₙ₁ := by
    change v₂ = p ↔ xₙ₂ = xₙ₁ + h • p
    constructor
    · intro he
      rw [← he, hv₂]
      abel
    · intro he
      dsimp [v₂]
      rw [he, show xₙ₁ + h • p - xₙ₁ = h • p by abel]
      simp [smul_smul, hh.ne']
  rw [← hiff]
  have hsub := subgradient_iff_gradient (r := h⁻¹ • (u - v₂))
    hφ.2.1 hφdiff.hasGradientAt
  have heq : v₂ - v₁ + h • gradient φ v₂ + h • gradient f xₙ₁ = 0 ↔
      h⁻¹ • (u - v₂) = gradient φ v₂ := by
    constructor
    · intro he
      have hrew : u - v₂ = h • gradient φ v₂ := by
        dsimp [u]
        calc
          _ = h • gradient φ v₂ - (v₂ - v₁ + h • gradient φ v₂ +
              h • gradient f xₙ₁) := by abel
          _ = _ := by rw [he, sub_zero]
      simp [hrew, smul_smul, hh.ne']
    · intro he
      have hrew := congrArg (fun y : Euc (Fin N) ↦ h • y) he
      change h • (h⁻¹ • (u - v₂)) = h • gradient φ v₂ at hrew
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul] at hrew
      dsimp [u] at hrew
      calc
        _ = h • gradient φ v₂ - (v₁ - h • gradient f xₙ₁ - v₂) := by abel
        _ = 0 := by rw [hrew, sub_self]
  rw [heq, ← hsub]
  refine ⟨fun hv ↦ ?_, fun he ↦ ?_⟩
  swap
  · change h⁻¹ • (u - v₂) ∈ subdifferential φ v₂
    rw [he]
    exact hp
  have hmono := isMonotone_subdifferential (fun y ↦ (φ y : EReal))
    ⟨by simp, ⟨0, by simp⟩⟩ (h⁻¹ • (u - v₂)) hv (h⁻¹ • (u - p)) hp
  rw [← smul_sub, show (u - v₂) - (u - p) = -(v₂ - p) by abel,
    real_inner_smul_left, inner_neg_left, real_inner_self_eq_norm_sq] at hmono
  have hn : ‖v₂ - p‖ = 0 := by
    by_contra hn
    exact (not_lt_of_ge hmono) (mul_neg_of_pos_of_neg (inv_pos.mpr hh)
      (neg_neg_of_pos (sq_pos_of_ne_zero hn)))
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The original second-difference equation is the velocity equation divided by the step. -/
theorem proximalGradientUpdate_iff_second_difference {N : ℕ} (φ f : Euc (Fin N) → ℝ)
    (hφ : IsDampingPotential φ) (h : ℝ) (hh : 0 < h)
    (xₙ xₙ₁ xₙ₂ : Euc (Fin N)) (hf : DifferentiableAt ℝ f xₙ₁)
    (hφdiff : DifferentiableAt ℝ φ (h⁻¹ • (xₙ₂ - xₙ₁))) :
    (h ^ 2)⁻¹ • (xₙ₂ - (2 : ℝ) • xₙ₁ + xₙ) +
      gradient φ (h⁻¹ • (xₙ₂ - xₙ₁)) + gradient f xₙ₁ = 0 ↔
        xₙ₂ = proximalGradientUpdate φ f hφ h hh xₙ xₙ₁ := by
  have hvel := proximalGradientUpdate_iff_velocity_equation φ f hφ h hh xₙ xₙ₁ xₙ₂ hf hφdiff
  dsimp only at hvel
  rw [← hvel]
  have hscale : h * (h ^ 2)⁻¹ = h⁻¹ := by field_simp [hh.ne']
  have heq : h • ((h ^ 2)⁻¹ • (xₙ₂ - (2 : ℝ) • xₙ₁ + xₙ) +
      gradient φ (h⁻¹ • (xₙ₂ - xₙ₁)) + gradient f xₙ₁) =
      h⁻¹ • (xₙ₂ - xₙ₁) - h⁻¹ • (xₙ₁ - xₙ) +
        h • gradient φ (h⁻¹ • (xₙ₂ - xₙ₁)) + h • gradient f xₙ₁ := by
    rw [smul_add, smul_add, smul_smul, hscale]
    module
  rw [← heq, smul_eq_zero]
  simp [hh.ne']
