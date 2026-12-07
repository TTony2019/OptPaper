import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

open ERealFunction
open scoped Gradient

/-- Parameters induced by a relaxed proximal step. -/
def ripaS (ρ μ : ℕ → ℝ) : ℕ → ℝ := fun k => ρ k * μ k
def ripaLambda (ρ μ : ℕ → ℝ) : ℕ → ℝ := fun k => (1 - ρ k) * μ k

/-- The relaxed inertial proximal algorithm (RIPA). -/
structure RIPA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
    (M : ∀ k : ℕ, 0 < k → ExtendedMoreauData H Φ (μ k)) : Prop where
  y_eq : ∀ k : ℕ, 0 < k → y k = x k + α k • (x k - x (k - 1))
  x_eq : ∀ (k : ℕ) (hk : 0 < k),
    x (k + 1) = (1 - ρ k) • y k + ρ k • (M k hk).prox (y k)

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem ripa_envelope_eq {Φ : H → EReal} {ell : ℝ}
    (D : ExtendedMoreauData H Φ ell) :
    D.envelope = moreauEnvelope Φ (⟨ell, D.parameter_pos⟩ : PosReal) := by
  funext x
  rw [D.envelope_eq, moreauEnvelope_apply, one_div]
  rfl

private theorem ripa_envelope_hasGradientAt {Φ : H → EReal} {ell : ℝ}
    (D : ExtendedMoreauData H Φ ell) (x : H) :
    HasGradientAt (fun y => (D.envelope y).toReal) (D.gradient x) x := by
  obtain ⟨D', hD'⟩ := ExtendedMoreauData.exists_on_hilbert
    D.proper D.lower_semicontinuous D.convex D.parameter_pos
  obtain ⟨hA, hp, hg⟩ := D.prox_yosida
  obtain ⟨hA', hp', hg'⟩ := D'.prox_yosida
  have henv : D.envelope = D'.envelope :=
    (ripa_envelope_eq D).trans (ripa_envelope_eq D').symm
  have hgrad : D.gradient = D'.gradient := hg.trans hg'.symm
  rw [henv, hgrad]
  exact hD' x

/-- The relaxed and gradient steps agree, including when the envelope step is absent. -/
theorem ripa_relaxed_eq_gradient {Φ : H → EReal} {μ : ℝ}
    (M : ExtendedMoreauData H Φ μ) (ρ : ℝ) (y : H) :
    (1 - ρ) • y + ρ • M.prox y = y - (ρ * μ) • M.gradient y := by
  rw [M.gradient_eq, smul_smul, mul_assoc, mul_inv_cancel₀ M.parameter_pos.ne', mul_one]
  module

/-- At positive envelope and proximal parameters, all three RIPA updates are equivalent. -/
theorem ripa_step_equivalences {Φ : H → EReal} {μ : ℝ}
    (M : ExtendedMoreauData H Φ μ) (ρ : ℝ)
    (L : ExtendedMoreauData H Φ ((1 - ρ) * μ))
    (MS : ExtendedMoreauData H L.envelope (ρ * μ)) (y w : H) :
    ((w = (1 - ρ) • y + ρ • M.prox y) ↔ (w = MS.prox y)) ∧
    ((w = (1 - ρ) • y + ρ • M.prox y) ↔ (w = y - (ρ * μ) • M.gradient y)) := by
  let f := ERealFunction.properIoi Φ M.proper
  let ell : PosReal := ⟨(1 - ρ) * μ, L.parameter_pos⟩
  let s : PosReal := ⟨ρ * μ, MS.parameter_pos⟩
  let m : PosReal := ⟨μ, M.parameter_pos⟩
  have hparam : s + ell = m := by
    apply Subtype.ext
    change ρ * μ + (1 - ρ) * μ = μ
    ring
  have hL : L.envelope = moreauEnvelope f ell := ripa_envelope_eq L
  have hM : M.envelope = moreauEnvelope f m := ripa_envelope_eq M
  have hMS : MS.envelope = moreauEnvelope L.envelope s := ripa_envelope_eq MS
  have henv : MS.envelope = M.envelope := by
    rw [hMS, hL, hM]
    exact (iterated_moreauEnvelope_eq_moreauEnvelope_add f s ell).trans (congrArg _ hparam)
  have hderiv := ripa_envelope_hasGradientAt MS y
  rw [henv] at hderiv
  have hgrad : MS.gradient y = M.gradient y := hderiv.unique (ripa_envelope_hasGradientAt M y)
  have hprox : MS.prox y = y - (ρ * μ) • M.gradient y := by
    rw [← hgrad, MS.gradient_eq, smul_smul, mul_inv_cancel₀ MS.parameter_pos.ne', one_smul]
    abel
  rw [hprox, ripa_relaxed_eq_gradient M ρ y]
  exact ⟨Iff.rfl, Iff.rfl⟩

end Hilbert
