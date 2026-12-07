import Mathlib
import Foundation.Convex.ProximalOperator
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_5

private theorem algo_8_dryFriction_mem_gammaZero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℝ} {φ : H → ℝ} (hφ : DryFriction r φ) : φ.toEReal ∈ Γ₀(H) := by
  apply ERealFunction.toEReal_mem_gammaZero_of_mem_gamma
  refine (ERealFunction.mem_gamma_iff _).2 ⟨?_, ?_⟩
  · intro x y a ha ha'
    change (φ (a • x + (1 - a) • y) : EReal) ≤
      (a : EReal) * (φ x : EReal) + (1 - (a : EReal)) * (φ y : EReal)
    rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa only [smul_eq_mul] using
      hφ.1.2 (Set.mem_univ x) (Set.mem_univ y) ha (sub_nonneg.mpr ha')
        (add_sub_cancel a 1)
  · exact (continuous_coe_real_ereal.comp hφ.2.1).lowerSemicontinuous

/-- IPAHDD-C-lasso, with separate iterate and observation spaces and the
canonical proximal maps at the two scales in the paper. -/
def algo_8 {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [FiniteDimensional ℝ G]
    (x y z : ℕ → H) (A : H →L[ℝ] G) (b : G)
    (g : H → Set.Ioi (⊥ : EReal)) (hg : g ∈ Γ₀(H))
    (φ : H → ℝ) (r : ℝ) (hφ : DryFriction r φ)
    (lam : ERealFunction.PosReal) (h γ β : ℝ) (hstep : 0 < h / (1 + γ * h)) : Prop :=
  let M : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - (lam : ℝ) • (A.adjoint ∘L A)
  let proxG := ERealFunction.scaledProximityOperator g hg lam
  let proxφ := ERealFunction.scaledProximityOperator φ.toEReal
    (algo_8_dryFriction_mem_gammaZero hφ) ⟨h / (1 + γ * h), hstep⟩
  (∀ k : ℕ, z k = (lam : ℝ)⁻¹ • M (x k - proxG (x k - (lam : ℝ) • A.adjoint (A (x k) - b)))) ∧
    ∀ k : ℕ,
      y (k + 1) = h⁻¹ • (x (k + 1) - x k) + β • z k ∧
      x (k + 2) = x (k + 1) - (β * h) • z (k + 1) + h • proxφ
        ((1 + γ * h)⁻¹ • y (k + 1) + (((γ * β - 1) * h) / (1 + γ * h)) • z (k + 1))
