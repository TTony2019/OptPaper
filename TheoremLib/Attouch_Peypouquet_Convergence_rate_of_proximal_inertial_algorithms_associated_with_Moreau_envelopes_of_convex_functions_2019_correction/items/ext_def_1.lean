import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1

def StandingERealConvex {H : Type*} [AddCommMonoid H] [Module ℝ H] (Φ : H → EReal) : Prop :=
  ∀ x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    Φ (a • x + b • y) ≤ (a : EReal) * Φ x + (b : EReal) * Φ y

/-- The standing assumptions `(𝒜)` collected as reusable data. -/
structure StandingAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (α ρ μ : ℕ → ℝ) : Prop where
  convex : StandingERealConvex Φ
  lower_semicontinuous : LowerSemicontinuous Φ
  proper : ERealFunction.IsProper Φ
  has_minimizer : ∃ minimizer : H, ∀ x, Φ minimizer ≤ Φ x
  alpha_mem : ∀ k, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1
  k0 : HasK0 α
  rho_mem : ∀ k, 1 ≤ k → 0 < ρ k ∧ ρ k ≤ 1
  mu_pos : ∀ k, 1 ≤ k → 0 < μ k
  lambda_mono : MonotoneOn (fun k => (1 - ρ k) * μ k) (Set.Ici 1)
  s_mono : MonotoneOn (fun k => ρ k * μ k) (Set.Ici 1)
  lambda_pos : ∀ k, 1 ≤ k → 0 < (1 - ρ k) * μ k
  s_pos : ∀ k, 1 ≤ k → 0 < ρ k * μ k

/-- Real-valued presentation retained for the algorithmic declarations. -/
structure RealStandingAssumptions (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → ℝ) (α ρ μ : ℕ → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ Φ
  lower_semicontinuous : LowerSemicontinuous Φ
  proper : ERealFunction.IsProper (fun x : H => (Φ x : EReal))
  has_minimizer : ∃ minimizer : H, ∀ x, Φ minimizer ≤ Φ x
  alpha_mem : ∀ k, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1
  k0 : HasK0 α
  rho_mem : ∀ k, 1 ≤ k → 0 < ρ k ∧ ρ k ≤ 1
  mu_pos : ∀ k, 1 ≤ k → 0 < μ k
  lambda_mono : MonotoneOn (fun k => (1 - ρ k) * μ k) (Set.Ici 1)
  s_mono : MonotoneOn (fun k => ρ k * μ k) (Set.Ici 1)
  lambda_pos : ∀ k, 1 ≤ k → 0 < (1 - ρ k) * μ k
  s_pos : ∀ k, 1 ≤ k → 0 < ρ k * μ k
