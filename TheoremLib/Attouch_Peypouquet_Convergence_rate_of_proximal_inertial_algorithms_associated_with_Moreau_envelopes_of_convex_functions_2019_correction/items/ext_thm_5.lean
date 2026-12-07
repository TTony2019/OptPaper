import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

open ERealFunction SetValuedOperator
open scoped Pointwise

/-- Resolvent comparison estimate of Bauschke--Combettes, Proposition 23.28(iii). -/
theorem prox_parameter_comparison {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (ell mu : ℝ)
    (Mell : ExtendedMoreauData H Φ ell) (Mmu : ExtendedMoreauData H Φ mu)
    (hell : 0 < ell) (hmu : 0 < mu) (x : H) :
    ‖Mmu.prox x - Mell.prox x‖ ≤ |mu / ell - 1| * ‖Mell.prox x - x‖ := by
  obtain ⟨hA, hEll, _⟩ := Mell.prox_yosida
  obtain ⟨hB, hMu, _⟩ := Mmu.prox_yosida
  let A := subdifferential Φ
  let p := Mell.prox x
  let w := p + (mu / ell) • (x - p)
  have hp : ell⁻¹ • (x - p) ∈ A p := by
    dsimp [p, A]
    rw [hEll]
    exact resolventMap_residual_mem _ hA ell hell x
  have hw : p ∈ (mu • A).resolvent w := by
    apply (mem_resolvent_smul_iff A mu w p).mpr
    refine ⟨ell⁻¹ • (x - p), hp, ?_⟩
    dsimp [w]
    rw [smul_smul, ← div_eq_mul_inv]
  have hMmu (v : H) : Mmu.prox v ∈ (mu • A).resolvent v := by
    rw [hMu]
    exact resolventMap_mem A hB mu hmu v
  have hres : p = Mmu.prox w :=
    resolvent_unique_of_monotone hA.1 hmu hw (hMmu w)
  calc
    ‖Mmu.prox x - p‖ = ‖Mmu.prox x - Mmu.prox w‖ := by rw [← hres]
    _ ≤ ‖x - w‖ := resolvent_selection_nonexpansive_single A hA.1 hmu Mmu.prox hMmu x w
    _ = |mu / ell - 1| * ‖p - x‖ := by
      rw [show x - w = (mu / ell - 1) • (p - x) by dsimp [w]; module,
        norm_smul, Real.norm_eq_abs]
