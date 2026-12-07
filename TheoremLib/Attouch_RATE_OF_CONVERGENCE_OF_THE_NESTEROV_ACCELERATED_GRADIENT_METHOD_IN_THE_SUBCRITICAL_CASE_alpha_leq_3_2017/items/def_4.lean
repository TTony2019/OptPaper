import Mathlib
import Foundation.Convex.Subdifferential
import Foundation.SetValued.Resolvent
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_2

open scoped Pointwise
open ERealFunction

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The minimizer set in equation (26) for the structured problem's nonsmooth term. -/
noncomputable def proximalMap (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (gamma : ℝ) (_hgamma : 0 < gamma) (x : H) : Set H :=
  Argmin (fun u : H => P.Psi u + ((‖u - x‖ ^ 2 / (2 * gamma) : ℝ) : EReal))

private theorem proximalMap_eq_scaledProximalPoints (P : StructuredMinimizationProblem H)
    (gamma : PosReal) (x : H) :
    proximalMap H P gamma gamma.property x =
      proximalPoints (gamma • properIoi P.Psi P.Psi_proper) x := by
  have hpos : (0 : EReal) < ((gamma : ℝ) : EReal) := EReal.coe_pos.mpr gamma.property
  have hscale (u : H) :
      proximalObjective (gamma • properIoi P.Psi P.Psi_proper) x u =
        ((gamma : ℝ) : EReal) *
          (P.Psi u + ((‖u - x‖ ^ 2 / (2 * (gamma : ℝ)) : ℝ) : EReal)) := by
    rw [EReal.left_distrib_of_nonneg_of_ne_top hpos.le (EReal.coe_ne_top _)]
    simp only [proximalObjective, posReal_smul_apply, ← EReal.coe_mul]
    rw [norm_sub_rev u x]
    congr 2
    field_simp [gamma.property.ne']
  ext u
  simp only [proximalMap, proximalPoints, mem_argmin_iff, isMinOn_univ_iff, hscale]
  constructor
  · intro h v
    exact mul_le_mul_of_nonneg_left (h v) hpos.le
  · intro h v
    have hdiv := (EReal.strictMono_div_right_of_pos hpos (EReal.coe_ne_top _)).monotone (h v)
    simpa only [EReal.mul_comm ((gamma : ℝ) : EReal),
      ← EReal.mul_div_right, EReal.div_mul_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hpos.ne'] using hdiv

/-- The minimizer in equation (26) exists and is unique. -/
theorem proximalMap_existsUnique (P : StructuredMinimizationProblem H)
    (gamma : ℝ) (hgamma : 0 < gamma) (x : H) :
    ∃! u, u ∈ proximalMap H P gamma hgamma x := by
  let g : PosReal := ⟨gamma, hgamma⟩
  have hf : properIoi P.Psi P.Psi_proper ∈ Γ₀(H) :=
    properIoi_mem_gammaZero_of_mem_gamma P.Psi_proper
      ⟨by
        intro u v a ha ha'
        simpa only [add_comm] using P.Psi_convex v u a ha ha',
        P.Psi_lowerSemicontinuous⟩
  rw [proximalMap_eq_scaledProximalPoints P g x]
  exact hasUniqueProxPoint_of_mem_gammaZero (smul_mem_gammaZero _ hf g) x

/-- The argmin in equation (26) equals the inverse relation `(I + gamma ∂Psi)⁻¹`. -/
theorem proximalMap_eq_resolvent (P : StructuredMinimizationProblem H)
    (gamma : ℝ) (hgamma : 0 < gamma) (x : H) :
    proximalMap H P gamma hgamma x =
      SetValuedOperator.resolvent (gamma • subdifferential P.Psi) x := by
  let g : PosReal := ⟨gamma, hgamma⟩
  let f := properIoi P.Psi P.Psi_proper
  have hf : f ∈ Γ₀(H) :=
    properIoi_mem_gammaZero_of_mem_gamma P.Psi_proper
      ⟨by
        intro u v a ha ha'
        simpa only [add_comm] using P.Psi_convex v u a ha ha',
        P.Psi_lowerSemicontinuous⟩
  have hg := smul_mem_gammaZero f hf g
  rw [proximalMap_eq_scaledProximalPoints P g x]
  ext u
  change IsProxPoint (g • f) x u ↔ u ∈ SetValuedOperator.resolvent (gamma • subdifferential P.Psi) x
  have hiff : IsProxPoint (g • f) x u ↔ u = Prox[g • f, hg] x := by
    constructor
    · exact eq_proximityOperator_of_isProxPoint _ (hasUniqueProxPoint_of_mem_gammaZero hg)
    · rintro rfl
      exact proximityOperator_isProxPoint _ (hasUniqueProxPoint_of_mem_gammaZero hg) x
  rw [hiff, eq_proximityOperator_iff_sub_mem_subdifferential hg,
    subdifferential_posReal_smul_eq_smul f g, SetValuedOperator.mem_resolvent_smul_iff]
  change x - u ∈ gamma • subdifferential P.Psi u ↔
    x ∈ SetValuedOperator.identityAddScaled (subdifferential P.Psi) gamma u
  constructor
  · rintro ⟨v, hv, heq⟩
    change gamma • v = x - u at heq
    exact ⟨v, hv, by rw [heq]; abel⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by abel⟩

end
