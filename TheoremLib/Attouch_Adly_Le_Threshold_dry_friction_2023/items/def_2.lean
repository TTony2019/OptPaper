import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.ProximalOperator
import Foundation.SetValued.Basic
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1

/-! Item `def_2`: `prox` realizes the paper's proximal argmin at every base point.  The
condition is supplied canonically by Foundation as `ERealFunction.IsProxPoint` applied to
the `lam`-scaled `toEReal` lift of `φ` under the unit proximal objective; the equivalence
is stated in `def_2_of_isProxPoint` / `isProxPoint_of_def_2` below. -/
recall ERealFunction.IsProxPoint

/-- Bridging, forward: the Foundation proximal-point condition
`IsProxPoint ((⟨lam, hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)` at every base
point implies the paper's `def_2` proximal inequality. -/
theorem def_2_of_isProxPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {prox : H → H} {lam : ℝ} {hlam : 0 < lam} :
    (∀ x : H,
      ERealFunction.IsProxPoint
        ((⟨lam, hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) →
      ∀ x ξ : H, lam * φ (prox x) + ‖x - prox x‖ ^ 2 / 2 ≤ lam * φ ξ + ‖x - ξ‖ ^ 2 / 2 := by
  intro h x ξ
  have hmem : prox x ∈
      Argmin (ERealFunction.proximalObjective
        ((⟨lam, hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x) := h x
  rw [ERealFunction.mem_argmin_iff, isMinOn_univ_iff] at hmem
  exact EReal.coe_le_coe_iff.1 (by
    simpa [ERealFunction.proximalObjective, ERealFunction.posReal_smul_apply, EReal.coe_mul,
      EReal.coe_add, div_eq_mul_inv, mul_comm] using hmem ξ)

/-- Bridging, converse: the paper's `def_2` proximal inequality implies the Foundation
proximal-point condition at every base point. -/
theorem isProxPoint_of_def_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : H → ℝ} {prox : H → H} {lam : ℝ} {hlam : 0 < lam} :
    (∀ x ξ : H, lam * φ (prox x) + ‖x - prox x‖ ^ 2 / 2 ≤ lam * φ ξ + ‖x - ξ‖ ^ 2 / 2) →
      ∀ x : H,
        ERealFunction.IsProxPoint
          ((⟨lam, hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x) := by
  intro h x
  unfold ERealFunction.IsProxPoint ERealFunction.proximalPoints
  rw [ERealFunction.mem_argmin_iff, isMinOn_univ_iff]
  intro ξ
  simpa [ERealFunction.proximalObjective, ERealFunction.posReal_smul_apply, EReal.coe_mul,
    EReal.coe_add, div_eq_mul_inv, mul_comm] using EReal.coe_le_coe (h x ξ)
