import Foundation.Analysis.ExtendedRealFunctions
import Mathlib
import Foundation.Convex.Gamma0
import Foundation.Convex.Subdifferential

open scoped InnerProductSpace

namespace Attouch2019

open ERealFunction

/-! Foundation supplies the paper's convex subdifferential
(Bauschke–Combettes, Definition 16.1). -/
recall ERealFunction.subdifferential

/-- For a proper convex function with `u 0 = 0`, the inner product of a subgradient
at a point of the effective domain with that point bounds the function value from above. -/
theorem inner_subgradient_ge_value_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : H → EReal) {x p : H}
    (hproper : IsProper u) (_hconv : IsConvex u) (hx : x ∈ dom u) (h0 : u 0 = 0)
    (hp : p ∈ subdifferential u x) : u x ≤ (inner ℝ p x : EReal) := by
  have hfinite : ((u x).toReal : EReal) = u x :=
    EReal.coe_toReal ((mem_dom_iff u x).mp hx).ne (hproper.1 x)
  have hp0 := hp 0
  change (⟪0 - x, p⟫_ℝ : EReal) + u x ≤ u 0 at hp0
  rw [h0, zero_sub, inner_neg_left, real_inner_comm p x, ← hfinite, ← EReal.coe_add] at hp0
  have hreal : -inner ℝ p x + (u x).toReal ≤ 0 := by
    exact_mod_cast hp0
  rw [← hfinite]
  exact_mod_cast (show (u x).toReal ≤ inner ℝ p x by linarith)

/-- Real-valued specialization used by the later friction estimates. -/
theorem inner_subgradient_ge_value {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → ℝ) {x p : H} (h0 : u 0 = 0) (hp : p ∈ subdifferential u x) :
    inner ℝ p x ≥ u x := by
  have hp0 := hp 0
  change (⟪0 - x, p⟫_ℝ : EReal) + (u x : EReal) ≤ (u 0 : EReal) at hp0
  norm_cast at hp0
  simp [h0, zero_sub, inner_neg_left] at hp0
  rw [real_inner_comm] at hp0
  linarith

end Attouch2019
