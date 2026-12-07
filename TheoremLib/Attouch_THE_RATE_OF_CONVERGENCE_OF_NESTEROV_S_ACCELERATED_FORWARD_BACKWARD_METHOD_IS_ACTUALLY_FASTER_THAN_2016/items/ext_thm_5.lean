import Mathlib
import Foundation.Convex.WeakClosed
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_5

namespace AttouchRate

private theorem convex_sublevel_of_ereal_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal)
    (hf : ∀ (u v : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
      f ((1 - t) • u + t • v) ≤ ((1 - t : ℝ) : EReal) * f u + (t : EReal) * f v)
    (a : EReal) : Convex ℝ (f ⁻¹' Set.Iic a) := by
  intro u hu v hv s t hs ht hst
  change f (s • u + t • v) ≤ a
  change f u ≤ a at hu
  change f v ≤ a at hv
  have hs_eq : s = 1 - t := by linarith
  have ht_one : t ≤ 1 := by linarith
  have hconv := hf u v t ht ht_one
  rw [← hs_eq] at hconv
  refine hconv.trans ?_
  calc
    (s : EReal) * f u + (t : EReal) * f v
        ≤ (s : EReal) * a + (t : EReal) * a := by
          exact add_le_add (mul_le_mul_of_nonneg_left hu (by exact_mod_cast hs))
            (mul_le_mul_of_nonneg_left hv (by exact_mod_cast ht))
    _ = ((s : EReal) + (t : EReal)) * a :=
      (EReal.right_distrib_of_nonneg (by exact_mod_cast hs) (by exact_mod_cast ht)).symm
    _ = ((s + t : ℝ) : EReal) * a := by norm_cast
    _ = a := by rw [hst]; simp

/-- Weak lower semicontinuity of a convex lower-semicontinuous real function. -/
theorem weak_lower_semicontinuous_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal)
    (hf_not_bot : ∀ u : H, f u ≠ ⊥)
    (hf_convex : ∀ (x y : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
      f ((1 - t) • x + t • y) ≤ ((1 - t : ℝ) : EReal) * f x + (t : EReal) * f y)
    (hf_lsc : LowerSemicontinuous f) (x : ℕ → H) (z : H)
    (hx : WeaklyConverges x z) : f z ≤ Filter.liminf (fun k => f (x k)) Filter.atTop := by
  have hxWeak : Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H z)) :=
    (weakConvergence_iff_forall_tendsto_inner_right x z).2 hx
  rw [Filter.le_liminf_iff]
  intro a haz
  let C : Set H := f ⁻¹' Set.Iic a
  have hC_closed : IsClosed C := by
    simpa [C] using hf_lsc.isClosed_preimage a
  have hC_convex : Convex ℝ C := by
    simpa [C] using convex_sublevel_of_ereal_convex f hf_convex a
  have hz_not_C : z ∉ C := by
    simpa [C] using (not_le_of_gt haz)
  have hC_weakClosed : IsClosed ((toWeakSpace ℝ H) '' C) :=
    (isClosed_iff_weak_image_isClosed_of_convex hC_convex).1 hC_closed
  have hz_not_image : toWeakSpace ℝ H z ∉ (toWeakSpace ℝ H) '' C := by
    rintro ⟨u, huC, hu_eq⟩
    exact hz_not_C ((toWeakSpace ℝ H).injective hu_eq ▸ huC)
  have hneigh : ((toWeakSpace ℝ H) '' C)ᶜ ∈ nhds (toWeakSpace ℝ H z) :=
    hC_weakClosed.isOpen_compl.mem_nhds hz_not_image
  have h_event_image : ∀ᶠ k in Filter.atTop, toWeakSpace ℝ H (x k) ∈
      ((toWeakSpace ℝ H) '' C)ᶜ := hxWeak hneigh
  filter_upwards [h_event_image] with k hk
  apply lt_of_not_ge
  intro hxk
  exact hk ⟨x k, hxk, rfl⟩

end AttouchRate
