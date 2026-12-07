import Mathlib
import Foundation.SetValued.Basic
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.ProximalOperator
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_def_3

open ERealFunction
open scoped InnerProductSpace

namespace AttouchRate

/-- The proximal map of a proper lower-semicontinuous convex function at step `s`. -/
structure ProximalMapping {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (s : ℝ) where
  prox : H → H
  s_pos : 0 < s
  proper : ERealFunction.IsProper f
  lower_semicontinuous : LowerSemicontinuous f
  convex : ∀ (x y : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
    f ((1 - t) • x + t • y) ≤ ((1 - t : ℝ) : EReal) * f x + (t : EReal) * f y
  optimality : ∀ u, s⁻¹ • (u - prox u) ∈ subdifferential f (prox u)
  unique : ∀ u x, s⁻¹ • (u - x) ∈ subdifferential f x → x = prox u

private theorem proximal_scale_comparison {s : ℝ} (hs : 0 < s)
    (a b : EReal) (c d : ℝ) :
    a + (c : EReal) ≤ b + (d : EReal) ↔
      (s : EReal) * a + ((s * c : ℝ) : EReal) ≤
        (s : EReal) * b + ((s * d : ℝ) : EReal) := by
  have hsE := EReal.coe_pos.mpr hs
  rw [EReal.coe_mul, EReal.coe_mul,
    ← EReal.left_distrib_of_nonneg_of_ne_top hsE.le (EReal.coe_ne_top s),
    ← EReal.left_distrib_of_nonneg_of_ne_top hsE.le (EReal.coe_ne_top s)]
  refine ⟨fun h => mul_le_mul_of_nonneg_left h hsE.le, ?_⟩
  intro h
  have hinv := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hs.le))
  simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hs.ne', EReal.coe_one, one_mul]
    using hinv

namespace ProximalMapping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {s : ℝ}

omit [InnerProductSpace ℝ H] in
private theorem scaled_proper (hs : 0 < s) (hf : IsProper f) :
    IsProper (fun y => (s : EReal) * f y) := by
  refine ⟨?_, ?_⟩
  · intro y
    exact (EReal.mul_ne_bot _ _).2
      ⟨Or.inl (EReal.coe_ne_bot s), Or.inr (hf.1 y), Or.inl (EReal.coe_ne_top s),
        Or.inl (EReal.coe_nonneg.mpr hs.le)⟩
  · obtain ⟨y, hy⟩ := hf.2
    refine ⟨y, ?_⟩
    change (s : EReal) * f y < ⊤
    refine lt_top_iff_ne_top.mpr ((EReal.mul_ne_top _ _).2 ?_)
    exact ⟨Or.inl (EReal.coe_ne_bot s), Or.inl (EReal.coe_nonneg.mpr hs.le),
      Or.inl (EReal.coe_ne_top s), Or.inr (ne_of_lt ((mem_dom_iff f y).1 hy))⟩

private theorem isMinOn_iff_unit_prox (hs : 0 < s) (hf : IsProper f) (u x : H) :
    IsMinOn (fun y => f y + (moreauQuadraticKernel ⟨s, hs⟩ (y - u) : EReal)) Set.univ x ↔
      IsProxPoint (properIoi _ (scaled_proper hs hf)) u x := by
  rw [IsProxPoint, proximalPoints, mem_argmin_iff, isMinOn_univ_iff, isMinOn_univ_iff]
  have hquad (y : H) :
      s * (1 / (2 * s) * ‖y - u‖ ^ 2) = (1 / 2 : ℝ) * ‖u - y‖ ^ 2 := by
    rw [norm_sub_rev y u]
    field_simp [hs.ne']
    <;> ring
  refine forall_congr' fun y => ?_
  have h := proximal_scale_comparison hs (f x) (f y)
    (1 / (2 * s) * ‖x - u‖ ^ 2) (1 / (2 * s) * ‖y - u‖ ^ 2)
  rw [hquad x, hquad y] at h
  simpa only [moreauQuadraticKernel_apply, proximalObjective, properIoi_apply] using h

/-- Global minimization of the proximal objective is equivalent to the resolvent inclusion. -/
theorem isMinOn_iff_mem_subdifferential (hs : 0 < s) (hf : IsProper f)
    (hconv : ∀ ⦃y z : H⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ 1 →
      f (a • y + (1 - a) • z) ≤ (a : EReal) * f y + (1 - a : EReal) * f z)
    (u x : H) :
    IsMinOn (fun y => f y + ((1 / (2 * s) * ‖y - u‖ ^ 2 : ℝ) : EReal)) Set.univ x ↔
      s⁻¹ • (u - x) ∈ subdifferential f x := by
  let g := properIoi _ (scaled_proper hs hf)
  have hg : ERealFunction.ConvexOn g (effectiveDomain g) := by
    refine ⟨(scaled_proper hs hf).2, fun _ hy => hy, ?_⟩
    intro y hy z hz a ha0 ha1
    change (s : EReal) * f (a • y + (1 - a) • z) ≤
      (a : EReal) * ((s : EReal) * f y) + ((1 - a : ℝ) : EReal) * ((s : EReal) * f z)
    have hsE := EReal.coe_nonneg.mpr hs.le
    calc
      _ ≤ (s : EReal) * ((a : EReal) * f y + ((1 - a : ℝ) : EReal) * f z) :=
        mul_le_mul_of_nonneg_left (hconv ha0.le ha1.le) hsE
      _ = _ := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top hsE (EReal.coe_ne_top s)]
        congr 1 <;> ac_rfl
  have hmin := isMinOn_iff_unit_prox hs hf u x
  simp only [moreauQuadraticKernel_apply] at hmin
  rw [hmin, isProxPoint_iff_forall_inner_add_le g hg,
    mem_subdifferential_iff]
  refine forall_congr' fun y => ?_
  have hinner : s * ⟪y - x, s⁻¹ • (u - x)⟫_ℝ = ⟪y - x, u - x⟫_ℝ := by
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  change ((⟪y - x, u - x⟫_ℝ : EReal) + (s : EReal) * f x ≤ (s : EReal) * f y) ↔
    ((⟪y - x, s⁻¹ • (u - x)⟫_ℝ : EReal) + f x ≤ f y)
  simpa only [mul_zero, EReal.coe_zero, add_zero, zero_add, add_comm, hinner] using
    (proximal_scale_comparison hs (f x) (f y) ⟪y - x, s⁻¹ • (u - x)⟫_ℝ 0).symm

/-- The proximal objective has a unique minimizer at each input in a real Hilbert space. -/
theorem existsUnique_minimizer [CompleteSpace H] (hs : 0 < s) (hf : IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : ∀ ⦃y z : H⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ 1 →
      f (a • y + (1 - a) • z) ≤ (a : EReal) * f y + (1 - a : EReal) * f z)
    (u : H) :
    ∃! x, IsMinOn (fun y => f y + ((1 / (2 * s) * ‖y - u‖ ^ 2 : ℝ) : EReal))
      Set.univ x := by
  have hg := properIoi_mem_gammaZero_of_mem_gamma (scaled_proper hs hf)
    (const_mul_mem_gamma_of_nonneg (mem_gamma_iff f |>.2 ⟨hconv, hlsc⟩) hs.le)
  obtain ⟨x, hx, hunique⟩ := hasUniqueProxPoint_of_mem_gammaZero hg u
  have hmin (y : H) := isMinOn_iff_unit_prox hs hf u y
  simp only [moreauQuadraticKernel_apply] at hmin
  exact ⟨x, (hmin x).2 hx, fun y hy => hunique y ((hmin y).1 hy)⟩

/-- Construct the proximal mapping from the function and step-size hypotheses. -/
noncomputable def ofProper [CompleteSpace H] (hs : 0 < s) (hf : IsProper f)
    (hlsc : LowerSemicontinuous f)
    (hconv : ∀ ⦃x y : H⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ 1 →
      f (a • x + (1 - a) • y) ≤ (a : EReal) * f x + (1 - a : EReal) * f y) :
    ProximalMapping f s := by
  classical
  let h := existsUnique_minimizer hs hf hlsc hconv
  refine
    { prox := fun u => (h u).choose
      s_pos := hs
      proper := hf
      lower_semicontinuous := hlsc
      convex := ?_
      optimality := fun u =>
        (isMinOn_iff_mem_subdifferential hs hf hconv u _).1 (h u).choose_spec.1
      unique := fun u x hx =>
        (h u).choose_spec.2 x ((isMinOn_iff_mem_subdifferential hs hf hconv u x).2 hx) }
  intro x y t ht0 ht1
  simpa only [add_comm] using hconv (x := y) (y := x) ht0 ht1

end ProximalMapping

end AttouchRate
