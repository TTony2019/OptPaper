import Mathlib
import Foundation.Convex.StronglyConvex

/-! `strongConvex_support_at` is supplied canonically by
`Foundation.Convex.StronglyConvex` (support estimate for real-valued strongly
convex functions in Jensen form; proof helper for Theorem 1 of this paper). -/
recall strongConvex_support_at

namespace AttouchBalhagChbaniRiahi2022

def IsGradientAt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (g x : H) : Prop :=
  ∀ h : H, HasDerivAt (fun s : ℝ => f (x + s • h)) (inner ℝ g h) 0

/-- Polyak's exponential value decay for the critically damped strongly-convex flow. -/
theorem polyak_exponential_decay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x dx ddx grad : ℝ → H) (μ t0 : ℝ) (xstar : H)
    (hμ : 0 < μ)
    (hmin : ∀ y : H, f xstar ≤ f y)
    (hstrong : ∀ u v : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • u + b • v) ≤ a * f u + b * f v - μ / 2 * a * b * ‖u - v‖ ^ 2)
    (hgrad : ∀ t ≥ t0, HasFDerivAt f (innerSL ℝ (grad t)) (x t))
    (hdx : ∀ t ≥ t0, HasDerivAt x (dx t) t)
    (hddx : ∀ t ≥ t0, HasDerivAt dx (ddx t) t)
    (hode : ∀ t ≥ t0, ddx t + (2 * Real.sqrt μ) • dx t + grad t = 0) :
    ∃ C ≥ 0, ∀ t ≥ t0, f (x t) - sInf (Set.range f) ≤ C * Real.exp (-Real.sqrt μ * t) := by
  let a : ℝ := Real.sqrt μ
  let q : ℝ → H := fun t => x t - xstar
  let v : ℝ → H := dx
  let w : ℝ → H := fun t => a • q t + v t
  let g : ℝ → ℝ := fun t => f (x t) - f xstar
  let E : ℝ → ℝ := fun t => g t + (1 / 2 : ℝ) * ‖w t‖ ^ 2
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 hμ
  have ha_sq : a ^ 2 = μ := by
    dsimp [a]
    exact Real.sq_sqrt (le_of_lt hμ)
  have hg_nonneg : ∀ t, 0 ≤ g t := by
    intro t
    exact sub_nonneg.mpr (hmin (x t))
  have hE_nonneg : ∀ t, 0 ≤ E t := by
    intro t
    apply add_nonneg (hg_nonneg t)
    positivity
  have hsInf : sInf (Set.range f) = f xstar := by
    apply le_antisymm
    · exact csInf_le ⟨f xstar, fun z hz => by
        rcases hz with ⟨y, rfl⟩
        exact hmin y⟩ ⟨xstar, rfl⟩
    · apply le_csInf
      · exact ⟨f xstar, ⟨xstar, rfl⟩⟩
      · intro z hz
        rcases hz with ⟨y, rfl⟩
        exact hmin y
  have hfirst : ∀ t ≥ t0,
      g t + μ / 2 * ‖q t‖ ^ 2 ≤ inner ℝ (grad t) (q t) := by
    intro t ht
    simpa [g, q] using strongConvex_support_at f μ hstrong (x t) xstar (grad t) (hgrad t ht)
  have hE_deriv : ∀ t ≥ t0, HasDerivAt E
      (-a * (a * inner ℝ (q t) (v t) + ‖v t‖ ^ 2 + inner ℝ (q t) (grad t))) t := by
    intro t ht
    have hq : HasDerivAt q (v t) t := by
      simpa [q, v] using (hdx t ht).sub_const xstar
    have hddx_eq : ddx t = -(2 * a) • v t - grad t := by
      calc
        ddx t = -((2 * a) • v t + grad t) := by
          apply eq_neg_of_add_eq_zero_left
          simpa [a, v, add_assoc] using hode t ht
        _ = -(2 * a) • v t - grad t := by
          rw [neg_add_rev, neg_smul]
          abel
    have hw : HasDerivAt w (-a • v t - grad t) t := by
      have hw0 := (hq.const_smul a).add (hddx t ht)
      have hcoeff : a • v t + ddx t = -a • v t - grad t := by
        rw [hddx_eq]
        module
      rw [← hcoeff]
      simpa only [w, v] using hw0
    have hg : HasDerivAt g (inner ℝ (grad t) (v t)) t := by
      have hg0 := (hgrad t ht).comp t (hdx t ht).hasFDerivAt
      simpa [g, Function.comp_def, innerSL_apply_apply, v] using hg0.hasDerivAt.sub_const (f xstar)
    have hnorm := hw.norm_sq.const_mul (1 / 2 : ℝ)
    have hsum := hg.add hnorm
    convert hsum using 1
    all_goals simp [w, q, v, real_inner_comm]
    all_goals ring
    rw [← real_inner_self_eq_norm_sq]
    simp [inner_add_left, inner_sub_right,
      inner_smul_right, real_inner_comm]
    ring
  have hE_ineq : ∀ t ≥ t0, deriv E t + a * E t ≤ 0 := by
    intro t ht
    rw [(hE_deriv t ht).deriv]
    have hbracket : g t - inner ℝ (q t) (grad t) + μ / 2 * ‖q t‖ ^ 2 -
        (1 / 2 : ℝ) * ‖v t‖ ^ 2 ≤ 0 := by
      rw [real_inner_comm]
      nlinarith [hfirst t ht, sq_nonneg ‖v t‖]
    have hid :
        -a * (a * inner ℝ (q t) (v t) + ‖v t‖ ^ 2 + inner ℝ (q t) (grad t)) +
            a * E t =
          a * (g t - inner ℝ (q t) (grad t) + μ / 2 * ‖q t‖ ^ 2 -
            (1 / 2 : ℝ) * ‖v t‖ ^ 2) := by
      rw [show E t = g t + (1 / 2 : ℝ) * ‖a • q t + v t‖ ^ 2 by rfl]
      simp_rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right]
      simp [inner_smul_right, real_inner_comm, norm_smul, abs_of_pos ha]
      ring_nf
      rw [show a ^ 3 = a * μ by rw [show a ^ 3 = a * a ^ 2 by ring, ha_sq]]
      ring
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le hbracket
  let F : ℝ → ℝ := fun s => Real.exp (a * s) * E s
  have hF_deriv : ∀ s ≥ t0, HasDerivAt F
      (Real.exp (a * s) * (deriv E s + a * E s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (a * r))
        (Real.exp (a * s) * a) s := by
      convert (Real.hasDerivAt_exp (a * s)).comp s
        ((hasDerivAt_id (x := s)).const_mul a) using 1
      all_goals simp
    have hprod := hexp.mul (hE_deriv s hs)
    rw [(hE_deriv s hs).deriv]
    convert hprod using 1
    all_goals simp
    all_goals ring
  have hF_cont : ContinuousOn F (Set.Ici t0) := by
    intro s hs
    exact (hF_deriv s hs).continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (interior (Set.Ici t0)) := by
    intro s hs
    have hs' : t0 ≤ s := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hs)
    exact (hF_deriv s hs').differentiableAt.differentiableWithinAt
  have hF_nonpos : ∀ s ∈ interior (Set.Ici t0), deriv F s ≤ 0 := by
    intro s hs
    have hs' : t0 ≤ s := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hs)
    rw [(hF_deriv s hs').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hE_ineq s hs')
  have hF_anti : AntitoneOn F (Set.Ici t0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t0) hF_cont hF_diff hF_nonpos
  have hE_bound : ∀ t ≥ t0,
      E t ≤ E t0 * Real.exp (a * t0) * Real.exp (-a * t) := by
    intro t ht
    have hFt : F t ≤ F t0 := hF_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have hmul := mul_le_mul_of_nonneg_left hFt (Real.exp_pos (-a * t)).le
    have hexpid : Real.exp (-a * t) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    dsimp [F] at hmul
    calc
      E t = 1 * E t := by ring
      _ = (Real.exp (-a * t) * Real.exp (a * t)) * E t := by rw [hexpid]
      _ = Real.exp (-a * t) * (Real.exp (a * t) * E t) := by ring
      _ ≤ Real.exp (-a * t) * (Real.exp (a * t0) * E t0) := hmul
      _ = E t0 * Real.exp (a * t0) * Real.exp (-a * t) := by ring
  refine ⟨E t0 * Real.exp (a * t0),
    mul_nonneg (hE_nonneg t0) (Real.exp_pos _).le, ?_⟩
  intro t ht
  rw [hsInf]
  have hg_le_E : g t ≤ E t := by
    dsimp [E]
    linarith [sq_nonneg ‖w t‖]
  calc
    f (x t) - f xstar = g t := rfl
    _ ≤ E t := hg_le_E
    _ ≤ E t0 * Real.exp (a * t0) * Real.exp (-a * t) := hE_bound t ht
    _ = (E t0 * Real.exp (a * t0)) * Real.exp (-Real.sqrt μ * t) := by
      simp only [a]

end AttouchBalhagChbaniRiahi2022
