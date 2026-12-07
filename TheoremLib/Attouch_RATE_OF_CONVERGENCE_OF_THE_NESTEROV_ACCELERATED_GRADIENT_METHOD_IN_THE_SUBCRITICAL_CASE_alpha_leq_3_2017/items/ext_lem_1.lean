import Mathlib
import Foundation.SetValued.Basic
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_5
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.def_6

private theorem convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (Phi : H → ℝ) (gradPhi : H → H)
    (hconvex : ConvexOn ℝ Set.univ Phi)
    (hgrad : ∀ y : H, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y) {y z : H} :
    Phi y - Phi z ≤ inner ℝ (gradPhi y) (y - z) := by
  let f : ℝ → ℝ := fun s => Phi (y + s • (z - y))
  have hline : ConvexOn ℝ Set.univ f := by
    let ell : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
    have hline' : ConvexOn ℝ Set.univ (Phi ∘ ell) := by
      simpa [ell] using hconvex.comp_affineMap ell
    apply hline'.congr
    intro s _
    simp [f, ell, AffineMap.lineMap_apply_module', add_comm]
  have haffine : HasDerivAt (fun s : ℝ => y + s • (z - y)) (z - y) 0 := by
    convert (hasDerivAt_id (𝕜 := ℝ) 0).smul_const (z - y) |>.const_add y using 1 <;> simp
  have hderiv : HasDerivAt f (inner ℝ (gradPhi y) (z - y)) 0 := by
    have hy : HasFDerivAt Phi (innerSL ℝ (gradPhi y))
        (y + (0 : ℝ) • (z - y)) := by
      simpa using hgrad y
    simpa only [f, innerSL_apply_apply] using hy.comp_hasDerivAt 0 haffine
  have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    (by norm_num : (0 : ℝ) < 1) hderiv
  norm_num [slope, f] at hslope
  rw [show y - z = -(z - y) by module, inner_neg_right]
  linarith

/- The improper-integral step is independent of the Lyapunov calculation.
   Keeping it separate makes the latter usable with either parameter choice. -/
open ERealFunction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem phi_support (P : StructuredMinimizationProblem H) (x y : H) :
    P.Phi x + inner ℝ (P.gradPhi x) (y - x) ≤ P.Phi y := by
  have h := convex_gap_le_inner_gradient P.Phi P.gradPhi P.Phi_convex
    (fun u => (P.gradPhi_isGradient u).hasFDerivAt) (y := x) (z := y)
  rw [show x - y = -(y - x) by abel, inner_neg_right] at h
  linarith

private theorem phi_smooth_upper (P : StructuredMinimizationProblem H) (x d : H) :
    P.Phi (x + d) ≤ P.Phi x + inner ℝ (P.gradPhi x) d +
      P.lipschitz_constant / 2 * ‖d‖ ^ 2 := by
  let L := P.lipschitz_constant
  let f : ℝ → ℝ := fun t =>
    P.Phi (x + t • d) - t * inner ℝ (P.gradPhi x) d - L / 2 * t ^ 2 * ‖d‖ ^ 2
  let D : ℝ → ℝ := fun t =>
    inner ℝ (P.gradPhi (x + t • d) - P.gradPhi x) d - L * t * ‖d‖ ^ 2
  have hd (t : ℝ) : HasDerivAt f (D t) t := by
    have hline : HasDerivAt (fun u : ℝ => x + u • d) d t := by
      simpa using ((hasDerivAt_id (𝕜 := ℝ) t).smul_const d).const_add x
    have hp : HasDerivAt (fun u : ℝ => P.Phi (x + u • d))
        (inner ℝ (P.gradPhi (x + t • d)) d) t := by
      simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply] using
        (P.gradPhi_isGradient (x + t • d)).hasFDerivAt.comp_hasDerivAt t hline
    have hquad := (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2))
    have hlin := (hasDerivAt_id (𝕜 := ℝ) t).mul_const (inner ℝ (P.gradPhi x) d)
    have hh := (hp.sub hlin).sub hquad
    have hvalue : D t = (inner ℝ (P.gradPhi (x + t • d)) d -
        1 * inner ℝ (P.gradPhi x) d) - L / 2 * (↑(2 : ℕ) * t ^ (2 - 1 : ℕ)) * ‖d‖ ^ 2 := by
      dsimp [D]
      rw [inner_sub_left]
      rw [show t ^ (2 - 1 : ℕ) = t by norm_num]
      ring
    rw [hvalue]
    exact hh
  have hnonpos (t : ℝ) (ht : 0 ≤ t) : D t ≤ 0 := by
    have hlip := P.gradPhi_lipschitz.norm_sub_le (x + t • d) x
    have hnorm : ‖x + t • d - x‖ = t * ‖d‖ := by
      rw [show x + t • d - x = t • d by abel, norm_smul, Real.norm_of_nonneg ht]
    change ‖P.gradPhi (x + t • d) - P.gradPhi x‖ ≤ L * ‖x + t • d - x‖ at hlip
    rw [hnorm] at hlip
    have hc := (real_inner_le_norm (P.gradPhi (x + t • d) - P.gradPhi x) d).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg d))
    dsimp [D]
    nlinarith [hc]
  have ha : AntitoneOn f (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t).deriv]
      exact hnonpos t (interior_subset ht).1
  have := ha (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  simp [f] at this
  linarith

private theorem phi_cocoercive (P : StructuredMinimizationProblem H) (x y : H) :
    ‖P.gradPhi x - P.gradPhi y‖ ^ 2 ≤
      P.lipschitz_constant * inner ℝ (P.gradPhi x - P.gradPhi y) (x - y) := by
  let L := P.lipschitz_constant
  have hL : 0 < L := P.lipschitz_pos
  have haux (u v : H) :
      ‖P.gradPhi u - P.gradPhi v‖ ^ 2 / (2 * L) ≤
        P.Phi u - P.Phi v - inner ℝ (P.gradPhi v) (u - v) := by
    let e := P.gradPhi u - P.gradPhi v
    let d := (-L⁻¹) • e
    have h1 := phi_smooth_upper P u d
    have h2 := phi_support P v (u + d)
    rw [show u + d - v = (u - v) + d by abel, inner_add_right] at h2
    have hinner : inner ℝ (P.gradPhi u) d - inner ℝ (P.gradPhi v) d =
        -L⁻¹ * ‖e‖ ^ 2 := by
      rw [← inner_sub_left]
      change inner ℝ e ((-L⁻¹) • e) = _
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖d‖ = L⁻¹ * ‖e‖ := by
      rw [show d = (-L⁻¹) • e by rfl, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr hL.le)]
    change _ ≤ P.Phi u + _ + L / 2 * ‖d‖ ^ 2 at h1
    rw [hnorm] at h1
    have halg : -L⁻¹ * ‖e‖ ^ 2 + L / 2 * (L⁻¹ * ‖e‖) ^ 2 =
        -(‖e‖ ^ 2 / (2 * L)) := by field_simp <;> ring
    change ‖e‖ ^ 2 / (2 * L) ≤ _
    linarith
  have hx := haux x y
  have hy := haux y x
  rw [norm_sub_rev (P.gradPhi y) (P.gradPhi x),
    show y - x = -(x - y) by abel, inner_neg_right] at hy
  change _ ≤ L * inner ℝ (P.gradPhi x - P.gradPhi y) (x - y)
  rw [mul_comm L]
  apply (div_le_iff₀ hL).mp
  rw [inner_sub_left]
  have hdiv : ‖P.gradPhi x - P.gradPhi y‖ ^ 2 / L =
      2 * (‖P.gradPhi x - P.gradPhi y‖ ^ 2 / (2 * L)) := by ring
  rw [hdiv]
  linarith

private theorem proximal_subgradient (P : StructuredMinimizationProblem H) (s : ℝ)
    (hs : 0 < s) (v : H) :
    s⁻¹ • (v - ifbProximalPoint P s hs v) ∈
      subdifferential P.Psi (ifbProximalPoint P s hs v) := by
  have h := ifbProximalPoint_mem P s hs v
  rw [proximalMap_eq_resolvent, SetValuedOperator.mem_resolvent_smul_iff] at h
  rcases h with ⟨a, ha, heq⟩
  change ifbProximalPoint P s hs v + s • a = v at heq
  have hdiff : v - ifbProximalPoint P s hs v = s • a := by
    calc
      _ = (ifbProximalPoint P s hs v + s • a) - ifbProximalPoint P s hs v :=
        congrArg (fun w => w - ifbProximalPoint P s hs v) heq.symm
      _ = _ := by abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  exact ha

private theorem psi_finite_of_subgradient (P : StructuredMinimizationProblem H) {z a : H}
    (ha : a ∈ subdifferential P.Psi z) : P.Psi z ≠ ⊤ := by
  obtain ⟨u, hu⟩ := P.Psi_proper.2
  intro hz
  have hh := (mem_subdifferential_iff P.Psi z a).mp ha u
  change (inner ℝ (u - z) a : EReal) + P.Psi z ≤ P.Psi u at hh
  rw [hz, EReal.coe_add_top] at hh
  exact ((ERealFunction.mem_dom_iff P.Psi u).mp hu).ne (top_unique hh)

private theorem proximal_nonexpansive (P : StructuredMinimizationProblem H) (s : ℝ)
    (hs : 0 < s) (u v : H) :
    ‖ifbProximalPoint P s hs u - ifbProximalPoint P s hs v‖ ≤ ‖u - v‖ := by
  let a := ifbProximalPoint P s hs u
  let b := ifbProximalPoint P s hs v
  have hm := isMonotone_subdifferential P.Psi P.Psi_proper
    _ (proximal_subgradient P s hs u) _ (proximal_subgradient P s hs v)
  change 0 ≤ inner ℝ (s⁻¹ • (u - a) - s⁻¹ • (v - b)) (a - b) at hm
  rw [← smul_sub, real_inner_smul_left] at hm
  have hinner := nonneg_of_mul_nonneg_right hm (inv_pos.mpr hs)
  rw [show u - a - (v - b) = (u - v) - (a - b) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq] at hinner
  have hc := real_inner_le_norm (u - v) (a - b)
  change ‖a - b‖ ≤ ‖u - v‖
  by_contra! h
  have ha : 0 < ‖a - b‖ := (norm_nonneg (u - v)).trans_lt h
  nlinarith [mul_pos (sub_pos.mpr h) ha]

private theorem forward_step_nonexpansive (P : StructuredMinimizationProblem H)
    {s : ℝ} (hs : 0 < s) (hstep : P.lipschitz_constant * s ≤ 1) (u v : H) :
    ‖(u - s • P.gradPhi u) - (v - s • P.gradPhi v)‖ ≤ ‖u - v‖ := by
  let e := P.gradPhi u - P.gradPhi v
  have hc := phi_cocoercive P u v
  change ‖e‖ ^ 2 ≤ P.lipschitz_constant * inner ℝ e (u - v) at hc
  have hI : 0 ≤ inner ℝ e (u - v) := by
    exact nonneg_of_mul_nonneg_right ((sq_nonneg ‖e‖).trans hc) P.lipschitz_pos
  have hsquare : s ^ 2 * ‖e‖ ^ 2 ≤ s * inner ℝ e (u - v) := by
    have h1 := mul_le_mul_of_nonneg_left hc (sq_nonneg s)
    have h2 := mul_le_mul_of_nonneg_right hstep (mul_nonneg hs.le hI)
    nlinarith
  rw [show u - s • P.gradPhi u - (v - s • P.gradPhi v) = (u - v) - s • e by
    dsimp [e]; module]
  have hh := norm_sub_sq_real (u - v) (s • e)
  rw [real_inner_smul_right, real_inner_comm e (u - v), norm_smul,
    Real.norm_of_nonneg hs.le] at hh
  have hsq : ‖u - v - s • e‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    nlinarith [mul_nonneg hs.le hI]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hsq

/-- Forward-backward descent, monotonicity and zero/minimizer characterization. -/
theorem forward_backward_descent_rule (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : StructuredMinimizationProblem H) {alpha s : ℝ} (hyp : IFBHypothesis H P alpha s) :
    let G := forwardBackwardOperator P s hyp.step_pos
    (∀ x y, P.objective (y - s • G y) ≤ P.objective x +
      ((inner ℝ (G y) (y - x) - (s / 2) * ‖G y‖ ^ 2 : ℝ) : EReal)) ∧
    (∀ u v, 0 ≤ inner ℝ (G u - G v) (u - v)) ∧
    (∀ z, z ∈ hyp.minimizers ↔ G z = 0) := by
  let G := forwardBackwardOperator P s hyp.step_pos
  let T := fun y => ifbProximalPoint P s hyp.step_pos (y - s • P.gradPhi y)
  have hs := hyp.step_pos
  have hstep : P.lipschitz_constant * s ≤ 1 := by
    have hh := (le_div_iff₀ P.lipschitz_pos).mp hyp.step_le
    simpa [mul_comm] using hh
  have hres (y : H) : s • G y = y - T y := by
    simp [G, T, forwardBackwardOperator, smul_smul, hs.ne']
  have hT (y : H) : T y = y - s • G y := by rw [hres]; abel
  have hsub (y : H) : G y - P.gradPhi y ∈ subdifferential P.Psi (T y) := by
    have h := proximal_subgradient P s hs (y - s • P.gradPhi y)
    change s⁻¹ • (y - s • P.gradPhi y - T y) ∈ _ at h
    rw [show y - s • P.gradPhi y - T y = (y - T y) - s • P.gradPhi y by abel,
      smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h
    exact h
  have hfinite (y : H) := psi_finite_of_subgradient P (hsub y)
  have hobj (x : H) (hx : P.Psi x ≠ ⊤) :
      P.objective x = ((P.Phi x + (P.Psi x).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal hx (P.Psi_proper.1 x)]
    rfl
  have hobjTop (x : H) (hx : P.Psi x = ⊤) : P.objective x = ⊤ := by
    simp [StructuredMinimizationProblem.objective, hx]
  have hdescent (x y : H) :
      P.objective (T y) ≤ P.objective x +
        ((inner ℝ (G y) (y - x) - s / 2 * ‖G y‖ ^ 2 : ℝ) : EReal) := by
    by_cases hx : P.Psi x = ⊤
    · rw [hobjTop x hx, EReal.top_add_coe]
      exact le_top
    rw [hobj (T y) (hfinite y), hobj x hx, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hp := (mem_subdifferential_iff P.Psi (T y) _).mp (hsub y) x
    change (inner ℝ (x - T y) (G y - P.gradPhi y) : EReal) + P.Psi (T y) ≤ P.Psi x at hp
    rw [← EReal.coe_toReal (hfinite y) (P.Psi_proper.1 (T y)),
      ← EReal.coe_toReal hx (P.Psi_proper.1 x), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hp
    have hu := phi_smooth_upper P y (T y - y)
    rw [show y + (T y - y) = T y by abel] at hu
    have hl := phi_support P y x
    have hi : inner ℝ (x - T y) (G y - P.gradPhi y) =
        inner ℝ (G y) (x - y) + s * ‖G y‖ ^ 2 -
          inner ℝ (P.gradPhi y) (x - y) - s * inner ℝ (P.gradPhi y) (G y) := by
      rw [hT, show x - (y - s • G y) = (x - y) + s • G y by abel,
        inner_add_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm (G y) (x - y), real_inner_comm (P.gradPhi y) (x - y),
        real_inner_comm (P.gradPhi y) (G y)]
      ring
    rw [hi] at hp
    rw [show T y - y = -(s • G y) by rw [hT]; abel, inner_neg_right,
      real_inner_smul_right, norm_neg, norm_smul, Real.norm_of_nonneg hs.le] at hu
    rw [show y - x = -(x - y) by abel, inner_neg_right]
    have hquad := mul_nonneg (sub_nonneg.mpr hstep)
      (mul_nonneg hs.le (sq_nonneg ‖G y‖))
    nlinarith
  refine ⟨fun x y => by rw [← hT]; exact hdescent x y, ?_, ?_⟩
  · intro u v
    have hne := (proximal_nonexpansive P s hs _ _).trans
      (forward_step_nonexpansive P hs hstep u v)
    change ‖T u - T v‖ ≤ ‖u - v‖ at hne
    have hc := (real_inner_le_norm (T u - T v) (u - v)).trans
      (mul_le_mul_of_nonneg_right hne (norm_nonneg (u - v)))
    have hid : s • (G u - G v) = (u - v) - (T u - T v) := by
      rw [smul_sub, hres, hres]; abel
    have hi : 0 ≤ inner ℝ (s • (G u - G v)) (u - v) := by
      rw [hid, inner_sub_left, real_inner_self_eq_norm_sq]
      nlinarith
    rw [real_inner_smul_left] at hi
    exact nonneg_of_mul_nonneg_right hi hs
  · intro z
    constructor
    · intro hz
      have hzobj := (hyp.minimizer_spec z).mp hz
      have hzfin : P.Psi z ≠ ⊤ := by
        intro ht
        obtain ⟨u, hu⟩ := P.Psi_proper.2
        have hu' := ((ERealFunction.mem_dom_iff P.Psi u).mp hu).ne
        have h := hyp.objective_inf_le u
        rw [← hzobj, hobjTop z ht, hobj u hu'] at h
        exact (EReal.coe_ne_top _) (top_unique h)
      have h := (hyp.objective_inf_le (T z)).trans (hdescent z z)
      rw [← hzobj, hobj z hzfin, ← EReal.coe_add, EReal.coe_le_coe_iff,
        sub_self, inner_zero_right] at h
      have hz0 : ‖G z‖ = 0 := by
        by_contra hn
        have hn' := lt_of_le_of_ne (norm_nonneg (G z)) (Ne.symm hn)
        nlinarith [mul_pos (show 0 < s / 2 by positivity) (sq_pos_of_pos hn')]
      exact norm_eq_zero.mp hz0
    · intro hz
      change G z = 0 at hz
      apply (hyp.minimizer_spec z).mpr
      apply le_antisymm _ (hyp.objective_inf_le z)
      obtain ⟨u, hu⟩ := hyp.minimizers_nonempty
      have hh := hdescent u z
      rw [hT, hz, smul_zero, sub_zero] at hh
      simpa [(hyp.minimizer_spec u).mp hu, hz] using hh