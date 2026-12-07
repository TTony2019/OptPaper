import Mathlib
import Foundation.Hilbert.WeakConvergence
import Foundation.Projection.BestApproximation
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_6
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

/- EXTERNAL DEPENDENCY: Baillon weak-not-strong semigroup example
   Source: J. B. Baillon, J. Funct. Anal. 28 (1978), pp. 369--376.
-/
namespace Guler1991

open Filter MeasureTheory
open scoped BigOperators Topology

local notation "SequenceHilbertSpace" => lp (fun _ : ℕ ↦ ℝ) 2

/-- Gaussian overlaps and cubic exponential heights give a supporting
inequality at the landing parameter of an alternating-projection step. -/
private lemma gaussian_support (s w β d : ℝ) (hs : 2 ≤ s) (hw : 2 ≤ w)
    (hβ : 0 ≤ β) (hd : d ≤ 1) (hstep : d = β * (3 * w ^ 2)) :
    Real.exp (-d * (s - w)) ≤
      1 - β + β * Real.exp ((s - w) ^ 2 / 2 - s ^ 3 + w ^ 3) := by
  let B (x : ℝ) := 3 * x ^ 2 + w - x
  let E (x : ℝ) := (x - w) ^ 2 / 2 - x ^ 3 + w ^ 3
  let R (x : ℝ) := B x * Real.exp (E x + d * (x - w))
  let F (x : ℝ) := 1 - β + β * Real.exp (E x) - Real.exp (-d * (x - w))
  have hB (x : ℝ) : HasDerivAt B (6 * x - 1) x := by
    unfold B
    convert (((hasDerivAt_id x).pow 2).const_mul 3 |>.add_const w).sub
      (hasDerivAt_id x) using 1 <;> simp <;> ring
  have hE (x : ℝ) : HasDerivAt E (-B x) x := by
    unfold E B
    convert (((((hasDerivAt_id x).sub_const w).pow 2).div_const 2).sub
      ((hasDerivAt_id x).pow 3)).add_const (w ^ 3) using 1 <;> simp <;> ring
  have hR (x : ℝ) : HasDerivAt R
      ((6 * x - 1 + B x * (d - B x)) * Real.exp (E x + d * (x - w))) x := by
    unfold R
    convert (hB x).mul (((hE x).add (((hasDerivAt_id x).sub_const w).const_mul d)).exp)
      using 1 <;> simp <;> ring
  have hF (x : ℝ) : HasDerivAt F
      ((d - β * R x) * Real.exp (-d * (x - w))) x := by
    have he : Real.exp (E x + d * (x - w)) * Real.exp (-d * (x - w)) =
        Real.exp (E x) := by rw [← Real.exp_add]; congr 1; ring
    unfold F
    convert (((hE x).exp.const_mul β).const_add (1 - β)).sub
      ((((hasDerivAt_id x).sub_const w).const_mul (-d)).exp) using 1
    simp only [R, id_eq, mul_one]
    calc
      _ = d * Real.exp (-d * (x - w)) -
          β * B x * (Real.exp (E x + d * (x - w)) * Real.exp (-d * (x - w))) := by ring
      _ = _ := by rw [he]; ring
  have hRanti : AntitoneOn R (Set.Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun x _ ↦ (hR x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hR x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 2 ≤ x := interior_subset hx
    rw [(hR x).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hBx : 2 * x ≤ B x := by
      dsimp [B]
      nlinarith [sq_nonneg (x - 2)]
    have hprod : (2 * x) * (2 * x - 1) ≤ B x * (B x - d) :=
      mul_le_mul hBx (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg (x - 2)]
  have hRw : R w = 3 * w ^ 2 := by simp [R, E, B]
  have hFw : F w = 0 := by simp [F, E]
  have hFleft : AntitoneOn F (Set.Icc 2 w) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ ↦ (hF x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : x ∈ Set.Icc 2 w := interior_subset hx
    have h := hRanti hx'.1 hw hx'.2
    rw [(hF x).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    rw [hstep, ← hRw]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left h hβ)
  have hFright : MonotoneOn F (Set.Ici w) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ ↦ (hF x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : w ≤ x := interior_subset hx
    have h := hRanti hw (hw.trans hx') hx'
    rw [(hF x).deriv]
    apply mul_nonneg _ (Real.exp_pos _).le
    rw [hstep, ← hRw]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hβ)
  apply sub_nonneg.mp
  change 0 ≤ F s
  rw [← hFw]
  rcases le_total s w with h | h
  · exact hFleft ⟨hs, h⟩ ⟨hw, le_rfl⟩ h
  · exact hFright (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

private noncomputable def gaussianHeight (t : ℝ) : ℝ := Real.exp (-t ^ 3)

private noncomputable def gaussianStep (t : ℝ) : ℝ :=
  gaussianHeight t ^ 2 / (1 + gaussianHeight t ^ 2) * (3 * t ^ 2)

private noncomputable def gaussianRatio (v w : ℝ) : ℝ :=
  Real.exp (-(w - v) ^ 2 / 2) / (1 + gaussianHeight w ^ 2)

private lemma gaussianHeight_le_one {t : ℝ} (ht : 0 ≤ t) : gaussianHeight t ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg ht _))

private lemma gaussianStep_bounds {t : ℝ} (ht : 4 ≤ t) :
    0 < gaussianStep t ∧ gaussianStep t ≤ 1 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have hh : 0 < gaussianHeight t := Real.exp_pos _
  have hpoly : 3 * t ^ 4 ≤ Real.exp (2 * t ^ 3) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * t ^ 3 by positivity)
    have h₁ : 3 * t ^ 4 ≤ 2 * t ^ 6 := by
      have h₂ : 3 ≤ 2 * t ^ 2 := by nlinarith [sq_nonneg (t - 4)]
      nlinarith only [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ t ^ 4 by positivity)]
    linarith only [h, h₁, show 0 ≤ 2 * t ^ 3 by positivity]
  have hpow : gaussianHeight t ^ 2 = (Real.exp (2 * t ^ 3))⁻¹ := by
    unfold gaussianHeight
    rw [sq, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have hb : (gaussianHeight t ^ 2) * (3 * t ^ 4) ≤ 1 := by
    rw [hpow]
    calc
      _ ≤ (Real.exp (2 * t ^ 3))⁻¹ * Real.exp (2 * t ^ 3) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 1 := inv_mul_cancel₀ (Real.exp_pos _).ne'
  refine ⟨by unfold gaussianStep; positivity, ?_⟩
  rw [le_div_iff₀ (by positivity : 0 < t ^ 2)]
  unfold gaussianStep
  calc
    _ = (gaussianHeight t ^ 2 * (3 * t ^ 4)) / (1 + gaussianHeight t ^ 2) := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (hb.trans (le_add_of_nonneg_right (sq_nonneg _)))

/-- Choose landing parameters by solving the implicit scalar step equation.
The reciprocal parameters telescope to bound the total loss of radius. -/
private lemma gaussian_parameters :
    ∃ t : ℕ → ℝ, (∀ n, 4 ≤ t n) ∧
      (∀ n, t (n + 1) - t n = gaussianStep (t (n + 1))) ∧
      (∀ n, (∑ j ∈ Finset.range n, (1 - gaussianRatio (t j) (t (j + 1)))) ≤ 1 / 2) := by
  classical
  let g (t : ℝ) := t - gaussianStep t
  have hg : ContinuousOn g (Set.Ici 4) := by
    apply Continuous.continuousOn
    unfold g gaussianStep gaussianHeight
    exact continuous_id.sub
      (((Continuous.pow (Real.continuous_exp.comp (by fun_prop)) 2).div
        (by fun_prop) (fun _ ↦ by positivity)).mul (by fun_prop))
  have hstepOne (w : ℝ) (hw : 4 ≤ w) : gaussianStep w ≤ 1 := by
    have hwpos : 0 < w := by linarith
    apply (gaussianStep_bounds hw).2.trans
    rw [div_le_iff₀ (pow_pos hwpos 2)]
    nlinarith [sq_nonneg (w - 4)]
  have hex (v : Set.Ici (4 : ℝ)) : ∃ w : Set.Ici (4 : ℝ), g w = v := by
    have hinterval : (v : ℝ) ≤ (v : ℝ) + 1 := by linarith
    have hlo : g v ≤ v := sub_le_self _ (gaussianStep_bounds v.property).1.le
    have hhi : (v : ℝ) ≤ g ((v : ℝ) + 1) := by
      have hv : 4 ≤ (v : ℝ) := v.property
      have hvnext : 4 ≤ (v : ℝ) + 1 := by linarith
      dsimp [g]
      linarith [hstepOne ((v : ℝ) + 1) hvnext]
    obtain ⟨w, hw, heq⟩ := intermediate_value_Icc hinterval
      (hg.mono (fun _ hx ↦ v.property.trans hx.1)) ⟨hlo, hhi⟩
    exact ⟨⟨w, v.property.trans hw.1⟩, heq⟩
  choose next hnext using hex
  let u : ℕ → Set.Ici (4 : ℝ) := Nat.rec ⟨4, Set.mem_Ici.mpr le_rfl⟩ fun _ v ↦ next v
  let t (n : ℕ) : ℝ := (u n).val
  have ht (n : ℕ) : 4 ≤ t n := (u n).property
  have hstep (n : ℕ) : t (n + 1) - t n = gaussianStep (t (n + 1)) := by
    have hn := hnext (u n)
    change t (n + 1) - gaussianStep (t (n + 1)) = t n at hn
    linarith
  refine ⟨t, ht, hstep, ?_⟩
  have hloss (j : ℕ) :
      1 - gaussianRatio (t j) (t (j + 1)) ≤ 2 * (1 / t j - 1 / t (j + 1)) := by
    let v := t j
    let w := t (j + 1)
    let d := w - v
    have hv : 0 < v := by dsimp [v]; linarith [ht j]
    have hw : 0 < w := by dsimp [w]; linarith [ht (j + 1)]
    have hd : d = gaussianStep w := hstep j
    have hb := gaussianStep_bounds (ht (j + 1))
    have hd0 : 0 ≤ d := (hd ▸ hb.1).le
    have hdle : d ≤ 1 / w ^ 2 := hd ▸ hb.2
    have hh : gaussianHeight w ^ 2 ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (gaussianHeight_le_one hw.le)
    have hh' : gaussianHeight w ^ 2 ≤ d / w ^ 2 := by
      rw [le_div_iff₀ (by positivity), hd]
      unfold gaussianStep
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left (show 1 + gaussianHeight w ^ 2 ≤ 3 by linarith)
        (show 0 ≤ gaussianHeight w ^ 2 * w ^ 2 by positivity)
      nlinarith only [h]
    have hdsq : d ^ 2 / 2 ≤ d / w ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hdle hd0
      nlinarith only [h, sq_nonneg d, show d * (1 / w ^ 2) = d / w ^ 2 by ring]
    have hratio : 1 - gaussianRatio v w ≤ gaussianHeight w ^ 2 + d ^ 2 / 2 := by
      unfold gaussianRatio
      have h := Real.add_one_le_exp (-(w - v) ^ 2 / 2)
      have hpos : 0 < 1 + gaussianHeight w ^ 2 := by positivity
      have hh0 : 0 ≤ gaussianHeight w ^ 2 := sq_nonneg _
      have hx : 1 - (gaussianHeight w ^ 2 + d ^ 2 / 2) ≤
          Real.exp (-(w - v) ^ 2 / 2) / (1 + gaussianHeight w ^ 2) := by
        rw [le_div_iff₀ hpos]
        change -d ^ 2 / 2 + 1 ≤ Real.exp (-(w - v) ^ 2 / 2) at h
        nlinarith only [h, sq_nonneg (gaussianHeight w ^ 2),
          mul_nonneg hh0 (sq_nonneg d)]
      linarith only [hx]
    have htel : d / w ^ 2 ≤ 1 / v - 1 / w := by
      have hden : v * w ≤ w ^ 2 := by
        have := mul_le_mul_of_nonneg_right (show v ≤ w by dsimp [d] at hd0; linarith) hw.le
        nlinarith only [this]
      have heq : 1 / v - 1 / w = d / (v * w) := by
        dsimp [d]
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_left hd0 (mul_pos hv hw) hden
    change 1 - gaussianRatio v w ≤ 2 * (1 / v - 1 / w)
    linarith only [hratio, hh', hdsq, htel]
  have hsum (n : ℕ) :
      (∑ j ∈ Finset.range n, (1 - gaussianRatio (t j) (t (j + 1)))) ≤
        2 * (1 / t 0 - 1 / t n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hloss n]
  intro n
  calc
    _ ≤ 2 * (1 / t 0 - 1 / t n) := hsum n
    _ ≤ 1 / 2 := by
      have hn : 0 ≤ 1 / t n := by
        have := ht n
        positivity
      change 2 * (1 / 4 - 1 / t n) ≤ 1 / 2
      linarith

private noncomputable def gaussianCoord (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => Real.exp (-t ^ 2 / 2) * t ^ i / Real.sqrt (i.factorial : ℝ)

private lemma gaussianCoord_mul (s t : ℝ) (i : ℕ) :
    gaussianCoord s (i + 1) * gaussianCoord t (i + 1) =
      Real.exp (-s ^ 2 / 2 - t ^ 2 / 2) * ((s * t) ^ i / (i.factorial : ℝ)) := by
  have hfac : 0 ≤ (i.factorial : ℝ) := by positivity
  have hex : Real.exp (-s ^ 2 / 2 - t ^ 2 / 2) =
      Real.exp (-s ^ 2 / 2) * Real.exp (-t ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [gaussianCoord, div_mul_div_comm, mul_pow, hex,
    Real.mul_self_sqrt hfac]
  ring

private lemma gaussianCoord_summable (s t : ℝ) :
    Summable (fun i ↦ gaussianCoord s i * gaussianCoord t i) := by
  apply (summable_nat_add_iff 1).mp
  simp only [gaussianCoord_mul]
  exact (Real.summable_pow_div_factorial (s * t)).mul_left _

private noncomputable def gaussianFeature (t : ℝ) : SequenceHilbertSpace :=
  ⟨gaussianCoord t, memℓp_gen (by
    have h := gaussianCoord_summable t t
    convert h using 1
    ext i
    simp [Real.norm_eq_abs, Real.rpow_natCast, sq_abs, pow_two])⟩

private lemma gaussianFeature_inner (s t : ℝ) :
    inner ℝ (gaussianFeature s) (gaussianFeature t) = Real.exp (-(s - t) ^ 2 / 2) := by
  rw [lp.inner_eq_tsum]
  change (∑' i : ℕ, gaussianCoord t i * gaussianCoord s i) = _
  rw [(gaussianCoord_summable t s).tsum_eq_zero_add]
  rw [show gaussianCoord t 0 = 0 from rfl, show gaussianCoord s 0 = 0 from rfl,
    mul_zero, zero_add]
  simp only [gaussianCoord_mul, tsum_mul_left]
  have hex : (∑' i : ℕ, (t * s) ^ i / (i.factorial : ℝ)) = Real.exp (t * s) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hex, ← Real.exp_add]
  congr 1
  ring

private lemma gaussianFeature_norm (t : ℝ) : ‖gaussianFeature t‖ = 1 := by
  have h := gaussianFeature_inner t t
  rw [real_inner_self_eq_norm_sq, sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero] at h
  nlinarith [norm_nonneg (gaussianFeature t)]

private lemma gaussianFeature_nonneg {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    0 ≤ gaussianFeature t (i + 1) := by
  change 0 ≤ Real.exp (-t ^ 2 / 2) * t ^ i / Real.sqrt (i.factorial : ℝ)
  positivity

private lemma gaussianFeature_coordinate_bound (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ t ≥ 4, gaussianFeature t (i + 1) ≤
      B * gaussianHeight t + ε * gaussianFeature t (i + 2) := by
  let T := max 4 (Real.sqrt ((i : ℝ) + 1) / ε)
  have hT : 4 ≤ T := le_max_left _ _
  refine ⟨(gaussianHeight T)⁻¹, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hpos : 0 < gaussianHeight T := Real.exp_pos _
  by_cases h : t ≤ T
  · have hheight : gaussianHeight T ≤ gaussianHeight t := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (pow_le_pow_left₀ ht0 h _)
    have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
      (gaussianFeature t) (i + 1)
    rw [gaussianFeature_norm, Real.norm_eq_abs,
      abs_of_nonneg (gaussianFeature_nonneg ht0 i)] at hcoord
    have h := one_le_inv_mul₀ hpos |>.mpr hheight
    linarith only [hcoord, h, mul_nonneg hε.le (gaussianFeature_nonneg ht0 (i + 1))]
  · have hsqrt : Real.sqrt ((i : ℝ) + 1) ≤ ε * t := by
      have hle : Real.sqrt ((i : ℝ) + 1) / ε ≤ t :=
        (le_max_right 4 _).trans (le_of_not_ge h)
      simpa only [mul_comm t ε] using (div_le_iff₀ hε).mp hle
    have hf : Real.sqrt ((i.factorial : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos i)).ne'
    have hi : Real.sqrt ((i : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have heq : gaussianFeature t (i + 1) * t =
        gaussianFeature t (i + 2) * Real.sqrt ((i : ℝ) + 1) := by
      change (Real.exp (-t ^ 2 / 2) * t ^ i / Real.sqrt (i.factorial : ℝ)) * t =
        (Real.exp (-t ^ 2 / 2) * t ^ (i + 1) / Real.sqrt ((i + 1).factorial : ℝ)) * _
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity), pow_succ]
      field_simp
      rw [pow_succ, mul_comm]
    have hle : gaussianFeature t (i + 1) ≤ ε * gaussianFeature t (i + 2) := by
      apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
      rw [heq]
      calc
        _ ≤ gaussianFeature t (i + 2) * (ε * t) :=
          mul_le_mul_of_nonneg_left hsqrt (gaussianFeature_nonneg ht0 (i + 1))
        _ = _ := by ring
    have hterm : 0 ≤ (gaussianHeight T)⁻¹ * gaussianHeight t :=
      mul_nonneg (inv_nonneg.mpr hpos.le) (Real.exp_pos _).le
    exact hle.trans (le_add_of_nonneg_left hterm)

/-- The alternating projection orbit in Hundal's construction. Its closed cone
is pointed and meets the projection hyperplane only at the origin. -/
private lemma hundal_alternating_projection_witness :
    ∃ (K : ConvexCone ℝ SequenceHilbertSpace) (e : SequenceHilbertSpace)
      (p : SequenceHilbertSpace → SequenceHilbertSpace)
      (z : ℕ → SequenceHilbertSpace) (δ : ℝ),
      IsClosed (K : Set SequenceHilbertSpace) ∧
      (0 : SequenceHilbertSpace) ∈ K ∧
      (∀ x ∈ K, -x ∈ K → x = 0) ∧
      ((K : Set SequenceHilbertSpace) ∩ ((ℝ ∙ e)ᗮ : Set SequenceHilbertSpace) = {0}) ∧
      (∀ x, IsBestApproximation x (K : Set SequenceHilbertSpace) (p x)) ∧
      (∀ n, z n ∈ (ℝ ∙ e)ᗮ) ∧
      (∀ n, z (n + 1) = ((ℝ ∙ e)ᗮ).starProjection (p (z n))) ∧
      0 < δ ∧ ∀ n, δ ≤ ‖z n‖ := by
  let e : ℕ → SequenceHilbertSpace := fun i ↦ lp.single 2 i 1
  let S : Submodule ℝ SequenceHilbertSpace := (ℝ ∙ e 0)ᗮ
  have hcoord (i : ℕ) (x : SequenceHilbertSpace) : inner ℝ (e i) x = x i := by
    simp only [e, lp.inner_single_left]
    change x i * 1 = x i
    exact mul_one _
  -- The adjacent inner products fix the radial ratios. The all-pairs
  -- inequalities ensure that each lifted point is a cone projection.
  obtain ⟨u, h, a, huS, hu, htail, hh, ha, hdiag, hsupp, hloss⟩ :
      ∃ (u : ℕ → SequenceHilbertSpace) (h a : ℕ → ℝ),
        (∀ n, u n ∈ S) ∧ (∀ n, ‖u n‖ = 1) ∧
        (∀ i (ε : Set.Ioi (0 : ℝ)), ∃ M : ℝ, ∀ n,
          |u (n + 1) i| ≤ M * h n + (ε : ℝ) * u (n + 1) (i + 1)) ∧
        (∀ n, 0 < h n) ∧ (∀ n, 0 < a n ∧ a n ≤ 1) ∧
        (∀ n, inner ℝ (u (n + 1)) (u n) = a n * (1 + h n ^ 2)) ∧
        (∀ n m, inner ℝ (u (m + 1)) (u n) ≤
          a n * (inner ℝ (u (m + 1)) (u (n + 1)) + h m * h n)) ∧
        (∀ n, (∑ j ∈ Finset.range n, (1 - a j)) ≤ 1 / 2) := by
    obtain ⟨t, ht, hstep, hloss⟩ := gaussian_parameters
    refine ⟨fun n ↦ gaussianFeature (t n), fun n ↦ gaussianHeight (t (n + 1)),
      fun n ↦ gaussianRatio (t n) (t (n + 1)), ?_, fun n ↦ gaussianFeature_norm _,
      ?_, fun n ↦ Real.exp_pos _, ?_, ?_, ?_, hloss⟩
    · intro n
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [hcoord]
      rfl
    · intro i ε
      cases i with
      | zero =>
        refine ⟨0, fun n ↦ ?_⟩
        change |(0 : ℝ)| ≤ 0 * _ + (ε : ℝ) * _
        have hn : 0 ≤ t (n + 1) := by linarith [ht (n + 1)]
        simpa using mul_nonneg ε.property.le (gaussianFeature_nonneg hn 0)
      | succ i =>
        obtain ⟨M, hM⟩ := gaussianFeature_coordinate_bound i ε.property
        refine ⟨M, fun n ↦ ?_⟩
        have hn : 0 ≤ t (n + 1) := by linarith [ht (n + 1)]
        simpa only [abs_of_nonneg (gaussianFeature_nonneg hn i)] using
          hM (t (n + 1)) (ht (n + 1))
    · intro n
      unfold gaussianRatio
      refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
      exact (Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (t (n + 1) - t n)])).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · intro n
      change inner ℝ (gaussianFeature (t (n + 1))) (gaussianFeature (t n)) =
        (Real.exp (-(t (n + 1) - t n) ^ 2 / 2) /
          (1 + gaussianHeight (t (n + 1)) ^ 2)) * (1 + gaussianHeight (t (n + 1)) ^ 2)
      rw [gaussianFeature_inner, div_mul_cancel₀ _ (by positivity)]
    · intro n m
      let s := t (m + 1)
      let v := t n
      let w := t (n + 1)
      let d := w - v
      let H := gaussianHeight w
      let β := H ^ 2 / (1 + H ^ 2)
      let E := (s - w) ^ 2 / 2 - s ^ 3 + w ^ 3
      let L := Real.exp (-(s - w) ^ 2 / 2)
      let R := Real.exp (-d ^ 2 / 2)
      have hw : 4 ≤ w := ht (n + 1)
      have hv : d = gaussianStep w := hstep n
      have hd : d ≤ 1 := by
        rw [hv]
        apply (gaussianStep_bounds hw).2.trans
        rw [div_le_iff₀ (show 0 < w ^ 2 by positivity)]
        nlinarith [sq_nonneg (w - 4)]
      have hsupp := gaussian_support s w β d (by dsimp [s]; linarith [ht (m + 1)])
        (by linarith) (by dsimp [β]; positivity) hd hv
      have hscaled := mul_le_mul_of_nonneg_left hsupp (show 0 ≤ R * L by
        dsimp [R, L]; positivity)
      have hleft : R * L * Real.exp (-d * (s - w)) = Real.exp (-(s - v) ^ 2 / 2) := by
        dsimp [R, L, d]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hheight : H * Real.exp E * L = gaussianHeight s := by
        unfold H E L gaussianHeight
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hright : R * L * (1 - β + β * Real.exp E) =
          gaussianRatio v w * (L + gaussianHeight s * H) := by
        unfold β gaussianRatio
        change _ = R / (1 + H ^ 2) * _
        rw [← hheight]
        field_simp
        ring
      change R * L * Real.exp (-d * (s - w)) ≤ R * L * (1 - β + β * Real.exp E) at hscaled
      rw [hleft, hright] at hscaled
      simpa only [gaussianFeature_inner, s, v, w, L, H] using hscaled
  let r : ℕ → ℝ := Nat.rec 1 (fun n radius ↦ radius * a n)
  have hrstep (n : ℕ) : r (n + 1) = r n * a n := rfl
  have hr_one (n : ℕ) : r n ≤ 1 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hrstep]
      exact (mul_le_mul_of_nonneg_right ih (ha n).1.le).trans (by simpa using (ha n).2)
  have hr_loss (n : ℕ) : 1 - (∑ j ∈ Finset.range n, (1 - a j)) ≤ r n := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, hrstep]
      have h := mul_le_mul_of_nonneg_right (hr_one n) (sub_nonneg.mpr (ha n).2)
      linarith
  have hr (n : ℕ) : 1 / 2 ≤ r n := by linarith [hr_loss n, hloss n]
  have hr_pos (n : ℕ) : 0 < r n := lt_of_lt_of_le (by norm_num) (hr n)
  choose M hM using htail
  have horth (n : ℕ) : inner ℝ (e 0) (u n) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (huS n)
  have horth' (n : ℕ) : inner ℝ (u n) (e 0) = 0 :=
    (real_inner_comm _ _).trans (horth n)
  have hu0 (n : ℕ) : u n 0 = 0 := (hcoord 0 (u n)).symm.trans (horth n)
  have he0 : e 0 0 = 1 := by simp [e, lp.single_apply_self]
  have he_inner : inner ℝ (e 0) (e 0) = 1 := (hcoord 0 _).trans he0
  obtain ⟨B, z, c, δ, hc0, hcB, hnormal, hsupport, hzS, hstep, hδ, hz⟩ :
      ∃ (B : ℕ → Set.Ioi (0 : ℝ) → ℝ) (z c : ℕ → SequenceHilbertSpace) (δ : ℝ),
        (∀ n, 0 ≤ c n 0) ∧
        (∀ n i (ε : Set.Ioi (0 : ℝ)),
          |c n i| ≤ B i ε * c n 0 + (ε : ℝ) * c n (i + 1)) ∧
        (∀ n, inner ℝ (c n) (z n - c n) = 0) ∧
        (∀ n m, inner ℝ (c m) (z n - c n) ≤ 0) ∧
        (∀ n, z n ∈ S) ∧
        (∀ n, z (n + 1) = S.starProjection (c n)) ∧
        0 < δ ∧ ∀ n, δ ≤ ‖z n‖ := by
    let z (n : ℕ) := r n • u n
    let c (n : ℕ) := r (n + 1) • (h n • e 0 + u (n + 1))
    let B (i : ℕ) (ε : Set.Ioi (0 : ℝ)) := |e 0 i| + M i ε
    have hc_height (n : ℕ) : c n 0 = r (n + 1) * h n := by
      change r (n + 1) * (h n * e 0 0 + u (n + 1) 0) = _
      rw [he0, hu0, mul_one, add_zero]
    have hresidual (m n : ℕ) :
        inner ℝ (c m) (z n - c n) = r (m + 1) * r n *
          (inner ℝ (u (m + 1)) (u n) -
            a n * (inner ℝ (u (m + 1)) (u (n + 1)) + h m * h n)) := by
      simp only [c, z, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, horth, horth', he_inner]
      rw [hrstep n]
      ring
    have hproj : S.starProjection (e 0) = 0 := by
      apply (Submodule.starProjection_apply_eq_zero_iff (K := S)).mpr
      intro x hx
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
    refine ⟨B, z, c, 1 / 2, fun n ↦ ?_, fun n i ε ↦ ?_, fun n ↦ ?_, fun n m ↦ ?_,
      fun n ↦ S.smul_mem _ (huS n), fun n ↦ ?_, by norm_num, fun n ↦ ?_⟩
    · rw [hc_height]
      exact mul_nonneg (hr_pos (n + 1)).le (hh n).le
    · have he_next : e 0 (i + 1) = 0 := by simp [e, lp.single_apply_ne]
      have hc_next : c n (i + 1) = r (n + 1) * u (n + 1) (i + 1) := by
        change r (n + 1) * (h n * e 0 (i + 1) + u (n + 1) (i + 1)) = _
        rw [he_next, mul_zero, zero_add]
      change |r (n + 1) * (h n * e 0 i + u (n + 1) i)| ≤
        B i ε * c n 0 + (ε : ℝ) * c n (i + 1)
      rw [hc_height, hc_next, abs_mul, abs_of_pos (hr_pos (n + 1))]
      calc
        _ ≤ r (n + 1) * (|h n * e 0 i| + |u (n + 1) i|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (hr_pos (n + 1)).le
        _ ≤ r (n + 1) * (h n * |e 0 i| +
            (M i ε * h n + (ε : ℝ) * u (n + 1) (i + 1))) := by
          rw [abs_mul, abs_of_pos (hh n)]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hM i ε n)) (hr_pos (n + 1)).le
        _ = _ := by dsimp [B]; ring
    · rw [hresidual, hdiag, real_inner_self_eq_norm_sq, hu]
      ring
    · rw [hresidual]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hr_pos (m + 1)).le (hr_pos n).le)
        (sub_nonpos.mpr (hsupp n m))
    · simp only [z, c, map_smul, map_add, hproj, smul_zero, zero_add]
      rw [Submodule.starProjection_eq_self_iff.mpr (huS (n + 1))]
    · simpa [z, norm_smul, hu, Real.norm_eq_abs, abs_of_pos (hr_pos n)] using hr n
  let C : Set SequenceHilbertSpace := {x | 0 ≤ x 0 ∧
    (∀ i (ε : Set.Ioi (0 : ℝ)), |x i| ≤ B i ε * x 0 + (ε : ℝ) * x (i + 1)) ∧
    (∀ n, inner ℝ x (z n - c n) ≤ 0)}
  let K : ConvexCone ℝ SequenceHilbertSpace :=
    { carrier := C
      smul_mem' := by
        intro a ha x hx
        obtain ⟨hx0, hxB, hxN⟩ := hx
        refine ⟨mul_nonneg ha.le hx0, fun i ε ↦ ?_, fun n ↦ ?_⟩
        · change |a * x i| ≤ B i ε * (a * x 0) + (ε : ℝ) * (a * x (i + 1))
          simp only [abs_mul, abs_of_pos ha]
          calc
            a * |x i| ≤ a * (B i ε * x 0 + (ε : ℝ) * x (i + 1)) :=
              mul_le_mul_of_nonneg_left (hxB i ε) ha.le
            _ = _ := by ring
        · rw [real_inner_smul_left]
          exact mul_nonpos_of_nonneg_of_nonpos ha.le (hxN n)
      add_mem' := by
        intro x hx y hy
        obtain ⟨hx0, hxB, hxN⟩ := hx
        obtain ⟨hy0, hyB, hyN⟩ := hy
        refine ⟨add_nonneg hx0 hy0, fun i ε ↦ ?_, fun n ↦ ?_⟩
        · change |x i + y i| ≤ B i ε * (x 0 + y 0) + (ε : ℝ) * (x (i + 1) + y (i + 1))
          calc
            _ ≤ |x i| + |y i| := abs_add_le _ _
            _ ≤ (B i ε * x 0 + (ε : ℝ) * x (i + 1)) +
                (B i ε * y 0 + (ε : ℝ) * y (i + 1)) := add_le_add (hxB i ε) (hyB i ε)
            _ = _ := by ring
        · rw [inner_add_left]
          exact add_nonpos (hxN n) (hyN n) }
  have hcontinuous (i : ℕ) : Continuous (fun x : SequenceHilbertSpace ↦ x i) := by
    have hi : Continuous (fun x ↦ inner ℝ (e i) x) := (innerSL ℝ (e i)).continuous
    simpa only [hcoord] using hi
  have hK : IsClosed (K : Set SequenceHilbertSpace) := by
    change IsClosed C
    have hC : C = {x | 0 ≤ x 0} ∩
        (⋂ i, ⋂ ε : Set.Ioi (0 : ℝ),
          {x | |x i| ≤ B i ε * x 0 + (ε : ℝ) * x (i + 1)}) ∩
        (⋂ n, {x | inner ℝ x (z n - c n) ≤ 0}) := by
      ext x
      simp [C, and_assoc]
    rw [hC]
    exact ((isClosed_le continuous_const (hcontinuous 0)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun ε ↦ isClosed_le (hcontinuous i).abs
        ((continuous_const.mul (hcontinuous 0)).add
          (continuous_const.mul (hcontinuous (i + 1)))))).inter
      (isClosed_iInter fun n ↦ isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have h0 : (0 : SequenceHilbertSpace) ∈ K := by
    change (0 : SequenceHilbertSpace) ∈ C
    refine ⟨le_rfl, fun i ε ↦ ?_, fun n ↦ ?_⟩
    · change |(0 : ℝ)| ≤ B i ε * 0 + (ε : ℝ) * 0
      simp
    · simp
  have hz0 (x : SequenceHilbertSpace) (hx : x ∈ K) (h : x 0 = 0) : x = 0 := by
    ext i
    change x i = 0
    by_contra hne
    let ε : Set.Ioi (0 : ℝ) := ⟨|x i| / (2 * (|x (i + 1)| + 1)), by
      exact div_pos (abs_pos.mpr hne) (by positivity)⟩
    have hi := (show x ∈ C from hx).2.1 i ε
    rw [h, mul_zero, zero_add] at hi
    have hi := hi.trans (mul_le_mul_of_nonneg_left (le_abs_self (x (i + 1))) ε.property.le)
    change |x i| ≤ (|x i| / (2 * (|x (i + 1)| + 1))) * |x (i + 1)| at hi
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hi
    nlinarith [abs_pos.mpr hne, mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x (i + 1)))]
  have hKS : (K : Set SequenceHilbertSpace) ∩ (S : Set SequenceHilbertSpace) = {0} := by
    ext x
    constructor
    · rintro ⟨hx, hxS⟩
      have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hxS
      exact Set.mem_singleton_iff.mpr (hz0 x hx ((hcoord 0 x).symm.trans h))
    · rintro (rfl : x = 0)
      exact ⟨h0, S.zero_mem⟩
  choose p hp huniq using
    existsUnique_bestApproximation_of_nonempty_isClosed_convex ⟨0, h0⟩ hK K.convex
  refine ⟨K, e 0, p, z, δ, hK, h0, ?_, hKS, hp, hzS, ?_, hδ, hz⟩
  · intro x hx hneg
    have hp0 : 0 ≤ x 0 := (show x ∈ C from hx).1
    have hn0 : 0 ≤ -x 0 := (show -x ∈ C from hneg).1
    exact hz0 x hx (by linarith)
  · intro n
    have hc : IsBestApproximation (z n) (K : Set SequenceHilbertSpace) (c n) := by
      apply (isBestApproximation_iff_mem_and_inner_sub_right_nonpos K.convex).mpr
      refine ⟨⟨hc0 n, hcB n, fun m ↦ hsupport m n⟩, ?_⟩
      intro x hx
      rw [inner_sub_left, hnormal, sub_zero]
      exact (show x ∈ C from hx).2.2 n
    rw [← huniq (z n) (c n) hc]
    exact hstep n

/-- The averaged projections onto Hundal's cone and its reflection have an
orbit whose norm is bounded away from zero. See Fact 4.1 and Theorem 5.1 of
Bauschke, Matoušková and Reich (2004). -/
private lemma baillon_discrete_witness :
    ∃ (K L : ConvexCone ℝ SequenceHilbertSpace)
      (p q : SequenceHilbertSpace → SequenceHilbertSpace)
      (z : ℕ → SequenceHilbertSpace) (δ : ℝ),
      IsClosed (K : Set SequenceHilbertSpace) ∧ IsClosed (L : Set SequenceHilbertSpace) ∧
      (K : Set SequenceHilbertSpace) ∩ (L : Set SequenceHilbertSpace) = {0} ∧
      (∀ x, IsBestApproximation x (K : Set SequenceHilbertSpace) (p x)) ∧
      (∀ x, IsBestApproximation x (L : Set SequenceHilbertSpace) (q x)) ∧
      (∀ n, z (n + 1) = (1 / 2 : ℝ) • (p (z n) + q (z n))) ∧
      0 < δ ∧ ∀ n, δ ≤ ‖z n‖ := by
  obtain ⟨K, e, p, z, δ, hK, h0, hpointed, hKS, hp, hzS, hstep, hδ, hz⟩ :=
    hundal_alternating_projection_witness
  let S : Submodule ℝ SequenceHilbertSpace := (ℝ ∙ e)ᗮ
  let R := S.reflection
  let L := K.map R.toLinearEquiv.toLinearMap
  let q (x : SequenceHilbertSpace) := R (p (R x))
  have hLcoe : (L : Set SequenceHilbertSpace) = R '' (K : Set SequenceHilbertSpace) := rfl
  have hL : IsClosed (L : Set SequenceHilbertSpace) := by
    rw [hLcoe]
    exact (R.toHomeomorph.isClosed_image).2 hK
  have hinv (x : SequenceHilbertSpace) : R (R x) = x := S.reflection_reflection x
  have hmean (x : SequenceHilbertSpace) : (1 / 2 : ℝ) • (x + R x) = S.starProjection x := by
    change (1 / 2 : ℝ) • (x + S.reflection x) = _
    rw [Submodule.reflection_apply, two_smul ℕ]
    module
  have hKL : (K : Set SequenceHilbertSpace) ∩ (L : Set SequenceHilbertSpace) = {0} := by
    ext x
    constructor
    · rintro ⟨hx, hxL⟩
      rw [hLcoe] at hxL
      obtain ⟨y, hy, hyx⟩ := hxL
      have hy' : R x ∈ K := by rwa [← hyx, hinv]
      have hmidK : (1 / 2 : ℝ) • (x + R x) ∈ K := by
        rw [smul_add]
        exact K.convex hx hy' (by norm_num) (by norm_num) (by norm_num)
      rw [hmean] at hmidK
      have hmidS : S.starProjection x ∈ S := (S.orthogonalProjection x).property
      have hmid0 : S.starProjection x = 0 := by
        have hm : S.starProjection x ∈ (K : Set SequenceHilbertSpace) ∩
            ((ℝ ∙ e)ᗮ : Set SequenceHilbertSpace) := ⟨hmidK, hmidS⟩
        rwa [hKS, Set.mem_singleton_iff] at hm
      have hRx : R x = -x := by
        change S.reflection x = -x
        simp [Submodule.reflection_apply, hmid0]
      rw [hRx] at hy'
      exact Set.mem_singleton_iff.mpr (hpointed x hx hy')
    · intro hx
      have hxe := Set.mem_singleton_iff.mp hx
      subst x
      refine ⟨h0, ?_⟩
      rw [hLcoe]
      exact ⟨0, h0, map_zero R⟩
  have hq (x : SequenceHilbertSpace) : IsBestApproximation x (L : Set SequenceHilbertSpace) (q x) := by
    rw [hLcoe]
    refine ⟨⟨p (R x), (hp (R x)).1, rfl⟩, ?_⟩
    change dist x (R (p (R x))) = Metric.infDist x (R '' (K : Set SequenceHilbertSpace))
    conv_lhs => rw [← hinv x, R.isometry.dist_eq]
    conv_rhs => rw [← hinv x, Metric.infDist_image R.isometry]
    simpa only [hinv] using (hp (R x)).2
  refine ⟨K, L, p, q, z, δ, hK, hL, hKL, hp, hq, ?_, hδ, hz⟩
  intro n
  have hfix : R (z n) = z n := Submodule.reflection_mem_subspace_eq_self (hzS n)
  change z (n + 1) = (1 / 2 : ℝ) • (p (z n) + R (p (R (z n))))
  rw [hfix, hmean]
  exact hstep n

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma baillon_projection_bounds
    {C : Set H} (hC : Convex ℝ C) {p : H → H}
    (hp : ∀ x, IsBestApproximation x C (p x)) (x y : H) :
    let d := Metric.infDist y C ^ 2 - Metric.infDist x C ^ 2
    let a := inner ℝ (x - p x) (y - x)
    2 * a ≤ d ∧ d ≤ 2 * a + ‖y - x‖ ^ 2 ∧
    ‖(x - p x) - (y - p y)‖ ^ 2 ≤ inner ℝ ((x - p x) - (y - p y)) (x - y) := by
  have hx := (isBestApproximation_iff_mem_and_inner_sub_right_nonpos hC).mp (hp x)
  have hy := (isBestApproximation_iff_mem_and_inner_sub_right_nonpos hC).mp (hp y)
  have hxy := hx.2 (p y) hy.1
  have hyx := hy.2 (p x) hx.1
  have hdx := (hp x).2
  have hdy := (hp y).2
  rw [dist_eq_norm] at hdx hdy
  dsimp only
  rw [← hdx, ← hdy]
  refine ⟨?_, ?_, ?_⟩
  · have heq : y - p y = (x - p x) + ((y - x) - (p y - p x)) := by abel
    conv_rhs => rw [heq, norm_add_sq_real, inner_sub_right]
    rw [real_inner_comm (p y - p x) (x - p x)]
    linarith [sq_nonneg ‖(y - x) - (p y - p x)‖]
  · have h := Metric.infDist_le_dist_of_mem (x := y) hx.1
    rw [← hdy, dist_eq_norm] at h
    have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
    have heq : y - p x = (x - p x) + (y - x) := by abel
    rw [heq, norm_add_sq_real] at hs
    linarith
  · let v := (x - p x) - (y - p y)
    change ‖v‖ ^ 2 ≤ inner ℝ v (x - y)
    have heq : x - y = v + (p x - p y) := by dsimp [v]; abel
    rw [heq, inner_add_right, real_inner_self_eq_norm_sq]
    have h : 0 ≤ inner ℝ v (p x - p y) := by
      dsimp only [v]
      rw [inner_sub_left, real_inner_comm (p x - p y) (x - p x),
        real_inner_comm (p x - p y) (y - p y), ← neg_sub (p y) (p x), inner_neg_left,
        inner_neg_left]
      rw [← neg_sub (p y) (p x), inner_neg_left] at hyx
      linarith
    linarith

/-- The sum of the two squared distances gives the potential for the residual
of the averaged projectors. -/
private lemma baillon_convex_potential
    {K L : Set H} (hK : IsClosed K) (hL : IsClosed L)
    (hKconvex : Convex ℝ K) (hLconvex : Convex ℝ L) (hKL : K ∩ L = {0})
    {p q : H → H} (hp : ∀ x, IsBestApproximation x K (p x))
    (hq : ∀ x, IsBestApproximation x L (q x)) :
    let F : H → ℝ := fun x ↦ (Metric.infDist x K ^ 2 + Metric.infDist x L ^ 2) / 4
    let g : H → H := fun x ↦ x - (1 / 2 : ℝ) • (p x + q x)
    let f : H → EReal := fun x ↦ (F x : EReal)
    (∀ x, 0 ≤ F x) ∧ (∀ x, F x = 0 ↔ x = 0) ∧ g 0 = 0 ∧
    ConvexOn ℝ Set.univ F ∧ (∀ x, HasFDerivAt F (innerSL ℝ (g x)) x) ∧
    LipschitzWith 1 g ∧
    (∀ x y, ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y)) ∧
    LowerSemicontinuous f ∧
    ∃ (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f),
      (∀ x, subdifferential f hproper hconvex x = {g x}) ∧
      (subdifferential f hproper hconvex).IsMaximalMonotone := by
  dsimp only
  have hmem : (0 : H) ∈ K ∩ L := by rw [hKL]; exact Set.mem_singleton _
  have hp0 : p 0 = 0 := by
    have h := (hp 0).2
    rw [Metric.infDist_zero_of_mem hmem.1] at h
    exact (dist_eq_zero.mp h).symm
  have hq0 : q 0 = 0 := by
    have h := (hq 0).2
    rw [Metric.infDist_zero_of_mem hmem.2] at h
    exact (dist_eq_zero.mp h).symm
  let F : H → ℝ := fun x => (Metric.infDist x K ^ 2 + Metric.infDist x L ^ 2) / 4
  let g : H → H := fun x => x - (1 / 2 : ℝ) • (p x + q x)
  have hg (x : H) : g x = (1 / 2 : ℝ) • ((x - p x) + (x - q x)) := by
    dsimp [g]
    module
  have hbounds (x y : H) :
      0 ≤ F y - F x - inner ℝ (g x) (y - x) ∧
      F y - F x - inner ℝ (g x) (y - x) ≤ ‖y - x‖ ^ 2 / 2 := by
    have h₁ := baillon_projection_bounds hKconvex hp x y
    have h₂ := baillon_projection_bounds hLconvex hq x y
    dsimp only at h₁ h₂
    obtain ⟨hl₁, hu₁, _⟩ := h₁
    obtain ⟨hl₂, hu₂, _⟩ := h₂
    rw [hg, real_inner_smul_left, inner_add_left]
    dsimp [F]
    constructor <;> linarith
  have hconv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    let w := a • x + b • y
    have hx := mul_nonneg ha (hbounds w x).1
    have hy := mul_nonneg hb (hbounds w y).1
    have heq : a • (x - w) + b • (y - w) = 0 := by
      calc
        a • (x - w) + b • (y - w) = w - (a + b) • w := by dsimp [w]; module
        _ = 0 := by rw [hab, one_smul, sub_self]
    have hi := congrArg (inner ℝ (g w)) heq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_zero_right] at hi
    change F w ≤ a * F x + b * F y
    have hf : (a + b) * F w = F w := by rw [hab, one_mul]
    nlinarith
  have hderiv (x : H) : HasFDerivAt F (innerSL ℝ (g x)) x := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff_ball.mpr ⟨2 * c, by positivity, ?_⟩
    intro y hy
    have hnorm : ‖y - x‖ < 2 * c := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    rw [innerSL_apply_apply, Real.norm_eq_abs, abs_of_nonneg (hbounds x y).1]
    refine (hbounds x y).2.trans ?_
    nlinarith [mul_nonneg (norm_nonneg (y - x)) (sub_nonneg.mpr hnorm.le)]
  have hfirm (x y : H) : ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y) := by
    let a := (x - p x) - (y - p y)
    let b := (x - q x) - (y - q y)
    have ha : ‖a‖ ^ 2 ≤ inner ℝ a (x - y) := (baillon_projection_bounds hKconvex hp x y).2.2
    have hb : ‖b‖ ^ 2 ≤ inner ℝ b (x - y) := (baillon_projection_bounds hLconvex hq x y).2.2
    have heq : g x - g y = (1 / 2 : ℝ) • (a + b) := by
      rw [hg x, hg y]
      dsimp [a, b]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      mul_pow, norm_add_sq_real, real_inner_smul_left, inner_add_left]
    have hs := sq_nonneg ‖a - b‖
    rw [norm_sub_sq_real] at hs
    nlinarith
  have hlip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    by_contra! h
    have hh := mul_pos ((norm_nonneg (x - y)).trans_lt h) (sub_pos.mpr h)
    nlinarith [(hfirm x y).trans (real_inner_le_norm _ _)]
  refine ⟨fun x => by positivity, ?_, by simp [hp0, hq0], hconv, hderiv, hlip, hfirm, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hxK : Metric.infDist x K = 0 := by nlinarith [sq_nonneg (Metric.infDist x L)]
      have hxL : Metric.infDist x L = 0 := by nlinarith [sq_nonneg (Metric.infDist x K)]
      have hxmem : x ∈ K ∩ L :=
        ⟨(hK.mem_iff_infDist_zero ⟨0, hmem.1⟩).mpr hxK,
         (hL.mem_iff_infDist_zero ⟨0, hmem.2⟩).mpr hxL⟩
      rw [hKL] at hxmem
      exact hxmem
    · rintro rfl
      simp [Metric.infDist_zero_of_mem hmem.1, Metric.infDist_zero_of_mem hmem.2]
  · apply Continuous.lowerSemicontinuous
    exact continuous_coe_real_ereal.comp
      (((Metric.continuous_infDist_pt K).pow 2).add
        ((Metric.continuous_infDist_pt L).pow 2) |>.div_const 4)
  · let f : H → EReal := fun x => F x
    have hpF : ERealFunction.IsProper f := ERealFunction.isProper_coe_real F
    have hcF : ConvexFunction ℝ f := by
      intro x y a b ha hb hab
      change (F (a • x + b • y) : EReal) ≤ (a : EReal) * (F x : EReal) +
        (b : EReal) * (F y : EReal)
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hconv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    let A := subdifferential f hpF hcF
    have hgraph : ∀ x, A x = {g x} := by
      intro x
      ext v
      change (∀ y, (F y : EReal) ≥ (F x : EReal) + (inner ℝ v (y - x) : ℝ)) ↔ v = g x
      simp only [← EReal.coe_add, ge_iff_le, EReal.coe_le_coe_iff]
      constructor
      · intro h
        let d := v - g x
        have hd : x + d - x = d := by abel
        have h₁ := h (x + d)
        have h₂ := (hbounds x (x + d)).2
        rw [hd] at h₁ h₂
        have hi : inner ℝ v d - inner ℝ (g x) d = ‖d‖ ^ 2 := by
          rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]
        have hh : ‖d‖ = 0 := by nlinarith [sq_nonneg ‖d‖]
        exact sub_eq_zero.mp (norm_eq_zero.mp hh)
      · rintro rfl
        intro y
        linarith [(hbounds x y).1]
    refine ⟨hpF, hcF, hgraph, ?_⟩
    constructor
    · intro x y u hu v hv
      change u ∈ A x at hu
      change v ∈ A y at hv
      rw [hgraph x, Set.mem_singleton_iff] at hu
      rw [hgraph y, Set.mem_singleton_iff] at hv
      rw [hu, hv]
      exact (sq_nonneg _).trans (hfirm x y)
    · intro B hB hAB xv hv
      rcases xv with ⟨x, v⟩
      change v ∈ B x at hv
      change v ∈ A x
      rw [hgraph x, Set.mem_singleton_iff]
      let d := v - g x
      let w := x + (1 / 2 : ℝ) • d
      have hw : g w ∈ B w := hAB (show (w, g w) ∈ A.graph by
        change g w ∈ A w
        simp [hgraph])
      have hm := hB v hv (g w) hw
      have he : x - w = (-(1 / 2) : ℝ) • d := by dsimp [w]; module
      rw [he, real_inner_smul_right, inner_sub_left] at hm
      have hi : inner ℝ v d - inner ℝ (g x) d = ‖d‖ ^ 2 := by
        rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]
      have hl := hlip.dist_le_mul x w
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, he, norm_smul,
        Real.norm_eq_abs, show |(-(1 / 2) : ℝ)| = 1 / 2 by norm_num] at hl
      rw [norm_sub_rev] at hl
      have hb := (real_inner_le_norm (g w - g x) d).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg d))
      rw [inner_sub_left] at hb
      have hd : ‖d‖ = 0 := by nlinarith [sq_nonneg ‖d‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp hd)

private lemma baillon_convex_support
    {F : H → ℝ} {g : H → H}
    (hconvex : ConvexOn ℝ Set.univ F) (hderiv : ∀ x, HasFDerivAt F (innerSL ℝ (g x)) x)
    (x y : H) : F x + inner ℝ (g x) (y - x) ≤ F y := by
  let a : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x y
  have ha (t : ℝ) : a t = x + t • (y - x) := by
    change AffineMap.lineMap x y t = _
    rw [AffineMap.lineMap_apply_module', add_comm]
  have hc : ConvexOn ℝ Set.univ (F ∘ a) := by
    simpa only [Set.preimage_univ] using hconvex.comp_affineMap a
  have hd : HasDerivAt (F ∘ a) (inner ℝ (g x) (y - x)) 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hx : a 0 = x := by simp [ha]
    have hae : (a : ℝ → H) = fun t => x + t • (y - x) := funext ha
    have hda : HasDerivAt a (y - x) 0 := by rw [hae]; exact hl
    have h := (hderiv (a 0)).comp_hasDerivAt 0 hda
    simpa only [hx, innerSL_apply_apply] using h
  have h := hc.le_slope_of_hasDerivWithinAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hd.hasDerivWithinAt
  have hs : inner ℝ (g x) (y - x) ≤ F y - F x := by
    simpa [slope, Function.comp_def, ha] using h
  linarith

/-- Energy decay and a tail bound for unit-step gradient descent. -/
private lemma baillon_discrete_energy
    {F : H → ℝ} {g : H → H} {z : ℕ → H}
    (hnonneg : ∀ x, 0 ≤ F x) (hzero : F 0 = 0) (hgzero : g 0 = 0)
    (hconvex : ConvexOn ℝ Set.univ F) (hderiv : ∀ x, HasFDerivAt F (innerSL ℝ (g x)) x)
    (hlip : LipschitzWith 1 g)
    (hfirm : ∀ x y, ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y))
    (hstep : ∀ n, z (n + 1) = z n - g (z n)) :
    Tendsto (fun n ↦ F (z n)) atTop (nhds 0) ∧
    ∀ m : ℕ, Summable (fun n : ℕ ↦ ‖g (z (m + n))‖ ^ 2) ∧
      (∑' n : ℕ, ‖g (z (m + n))‖ ^ 2) ≤ 2 * F (z m) := by
  have hdescent (x : H) : F (x - g x) + ‖g x‖ ^ 2 / 2 ≤ F x := by
    let a (t : ℝ) := x - t • g x
    let b (t : ℝ) := F (a t) + (t - t ^ 2 / 2) * ‖g x‖ ^ 2
    have hd (t : ℝ) : HasDerivAt b
        (inner ℝ (g (a t)) (-g x) + (1 - t) * ‖g x‖ ^ 2) t := by
      have ha : HasDerivAt a (-g x) t := by
        simpa [a] using ((hasDerivAt_id t).smul_const (g x)).const_sub x
      have hf := (hderiv (a t)).comp_hasDerivAt t ha
      have hb : HasDerivAt (fun s : ℝ => (s - s ^ 2 / 2) * ‖g x‖ ^ 2)
          ((1 - t) * ‖g x‖ ^ 2) t := by
        convert (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).mul_const
          (‖g x‖ ^ 2)) using 1 <;> simp only [id_eq] <;> ring
      exact hf.add hb
    have hanti : AntitoneOn b (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hl := hlip.dist_le_mul (a t) x
      have heq : a t - x = -(t • g x) := by dsimp [a]; abel
      rw [dist_eq_norm, dist_eq_norm, heq, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht0, NNReal.coe_one, one_mul] at hl
      have hi := (real_inner_le_norm (g x - g (a t)) (g x)).trans
        (mul_le_mul_of_nonneg_right (by simpa only [norm_sub_rev] using hl) (norm_nonneg _))
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at hi
      rw [(hd t).deriv, inner_neg_right]
      nlinarith
    have h := hanti (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) zero_le_one
    dsimp [b, a] at h
    norm_num at h
    linarith
  have hF (n : ℕ) : F (z n) + ‖z (n + 1)‖ ^ 2 ≤ ‖z n‖ ^ 2 := by
    have hs := baillon_convex_support hconvex hderiv (z n) 0
    rw [hzero, zero_sub, inner_neg_right] at hs
    have hf := hfirm (z n) 0
    rw [hgzero, sub_zero, sub_zero] at hf
    rw [hstep, norm_sub_sq_real, real_inner_comm (g (z n)) (z n)]
    linarith
  have hFs (N : ℕ) : (∑ n ∈ Finset.range N, F (z n)) + ‖z N‖ ^ 2 ≤ ‖z 0‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith [hF N]
  constructor
  · have hs : Summable (fun n => F (z n)) := summable_of_sum_range_le (c := ‖z 0‖ ^ 2)
      (fun n => hnonneg (z n)) (fun N => by linarith [hFs N, sq_nonneg ‖z N‖])
    exact hs.tendsto_atTop_zero
  · intro m
    have hsum (N : ℕ) :
        (∑ n ∈ Finset.range N, ‖g (z (m + n))‖ ^ 2) + 2 * F (z (m + N)) ≤ 2 * F (z m) := by
      induction N with
      | zero => simp
      | succ N ih =>
          have hn := hdescent (z (m + N))
          rw [← hstep] at hn
          rw [Finset.sum_range_succ, Nat.add_succ]
          linarith
    have hb (N : ℕ) : (∑ n ∈ Finset.range N, ‖g (z (m + n))‖ ^ 2) ≤ 2 * F (z m) := by
      linarith [hsum N, hnonneg (z (m + N))]
    exact ⟨summable_of_sum_range_le (fun _ => sq_nonneg _) hb,
      Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hb⟩

private lemma baillon_ac_comp {V : ℝ → H} {a b : ℝ}
    (hV : AbsolutelyContinuousOnInterval V a b) {G : H → ℝ} {C : ℝ}
    (hbound : ∀ s ∈ Set.uIcc a b, ∀ t ∈ Set.uIcc a b,
      dist (G (V s)) (G (V t)) ≤ C * dist (V s) (V t)) :
    AbsolutelyContinuousOnInterval (fun t => G (V t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hV ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hV (ε / (max C 0 + 1)) (by positivity)
  refine ⟨δ, hδ, fun E hE hsmall => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (max C 0 + 1) * dist (V (E.2 i).1) (V (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hbound _ (hE.1 i hi).1 _ (hE.1 i hi).2).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) dist_nonneg)
    _ < ε := by
      rw [← Finset.mul_sum]
      exact (lt_div_iff₀' (by positivity : 0 < max C 0 + 1)).mp (h E hE hsmall)

private lemma baillon_ac_norm_sq {V : ℝ → H} {a b : ℝ}
    (hV : AbsolutelyContinuousOnInterval V a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖V t‖ ^ 2) a b := by
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖V t‖) a b := by
    apply baillon_ac_comp hV (C := 1)
    intro s _ t _
    rw [one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  simpa only [pow_two] using hn.mul hn

private lemma baillon_flow_deriv {g : H → H} {A : SetValuedOperator H H}
    {x : H} {u : NNReal → H} (hgraph : ∀ y, A y = {g y})
    (hu : IsStrongTrajectory A x u) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)),
      HasDerivAt (fun s : ℝ => u s.toNNReal) (-g (u t.toNNReal)) t := by
  have h := ae_restrict_of_ae_restrict_of_subset
    (show Set.Ioc a b ⊆ Set.Ioi 0 from fun _ ht => ha.trans_lt ht.1) hu.2.2.2
  filter_upwards [h] with t ht
  obtain ⟨v, hv, hd⟩ := ht
  change v ∈ A (u t.toNNReal) at hv
  rw [hgraph, Set.mem_singleton_iff] at hv
  subst v
  exact hd

private lemma baillon_flow_energy_identity {F : H → ℝ} {g : H → H}
    {A : SetValuedOperator H H} {x : H} {u : NNReal → H}
    (hconvex : ConvexOn ℝ Set.univ F)
    (hderiv : ∀ y, HasFDerivAt F (innerSL ℝ (g y)) y)
    (hlip : LipschitzWith 1 g) (hgraph : ∀ y, A y = {g y})
    (hu : IsStrongTrajectory A x u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    F (u a.toNNReal) - F (u b.toNNReal) =
      ∫ t in a..b, ‖g (u t.toNNReal)‖ ^ 2 := by
  let V (t : ℝ) := u t.toNNReal
  have hVc : Continuous V := hu.2.1.comp continuous_real_toNNReal
  have hV : AbsolutelyContinuousOnInterval V a b :=
    (hu.2.2.1 b (ha.trans hab)).mono (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]
      exact Set.Icc_subset_Icc_left ha)
  have hcont : Continuous (fun t => ‖g (V t)‖) := (hlip.continuous.comp hVc).norm
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := a) (b := b)).image hcont).bddAbove
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc a b) : ‖g (V t)‖ ≤ C :=
    hC ⟨t, ht, rfl⟩
  have hAC : AbsolutelyContinuousOnInterval (fun t => F (V t)) a b := by
    apply baillon_ac_comp hV (C := C)
    intro s hs t ht
    have hst := baillon_convex_support hconvex hderiv (V s) (V t)
    have hts := baillon_convex_support hconvex hderiv (V t) (V s)
    have hs' := (real_inner_le_norm (g (V s)) (V s - V t)).trans
      (mul_le_mul_of_nonneg_right (hbound s hs) (norm_nonneg _))
    have ht' := (real_inner_le_norm (g (V t)) (V t - V s)).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _))
    rw [← neg_sub (V s) (V t), inner_neg_right] at hst
    rw [← neg_sub (V t) (V s), inner_neg_right] at hts
    rw [norm_sub_rev (V t) (V s)] at ht'
    rw [Real.dist_eq, dist_eq_norm, abs_le]
    constructor <;> linarith
  have heq : deriv (fun t => F (V t)) =ᵐ[volume.restrict (Set.uIoc a b)]
      (fun t => -(‖g (V t)‖ ^ 2)) := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [baillon_flow_deriv hgraph hu ha (b := b)] with t ht
    change HasDerivAt V (-g (V t)) t at ht
    have hd := (hderiv (V t)).comp_hasDerivAt t ht
    simpa only [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq] using hd.deriv
  have h := (intervalIntegral.integral_congr_ae_restrict heq).symm.trans hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_neg] at h
  change -(∫ t in a..b, ‖g (V t)‖ ^ 2) = F (V b) - F (V a) at h
  linarith

private lemma baillon_ac_deriv_bound {E B : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hE : AbsolutelyContinuousOnInterval E a b) (hB : IntervalIntegrable B volume a b)
    (h : deriv E ≤ᵐ[volume.restrict (Set.Ioc a b)] B) :
    E b - E a ≤ ∫ t in a..b, B t := by
  rw [← hE.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_ae_restrict hE.intervalIntegrable_deriv.1 hB.1 h

/-- Compare the affine interpolation of a tail of unit-step gradient descent
with the strong trajectory from the same starting point. -/
private lemma baillon_flow_comparison
    {F : H → ℝ} {g : H → H} {A : SetValuedOperator H H}
    {z : ℕ → H} {m : ℕ} {u : NNReal → H}
    (hnonneg : ∀ x, 0 ≤ F x) (hconvex : ConvexOn ℝ Set.univ F)
    (hderiv : ∀ x, HasFDerivAt F (innerSL ℝ (g x)) x)
    (hlip : LipschitzWith 1 g) (hA : A.IsMonotone) (hgraph : ∀ x, A x = {g x})
    (hstep : ∀ n, z (n + 1) = z n - g (z n))
    (hsum : Summable (fun n : ℕ ↦ ‖g (z (m + n))‖ ^ 2))
    (henergy : (∑' n : ℕ, ‖g (z (m + n))‖ ^ 2) ≤ 2 * F (z m))
    (hu : IsStrongTrajectory A (z m) u) :
    ∀ t : NNReal,
      let n := ⌊(t : ℝ)⌋₊
      let w := AffineMap.lineMap (z (m + n)) (z (m + n + 1)) ((t : ℝ) - (n : ℝ))
      (∫ s in (0 : ℝ)..(t : ℝ), ‖g (u s.toNNReal)‖ ^ 2) ≤ F (z m) ∧
        ‖w - u t‖ ^ 2 ≤ 7 * F (z m) := by
  let V (s : ℝ) := u s.toNNReal
  let J (s : ℝ) := ‖g (V s)‖ ^ 2
  have hVc : Continuous V := hu.2.1.comp continuous_real_toNNReal
  have hJ : Continuous J := (hlip.continuous.comp hVc).norm.pow 2
  let k (n : ℕ) := g (z (m + n))
  let w (n : ℕ) (s : ℝ) := z (m + n) - (s - (n : ℝ)) • k n
  have hw0 (n : ℕ) : w n n = z (m + n) := by simp [w]
  have hw1 (n : ℕ) : w n ((n : ℝ) + 1) = z (m + n + 1) := by
    simp [w, k, hstep]
  -- Monotonicity controls the node-to-flow difference. The affine displacement
  -- from the node contributes one squared gradient term from each trajectory.
  have hcell (n : ℕ) (b : ℝ) (hnb : (n : ℝ) ≤ b) (hb : b ≤ (n : ℝ) + 1) :
      ‖w n b - V b‖ ^ 2 - ‖z (m + n) - V n‖ ^ 2 ≤
        3 * ‖k n‖ ^ 2 + ∫ s in (n : ℝ)..b, J s := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hv : AbsolutelyContinuousOnInterval V n b :=
      (hu.2.2.1 b (hn0.trans hnb)).mono (by
        rw [Set.uIcc_of_le hnb, Set.uIcc_of_le (hn0.trans hnb)]
        exact Set.Icc_subset_Icc_left hn0)
    have hwLip : LipschitzWith ‖k n‖₊ (w n) := by
      apply LipschitzWith.of_dist_le_mul
      intro r s
      have heq : w n r - w n s = (s - r) • k n := by dsimp [w]; module
      rw [dist_eq_norm, heq, norm_smul, dist_eq_norm, norm_sub_rev r s]
      exact mul_comm _ _ |>.le
    have hw : AbsolutelyContinuousOnInterval (w n) n b :=
      hwLip.lipschitzOnWith.absolutelyContinuousOnInterval
    have hE := baillon_ac_norm_sq (hw.sub hv)
    have hB : Continuous (fun s => 3 * ‖k n‖ ^ 2 + J s) := continuous_const.add hJ
    have hle := baillon_ac_deriv_bound hnb hE (hB.intervalIntegrable n b) (by
      filter_upwards [baillon_flow_deriv hgraph hu hn0 (b := b),
        ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (n : ℝ)) (b := b))]
        with s hs hns
      have hwd : HasDerivAt (w n) (-k n) s := by
        simpa only [w, id_eq, one_smul] using
          (((hasDerivAt_id s).sub_const (n : ℝ)).smul_const (k n)).const_sub (z (m + n))
      change HasDerivAt V (-g (V s)) s at hs
      rw [((hwd.sub hs).norm_sq).deriv]
      change 2 * inner ℝ (w n s - V s) (-k n - -g (V s)) ≤ _
      have hzn : k n ∈ A (z (m + n)) := by rw [hgraph]; simp [k]
      have hVn : g (V s) ∈ A (V s) := by rw [hgraph]; simp
      have hmono := hA (g (V s)) hVn (k n) hzn
      have hθ0 : 0 ≤ s - (n : ℝ) := sub_nonneg.mpr hns.1.le
      have hθ1 : s - (n : ℝ) ≤ 1 := by linarith [hns.2.trans hb]
      have hdiff : w n s - V s =
          (z (m + n) - V s) + (-((s - (n : ℝ)) • k n)) := by dsimp [w]; abel
      have hre : -k n - -g (V s) = g (V s) - k n := by abel
      have hinner : inner ℝ (z (m + n) - V s) (g (V s) - k n) =
          -inner ℝ (g (V s) - k n) (V s - z (m + n)) := by
        calc
          _ = inner ℝ (g (V s) - k n) (-(V s - z (m + n))) := by
            rw [neg_sub, real_inner_comm]
          _ = _ := inner_neg_right _ _
      rw [hre, hdiff, inner_add_left, hinner]
      have hneg : ‖-((s - (n : ℝ)) • k n)‖ ≤ ‖k n‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ1
      have hb' := (real_inner_le_norm (-((s - (n : ℝ)) • k n)) (g (V s) - k n)).trans
        (mul_le_mul hneg (norm_sub_le _ _) (norm_nonneg _) (norm_nonneg _))
      change _ ≤ 3 * ‖k n‖ ^ 2 + ‖g (V s)‖ ^ 2
      nlinarith [sq_nonneg (‖g (V s)‖ - ‖k n‖)])
    change ‖w n b - V b‖ ^ 2 - ‖w n n - V n‖ ^ 2 ≤
      ∫ s in (n : ℝ)..b, 3 * ‖k n‖ ^ 2 + J s at hle
    rw [hw0, intervalIntegral.integral_add (continuous_const.intervalIntegrable n b)
      (hJ.intervalIntegrable n b), intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : b - (n : ℝ) ≤ 1 := by linarith
    nlinarith [mul_le_of_le_one_left (show 0 ≤ 3 * ‖k n‖ ^ 2 by positivity) hlen]
  have hsum' (n : ℕ) :
      ‖z (m + n) - V n‖ ^ 2 ≤
        3 * (∑ i ∈ Finset.range n, ‖k i‖ ^ 2) + ∫ s in (0 : ℝ)..(n : ℝ), J s := by
    induction n with
    | zero => simp [V, hu.1]
    | succ n ih =>
      have h := hcell n ((n : ℝ) + 1) (by linarith) le_rfl
      rw [hw1] at h
      rw [Nat.cast_succ, Finset.sum_range_succ, ←
        intervalIntegral.integral_add_adjacent_intervals (hJ.intervalIntegrable 0 n)
          (hJ.intervalIntegrable n ((n : ℝ) + 1)), Nat.add_succ]
      linarith only [h, ih]
  intro t
  let n := ⌊(t : ℝ)⌋₊
  have hnt : (n : ℝ) ≤ t := Nat.floor_le t.property
  have ht1 : (t : ℝ) ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have henergy' : (∫ s in (0 : ℝ)..(t : ℝ), J s) ≤ F (z m) := by
    have he := baillon_flow_energy_identity hconvex hderiv hlip hgraph hu
      (a := 0) (b := t) le_rfl t.property
    calc
      _ = F (z m) - F (u t) := by simpa [J, V, hu.1] using he.symm
      _ ≤ _ := sub_le_self _ (hnonneg _)
  refine ⟨henergy', ?_⟩
  have h := hcell n t hnt ht1
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hJ.intervalIntegrable 0 n) (hJ.intervalIntegrable n t)
  have hpartial := hsum.sum_le_tsum (Finset.range (n + 1)) (fun i _ => sq_nonneg _)
  change (∑ i ∈ Finset.range (n + 1), ‖k i‖ ^ 2) ≤ _ at hpartial
  rw [Finset.sum_range_succ] at hpartial
  have hw_eq : AffineMap.lineMap (z (m + n)) (z (m + n + 1)) ((t : ℝ) - (n : ℝ)) =
      w n t := by
    rw [AffineMap.lineMap_apply_module', hstep]
    dsimp [w, k]
    module
  change ‖AffineMap.lineMap (z (m + n)) (z (m + n + 1)) ((t : ℝ) - (n : ℝ)) -
    u t‖ ^ 2 ≤ 7 * F (z m)
  rw [hw_eq]
  have htV : V t = u t := by simp [V]
  rw [← htV]
  linarith only [h, hsum' n, hadd, hpartial, henergy, henergy']

end HilbertSpace

/-- Every strong trajectory of the convex potential with unique zero
converges weakly to zero. -/
private lemma baillon_flow_weak_limit
    {F : SequenceHilbertSpace → ℝ} {g : SequenceHilbertSpace → SequenceHilbertSpace}
    {A : SetValuedOperator SequenceHilbertSpace SequenceHilbertSpace}
    {x : SequenceHilbertSpace} {u : NNReal → SequenceHilbertSpace}
    (hnonneg : ∀ y, 0 ≤ F y) (hzero : ∀ y, F y = 0 ↔ y = 0)
    (hconvex : ConvexOn ℝ Set.univ F) (hderiv : ∀ y, HasFDerivAt F (innerSL ℝ (g y)) y)
    (hlip : LipschitzWith 1 g) (hgraph : ∀ y, A y = {g y})
    (hu : IsStrongTrajectory A x u) :
    Tendsto (fun t ↦ toWeakSpace ℝ SequenceHilbertSpace (u t)) atTop
      (nhds (toWeakSpace ℝ SequenceHilbertSpace 0)) := by
  let V (t : ℝ) := u t.toNNReal
  have hVc : Continuous V := hu.2.1.comp continuous_real_toNNReal
  have hF0 : F 0 = 0 := (hzero 0).2 rfl
  have hdec {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : F (V t) ≤ F (V s) := by
    have he := baillon_flow_energy_identity hconvex hderiv hlip hgraph hu hs hst
    have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) hst
      (fun r => sq_nonneg ‖g (V r)‖)
    change F (V s) - F (V t) = _ at he
    linarith
  have hFc : Continuous (fun s => F (V s)) :=
    ((fun y => (hderiv y).continuousAt) |> continuous_iff_continuousAt.mpr).comp hVc
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖V t‖ ^ 2 + 2 * (t * F (V t)) ≤ ‖x‖ ^ 2 := by
    have hV : AbsolutelyContinuousOnInterval V 0 t := hu.2.2.1 t ht
    have hE := baillon_ac_norm_sq hV
    have hB : Continuous (fun s => -2 * F (V s)) := continuous_const.mul hFc
    have h := baillon_ac_deriv_bound ht hE (hB.intervalIntegrable 0 t) (by
      filter_upwards [baillon_flow_deriv hgraph hu (b := t) (a := 0) le_rfl] with s hs
      change HasDerivAt V (-g (V s)) s at hs
      rw [hs.norm_sq.deriv, inner_neg_right]
      have hh := baillon_convex_support hconvex hderiv (V s) 0
      rw [hF0, zero_sub, inner_neg_right, real_inner_comm] at hh
      change _ ≤ -2 * F (V s)
      linarith)
    have hi := intervalIntegral.integral_mono_on (μ := volume) ht
      (continuous_const.intervalIntegrable 0 t) (hFc.intervalIntegrable 0 t)
      (fun s hs => hdec hs.1 hs.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    rw [intervalIntegral.integral_const_mul] at h
    have hV0 : V 0 = x := by simpa [V] using hu.1
    rw [hV0] at h
    linarith
  have hU (t : NNReal) : V t = u t := by simp [V]
  have hnorm (t : NNReal) : ‖u t‖ ≤ ‖x‖ := by
    have hh := hbound t t.property
    rw [hU] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((le_add_of_nonneg_right
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg t.property (hnonneg (u t))))).trans hh)
  have hF : Tendsto (fun t : NNReal => F (u t)) atTop (nhds 0) := by
    refine tendsto_order.2 ⟨fun ε hε => Eventually.of_forall (fun t => hε.trans_le (hnonneg _)),
      fun ε hε => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ ^ 2 / (2 * ε))
    refine eventually_atTop.2 ⟨(n : NNReal), fun t ht => ?_⟩
    have hnt : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hlt := (div_lt_iff₀ (show 0 < 2 * ε by positivity)).mp (hn.trans_le hnt)
    have hh := hbound t t.property
    rw [hU] at hh
    by_contra! hc
    have hmul := mul_le_mul_of_nonneg_left hc t.property
    nlinarith [sq_nonneg ‖u t‖]
  apply Filter.tendsto_of_subseq_tendsto
  intro ts hts
  have hb : Bornology.IsBounded (Set.range (u ∘ ts)) := by
    apply (Metric.isBounded_closedBall (x := (0 : SequenceHilbertSpace)) (r := ‖x‖)).subset
    rintro _ ⟨n, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, Function.comp_apply] using hnorm (ts n)
  obtain ⟨y, φ, hφ, hy⟩ := bounded_sequence_has_weakly_convergent_subsequence (u ∘ ts) hb
  -- The supporting affine functional at the weak limit bounds its potential
  -- by the limiting values along the trajectory.
  have hsub := hts.comp hφ.tendsto_atTop
  have hi := tendsto_apply_of_tendsto_toWeakSpace hy (innerSL ℝ (g y))
  have hi' : Tendsto (fun n => F y + inner ℝ (g y) (u (ts (φ n)) - y)) atTop (nhds (F y)) := by
    simp only [innerSL_apply_apply, Function.comp_apply] at hi
    simpa only [inner_sub_right, sub_self, add_zero] using
      (tendsto_const_nhds (x := F y)).add
        (hi.sub (tendsto_const_nhds (x := inner ℝ (g y) y)))
  have hle : F y ≤ 0 := le_of_tendsto_of_tendsto' hi' (hF.comp hsub)
    (fun n => baillon_convex_support hconvex hderiv y (u (ts (φ n))))
  have hy0 := (hzero y).1 (le_antisymm hle (hnonneg y))
  exact ⟨φ, hy0 ▸ hy⟩

theorem baillon_weak_not_strong_example : ∃ (f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal)
    (x xstar : lp (fun _ : ℕ ↦ ℝ) 2)
    (A : SetValuedOperator (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2))
    (S : ContractiveSemigroup (closure (ERealFunction.effectiveDom f)))
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f),
    A = subdifferential f hproper hconvex ∧ IsGeneratedMildSemigroup A S ∧
    ∃ hx : x ∈ closure (ERealFunction.effectiveDom f),
      f xstar = sInf (Set.range f) ∧
      Filter.Tendsto
        (fun t : NNReal ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (S.toFun t ⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℝ) 2))
        Filter.atTop (nhds (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xstar)) ∧
      ¬ Filter.Tendsto
        (fun t : NNReal ↦ (S.toFun t ⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℝ) 2))
        Filter.atTop (nhds xstar) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst j
      simp [e]
    · simp [e, lp.inner_single_left, hij]
  have heWeak : Filter.Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (e n))
      Filter.atTop (nhds (0 : WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) :=
    orthonormal_sequence_tendsto_zero_weakly e he
  have heNotStrong : ¬ Filter.Tendsto e Filter.atTop
      (nhds (0 : lp (fun _ : ℕ ↦ ℝ) 2)) :=
    orthonormal_sequence_not_tendsto_zero_strongly e he
  obtain ⟨K, L, p, q, z, δ, hK, hL, hKL, hp, hq, hstep, hδ, hz⟩ :=
    baillon_discrete_witness
  let F : SequenceHilbertSpace → ℝ :=
    fun x => (Metric.infDist x K ^ 2 + Metric.infDist x L ^ 2) / 4
  let g : SequenceHilbertSpace → SequenceHilbertSpace := fun x => x - (1 / 2 : ℝ) • (p x + q x)
  let f : SequenceHilbertSpace → EReal := fun x => F x
  obtain ⟨hnonneg, hzero, hgzero, hconvex, hderiv, hlip, hfirm, hclosed,
      hproper, hc, hgraph, hmax⟩ :=
    baillon_convex_potential hK hL K.convex L.convex hKL hp hq
  let A := subdifferential f hproper hc
  have hA : A.IsMaximalMonotone := hmax
  have hgrad (n : ℕ) : z (n + 1) = z n - g (z n) := by
    rw [hstep]
    dsimp [g]
    abel
  have hFzero : F 0 = 0 := (hzero 0).2 rfl
  obtain ⟨hF, hs⟩ := baillon_discrete_energy hnonneg hFzero hgzero hconvex hderiv hlip hfirm hgrad
  have hsmall : ∀ᶠ m in atTop, F (z m) < δ ^ 2 / 28 :=
    hF.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ ^ 2 / 28))
  obtain ⟨m, hm⟩ := hsmall.exists
  have hdom (y : SequenceHilbertSpace) : y ∈ A.dom := by
    apply (SetValuedOperator.mem_dom_iff A y).mpr
    exact ⟨g y, by change g y ∈ A y; rw [show A y = {g y} from hgraph y]; simp⟩
  have hdomeq : A.dom = ERealFunction.effectiveDom f := by
    ext y
    have hy : y ∈ ERealFunction.effectiveDom f :=
      (ERealFunction.mem_effectiveDom_iff_exists_real f y).mpr ⟨F y, rfl⟩
    exact iff_of_true (hdom y) hy
  obtain ⟨S, hS⟩ := maximal_monotone_generates_contractive_semigroup A hA
  have hgen : ∃ S : ContractiveSemigroup (closure (ERealFunction.effectiveDom f)),
      IsGeneratedMildSemigroup A S := by
    rw [← hdomeq]
    exact ⟨S, hS⟩
  obtain ⟨S', hS'⟩ := hgen
  have hx : z m ∈ closure (ERealFunction.effectiveDom f) :=
    subset_closure (hdomeq ▸ hdom (z m))
  let u : NNReal → SequenceHilbertSpace := fun t => S'.toFun t ⟨z m, hx⟩
  have hu : IsStrongTrajectory A (z m) u := by
    obtain ⟨_, hs'⟩ := hS'
    exact ((hs' ⟨z m, hx⟩).2 (hdom (z m))).1
  refine ⟨f, z m, 0, A, S', hproper, hclosed, hc, rfl, hS', hx, ?_, ?_, ?_⟩
  · apply le_antisymm
    · apply le_sInf
      rintro _ ⟨y, rfl⟩
      change (F 0 : EReal) ≤ (F y : EReal)
      rw [EReal.coe_le_coe_iff, hFzero]
      exact hnonneg y
    · exact sInf_le ⟨0, rfl⟩
  · exact baillon_flow_weak_limit hnonneg hzero hconvex hderiv hlip hgraph hu
  · change ¬ Tendsto u atTop (nhds 0)
    intro ht
    have hnat := ht.comp (tendsto_natCast_atTop_atTop (R := NNReal))
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp hnat (δ / 2) (by positivity))
    have hn' : ‖u (n : NNReal)‖ < δ / 2 := by simpa [dist_zero_right] using hn n le_rfl
    have hcomparison :=
      (baillon_flow_comparison hnonneg hconvex hderiv hlip hA.1 hgraph hgrad
        (hs m).1 (hs m).2 hu (n : NNReal)).2
    simp only [NNReal.coe_natCast, Nat.floor_natCast, sub_self, AffineMap.lineMap_apply_zero]
      at hcomparison
    have hd : ‖z (m + n) - u (n : NNReal)‖ < δ / 2 := by
      by_contra! h
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ δ / 2) (norm_nonneg _)).mpr h
      change ‖z (m + n) - u (n : NNReal)‖ ^ 2 ≤ 7 * F (z m) at hcomparison
      linarith only [hsq, hcomparison, hm]
    have htriangle := norm_sub_le (z (m + n) - u (n : NNReal)) (-u (n : NNReal))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htriangle
    linarith [hz (m + n)]
end Guler1991
