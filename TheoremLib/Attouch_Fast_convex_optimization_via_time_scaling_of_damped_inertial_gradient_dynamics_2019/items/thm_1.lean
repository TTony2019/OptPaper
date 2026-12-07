import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1

namespace AttouchChbaniRiahi2019

open Filter

def HGammaBeta (t0 : ℝ) (γ β : ℝ → ℝ) : Prop :=
  ∀ t ≥ t0, Gamma t0 γ t * deriv β t ≤ β t * (3 - 2 * γ t * Gamma t0 γ t)

/-- The growth condition with the derivative taken on the time half-line. -/
def HGammaBetaOn (t0 : ℝ) (γ β : ℝ → ℝ) : Prop :=
  ∀ t ≥ t0, Gamma t0 γ t * derivWithin β (Set.Ici t0) t ≤
    β t * (3 - 2 * γ t * Gamma t0 γ t)

/-- Derivative of the anchor function along a classical trajectory. -/
theorem h_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v : ℝ → H) (z : H) {t : ℝ} (hx : HasDerivAt x (v t) t) :
    HasDerivAt (h x z) (inner ℝ (v t) (x t - z)) t := by
  unfold h
  convert (hx.sub_const z).norm_sq.const_mul (1 / 2 : ℝ) using 1
  all_goals simp [real_inner_comm]

/-- Derivative of the mechanical energy along the classical IGS equation. -/
theorem W_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H) {t : ℝ}
    (hβ : HasDerivAt β (deriv β t) t)
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-γ t • v t - β t • gradΦ (x t)) t)
    (hgrad : HasGradientAt Φ (gradΦ (x t)) (x t)) :
    HasDerivAt (W β Φ m x v)
      (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) t := by
  have hΦ : HasDerivAt (fun s => Φ (x s)) (inner ℝ (gradΦ (x t)) (v t)) t :=
    hgrad.hasFDerivAt.comp_hasDerivAt t hx
  unfold W
  convert (hv.norm_sq.const_mul (1 / 2 : ℝ)).add (hβ.mul (hΦ.sub_const m)) using 1
  all_goals simp [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_comm]

/-- Derivative of the inner-product form of the anchor derivative. -/
theorem anchor_inner_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (γ β : ℝ → ℝ) (gradΦ : H → H) (x v : ℝ → H) (z : H) {t : ℝ}
    (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-γ t • v t - β t • gradΦ (x t)) t) :
    HasDerivAt (fun s => inner ℝ (v s) (x s - z))
      (inner ℝ (-γ t • v t - β t • gradΦ (x t)) (x t - z) + ‖v t‖ ^ 2) t := by
  convert hv.inner ℝ (hx.sub_const z) using 1
  all_goals simp [add_comm]

/-- A minimizer makes the objective gap nonnegative. -/
theorem objective_gap_nonneg
    {H : Type*} (Φ : H → ℝ) (m : ℝ) (z y : H)
    (hz : ∀ w, Φ z ≤ Φ w) (hm : m = Φ z) : 0 ≤ Φ y - m := by
  rw [hm]
  exact sub_nonneg.mpr (hz y)

/-- First-order support inequality for a differentiable convex potential. -/
private theorem convex_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : H → ℝ) (gradΦ : H → H) (hconvex : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y) (u w : H) :
    Φ u - Φ w ≤ inner ℝ (gradΦ u) (u - w) := by
  let L : ℝ → H := AffineMap.lineMap u w
  have hL : ConvexOn ℝ Set.univ (fun s : ℝ => Φ (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconvex.comp_affineMap (AffineMap.lineMap u w)
  have hline : HasDerivAt L (w - u) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id 0).smul_const (w - u)) using 1
    · ext s
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hderiv : HasDerivAt (fun s : ℝ => Φ (L s))
      (inner ℝ (gradΦ u) (w - u)) 0 := by
    have hΦL : HasFDerivAt Φ (innerSL ℝ (gradΦ u)) (L 0) := by
      simpa [L, AffineMap.lineMap_apply_module'] using (hgrad u).hasFDerivAt
    simpa [L, AffineMap.lineMap_apply_module'] using hΦL.comp_hasDerivAt 0 hline
  have hslope := hL.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradΦ u) (w - u) = -inner ℝ (gradΦ u) (u - w) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

/-- The ordinary derivative formula for `Gamma` at an interior point only
needs continuity on the time half-line. -/
private theorem gamma_hasDerivAt_on_tail (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) t := by
  have hp_ne : ∀ u, t0 ≤ u → p t0 γ u ≠ 0 := by
    intro u hu
    simp [p]
  have hp_deriv : ∀ u, t0 ≤ u →
      HasDerivWithinAt (p t0 γ) (γ u * p t0 γ u) (Set.Ici t0) u := by
    intro u hu
    have hInt : IntervalIntegrable γ MeasureTheory.volume t0 u :=
      (hγ.mono (by
        intro s hs
        have hs' : s ∈ Set.Icc t0 u := by simpa [Set.uIcc_of_le hu] using hs
        exact hs'.1)).intervalIntegrable
    have hprim : HasDerivWithinAt (fun w => ∫ s in t0..w, γ s) (γ u)
        (Set.Ici t0) u := by
      rcases hu.eq_or_lt with rfl | hlt
      · apply intervalIntegral.integral_hasDerivWithinAt_right hInt
          (s := Set.Ici t0) (t := Set.Ioi t0)
        · exact ⟨Set.Ioi t0, self_mem_nhdsWithin,
            (hγ.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
        · exact (hγ.continuousWithinAt (by simp)).mono Set.Ioi_subset_Ici_self
      · exact (intervalIntegral.integral_hasDerivAt_right hInt
          ⟨Set.Ici t0, Ici_mem_nhds hlt, hγ.aestronglyMeasurable measurableSet_Ici⟩
          (hγ.continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..u, γ s)).comp_hasDerivWithinAt u hprim
    have hpexp : HasDerivWithinAt (fun w => Real.exp (∫ s in t0..w, γ s))
        (Real.exp (∫ s in t0..u, γ s) * γ u) (Set.Ici t0) u := by
      simpa only [Function.comp_apply] using hexp
    convert hpexp using 1
    all_goals simp [p]
    all_goals ring
  have hp_cont : ContinuousOn (p t0 γ) (Set.Ici t0) := fun u hu =>
    (hp_deriv u hu).continuousWithinAt
  let f : ℝ → ℝ := fun s => (p t0 γ s)⁻¹
  let T : ℝ → ℝ := fun u => ∫ s, if u ≤ s then f s else 0
  let F : ℝ → ℝ := fun u => ∫ s in Set.Ioi u, f s
  have hf_cont : ContinuousOn f (Set.Ici t0) := fun u hu =>
    (hp_cont u hu).inv₀ (hp_ne u hu)
  have hTF : ∀ u, T u = F u := by
    intro u
    change (∫ s, if u ≤ s then f s else 0) = ∫ s in Set.Ioi u, f s
    rw [show (fun s => if u ≤ s then f s else 0) = (Set.Ici u).indicator f by
      funext s
      simp [Set.indicator], MeasureTheory.integral_indicator measurableSet_Ici,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
  have hlocal : T =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => F t - ∫ s in t..u, f s := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hTF u]
    have hft : MeasureTheory.IntegrableOn f (Set.Ioi t) :=
      hH0.mono_set (by intro x hx; exact le_trans ht.le (le_of_lt hx))
    have hfu : MeasureTheory.IntegrableOn f (Set.Ioi u) :=
      hH0.mono_set (by intro x hx; exact le_trans hu (le_of_lt (show u < x from hx)))
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi' hft hfu
    dsimp [F] at hsub ⊢
    linarith
  have hprim : HasDerivWithinAt (fun u => F t - ∫ s in t..u, f s) (-(f t))
      (Set.Ici t0) t := by
    have hderiv : HasDerivWithinAt (fun u => ∫ s in t..u, f s) (f t)
        (Set.Ici t0) t := by
      exact (intervalIntegral.integral_hasDerivAt_right (by simp)
        ⟨Set.Ici t0, Ici_mem_nhds ht, hf_cont.aestronglyMeasurable measurableSet_Ici⟩
        (hf_cont.continuousAt (Ici_mem_nhds ht))).hasDerivWithinAt
    exact hderiv.const_sub (F t)
  have hT : HasDerivWithinAt T (-(f t)) (Set.Ici t0) t := by
    apply hprim.congr_of_eventuallyEq hlocal
    simp [T, hTF]
  have hprod := (hp_deriv t ht.le).mul hT
  have hGamma_local : Gamma t0 γ =ᶠ[nhdsWithin t (Set.Ici t0)] fun u => p t0 γ u * T u := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    change p t0 γ u * ∫ s in Set.Ici u, (p t0 γ s)⁻¹ = p t0 γ u * T u
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF u).symm
  have hGamma_t : Gamma t0 γ t = p t0 γ t * T t := by
    change p t0 γ t * ∫ s in Set.Ici t, (p t0 γ s)⁻¹ = p t0 γ t * T t
    congr 1
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    simpa [T, F, f] using (hTF t).symm
  have hder := hprod.congr_of_eventuallyEq hGamma_local hGamma_t
  have hwithin : HasDerivWithinAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) (Set.Ici t0) t := by
    convert hder using 1
    dsimp [f]
    field_simp [hp_ne t ht.le]
    rw [hGamma_t]
    ring
  exact hwithin.hasDerivAt (Ici_mem_nhds ht)

/-- The tail integral occurring in `Gamma` has derivative `-1 / p` away
from the initial endpoint. -/
private theorem tail_hasDerivAt (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) {t : ℝ} (ht : t0 < t) :
    HasDerivAt (fun u => ∫ s in Set.Ici u, (p t0 γ s)⁻¹) (-(p t0 γ t)⁻¹) t := by
  have hp_int : IntervalIntegrable γ MeasureTheory.volume t0 t :=
    (hγ.mono (by
      intro s hs
      have hs' : s ∈ Set.Icc t0 t := by simpa [Set.uIcc_of_le ht.le] using hs
      exact hs'.1)).intervalIntegrable
  have hp_prim : HasDerivAt (fun u => ∫ s in t0..u, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right hp_int
      ⟨Set.Ici t0, Ici_mem_nhds ht, hγ.aestronglyMeasurable measurableSet_Ici⟩
      (hγ.continuousAt (Ici_mem_nhds ht))
  have hp : HasDerivAt (p t0 γ) (γ t * p t0 γ t) t := by
    have hexp := (Real.hasDerivAt_exp (∫ s in t0..t, γ s)).comp t hp_prim
    convert hexp using 1
    all_goals simp [p]
    all_goals ring
  have hG := gamma_hasDerivAt_on_tail t0 γ hγ hH0 ht
  have hp_ne : ∀ u : ℝ, p t0 γ u ≠ 0 := by intro u; simp [p]
  have hquot : HasDerivAt (fun u => Gamma t0 γ u / p t0 γ u)
      (((γ t * Gamma t0 γ t - 1) * p t0 γ t -
        Gamma t0 γ t * (γ t * p t0 γ t)) / (p t0 γ t) ^ 2) t := by
    convert hG.div hp (hp_ne t) using 1
  have hident : (fun u => Gamma t0 γ u / p t0 γ u) =
      fun u => ∫ s in Set.Ici u, (p t0 γ s)⁻¹ := by
    funext u
    unfold Gamma
    field_simp [hp_ne u]
  rw [hident] at hquot
  convert hquot using 1
  field_simp [hp_ne t]
  ring

/-- Positivity of the tail factor on the interior of the time half-line. -/
private theorem gamma_pos (t0 : ℝ) (γ : ℝ → ℝ) (hH0 : H0 t0 γ)
    {t : ℝ} (ht : t0 ≤ t) : 0 < Gamma t0 γ t := by
  have hp : 0 < p t0 γ t := Real.exp_pos _
  have htail : 0 < ∫ s in Set.Ici t, (p t0 γ s)⁻¹ := by
    apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun s =>
        (inv_pos.mpr (show 0 < p t0 γ s from Real.exp_pos _)).le)
      (hH0.mono_set (by intro s hs; exact ht.trans hs))).2
    have hsupp : Function.support (fun s : ℝ => (p t0 γ s)⁻¹) = Set.univ := by
      ext s
      simp [Function.mem_support, ne_eq, p]
    rw [hsupp]
    simp
  exact mul_pos hp htail

/-- Theorem 2.1 on the paper's time half-line, using right derivatives at its endpoint. -/
theorem theorem_2_1_on
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (_hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hγcont : ContinuousOn γ (Set.Ici t0)) (_hβcont : ContinuousOn β (Set.Ici t0))
    (_hγ : ∀ t ≥ t0, 0 ≤ γ t) (hβ : ∀ t ≥ t0, 0 < β t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hβdiff : ∀ t ≥ t0, DifferentiableWithinAt ℝ β (Set.Ici t0) t)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-γ t • v t - β t • gradΦ (x t)) (Set.Ici t0) t)
    (hHG : HGammaBetaOn t0 γ β) :
    (∃ C : ℝ, ∀ᶠ t in atTop, |Φ (x t) - m| ≤ C / (β t * Gamma t0 γ t ^ 2)) ∧
      Bornology.IsBounded (x '' Set.Ici t0) := by
  have hxdiff_at {t : ℝ} (ht : t0 < t) : HasDerivAt x (v t) t :=
    (hxdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hvdiff_at {t : ℝ} (ht : t0 < t) :
      HasDerivAt v (-γ t • v t - β t • gradΦ (x t)) t :=
    (hvdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hβdiff_at {t : ℝ} (ht : t0 < t) : HasDerivAt β (deriv β t) t :=
    ((hβdiff t ht.le).differentiableAt (Ici_mem_nhds ht)).hasDerivAt
  rcases hmin with ⟨z, hzmin, hm⟩
  have hgap_nonneg : ∀ t, 0 ≤ Φ (x t) - m := fun t =>
    objective_gap_nonneg Φ m z (x t) hzmin hm
  have hGamma_deriv : ∀ ⦃t : ℝ⦄, t0 < t →
      HasDerivAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) t := by
    intro t ht
    exact gamma_hasDerivAt_on_tail t0 γ hγcont hH0 ht
  have htail_deriv : ∀ ⦃t : ℝ⦄, t0 < t →
      HasDerivAt (fun u => ∫ s in Set.Ici u, (p t0 γ s)⁻¹) (-(p t0 γ t)⁻¹) t := by
    intro t ht
    exact tail_hasDerivAt t0 γ hγcont hH0 ht
  have hsupport : ∀ t : ℝ,
      Φ (x t) - m ≤ inner ℝ (gradΦ (x t)) (x t - z) := by
    intro t
    have hs := convex_support Φ gradΦ hconvex hgrad (x t) z
    rw [← hm] at hs
    exact hs
  have hanchor : ∀ ⦃t : ℝ⦄, t0 < t →
      deriv (fun s => inner ℝ (v s) (x s - z)) t +
          γ t * deriv (h x z) t ≤
        ‖v t‖ ^ 2 - β t * (Φ (x t) - m) := by
    intro t ht
    have hh : deriv (h x z) t = inner ℝ (v t) (x t - z) :=
      (h_hasDerivAt x v z (hxdiff_at ht)).deriv
    have hi : deriv (fun s => inner ℝ (v s) (x s - z)) t =
        inner ℝ (-γ t • v t - β t • gradΦ (x t)) (x t - z) + ‖v t‖ ^ 2 :=
      (anchor_inner_hasDerivAt γ β gradΦ x v z (hxdiff_at ht)
        (hvdiff_at ht)).deriv
    rw [hh, hi]
    have hβt : 0 < β t := hβ t ht.le
    have hs := hsupport t
    simp only [inner_sub_left, real_inner_smul_left]
    nlinarith
  let c : ℝ := t0 + 1
  have hc : t0 < c := by
    dsimp [c]
    linarith
  have henergy_deriv : ∀ ⦃t : ℝ⦄, t0 < t →
      HasDerivAt (energy t0 γ β Φ m x v z)
        (Gamma t0 γ t ^ 2 * (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) +
          (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1)) * W β Φ m x v t +
          inner ℝ (v t) (x t - z) +
          (γ t * Gamma t0 γ t - 1) * inner ℝ (v t) (x t - z) +
          Gamma t0 γ t *
            (inner ℝ (-γ t • v t - β t • gradΦ (x t)) (x t - z) + ‖v t‖ ^ 2)) t := by
    intro t ht
    have hlocal : energy t0 γ β Φ m x v z =ᶠ[nhds t]
        fun s => Gamma t0 γ s ^ 2 * W β Φ m x v s + h x z s +
          Gamma t0 γ s * inner ℝ (v s) (x s - z) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      have hhs : deriv (h x z) s = inner ℝ (v s) (x s - z) :=
        (h_hasDerivAt x v z (hxdiff_at hs)).deriv
      simp only [energy, hhs]
    have hW := W_hasDerivAt γ β Φ gradΦ m x v
      (hβdiff_at ht) (hxdiff_at ht) (hvdiff_at ht) (hgrad (x t))
    have hG := hGamma_deriv ht
    have hh := h_hasDerivAt x v z (hxdiff_at ht)
    have hA := anchor_inner_hasDerivAt γ β gradΦ x v z (hxdiff_at ht) (hvdiff_at ht)
    have hraw := (((hG.pow 2).mul hW).add hh).add (hG.mul hA)
    convert hraw.congr_of_eventuallyEq hlocal using 1
    all_goals simp only [Pi.pow_apply]
    all_goals ring
  have henergy_le : ∀ ⦃t : ℝ⦄, t0 < t →
      deriv (energy t0 γ β Φ m x v z) t ≤
        (Φ (x t) - m) * Gamma t0 γ t *
          (Gamma t0 γ t * deriv β t + β t * (2 * γ t * Gamma t0 γ t - 3)) := by
    intro t ht
    have hd := (henergy_deriv ht).deriv
    have hW : W β Φ m x v t = (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) := rfl
    have hG : 0 < Gamma t0 γ t := gamma_pos t0 γ hH0 ht.le
    have hb : 0 < β t := hβ t ht.le
    have hs := hsupport t
    rw [hW] at hd
    simp only [inner_sub_left, real_inner_smul_left] at hd
    have hscalar : -Gamma t0 γ t * β t ≤ 0 := by nlinarith
    have hinner : -Gamma t0 γ t * β t * inner ℝ (gradΦ (x t)) (x t - z) ≤
        -Gamma t0 γ t * β t * (Φ (x t) - m) := by
      exact mul_le_mul_of_nonpos_left hs hscalar
    nlinarith [hd, hinner]
  have hEanti : AntitoneOn (energy t0 γ β Φ m x v z) (Set.Ici c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici c)
    · intro t ht
      exact (henergy_deriv (lt_of_lt_of_le hc (by simpa using ht))).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : c < t := by simpa only [interior_Ici] using ht
      exact (henergy_deriv (lt_trans hc ht')).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : c < t := by simpa only [interior_Ici] using ht
      have ht0 := hc.trans ht'
      have hineq := hHG t ht0.le
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht0)] at hineq
      have hfac : Gamma t0 γ t * deriv β t + β t *
          (2 * γ t * Gamma t0 γ t - 3) ≤ 0 := by linarith
      have hnonneg : 0 ≤ (Φ (x t) - m) * Gamma t0 γ t :=
        mul_nonneg (hgap_nonneg t) (gamma_pos t0 γ hH0 (le_trans hc.le ht'.le)).le
      exact (henergy_le (lt_trans hc ht')).trans
        (mul_nonpos_of_nonneg_of_nonpos hnonneg hfac)
  have hE_le : ∀ t, c ≤ t → energy t0 γ β Φ m x v z t ≤ energy t0 γ β Φ m x v z c := by
    intro t ht
    exact hEanti (a := c) (b := t) (by simp) (by simpa using ht) ht
  constructor
  · refine ⟨energy t0 γ β Φ m x v z c, ?_⟩
    filter_upwards [eventually_ge_atTop c] with t ht
    have ht0 : t0 ≤ t := le_trans hc.le ht
    have hh : deriv (h x z) t = inner ℝ (v t) (x t - z) :=
      (h_hasDerivAt x v z (hxdiff_at (hc.trans_le ht))).deriv
    rcases energy_completed_square t0 γ β Φ m x v z t hH0 hzmin hm (hβ t ht0).le ht0 hh with ⟨hcomp, _⟩
    have hpot : Gamma t0 γ t ^ 2 * β t * (Φ (x t) - m) ≤ energy t0 γ β Φ m x v z t := by
      rw [hcomp]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _))
    have hbound := hpot.trans (hE_le t ht)
    have hden : 0 < β t * Gamma t0 γ t ^ 2 :=
      mul_pos (hβ t ht0) (sq_pos_of_pos (gamma_pos t0 γ hH0 ht0))
    rw [abs_of_nonneg (hgap_nonneg t)]
    apply (le_div_iff₀ hden).2
    convert hbound using 1
    all_goals ring
  · let q : ℝ → ℝ := fun t => ∫ s in Set.Ici t, (p t0 γ s)⁻¹
    have hq_pos : ∀ ⦃t : ℝ⦄, t0 ≤ t → 0 < q t := by
      intro t ht
      have hG := gamma_pos t0 γ hH0 ht
      have hp : 0 < p t0 γ t := Real.exp_pos _
      change 0 < p t0 γ t * q t at hG
      nlinarith
    have hquot_deriv : ∀ (C : ℝ) ⦃t : ℝ⦄, t0 < t →
        HasDerivAt (fun s => (h x z s - C) / q s)
          ((q t * deriv (h x z) t - (-(p t0 γ t)⁻¹) * (h x z t - C)) / q t ^ 2) t := by
      intro C t ht
      have hh := h_hasDerivAt x v z (hxdiff_at ht)
      have hq := htail_deriv ht
      have hne : q t ≠ 0 := ne_of_gt (hq_pos ht.le)
      have hhd : deriv (h x z) t = inner ℝ (v t) (x t - z) := hh.deriv
      rw [hhd]
      convert (hh.sub_const C).div hq hne using 1
      all_goals dsimp [q]
      all_goals field_simp [hne]
    have hanchor_bound : ∀ ⦃t : ℝ⦄, c ≤ t →
        h x z t + Gamma t0 γ t * deriv (h x z) t ≤ energy t0 γ β Φ m x v z c := by
      intro t ht
      have ht0 : t0 ≤ t := le_trans hc.le ht
      have hh : deriv (h x z) t = inner ℝ (v t) (x t - z) :=
        (h_hasDerivAt x v z (hxdiff_at (hc.trans_le ht))).deriv
      rcases energy_completed_square t0 γ β Φ m x v z t hH0 hzmin hm
        (hβ t ht0).le ht0 hh with ⟨hcomp, _⟩
      have hpot : 0 ≤ Gamma t0 γ t ^ 2 * β t * (Φ (x t) - m) := by
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (hβ t ht0).le) (hgap_nonneg t)
      have hsquare : (1 / 2 : ℝ) * ‖x t - z + Gamma t0 γ t • v t‖ ^ 2 ≤
          energy t0 γ β Φ m x v z c := by
        calc
          _ ≤ Gamma t0 γ t ^ 2 * β t * (Φ (x t) - m) +
              (1 / 2 : ℝ) * ‖x t - z + Gamma t0 γ t • v t‖ ^ 2 :=
            le_add_of_nonneg_left hpot
          _ = energy t0 γ β Φ m x v z t := hcomp.symm
          _ ≤ _ := hE_le t ht
      rw [h, hh]
      rw [norm_add_sq_real, real_inner_smul_right] at hsquare
      rw [real_inner_comm] at hsquare
      nlinarith [sq_nonneg ‖Gamma t0 γ t • v t‖]
    let Ec : ℝ := energy t0 γ β Φ m x v z c
    have hnum_nonpos : ∀ ⦃t : ℝ⦄, c < t →
        q t * deriv (h x z) t - (-(p t0 γ t)⁻¹) * (h x z t - Ec) ≤ 0 := by
      intro t ht
      have hp : 0 < p t0 γ t := Real.exp_pos _
      have ha := hanchor_bound (le_of_lt ht)
      have hrewrite :
          q t * deriv (h x z) t - (-(p t0 γ t)⁻¹) * (h x z t - Ec) =
            (h x z t + Gamma t0 γ t * deriv (h x z) t - Ec) / p t0 γ t := by
        dsimp [q, Ec]
        unfold Gamma
        field_simp [ne_of_gt hp]
        ring
      rw [hrewrite]
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact hp.le
    have hquot_anti : AntitoneOn (fun t => (h x z t - Ec) / q t) (Set.Ici c) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici c)
      · intro t ht
        exact (hquot_deriv Ec (lt_of_lt_of_le hc (by simpa using ht))).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : c < t := by simpa only [interior_Ici] using ht
        exact (hquot_deriv Ec (lt_trans hc ht')).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : c < t := by simpa only [interior_Ici] using ht
        have hn := hnum_nonpos ht'
        rw [(hquot_deriv Ec (lt_trans hc ht')).deriv]
        exact div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)
    have hq_le : ∀ ⦃t : ℝ⦄, c ≤ t → q t ≤ q c := by
      intro t ht
      dsimp [q]
      apply MeasureTheory.setIntegral_mono_set
      · exact hH0.mono_set (by
          intro s hs
          exact le_trans hc.le hs)
      · exact Filter.Eventually.of_forall (fun s =>
          (inv_pos.mpr (Real.exp_pos _)).le)
      · exact Filter.Eventually.of_forall (by
          intro s hs
          exact le_trans ht hs)
    let K : ℝ := max ((h x z c - Ec) / q c) 0
    have hK : 0 ≤ K := le_max_right _ _
    have hh_bound : ∀ ⦃t : ℝ⦄, c ≤ t → h x z t ≤ Ec + K * q c := by
      intro t ht
      have hqt : 0 < q t := hq_pos (le_trans hc.le ht)
      have hqc : 0 < q c := hq_pos hc.le
      have hquot : (h x z t - Ec) / q t ≤ (h x z c - Ec) / q c :=
        hquot_anti (by simp) (by simpa using ht) ht
      have hquotK : (h x z t - Ec) / q t ≤ K :=
        hquot.trans (le_max_left _ _)
      have hlinear : h x z t - Ec ≤ K * q t := (div_le_iff₀ hqt).mp hquotK
      have htail : K * q t ≤ K * q c :=
        mul_le_mul_of_nonneg_left (hq_le ht) hK
      linarith
    have htail : Bornology.IsBounded (x '' Set.Ici c) := by
      refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (2 * (Ec + K * q c)) + ‖z‖, ?_⟩
      intro y hy
      rcases hy with ⟨t, ht, rfl⟩
      have hh := hh_bound ht
      have hsq : ‖x t - z‖ ^ 2 ≤ 2 * (Ec + K * q c) := by
        dsimp [h] at hh
        nlinarith
      have hnorm : ‖x t - z‖ ≤ Real.sqrt (2 * (Ec + K * q c)) :=
        Real.le_sqrt_of_sq_le hsq
      calc
        ‖x t‖ = ‖(x t - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖x t - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ Real.sqrt (2 * (Ec + K * q c)) + ‖z‖ := add_le_add hnorm le_rfl
    have hxcont : ContinuousOn x (Set.Icc t0 c) := by
      intro s hs
      exact (hxdiff s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hinit : Bornology.IsBounded (x '' Set.Icc t0 c) :=
      (isCompact_Icc.image_of_continuousOn hxcont).isBounded
    apply (hinit.union htail).subset
    rintro y ⟨t, ht, rfl⟩
    rcases le_total t c with htc | hct
    · exact Set.mem_union_left _ ⟨t, ⟨ht, htc⟩, rfl⟩
    · exact Set.mem_union_right _ ⟨t, hct, rfl⟩

/-- Ambient-derivative corollary of `theorem_2_1_on` for existing callers. -/
theorem theorem_2_1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (_hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hγcont : ContinuousOn γ (Set.Ici t0)) (_hβcont : ContinuousOn β (Set.Ici t0))
    (_hγ : ∀ t ≥ t0, 0 ≤ γ t) (hβ : ∀ t ≥ t0, 0 < β t) (hH0 : H0 t0 γ)
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hβdiff : ∀ t ≥ t0, HasDerivAt β (deriv β t) t)
    (hxdiff : ∀ t ≥ t0, HasDerivAt x (v t) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivAt v (-γ t • v t - β t • gradΦ (x t)) t)
    (_hIGS : SolvesIGS t0 γ β gradΦ x v)
    (hHG : HGammaBeta t0 γ β) :
    (∃ C : ℝ, ∀ᶠ t in atTop, |Φ (x t) - m| ≤ C / (β t * Gamma t0 γ t ^ 2)) ∧
      Bornology.IsBounded (x '' Set.Ici t0) := by
  refine theorem_2_1_on t0 γ β Φ gradΦ m x v hconvex _hC1 hmin hγcont _hβcont _hγ hβ hH0
    hgrad (fun t ht => (hβdiff t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hxdiff t ht).hasDerivWithinAt)
    (fun t ht => (hvdiff t ht).hasDerivWithinAt) ?_
  intro t ht
  have hUnique : UniqueDiffWithinAt ℝ (Set.Ici t0) t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact uniqueDiffWithinAt_Ici t0
    · exact uniqueDiffWithinAt_of_mem_nhds (Ici_mem_nhds ht)
  rw [(hβdiff t ht).hasDerivWithinAt.derivWithin hUnique]
  exact hHG t ht

end AttouchChbaniRiahi2019
