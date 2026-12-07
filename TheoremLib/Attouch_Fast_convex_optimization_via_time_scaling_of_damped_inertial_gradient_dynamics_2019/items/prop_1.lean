import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.def_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.thm_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_1

namespace AttouchChbaniRiahi2019

private theorem gamma_hasDerivAt_on_tail_prop1 (t0 : ℝ) (γ : ℝ → ℝ)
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
        (Set.Ici t0) t :=
      (intervalIntegral.integral_hasDerivAt_right (by simp)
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

private theorem gamma_pos_prop1 (t0 : ℝ) (γ : ℝ → ℝ) (hH0 : H0 t0 γ)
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

private theorem gamma_continuousOn_prop1 (t0 : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t0)) (hH0 : H0 t0 γ) :
    ContinuousOn (Gamma t0 γ) (Set.Ici t0) := by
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
  have hf : MeasureTheory.IntegrableOn f (Set.Ioi t0) := by
    simpa [f] using ((integrableOn_Ici_iff_integrableOn_Ioi).mp hH0)
  have htail : ContinuousOn (fun u => ∫ s in Set.Ioi u, f s) (Set.Ici t0) :=
    hf.continuousOn_Ici_primitive_Ioi
  apply (hp_cont.mul htail).congr
  intro u hu
  dsimp [Gamma, f]
  rw [← MeasureTheory.integral_Ici_eq_integral_Ioi]

private theorem convex_support_prop1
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

/-- The integral energy estimate of Proposition 1. -/
theorem proposition_1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (t0 : ℝ) (γ β : ℝ → ℝ)
    (Φ : H → ℝ) (gradΦ : H → H) (m : ℝ) (x v : ℝ → H)
    (hconvex : ConvexOn ℝ Set.univ Φ) (hC1 : ContDiff ℝ 1 Φ)
    (hmin : ∃ z, (∀ y, Φ z ≤ Φ y) ∧ m = Φ z)
    (hβcont : ContinuousOn β (Set.Ici t0)) (hγcont : ContinuousOn γ (Set.Ici t0))
    (hgrad : ∀ y, HasGradientAt Φ (gradΦ y) y)
    (hxdiff : ∀ t ≥ t0, HasDerivWithinAt x (v t) (Set.Ici t0) t)
    (hvdiff : ∀ t ≥ t0,
      HasDerivWithinAt v (-γ t • v t - β t • gradΦ (x t)) (Set.Ici t0) t)
    (hplus : HGammaBetaPlus t0 γ β) :
    MeasureTheory.IntegrableOn (fun t => Gamma t0 γ t * W β Φ m x v t) (Set.Ici t0) := by
  rcases hmin with ⟨z, hz, hm⟩
  rcases hplus with ⟨hH0, _, hβpos, t1, ht1, ρ, hρ, hρineq⟩
  have hxAt {t : ℝ} (ht : t0 < t) : HasDerivAt x (v t) t :=
    (hxdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hvAt {t : ℝ} (ht : t0 < t) :
      HasDerivAt v (-γ t • v t - β t • gradΦ (x t)) t :=
    (hvdiff t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hβAt {t : ℝ} (ht : t1 < t) : HasDerivAt β (deriv β t) t := by
    obtain ⟨dβ, hdβ, _⟩ := hρineq t ht.le
    have hd := hdβ.hasDerivAt (Ici_mem_nhds (ht1.trans_lt ht))
    rwa [hd.deriv]
  let T : ℝ := max (t0 + 1) (t1 + 1)
  have ht0T : t0 < T := by
    dsimp [T]
    linarith [le_max_left (t0 + 1) (t1 + 1)]
  have ht1T : t1 < T := by
    dsimp [T]
    linarith [le_max_right (t0 + 1) (t1 + 1)]
  have hgap : ∀ t, 0 ≤ Φ (x t) - m := by
    intro t
    exact objective_gap_nonneg Φ m z (x t) hz hm
  have hW_nonneg : ∀ t, t0 ≤ t → 0 ≤ W β Φ m x v t := by
    intro t ht
    unfold W
    exact add_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (hβpos t ht).le (hgap t))
  have hP_nonneg : ∀ t, t0 ≤ t → 0 ≤ Gamma t0 γ t * β t * (Φ (x t) - m) := by
    intro t ht
    have hGamma : 0 ≤ Gamma t0 γ t := by
      unfold Gamma
      exact mul_nonneg (Real.exp_pos _).le
        (MeasureTheory.setIntegral_nonneg_ae
          measurableSet_Ici
          (Filter.Eventually.of_forall fun s _ =>
            inv_nonneg.mpr (Real.exp_pos _).le))
    exact mul_nonneg (mul_nonneg hGamma (hβpos t ht).le) (hgap t)
  have hW_deriv : ∀ t, t1 < t →
      HasDerivAt (W β Φ m x v)
        (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) t := by
    intro t ht
    exact W_hasDerivAt γ β Φ gradΦ m x v
      (hβAt ht) (hxAt (ht1.trans_lt ht)) (hvAt (ht1.trans_lt ht)) (hgrad (x t))
  have hstrict_tail : ∀ t, T ≤ t →
      Gamma t0 γ t * deriv β t + β t * (2 * γ t * Gamma t0 γ t - 3)
        ≤ -ρ * β t := by
    intro t ht
    obtain ⟨dβ, hdβ, hρt⟩ := hρineq t (le_trans ht1T.le ht)
    have hderiv := (hdβ.hasDerivAt (Ici_mem_nhds (ht0T.trans_le ht))).deriv
    simpa only [hderiv] using hρt
  have hGamma_deriv : ∀ ⦃t : ℝ⦄, t0 < t →
      HasDerivAt (Gamma t0 γ) (γ t * Gamma t0 γ t - 1) t := by
    intro t ht
    exact gamma_hasDerivAt_on_tail_prop1 t0 γ hγcont hH0 ht
  have hsupport : ∀ t : ℝ,
      Φ (x t) - m ≤ inner ℝ (gradΦ (x t)) (x t - z) := by
    intro t
    have hs := convex_support_prop1 Φ gradΦ hconvex hgrad (x t) z
    rw [← hm] at hs
    exact hs
  have henergy_deriv : ∀ ⦃t : ℝ⦄, t1 < t →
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
        (h_hasDerivAt x v z (hxAt (ht1.trans_lt hs))).deriv
      simp only [energy, hhs]
    have htime := ht1.trans_lt ht
    have hW := hW_deriv t ht
    have hG := hGamma_deriv htime
    have hh := h_hasDerivAt x v z (hxAt htime)
    have hA := anchor_inner_hasDerivAt γ β gradΦ x v z (hxAt htime) (hvAt htime)
    have hraw := (((hG.pow 2).mul hW).add hh).add (hG.mul hA)
    convert hraw.congr_of_eventuallyEq hlocal using 1
    all_goals simp only [Pi.pow_apply]
    all_goals ring
  have henergy_le : ∀ ⦃t : ℝ⦄, t1 < t →
      deriv (energy t0 γ β Φ m x v z) t ≤
        (Φ (x t) - m) * Gamma t0 γ t *
          (Gamma t0 γ t * deriv β t + β t * (2 * γ t * Gamma t0 γ t - 3)) := by
    intro t ht
    have hd := (henergy_deriv ht).deriv
    have hW : W β Φ m x v t = (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) := rfl
    have htime := ht1.trans ht.le
    have hG : 0 < Gamma t0 γ t := gamma_pos_prop1 t0 γ hH0 htime
    have hb : 0 < β t := hβpos t htime
    have hs := hsupport t
    rw [hW] at hd
    simp only [inner_sub_left, real_inner_smul_left] at hd
    have hscalar : -Gamma t0 γ t * β t ≤ 0 := by nlinarith
    have hinner : -Gamma t0 γ t * β t * inner ℝ (gradΦ (x t)) (x t - z) ≤
        -Gamma t0 γ t * β t * (Φ (x t) - m) :=
      mul_le_mul_of_nonpos_left hs hscalar
    nlinarith [hd, hinner]
  let P : ℝ → ℝ := fun t => Gamma t0 γ t * β t * (Φ (x t) - m)
  let K : ℝ → ℝ := fun t => Gamma t0 γ t * ‖v t‖ ^ 2
  have hP_nonneg' : ∀ t, t0 ≤ t → 0 ≤ P t := by
    intro t ht
    exact hP_nonneg t ht
  have hK_nonneg : ∀ t, t0 ≤ t → 0 ≤ K t := by
    intro t ht
    exact mul_nonneg (gamma_pos_prop1 t0 γ hH0 ht).le (sq_nonneg _)
  have hmech_deriv : ∀ ⦃t : ℝ⦄, t1 < t →
      deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) t + K t =
        (2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * β t +
          Gamma t0 γ t ^ 2 * deriv β t) * (Φ (x t) - m) := by
    intro t ht
    have hraw := ((hGamma_deriv (ht1.trans_lt ht)).pow 2).mul (hW_deriv t ht)
    have hd := hraw.deriv
    rw [show W β Φ m x v t = (1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m) from rfl] at hd
    dsimp [K]
    change deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) t = _ at hd
    norm_num at hd
    have hd' : deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) t =
        2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) *
            ((1 / 2) * ‖v t‖ ^ 2 + β t * (Φ (x t) - m)) +
          Gamma t0 γ t ^ 2 * (-γ t * ‖v t‖ ^ 2 + deriv β t * (Φ (x t) - m)) := by
      convert hd using 1; ring
    rw [hd']
    ring
  have hmech_le : ∀ t, T ≤ t →
      deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) t + K t ≤ P t := by
    intro t ht
    have ht0 : t0 < t := lt_of_lt_of_le ht0T ht
    have hcoef := hstrict_tail t ht
    have hG : 0 < Gamma t0 γ t := gamma_pos_prop1 t0 γ hH0 ht0.le
    have hb : 0 < β t := hβpos t ht0.le
    have hgap' := hgap t
    have hmain := hmech_deriv (ht1T.trans_le ht)
    have hbracket :
        2 * Gamma t0 γ t * (γ t * Gamma t0 γ t - 1) * β t +
          Gamma t0 γ t ^ 2 * deriv β t ≤ Gamma t0 γ t * β t := by
      have hmul := mul_le_mul_of_nonneg_left hcoef hG.le
      have hpos : 0 < Gamma t0 γ t * (ρ * β t) := mul_pos hG (mul_pos hρ hb)
      nlinarith [hmul, hpos.le]
    have hmul := mul_le_mul_of_nonneg_right hbracket hgap'
    dsimp [P] at hmul ⊢
    linarith
  -- The remaining argument integrates the strict Lyapunov dissipation on the
  -- tail beginning at `T`, then combines it with the weighted mechanical
  -- energy inequality to control both nonnegative summands of `W`.
  have hP_cont : ContinuousOn P (Set.Ici T) := by
    intro s hs
    have hs0 : t0 < s := lt_of_lt_of_le ht0T hs
    have hPhi_x : ContinuousAt (fun u : ℝ => Φ (x u)) s :=
      ((hgrad (x s)).hasFDerivAt.comp_hasDerivAt s
        (hxAt hs0)).continuousAt
    have hm_cont : ContinuousAt (fun _ : ℝ => m) s := continuousAt_const
    have hP_at : ContinuousAt (fun u : ℝ =>
        Gamma t0 γ u * β u * (Φ (x u) - m)) s :=
      by
        convert ((hGamma_deriv hs0).continuousAt.mul
          ((hβAt (ht1T.trans_le hs)).continuousAt.mul
            (hPhi_x.sub hm_cont))) using 1
        ext u
        simp [mul_assoc]
    show ContinuousWithinAt P (Set.Ici T) s
    simpa [P] using hP_at.continuousWithinAt
  have hK_cont : ContinuousOn K (Set.Ici T) := by
    intro s hs
    have hs0 : t0 < s := lt_of_lt_of_le ht0T hs
    dsimp [K]
    exact ((hGamma_deriv hs0).continuousAt.mul
      ((hvAt hs0).continuousAt.norm.pow _)).continuousWithinAt
  have hE_cont : ContinuousOn (energy t0 γ β Φ m x v z) (Set.Ici T) := by
    intro s hs
    exact (henergy_deriv (ht1T.trans_le hs)).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) (Set.Ici T) := by
    intro s hs
    have hs0 : t0 < s := lt_of_lt_of_le ht0T hs
    exact (((hGamma_deriv hs0).pow 2).mul
      (hW_deriv s (ht1T.trans_le hs))).continuousAt.continuousWithinAt
  have hP_int : ∀ R, T ≤ R → IntervalIntegrable P MeasureTheory.volume T R := by
    intro R hR
    apply (hP_cont.mono ?_).intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le hR] at hs
    exact hs.1
  have hK_int : ∀ R, T ≤ R → IntervalIntegrable K MeasureTheory.volume T R := by
    intro R hR
    apply (hK_cont.mono ?_).intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le hR] at hs
    exact hs.1
  have hnegE_deriv : ∀ ⦃s : ℝ⦄, t1 < s →
      HasDerivAt (fun u => -energy t0 γ β Φ m x v z u)
        (-(deriv (energy t0 γ β Φ m x v z) s)) s := by
    intro s hs
    have hraw := henergy_deriv hs
    have hraw_deriv := hraw.deriv
    convert hraw.neg using 1
    rw [hraw_deriv]
  have hnegG_deriv : ∀ ⦃s : ℝ⦄, t1 < s →
      HasDerivAt (fun u => -(Gamma t0 γ u ^ 2 * W β Φ m x v u))
        (-(deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) s)) s := by
    intro s hs
    have hraw : HasDerivAt (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) _ s :=
      ((hGamma_deriv (ht1.trans_lt hs)).pow 2).mul (hW_deriv s hs)
    have hraw_deriv := hraw.deriv
    convert hraw.neg using 1
    rw [hraw_deriv]
  have hE_nonneg : ∀ s, T ≤ s → 0 ≤ energy t0 γ β Φ m x v z s := by
    intro s hs
    have hinner : deriv (h x z) s = inner ℝ (v s) (x s - z) :=
      (h_hasDerivAt x v z (hxAt (ht0T.trans_le hs))).deriv
    simpa [energy, hinner] using (energy_completed_square t0 γ β Φ m x v z s hH0 hz hm
      (hβpos s (ht0T.le.trans hs)).le (ht0T.le.trans hs) hinner).2
  have hP_bound : ∀ R, T ≤ R →
      (∫ s in T..R, P s) ≤ energy t0 γ β Φ m x v z T / ρ := by
    intro R hR
    have hcmp := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun u => -energy t0 γ β Φ m x v z u)
      (g' := fun u => -(deriv (energy t0 γ β Φ m x v z) u))
      (φ := fun u => ρ * P u) hR
      (hE_cont.neg.mono (by intro s hs; exact hs.1))
      (by
        intro s hs
        exact (hnegE_deriv (ht1T.trans_le hs.1.le)).hasDerivWithinAt)
      ((hP_cont.mono (by intro s hs; exact hs.1)).integrableOn_Icc.const_mul ρ)
      (by
        intro s hs
        have hmain := henergy_le (ht1T.trans_le hs.1.le)
        have hcoef := hstrict_tail s hs.1.le
        have hfac : 0 ≤ (Φ (x s) - m) * Gamma t0 γ s :=
          mul_nonneg (hgap s) (gamma_pos_prop1 t0 γ hH0 (ht0T.le.trans hs.1.le)).le
        have hmul := mul_le_mul_of_nonneg_left hcoef hfac
        dsimp [P]
        nlinarith)
    rw [intervalIntegral.integral_const_mul] at hcmp
    have hER := hE_nonneg R hR
    apply (le_div_iff₀ hρ).2
    nlinarith
  have hK_bound : ∀ R, T ≤ R →
      (∫ s in T..R, K s) ≤ Gamma t0 γ T ^ 2 * W β Φ m x v T +
        energy t0 γ β Φ m x v z T / ρ := by
    intro R hR
    have hcmp := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun u => -(Gamma t0 γ u ^ 2 * W β Φ m x v u))
      (g' := fun u => -(deriv (fun u => Gamma t0 γ u ^ 2 * W β Φ m x v u) u))
      (φ := fun u => K u - P u) hR
      (hG_cont.neg.mono (by intro s hs; exact hs.1))
      (by
        intro s hs
        exact (hnegG_deriv (ht1T.trans_le hs.1.le)).hasDerivWithinAt)
      ((hK_cont.mono (by intro s hs; exact hs.1)).integrableOn_Icc.sub
        (hP_cont.mono (by intro s hs; exact hs.1)).integrableOn_Icc)
      (by
        intro s hs
        have hmain := hmech_le s hs.1.le
        linarith)
    rw [intervalIntegral.integral_sub (hK_int R hR) (hP_int R hR)] at hcmp
    have hGR : 0 ≤ Gamma t0 γ R ^ 2 * W β Φ m x v R :=
      mul_nonneg (sq_nonneg _) (hW_nonneg R (ht0T.le.trans hR))
    have hP := hP_bound R hR
    nlinarith
  have hP_tail : MeasureTheory.IntegrableOn P (Set.Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (b := fun R : ℝ => R) (l := Filter.atTop)
      (energy t0 γ β Φ m x v z T / ρ) T ?_ Filter.tendsto_id ?_
    · intro R
      by_cases hR : T ≤ R
      · exact ((hP_cont.mono (by intro s hs; exact hs.1)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hR))]
        exact MeasureTheory.integrableOn_empty
    · filter_upwards [Filter.eventually_ge_atTop T] with R hR
      have hnorm : (∫ s in T..R, ‖P s‖) = ∫ s in T..R, P s := by
        apply intervalIntegral.integral_congr
        intro s hs
        change ‖P s‖ = P s
        have hsIcc : s ∈ Set.Icc T R := by
          simpa [Set.uIcc_of_le hR] using hs
        exact Real.norm_of_nonneg (hP_nonneg' s (ht0T.le.trans hsIcc.1))
      rw [hnorm]
      exact hP_bound R hR
  have hK_tail : MeasureTheory.IntegrableOn K (Set.Ici T) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (b := fun R : ℝ => R) (l := Filter.atTop)
      (Gamma t0 γ T ^ 2 * W β Φ m x v T + energy t0 γ β Φ m x v z T / ρ) T ?_ Filter.tendsto_id ?_
    · intro R
      by_cases hR : T ≤ R
      · exact ((hK_cont.mono (by intro s hs; exact hs.1)).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · rw [Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hR))]
        exact MeasureTheory.integrableOn_empty
    · filter_upwards [Filter.eventually_ge_atTop T] with R hR
      have hnorm : (∫ s in T..R, ‖K s‖) = ∫ s in T..R, K s := by
        apply intervalIntegral.integral_congr
        intro s hs
        change ‖K s‖ = K s
        have hsIcc : s ∈ Set.Icc T R := by
          simpa [Set.uIcc_of_le hR] using hs
        exact Real.norm_of_nonneg (hK_nonneg s (ht0T.le.trans hsIcc.1))
      rw [hnorm]
      exact hK_bound R hR
  have hweighted_tail : MeasureTheory.IntegrableOn
      (fun t => Gamma t0 γ t * W β Φ m x v t) (Set.Ici T) := by
    apply ((hK_tail.const_mul (1 / 2)).add hP_tail).congr
    refine Filter.Eventually.of_forall ?_
    intro t
    change (1 / 2) * K t + P t = Gamma t0 γ t * W β Φ m x v t
    dsimp [K, P, W]
    ring
  have hGamma_cont : ContinuousOn (Gamma t0 γ) (Set.Ici t0) :=
    gamma_continuousOn_prop1 t0 γ hγcont hH0
  have hweighted_cont : ContinuousOn (fun t => Gamma t0 γ t * W β Φ m x v t)
      (Set.Icc t0 T) := by
    intro s hs
    have hΓ : ContinuousWithinAt (Gamma t0 γ) (Set.Icc t0 T) s :=
      (hGamma_cont s (Set.mem_Ici.mpr hs.1)).mono Set.Icc_subset_Ici_self
    have hβs : ContinuousWithinAt β (Set.Icc t0 T) s :=
      (hβcont s hs.1).mono Set.Icc_subset_Ici_self
    have hxs : ContinuousWithinAt x (Set.Icc t0 T) s :=
      (hxdiff s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hvs : ContinuousWithinAt v (Set.Icc t0 T) s :=
      (hvdiff s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hΦx : ContinuousWithinAt (fun u : ℝ => Φ (x u)) (Set.Icc t0 T) s :=
      hC1.continuous.continuousAt.comp_continuousWithinAt hxs
    have hW : ContinuousWithinAt (fun u : ℝ => W β Φ m x v u) (Set.Icc t0 T) s := by
      simpa [W] using
        ((hvs.norm.pow 2).const_mul (1 / 2)).add (hβs.mul (hΦx.sub continuousWithinAt_const))
    exact hΓ.mul hW
  have hprefix : MeasureTheory.IntegrableOn
      (fun t => Gamma t0 γ t * W β Φ m x v t) (Set.Icc t0 T) :=
    hweighted_cont.integrableOn_Icc
  have hcover : Set.Ici t0 = Set.Icc t0 T ∪ Set.Ici T := by
    ext q
    constructor
    · intro hq
      rcases le_total q T with hqT | hTq
      · exact Or.inl ⟨hq, hqT⟩
      · exact Or.inr hTq
    · intro hq
      rcases hq with hq | hq
      · exact hq.1
      · exact ht0T.le.trans hq
  rw [hcover]
  exact hprefix.union hweighted_tail

end AttouchChbaniRiahi2019
