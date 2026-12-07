import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_3
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_4
import Foundation.Differentiation.Gateaux
namespace AttouchFadiliKungurtsevHessianDamping2023

private theorem explicit_auxiliary_derivative {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {β t₀ t : ℝ} {x q u du dx : ℝ → H}
    (hu : u = explicitAuxiliaryVariable β t₀ x q) (hq : Continuous q)
    (hx : HasDerivAt x (dx t) t) (hdu : HasDerivAt u (du t) t) :
    du t = dx t + β • q t := by
  subst u
  have hIntegral : HasDerivAt (fun s => ∫ r in t₀..s, q r) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable t₀ t)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
  have haux : HasDerivAt (explicitAuxiliaryVariable β t₀ x q)
      (dx t + β • q t) t := by
    simpa [explicitAuxiliaryVariable] using hx.add (hIntegral.const_smul β)
  exact hdu.unique haux

/-- Chain rule for the objective along an explicit trajectory. -/
private theorem explicit_objective_path_deriv_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {gradf : H → H}
    {x dx : ℝ → H} {t : ℝ} (hgrad : HasGradientAt f (gradf (x t)) (x t))
    (hx : HasDerivAt x (dx t) t) :
    HasDerivAt (fun s => f (x s)) (inner ℝ (gradf (x t)) (dx t)) t := by
  simpa only [Function.comp_apply, InnerProductSpace.toDual_apply_apply] using
    HasFDerivAt.comp_hasDerivAt (l := f) (f := x) t hgrad.hasFDerivAt hx

/-- Supporting-gradient inequality for a differentiable convex objective. -/
private theorem explicit_convex_gradient_support_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {gradf : H → H}
    (hconv : ConvexOn ℝ Set.univ f)
    (hdir : ∀ z v : H, HasDerivAt (fun s : ℝ => f (z + s • v))
      (inner ℝ (gradf z) v) 0) (x z : H) :
    f x - f z ≤ inner ℝ (gradf x) (x - z) := by
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap x z
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (x + s • (z - x))) := by
    simpa [line, Function.comp_def, AffineMap.lineMap_apply_module, sub_eq_add_neg,
      add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hconv.comp_affineMap line
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one (hdir x (z - x))
  rw [slope] at hslope
  norm_num [vsub_eq_sub, sub_eq_add_neg, add_smul] at hslope
  simp only [inner_add_right, inner_neg_right] at hslope
  rw [inner_sub_right]
  linarith

/-- A bounded nonnegative continuous prefix integral is integrable on a tail. -/
private theorem explicit_integrableOn_Ici_of_nonneg_prefix_bound (a K : ℝ) (q : ℝ → ℝ)
    (hcont : ContinuousOn q (Set.Ici a))
    (hnonneg : ∀ t ∈ Set.Ici a, 0 ≤ q t)
    (hprefix : ∀ T, a ≤ T → ∫ s in a..T, q s ≤ K) :
    MeasureTheory.IntegrableOn q (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
    K a (b := fun n : ℕ => a + n)
  · intro n
    have han : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le]
    · exact (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc han
    · exact han
  · simpa [add_comm] using Filter.tendsto_atTop_add_const_right Filter.atTop a
      tendsto_natCast_atTop_atTop
  · filter_upwards [] with n
    have han : a ≤ a + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hnorm : (∫ s : ℝ in a..a + (n : ℝ), ‖q s‖) =
        ∫ s : ℝ in a..a + (n : ℝ), q s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with s hs
      rw [Set.uIoc_of_le han] at hs
      exact Real.norm_of_nonneg (hnonneg s hs.1.le)
    rw [hnorm]
    exact hprefix _ han

/-- Join a compact initial interval to an integrable tail. -/
private theorem explicit_integrableOn_Ici_join_compact (t₀ a : ℝ) (h : t₀ ≤ a)
    (q : ℝ → ℝ) (hcompact : MeasureTheory.IntegrableOn q (Set.Icc t₀ a))
    (htail : MeasureTheory.IntegrableOn q (Set.Ici a)) :
    MeasureTheory.IntegrableOn q (Set.Ici t₀) := by
  have hcover : Set.Ici t₀ = Set.Icc t₀ a ∪ Set.Ici a := by
    ext t
    constructor
    · intro ht
      by_cases hat : a ≤ t
      · exact Or.inr hat
      · exact Or.inl ⟨ht, le_of_not_ge hat⟩
    · intro ht
      rcases ht with ht | ht
      · exact ht.1
      · exact h.trans ht
  rw [hcover]
  exact MeasureTheory.integrableOn_union.mpr ⟨hcompact, htail⟩

set_option maxHeartbeats 1000000 in
/-- Theorem 3.1: asymptotic estimates for smooth explicit perturbed dynamics. -/
private theorem theorem_3_1_extended
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (gradf : H → H) (e de x dx u du : ℝ → H)
    (_hα : 0 < α) (_hβ : 0 < β) (_hf_C2 : ContDiff ℝ 2 f) (_hinf : BddBelow (Set.range f))
    (_ht₀ : 0 < t₀) (_hconvex : ConvexOn ℝ Set.univ f)
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hu : u = explicitAuxiliaryVariable β t₀ x (fun s => gradf (x s)))
    (hdu : ∀ t, HasDerivAt u (du t) t)
    (htrajectory : ∃ ddx dgradf : ℝ → H,
      (∀ t, HasDerivAt x (dx t) t) ∧ (∀ t, HasDerivAt dx (ddx t) t) ∧
      (∀ t, HasDerivAt (fun s => gradf (x s)) (dgradf t) t) ∧
      (∀ t, HasDerivAt e (de t) t) ∧ ∀ t ≥ t₀,
        ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0)
    (he : MeasureTheory.IntegrableOn (fun t => ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => ‖de t‖) (Set.Ici t₀)) :
    BddAbove ((fun t => ‖du t‖) '' Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖dx t‖^2 / t) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖gradf (x t)‖^2) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖du t‖^2 / t) (Set.Ici t₀) ∧
    Filter.Tendsto (fun t => ‖du t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖dx t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖gradf (x t)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (sInf (Set.range f))) := by
  rcases htrajectory with ⟨ddx, dgradf, hx, hdx, hgradpath, hederiv, hdyn⟩
  have hgradcont : Continuous (fun t => gradf (x t)) :=
    continuous_iff_continuousAt.2 fun t => (hgradpath t).continuousAt
  have hdu_eq : ∀ t, du t = dx t + β • gradf (x t) := by
    intro t
    exact explicit_auxiliary_derivative hu hgradcont (hx t) (hdu t)
  have hobj : ∀ t, HasDerivAt (fun s => f (x s))
      (inner ℝ (gradf (x t)) (dx t)) t := fun t =>
    explicit_objective_path_deriv_local (hgradf (x t)) (hx t)
  have hdu_deriv : ∀ t, HasDerivAt du (ddx t + β • dgradf t) t := by
    intro t
    have h := (hdx t).add ((hgradpath t).const_smul β)
    convert h using 1
    · ext s
      exact hdu_eq s
  have hdu_dyn : ∀ t, t₀ ≤ t →
      ddx t + β • dgradf t = -(α / t) • dx t - gradf (x t) -
        explicitPerturbation β e de t := by
    intro t ht
    calc
      ddx t + β • dgradf t =
          (ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t) -
            ((α / t) • dx t + β • de t + gradf (x t) + e t) := by module
      _ = -(α / t) • dx t - gradf (x t) - explicitPerturbation β e de t := by
        rw [hdyn t ht]
        simp only [explicitPerturbation]
        module
  have hdu_norm_sq : ∀ t, HasDerivAt (fun s => ‖du s‖ ^ 2 / 2)
      (inner ℝ (du t) (ddx t + β • dgradf t)) t := by
    intro t
    simpa using (hdu_deriv t).norm_sq.div_const 2
  have hde_eq_deriv : de = deriv e := by
    ext t
    exact (hederiv t).deriv.symm
  have he_cont : Continuous e :=
    continuous_iff_continuousAt.2 fun t => (hederiv t).continuousAt
  have he_vec : MeasureTheory.IntegrableOn e (Set.Ici t₀) := by
    rw [MeasureTheory.IntegrableOn] at he ⊢
    exact (MeasureTheory.integrable_norm_iff he_cont.aestronglyMeasurable).mp he
  have hde_vec : MeasureTheory.IntegrableOn de (Set.Ici t₀) := by
    rw [MeasureTheory.IntegrableOn] at hde ⊢
    rw [hde_eq_deriv] at hde ⊢
    exact (MeasureTheory.integrable_norm_iff
      (aestronglyMeasurable_deriv e _)).mp hde
  have hg_vec : MeasureTheory.IntegrableOn (explicitPerturbation β e de) (Set.Ici t₀) := by
    simpa only [explicitPerturbation] using he_vec.add (hde_vec.smul β)
  have hdu_cont : Continuous du :=
    continuous_iff_continuousAt.2 fun t => (hdu_deriv t).continuousAt
  have hpair_interval : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b →
      IntervalIntegrable (fun s =>
        inner ℝ (du s) (explicitPerturbation β e de s)) MeasureTheory.volume a b := by
    intro a b ha hab
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    rw [MeasureTheory.IntegrableOn]
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_bound_of_continuousOn
      (hdu_cont.continuousOn)
    have hsubset : Set.Icc a b ⊆ Set.Ici t₀ := by
      intro s hs
      exact ha.trans hs.1
    have hg_int : MeasureTheory.Integrable (explicitPerturbation β e de)
        (MeasureTheory.volume.restrict (Set.Icc a b)) := hg_vec.mono hsubset le_rfl
    apply MeasureTheory.Integrable.mono' (hg_int.norm.const_mul M)
    · exact (hdu_cont.aestronglyMeasurable.inner hg_int.aestronglyMeasurable)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs
      calc
        ‖inner ℝ (du s) (explicitPerturbation β e de s)‖ ≤
            ‖du s‖ * ‖explicitPerturbation β e de s‖ := norm_inner_le_norm _ _
        _ ≤ M * ‖explicitPerturbation β e de s‖ :=
          mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _)
  let A := max t₀ (2 * α * β)
  let G := fun t => gradf (x t)
  let K := fun t => ‖du t‖ ^ 2 / 2 + f (x t) - sInf (Set.range f)
  let P := fun t => inner ℝ (du t) (explicitPerturbation β e de t)
  let D := fun t => -(α / t) * ‖dx t‖ ^ 2 - β * ‖G t‖ ^ 2 -
    (α * β / t) * inner ℝ (dx t) (G t)
  let Q := fun t => α / (2 * t) * ‖dx t‖ ^ 2 + β / 2 * ‖G t‖ ^ 2
  have hA : t₀ ≤ A := le_max_left _ _
  have hK0 (t : ℝ) : 0 ≤ K t := by
    have h := csInf_le _hinf (show f (x t) ∈ Set.range f from ⟨x t, rfl⟩)
    dsimp [K]
    linarith [sq_nonneg ‖du t‖]
  have hKderiv {t : ℝ} (ht : A ≤ t) : HasDerivAt K (D t - P t) t := by
    convert ((hdu_norm_sq t).add (hobj t)).sub_const (sInf (Set.range f)) using 1
    rw [hdu_dyn t (hA.trans ht)]
    dsimp only [D, P, G]
    rw [inner_sub_right, hdu_eq t]
    simp only [inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (gradf (x t)) (dx t)]
    ring
  have hDle {t : ℝ} (ht : A ≤ t) : D t ≤ -Q t := by
    have htpos := _ht₀.trans_le (hA.trans ht)
    have htail : 2 * α * β ≤ t := (le_max_right _ _).trans ht
    have hnorm : -(‖dx t‖ * ‖G t‖) ≤ inner ℝ (dx t) (G t) := by
      have h := real_inner_le_norm (-(dx t)) (G t)
      rw [inner_neg_left, norm_neg] at h
      linarith
    have hx : 0 ≤ α / (2 * t) := by positivity
    have htwice : α * β / t = 2 * (α / (2 * t)) * β := by ring
    have hcoef : (α / (2 * t)) * β ^ 2 ≤ β / 2 := by
      have hb := (div_le_iff₀ (show 0 < 2 * t by positivity)).2
        (show α * β ≤ (1 / 2 : ℝ) * (2 * t) by linarith)
      have hm := mul_le_mul_of_nonneg_right hb _hβ.le
      nlinarith only [hm, show α * β / (2 * t) * β = α / (2 * t) * β ^ 2 by ring]
    have hcross := mul_le_mul_of_nonneg_left hnorm
      (show 0 ≤ α * β / t by positivity)
    rw [htwice] at hcross
    have hyoung := mul_nonneg hx (sq_nonneg (‖dx t‖ - β * ‖G t‖))
    have hgrad := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖G t‖)
    have hnormA : α / t = 2 * (α / (2 * t)) := by ring
    dsimp only [D, Q]
    rw [htwice, hnormA]
    nlinarith only [hcross, hyoung, hgrad]
  have hdx_cont : Continuous dx := continuous_iff_continuousAt.2 fun t =>
    (hdx t).continuousAt
  have hquot (a b : ℝ) (ha : A ≤ a) :
      ContinuousOn (fun t : ℝ => (1 : ℝ) / t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht =>
      (_ht₀.trans_le ((hA.trans ha).trans ht.1)).ne')
  have hfinite {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b) :
      K b + (∫ t in a..b, P t) + (∫ t in a..b, Q t) ≤ K a := by
    have hαc : ContinuousOn (fun t : ℝ => α / t) (Set.Icc a b) := by
      simpa [div_eq_mul_inv] using (continuousOn_const (c := α)).mul (hquot a b ha)
    have hαβc : ContinuousOn (fun t : ℝ => α * β / t) (Set.Icc a b) := by
      simpa [div_eq_mul_inv] using (continuousOn_const (c := α * β)).mul (hquot a b ha)
    have hDc : ContinuousOn D (Set.Icc a b) := by
      exact (((hαc.neg.mul (hdx_cont.norm.pow 2).continuousOn).sub
        (continuousOn_const.mul (hgradcont.norm.pow 2).continuousOn)).sub
        (hαβc.mul (hdx_cont.inner hgradcont).continuousOn))
    have hQc : ContinuousOn Q (Set.Icc a b) := by
      have hα2c : ContinuousOn (fun t : ℝ => α / (2 * t)) (Set.Icc a b) :=
        continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun t ht =>
          mul_ne_zero (by norm_num) (_ht₀.trans_le ((hA.trans ha).trans ht.1)).ne')
      exact (hα2c.mul (hdx_cont.norm.pow 2).continuousOn).add
        (continuousOn_const.mul (hgradcont.norm.pow 2).continuousOn)
    have hDi : IntervalIntegrable D MeasureTheory.volume a b :=
      hDc.intervalIntegrable_of_Icc hab
    have hQi : IntervalIntegrable Q MeasureTheory.volume a b :=
      hQc.intervalIntegrable_of_Icc hab
    have hPi : IntervalIntegrable P MeasureTheory.volume a b :=
      hpair_interval (hA.trans ha) hab
    have hFTC : (∫ t in a..b, D t - P t) = K b - K a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (fun t ht => (hKderiv (ha.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => hKderiv (ha.trans ht.1.le)) (hDi.sub hPi)
    have hcomp := intervalIntegral.integral_mono_on hab hDi hQi.neg
      (fun t ht => hDle (ha.trans ht.1))
    rw [intervalIntegral.integral_sub hDi hPi] at hFTC
    change (∫ t in a..b, D t) ≤ ∫ t in a..b, -Q t at hcomp
    rw [intervalIntegral.integral_neg] at hcomp
    linarith
  let m := fun t => ‖explicitPerturbation β e de t‖
  let w := fun t => ‖du t‖
  have hm : MeasureTheory.IntegrableOn m (Set.Ici t₀) := hg_vec.norm
  have hQ0 (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Q t := by
    have := _ht₀.trans_le ht
    dsimp [Q]
    positivity
  have hw_tail : ∀ t ≥ A, w t ≤ Real.sqrt (2 * K A) + ∫ s in Set.Ici t₀, m s := by
    intro t ht
    have hm_int : ∀ r ≥ A, IntervalIntegrable m MeasureTheory.volume A r := by
      intro r hr
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr]
      exact hm.mono_set (fun _ hs => hA.trans hs.1)
    have hwc := hdu_cont.norm
    have hw0 (s : ℝ) : 0 ≤ w s := norm_nonneg _
    have hineq (r : ℝ) (hr : A ≤ r) :
        w r ^ 2 / 2 ≤ (Real.sqrt (2 * K A)) ^ 2 / 2 + ∫ s in A..r, m s * w s := by
      have hPi := hpair_interval hA hr
      have hQint : 0 ≤ ∫ s in A..r, Q s :=
        intervalIntegral.integral_nonneg hr (fun s hs => hQ0 s (hA.trans hs.1))
      have hMW : IntervalIntegrable (fun s => m s * w s) MeasureTheory.volume A r :=
        (hm_int r hr).mul_continuousOn (by
          rw [Set.uIcc_of_le hr]
          exact hwc.continuousOn)
      have hIP : (∫ s in A..r, -P s) ≤ ∫ s in A..r, m s * w s := by
        apply intervalIntegral.integral_mono_on hr hPi.neg hMW
        intro s _
        calc
          -P s ≤ ‖P s‖ := neg_le_abs _
          _ ≤ w s * m s := norm_inner_le_norm _ _
          _ = _ := mul_comm _ _
      rw [intervalIntegral.integral_neg] at hIP
      have hKlb : w r ^ 2 / 2 ≤ K r := by
        have h := csInf_le _hinf (show f (x r) ∈ Set.range f from ⟨x r, rfl⟩)
        dsimp only [K, w]
        linarith only [h]
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (hK0 A))]
      linarith only [hfinite le_rfl hr, hKlb, hQint, hIP]
    have hgr := gronwall_lemma A t (Real.sqrt (2 * K A)) m w (Real.sqrt_nonneg _)
      (fun s _ _ => norm_nonneg _) (hm_int t ht) hwc.continuousOn
      (fun r hr _ => hineq r hr) t ht le_rfl
    rw [abs_of_nonneg (hw0 t), intervalIntegral.integral_of_le ht] at hgr
    exact hgr.trans (add_le_add_right
      (MeasureTheory.setIntegral_mono_set hm
        (Filter.Eventually.of_forall fun s => norm_nonneg (explicitPerturbation β e de s))
        (Filter.Eventually.of_forall (fun s hs => hA.trans hs.1.le) :
          Set.Ioc A t ≤ᵐ[MeasureTheory.volume] Set.Ici t₀)) _)
  have hw_bound : BddAbove (w '' Set.Ici t₀) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (hdu_cont.norm.continuousOn
      (s := Set.Icc t₀ A))
    refine ⟨max C (Real.sqrt (2 * K A) + ∫ s in Set.Ici t₀, m s), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t A with htA | htA
    · exact (hC ⟨t, ⟨ht, htA⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hw_tail t htA).trans (le_max_right _ _)
  have hQc : ContinuousOn Q (Set.Ici t₀) := by
    have hα2c : ContinuousOn (fun t : ℝ => α / (2 * t)) (Set.Ici t₀) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) (fun t ht =>
        mul_ne_zero (by norm_num) (_ht₀.trans_le ht).ne')
    exact (hα2c.mul (hdx_cont.norm.pow 2).continuousOn).add
      (continuousOn_const.mul (hgradcont.norm.pow 2).continuousOn)
  obtain ⟨M, hM⟩ := hw_bound
  have hMP {t : ℝ} (ht : t ∈ Set.Ici t₀) : ‖P t‖ ≤ M * m t :=
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM ⟨t, ht, rfl⟩) (norm_nonneg _))
  have hP : MeasureTheory.IntegrableOn P (Set.Ici t₀) := by
    apply MeasureTheory.Integrable.mono' (hm.const_mul M)
      (hdu_cont.aestronglyMeasurable.inner hg_vec.aestronglyMeasurable)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    exact hMP ht
  have hQ : MeasureTheory.IntegrableOn Q (Set.Ici t₀) := by
    apply explicit_integrableOn_Ici_join_compact t₀ A hA Q
      ((hQc.mono Set.Icc_subset_Ici_self).integrableOn_compact isCompact_Icc)
    apply explicit_integrableOn_Ici_of_nonneg_prefix_bound A
      (K A + ∫ t in Set.Ici t₀, ‖P t‖) Q (hQc.mono (fun t ht => hA.trans ht))
      (fun t ht => hQ0 t (hA.trans ht))
    intro T hT
    have hn : -(∫ t in A..T, P t) ≤ ∫ t in Set.Ici t₀, ‖P t‖ := by
      rw [intervalIntegral.integral_of_le hT]
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      apply MeasureTheory.setIntegral_mono_set hP.norm
        (Filter.Eventually.of_forall fun t => norm_nonneg (P t))
      exact Filter.Eventually.of_forall fun t ht => hA.trans ht.1.le
    linarith only [hfinite le_rfl hT, hK0 T, hn]
  let qx (t : ℝ) := ‖dx t‖ ^ 2 / t
  let qg (t : ℝ) := ‖G t‖ ^ 2
  let qu (t : ℝ) := ‖du t‖ ^ 2 / t
  have hqx_c : ContinuousOn qx (Set.Ici t₀) :=
    (hdx_cont.norm.pow 2).continuousOn.div continuousOn_id (fun t ht => (_ht₀.trans_le ht).ne')
  have hqg_c : ContinuousOn qg (Set.Ici t₀) := (hgradcont.norm.pow 2).continuousOn
  have hqu_c : ContinuousOn qu (Set.Ici t₀) :=
    (hdu_cont.norm.pow 2).continuousOn.div continuousOn_id (fun t ht => (_ht₀.trans_le ht).ne')
  have hQeq (t : ℝ) : Q t = (α / 2) * qx t + (β / 2) * qg t := by
    dsimp [Q, qx, qg]
    ring
  have hqx0 (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ qx t :=
    div_nonneg (sq_nonneg _) (_ht₀.trans_le ht).le
  have hqg0 (t : ℝ) : 0 ≤ qg t := sq_nonneg _
  have hqx : MeasureTheory.IntegrableOn qx (Set.Ici t₀) := by
    apply MeasureTheory.Integrable.mono' (hQ.const_mul (2 / α))
      (hqx_c.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hqx0 t ht), hQeq, mul_add]
    have ha : 2 / α * (α / 2 * qx t) = qx t := by field_simp [_hα.ne']
    rw [ha]
    exact le_add_of_nonneg_right (by have := hqg0 t; positivity)
  have hqg : MeasureTheory.IntegrableOn qg (Set.Ici t₀) := by
    apply MeasureTheory.Integrable.mono' (hQ.const_mul (2 / β))
      (hqg_c.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (hqg0 t), hQeq, mul_add]
    have hb : 2 / β * (β / 2 * qg t) = qg t := by field_simp [_hβ.ne']
    rw [hb]
    exact le_add_of_nonneg_left (by have := hqx0 t ht; positivity)
  have hqu : MeasureTheory.IntegrableOn qu (Set.Ici t₀) := by
    apply MeasureTheory.Integrable.mono'
      ((hqx.const_mul (2 : ℝ)).add (hqg.const_mul (2 * β ^ 2 / t₀)))
      (hqu_c.aestronglyMeasurable measurableSet_Ici)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have htpos := _ht₀.trans_le ht
    have hnorm : ‖du t‖ ≤ ‖dx t‖ + β * ‖G t‖ := by
      rw [hdu_eq]
      simpa only [G, norm_smul, Real.norm_of_nonneg _hβ.le] using
        (norm_add_le (dx t) (β • gradf (x t)))
    have hsq := pow_le_pow_left₀ (norm_nonneg (du t)) hnorm 2
    have hYoung : ‖du t‖ ^ 2 ≤ 2 * ‖dx t‖ ^ 2 + (2 * β ^ 2) * ‖G t‖ ^ 2 := by
      nlinarith only [hsq, sq_nonneg (‖dx t‖ - β * ‖G t‖)]
    change ‖qu t‖ ≤ 2 * qx t + (2 * β ^ 2 / t₀) * qg t
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) htpos.le)]
    calc
      qu t ≤ (2 * ‖dx t‖ ^ 2 + (2 * β ^ 2) * ‖G t‖ ^ 2) / t :=
        div_le_div_of_nonneg_right hYoung htpos.le
      _ = 2 * qx t + (2 * β ^ 2 / t) * qg t := by dsimp [qx, qg]; ring
      _ ≤ _ := add_le_add_right
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (show 0 ≤ 2 * β ^ 2 by positivity) _ht₀ ht) (hqg0 t)) _
  refine ⟨⟨M, hM⟩, hqx, hqg, hqu, ?_⟩
  let W (t : ℝ) := K t + ∫ s in A..t, P s
  have hW_anti : AntitoneOn W (Set.Ici A) := by
    intro a ha b hb hab
    have hpi := hpair_interval hA ha
    have hpab := hpair_interval (hA.trans ha) hab
    have hsplit : (∫ t in A..a, P t) + ∫ t in a..b, P t = ∫ t in A..b, P t :=
      intervalIntegral.integral_add_adjacent_intervals hpi hpab
    have hq0 : 0 ≤ ∫ t in a..b, Q t :=
      intervalIntegral.integral_nonneg hab (fun t ht => hQ0 t (hA.trans (ha.trans ht.1)))
    dsimp [W]
    linarith only [hfinite ha hab, hsplit, hq0]
  have hP_tail : MeasureTheory.IntegrableOn P (Set.Ioi A) :=
    hP.mono_set (fun _ ht => hA.trans ht.le)
  let J : ℝ := ∫ t in Set.Ici t₀, ‖P t‖
  have hW_lower (t : ℝ) (ht : A ≤ t) : -J ≤ W t := by
    have hPn : -(∫ s in A..t, P s) ≤ J := by
      rw [intervalIntegral.integral_of_le ht]
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      exact MeasureTheory.setIntegral_mono_set hP.norm
        (Filter.Eventually.of_forall fun s => norm_nonneg (P s))
        (Filter.Eventually.of_forall fun s hs => hA.trans hs.1.le)
    dsimp [W]
    linarith only [hPn, hK0 t]
  let Wext (t : ℝ) := W (max A t)
  have hWext_anti : Antitone Wext :=
    fun a b hab => hW_anti (show max A a ∈ Set.Ici A from le_max_left A a)
      (show max A b ∈ Set.Ici A from le_max_left A b) (max_le_max le_rfl hab)
  have hWext_lo : BddBelow (Set.range Wext) := by
    refine ⟨-J, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hW_lower _ (le_max_left _ _)
  let Kinf := (⨅ t, Wext t) - ∫ t in Set.Ioi A, P t
  have hW_lim : Filter.Tendsto W Filter.atTop (nhds (⨅ t, Wext t)) := by
    apply (tendsto_atTop_ciInf hWext_anti hWext_lo).congr'
    filter_upwards [Filter.eventually_ge_atTop A] with t ht
    simp only [Wext, max_eq_right ht]
  have hP_lim : Filter.Tendsto (fun t : ℝ => ∫ s in A..t, P s) Filter.atTop
      (nhds (∫ t in Set.Ioi A, P t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi A hP_tail Filter.tendsto_id
  have hK_lim : Filter.Tendsto K Filter.atTop (nhds Kinf) := by
    simpa only [Kinf, W, add_sub_cancel_right] using hW_lim.sub hP_lim
  have hKinf0 : 0 ≤ Kinf :=
    ge_of_tendsto hK_lim (Filter.Eventually.of_forall hK0)
  -- Shift the lower endpoint in the auxiliary integral to the start of the estimates.
  let X (t : ℝ) := ∫ s in A..t, G s
  let U (t : ℝ) := x t + β • X t
  have hX (t : ℝ) : HasDerivAt X (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgradcont.intervalIntegrable A t)
      hgradcont.aestronglyMeasurable.stronglyMeasurableAtFilter hgradcont.continuousAt
  have hU (t : ℝ) : HasDerivAt U (du t) t :=
    (hdu_eq t).symm ▸ (hx t).add ((hX t).const_smul β)
  have hApos := _ht₀.trans_le hA
  have hM0 : 0 ≤ M := (norm_nonneg (du A)).trans (hM ⟨A, hA, rfl⟩)
  have hUdist (z : H) {t : ℝ} (ht : A ≤ t) :
      ‖U t - z‖ / t ≤ ‖U A - z‖ / A + M := by
    have htpos := hApos.trans_le ht
    have hsub := norm_image_sub_le_of_norm_deriv_le_segment' (f := U) (f' := du)
      (a := A) (b := t) (fun s _ => (hU s).hasDerivWithinAt)
      (fun s hs => hM ⟨s, hA.trans hs.1, rfl⟩) t ⟨ht, le_rfl⟩
    have htri : ‖U t - z‖ ≤ M * (t - A) + ‖U A - z‖ := by
      rw [show U t - z = (U t - U A) + (U A - z) by abel]
      exact (norm_add_le _ _).trans (add_le_add_left hsub _)
    calc
      ‖U t - z‖ / t ≤ (M * t + ‖U A - z‖) / t :=
        div_le_div_of_nonneg_right (htri.trans (by
          nlinarith only [mul_nonneg hM0 hApos.le])) htpos.le
      _ = ‖U A - z‖ / t + M := by field_simp; ring
      _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left (norm_nonneg _) hApos ht) _
  have hgrad_support (z : H) (t : ℝ) :
      f (x t) - f z ≤ inner ℝ (G t) (x t - z) := by
    apply explicit_convex_gradient_support_local _hconvex ?_
    intro p v
    have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hg : HasFDerivAt f ((InnerProductSpace.toDual ℝ H) (gradf p))
        (p + (0 : ℝ) • v) := by simpa using (hgradf p).hasFDerivAt
    simpa only [InnerProductSpace.toDual_apply_apply] using hg.comp_hasDerivAt 0 hline
  have hKinf_eq : Kinf = 0 := by
    by_contra hn
    have hKpos : 0 < Kinf := lt_of_le_of_ne hKinf0 (Ne.symm hn)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty f) (show sInf (Set.range f) < sInf (Set.range f) + Kinf / 4 by linarith)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
      (hK_lim.eventually_const_lt (show 3 * Kinf / 4 < Kinf by linarith))
    let C := max A B
    have hAC : A ≤ C := le_max_left _ _
    have hCpos := hApos.trans_le hAC
    let R := ‖U A - z‖ / A + M
    have hR : 0 ≤ R := add_nonneg (div_nonneg (norm_nonneg _) hApos.le) hM0
    let h (t : ℝ) := ‖U t - z‖ ^ 2 / 2
    let dh (t : ℝ) := inner ℝ (U t - z) (du t)
    let Jx (t : ℝ) := ‖X t‖ ^ 2 / 2
    let dJ (t : ℝ) := inner ℝ (X t) (G t)
    let v (t : ℝ) := ddx t + β • dgradf t
    let ddh (t : ℝ) := ‖du t‖ ^ 2 + inner ℝ (U t - z) (v t)
    have hD (t : ℝ) : HasDerivAt h (dh t) t := by
      simpa [h, dh] using ((hU t).sub_const z).norm_sq.div_const 2
    have hDD (t : ℝ) : HasDerivAt dh (ddh t) t := by
      simpa [dh, ddh, v, real_inner_self_eq_norm_sq, add_comm] using
        ((hU t).sub_const z).inner ℝ (hdu_deriv t)
    have hJ (t : ℝ) : HasDerivAt Jx (dJ t) t := by
      simpa [Jx, dJ] using (hX t).norm_sq.div_const 2
    let k (t : ℝ) := 1 / t - α * β / t ^ 2
    let dk (t : ℝ) := -1 / t ^ 2 + 2 * α * β / t ^ 3
    have hk (t : ℝ) (ht : A ≤ t) : 1 / (2 * t) ≤ k t ∧ k t ≤ 1 / t ∧ dk t ≤ 0 := by
      have htpos := hApos.trans_le ht
      have ht₂ := (le_max_right t₀ (2 * α * β)).trans ht
      have hnon : 0 ≤ α * β / t ^ 2 := by positivity
      refine ⟨?_, sub_le_self _ hnon, ?_⟩
      · have hle := (div_le_div_of_nonneg_right ht₂ (sq_nonneg t))
        dsimp [k]
        field_simp [htpos.ne'] at hle ⊢
        nlinarith only [hle]
      · dsimp [dk]
        field_simp [htpos.ne']
        nlinarith only [ht₂]
    let F (t : ℝ) := dh t / t + (α + 1) * (h t / t ^ 2) + β * (k t * Jx t)
    let dF (t : ℝ) := ddh t / t + α * dh t / t ^ 2 -
      2 * (α + 1) * h t / t ^ 3 + β * (dk t * Jx t + k t * dJ t)
    have hF (t : ℝ) (ht : A ≤ t) : HasDerivAt F (dF t) t := by
      have htne := (hApos.trans_le ht).ne'
      have hi := hasDerivAt_id t
      have hh := ((hDD t).div hi htne).add
        (((hD t).div (hi.pow 2) (pow_ne_zero _ htne)).const_mul (α + 1))
      have hkD : HasDerivAt k (dk t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).div hi htne).sub
          ((hasDerivAt_const t (α * β)).div (hi.pow 2) (pow_ne_zero _ htne)) using 1
        dsimp [dk]
        field_simp [htne] <;> ring
      convert hh.add (((hkD.mul (hJ t))).const_mul β) using 1
      dsimp only [dF, id_eq, Pi.pow_apply]
      field_simp [htne] <;> ring
    have hdiff (t : ℝ) (ht : A ≤ t) :
        ddh t / t + α * dh t / t ^ 2 + β * k t * dJ t =
          qu t - k t * inner ℝ (G t) (x t - z) -
            inner ℝ (U t - z) (explicitPerturbation β e de t) / t := by
      have hvAdd : v t + (α / t) • du t =
          -(1 - α * β / t) • G t - explicitPerturbation β e de t := by
        dsimp only [v, G]
        rw [hdu_dyn t (hA.trans ht), hdu_eq t]
        module
      have hpair : inner ℝ (U t - z) (G t) =
          inner ℝ (G t) (x t - z) + β * dJ t := by
        rw [show U t - z = (x t - z) + β • X t by dsimp [U]; abel]
        rw [inner_add_left, real_inner_smul_left, real_inner_comm (x t - z)]
      have halg := congrArg (inner ℝ (U t - z)) hvAdd
      rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
        hpair] at halg
      change inner ℝ (U t - z) (v t) + (α / t) * dh t =
        -(1 - α * β / t) * (inner ℝ (G t) (x t - z) + β * dJ t) -
          inner ℝ (U t - z) (explicitPerturbation β e de t) at halg
      dsimp only [ddh, qu, k]
      linear_combination halg / t
    let q (t : ℝ) := (3 / 2 : ℝ) * qu t + R * m t
    have hq : MeasureTheory.IntegrableOn q (Set.Ici t₀) :=
      (hqu.const_mul _).add (hm.const_mul _)
    have hq0 (t : ℝ) (ht : C ≤ t) : 0 ≤ q t := by
      have htpos := hCpos.trans_le ht
      dsimp [q, qu, m]
      positivity
    have hdF_le (t : ℝ) (ht : C ≤ t) : dF t ≤ q t - Kinf / 4 * (1 / t) := by
      have hat := hAC.trans ht
      have htpos := hCpos.trans_le ht
      obtain ⟨hkl, hku, hdk⟩ := hk t hat
      have hk0 := (show 0 ≤ 1 / (2 * t) by positivity).trans hkl
      have hnegative : -2 * (α + 1) * h t / t ^ 3 ≤ 0 := by
        have hh : 0 ≤ h t := by dsimp [h]; positivity
        have ha : 0 ≤ α + 1 := by linarith [_hα]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh) (by positivity)
      have hβdk : β * (dk t * Jx t) ≤ 0 := by
        have hj : 0 ≤ Jx t := by dsimp [Jx]; positivity
        exact mul_nonpos_of_nonneg_of_nonpos _hβ.le (mul_nonpos_of_nonpos_of_nonneg hdk hj)
      have hobj := hgrad_support z t
      have hgap := hB t ((le_max_right A B).trans ht)
      have hpot : Kinf / 2 - ‖du t‖ ^ 2 / 2 ≤ f (x t) - f z := by
        dsimp [K] at hgap
        linarith only [hgap, hz]
      have hkin := mul_le_mul_of_nonneg_right hku (show 0 ≤ ‖du t‖ ^ 2 / 2 by positivity)
      have hlow := mul_le_mul_of_nonneg_right hkl (show 0 ≤ Kinf / 2 by positivity)
      have hforce : -(inner ℝ (U t - z) (explicitPerturbation β e de t) / t) ≤ R * m t := by
        have hcs := real_inner_le_norm (-(U t - z)) (explicitPerturbation β e de t)
        rw [inner_neg_left, norm_neg] at hcs
        calc
          _ = -inner ℝ (U t - z) (explicitPerturbation β e de t) / t := by ring
          _ ≤ (‖U t - z‖ * m t) / t := div_le_div_of_nonneg_right hcs htpos.le
          _ = (‖U t - z‖ / t) * m t := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hUdist z hat) (norm_nonneg _)
      have hs := mul_le_mul_of_nonneg_left (hpot.trans hobj) hk0
      have heq := hdiff t hat
      dsimp only [dF, q, qu] at *
      have hhalf : 1 / (2 * t) * (Kinf / 2) = Kinf / 4 * (1 / t) := by ring
      simp only [div_eq_mul_inv, one_mul] at heq hnegative hforce hs hkin hlow hhalf ⊢
      nlinarith only [heq, hnegative, hβdk, hforce, hs, hkin, hlow, hhalf]
    have hFbound (t : ℝ) (ht : C ≤ t) : -(R * M) ≤ F t := by
      have htpos := hCpos.trans_le ht
      have hat := hAC.trans ht
      have hc := real_inner_le_norm (-(U t - z)) (du t)
      rw [inner_neg_left, norm_neg] at hc
      have hvb : -(dh t / t) ≤ R * M := by
        calc
          _ = -inner ℝ (U t - z) (du t) / t := by dsimp [dh]; ring
          _ ≤ (‖U t - z‖ * ‖du t‖) / t := div_le_div_of_nonneg_right hc htpos.le
          _ = (‖U t - z‖ / t) * ‖du t‖ := by ring
          _ ≤ R * M := mul_le_mul (hUdist z hat) (hM ⟨t, hA.trans hat, rfl⟩)
            (norm_nonneg _) hR
      have h₁ : 0 ≤ (α + 1) * (h t / t ^ 2) := by dsimp [h]; positivity
      have h₂ : 0 ≤ β * (k t * Jx t) := by
        have hk0 := (show 0 ≤ 1 / (2 * t) by positivity).trans (hk t hat).1
        dsimp [Jx]
        positivity
      dsimp only [F]
      linarith only [hvb, h₁, h₂]
    have hprefix (T : ℝ) (hT : C ≤ T) :
        (Kinf / 4) * Real.log (T / C) ≤ F C + R * M + ∫ t in Set.Ici t₀, q t := by
      let S := Set.Icc C T
      have htpos (t : ℝ) (ht : t ∈ S) : 0 < t := hCpos.trans_le ht.1
      have huC : Continuous (fun t => U t - z) :=
        continuous_iff_continuousAt.2 fun t => ((hU t).sub_const z).continuousAt
      have hXc : Continuous X := continuous_iff_continuousAt.2 fun t =>
        (hX t).continuousAt
      have hsub : S ⊆ Set.Ici t₀ := fun _ ht => hA.trans (hAC.trans ht.1)
      have hdivC : ContinuousOn (fun t : ℝ => 1 / t) S :=
        continuousOn_const.div continuousOn_id (fun t ht => (htpos t ht).ne')
      let pF (t : ℝ) := inner ℝ (U t - z) (explicitPerturbation β e de t) / t
      have hpF : IntervalIntegrable pF MeasureTheory.volume C T := by
        let Jv (t : ℝ) := (1 / t) • (U t - z)
        have hjv : ContinuousOn Jv S := hdivC.smul huC.continuousOn
        obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn hjv
        have hg := hg_vec.mono_set hsub
        have heq (t : ℝ) : pF t = inner ℝ (Jv t) (explicitPerturbation β e de t) := by
          dsimp [pF, Jv]
          rw [real_inner_smul_left]
          ring
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
        apply MeasureTheory.Integrable.mono' (hg.norm.const_mul N)
        · rw [funext heq]
          exact (hjv.aestronglyMeasurable measurableSet_Icc).inner hg.aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
          rw [heq t]
          exact (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hN t ht) (norm_nonneg _))
      have hkC : ContinuousOn k S :=
        hdivC.sub (continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
          pow_ne_zero _ (htpos t ht).ne'))
      have hdkC : ContinuousOn dk S :=
        (continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
          pow_ne_zero _ (htpos t ht).ne')).add
          (continuousOn_const.div (continuousOn_id.pow _) (fun t ht =>
            pow_ne_zero _ (htpos t ht).ne'))
      let Rest (t : ℝ) := qu t - k t * inner ℝ (G t) (x t - z) -
        2 * (α + 1) * h t / t ^ 3 + β * (dk t * Jx t)
      have hRest : ContinuousOn Rest S := by
        have hxC := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
        have hdistC : Continuous h := huC.norm.pow 2 |>.div_const 2
        have hJc : Continuous Jx := hXc.norm.pow 2 |>.div_const 2
        exact (((hqu_c.mono hsub).sub
          (hkC.mul (hgradcont.inner (hxC.sub continuous_const)).continuousOn)).sub
          ((continuousOn_const.mul hdistC.continuousOn).div
            (continuousOn_id.pow _) (fun t ht => pow_ne_zero _ (htpos t ht).ne'))).add
          (continuousOn_const.mul (hdkC.mul hJc.continuousOn))
      have hInt : IntervalIntegrable dF MeasureTheory.volume C T := by
        exact ((show IntervalIntegrable Rest MeasureTheory.volume C T from
          hRest.intervalIntegrable_of_Icc hT).sub hpF).congr_ae (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le hT] at ht
          have hh := hdiff t (hAC.trans ht.1.le)
          dsimp only [Rest, dF, pF]
          linarith only [hh])
      have hqI : IntervalIntegrable q MeasureTheory.volume C T := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
        exact hq.mono_set hsub
      have hiI : IntervalIntegrable (fun t : ℝ => 1 / t) MeasureTheory.volume C T :=
        hdivC.intervalIntegrable_of_Icc hT
      have hcomp := intervalIntegral.integral_mono_on hT hInt
        (hqI.sub (hiI.const_mul (Kinf / 4))) (fun t ht => hdF_le t ht.1)
      have hFTC : (∫ t in C..T, dF t) = F T - F C :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
          (fun t ht => (hF t (hAC.trans ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => hF t (hAC.trans ht.1.le)) hInt
      change (∫ t in C..T, dF t) ≤ ∫ t in C..T, q t - Kinf / 4 * (1 / t) at hcomp
      rw [hFTC, intervalIntegral.integral_sub hqI (hiI.const_mul (Kinf / 4)),
        intervalIntegral.integral_const_mul, integral_one_div_of_pos hCpos (hCpos.trans_le hT)] at hcomp
      have hqB : (∫ t in C..T, q t) ≤ ∫ t in Set.Ici t₀, q t := by
        rw [intervalIntegral.integral_of_le hT]
        apply MeasureTheory.setIntegral_mono_set hq
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
          have htpos := _ht₀.trans_le ht
          dsimp [q, qu, m]
          positivity
        · exact Filter.Eventually.of_forall fun _ ht => hsub ⟨ht.1.le, ht.2⟩
      linarith only [hcomp, hFbound T hT, hqB]
    let Z := F C + R * M + ∫ t in Set.Ici t₀, q t
    let T := C * Real.exp (max 1 (Z / (Kinf / 4) + 1))
    have hZpos : 0 < Kinf / 4 := by positivity
    have hT : C ≤ T := by
      have h₁ : 1 ≤ Real.exp (max 1 (Z / (Kinf / 4) + 1)) := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
          ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left 1 (Z / (Kinf / 4) + 1)))
      exact le_mul_of_one_le_right hCpos.le h₁
    have hLog : Real.log (T / C) = max 1 (Z / (Kinf / 4) + 1) := by
      have heq : T / C = Real.exp (max 1 (Z / (Kinf / 4) + 1)) := by
        dsimp only [T]
        field_simp [hCpos.ne']
      rw [heq, Real.log_exp]
    have hL := hprefix T hT
    rw [hLog] at hL
    change (Kinf / 4) * max 1 (Z / (Kinf / 4) + 1) ≤ Z at hL
    have hh := (mul_le_mul_of_nonneg_left (le_max_right 1 (Z / (Kinf / 4) + 1)) hZpos.le).trans hL
    rw [mul_add, mul_one, mul_comm (Kinf / 4) (Z / (Kinf / 4)),
      div_mul_cancel₀ _ hZpos.ne'] at hh
    linarith only [hh, hZpos]
  rw [hKinf_eq] at hK_lim
  let gap (t : ℝ) := f (x t) - sInf (Set.range f)
  have hgap0 (t : ℝ) : 0 ≤ gap t :=
    sub_nonneg.mpr (csInf_le _hinf ⟨x t, rfl⟩)
  have hgap_lim : Filter.Tendsto gap Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK_lim hgap0
    intro t
    dsimp [gap, K]
    linarith only [sq_nonneg ‖du t‖]
  have hf_lim : Filter.Tendsto (fun t => f (x t)) Filter.atTop
      (nhds (sInf (Set.range f))) := by
    simpa only [gap, sub_add_cancel, zero_add] using hgap_lim.add_const (sInf (Set.range f))
  have hdu_lim : Filter.Tendsto (fun t => ‖du t‖) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun t => Real.sqrt (2 * K t)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hK_lim.const_mul (2 : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt
      (fun t => norm_nonneg (du t))
    intro t
    apply Real.le_sqrt_of_sq_le
    have hnon := hgap0 t
    dsimp [K, gap] at *
    linarith only [hnon]
  have hcurvature (t : ℝ) : 0 ≤ inner ℝ (dx t) (dgradf t) := by
    have hg := (hgradpath t).tendsto_slope_zero_right
    have hx' := (hx t).tendsto_slope_zero_right
    have hlim := (continuous_inner (𝕜 := ℝ) (E := H)).continuousAt.tendsto.comp
      (hx'.prodMk_nhds hg)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with s hs
    have hpos (r : ℝ) : 0 ≤ inner ℝ (x r - x t) (G r - G t) := by
      have h₁ := hgrad_support (x t) r
      have h₂ := hgrad_support (x r) t
      rw [show x t - x r = -(x r - x t) by abel, inner_neg_right] at h₂
      change f (x r) - f (x t) ≤ inner ℝ (G r) (x r - x t) at h₁
      change f (x t) - f (x r) ≤ -inner ℝ (G t) (x r - x t) at h₂
      simp only [inner_sub_right]
      rw [← real_inner_comm (G r) (x r - x t)] at h₁
      rw [← real_inner_comm (G t) (x r - x t)] at h₂
      linarith only [h₁, h₂]
    change 0 ≤ inner ℝ (s⁻¹ • (x (t + s) - x t)) (s⁻¹ • (G (t + s) - G t))
    rw [real_inner_smul_left, real_inner_smul_right]
    have hp := hpos (t + s)
    exact mul_nonneg (inv_nonneg.mpr hs.le) (mul_nonneg (inv_nonneg.mpr hs.le) hp)
  have hgrad_deriv_cont : Continuous dgradf := by
    have hxC : ContDiff ℝ 1 x := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (hx t).differentiableAt, ?_⟩
      exact (funext fun t => (hx t).deriv) ▸ hdx_cont
    have hgf : gradient f = gradf := funext fun u => (hgradf u).gradient
    have hG : ContDiff ℝ 1 G := by
      let A := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hc : ContDiff ℝ 1 (gradient f) :=
        A.contDiff.comp (_hf_C2.fderiv_right (m := 1) (by norm_num))
      rw [hgf] at hc
      exact hc.comp hxC
    rw [contDiff_one_iff_deriv] at hG
    exact (funext fun t => (hgradpath t).deriv) ▸ hG.2
  let S (t : ℝ) := Real.sqrt (1 + ‖dx t‖ ^ 2 + 2 * gap t)
  have hSpos (t : ℝ) : 0 < S t := Real.sqrt_pos.2 (by
    linarith only [sq_nonneg ‖dx t‖, hgap0 t])
  have hSsq (t : ℝ) : S t ^ 2 = 1 + ‖dx t‖ ^ 2 + 2 * gap t :=
    Real.sq_sqrt (by linarith only [sq_nonneg ‖dx t‖, hgap0 t])
  have hSdx (t : ℝ) : ‖dx t‖ ≤ S t := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hgap0 t]
  have hSone (t : ℝ) : 1 ≤ S t := by
    apply Real.le_sqrt_of_sq_le
    linarith only [sq_nonneg ‖dx t‖, hgap0 t]
  have hSc : Continuous S := by
    have hfC := _hf_C2.continuous.comp
      (continuous_iff_continuousAt.2 fun t => (hx t).continuousAt)
    exact (continuous_const.add (hdx_cont.norm.pow 2) |>.add
      (continuous_const.mul (hfC.sub continuous_const))).sqrt
  let F (t : ℝ) := (S t)⁻¹ • dx t
  have hFc : Continuous F := (hSc.inv₀ fun t => (hSpos t).ne').smul hdx_cont
  have hFbound (t : ℝ) : ‖F t‖ ≤ 1 := by
    rw [show ‖F t‖ = ‖dx t‖ / S t by
      dsimp [F]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hSpos t).le), div_eq_inv_mul]]
    exact (div_le_one (hSpos t)).mpr (hSdx t)
  let Ps (t : ℝ) := inner ℝ (F t) (explicitPerturbation β e de t)
  have hPs (t : ℝ) : ‖Ps t‖ ≤ m t :=
    (norm_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right (hFbound t) (norm_nonneg _))
  have hPsI : MeasureTheory.IntegrableOn Ps (Set.Ici t₀) := by
    apply MeasureTheory.Integrable.mono' hm
      (hFc.aestronglyMeasurable.inner hg_vec.aestronglyMeasurable)
    exact Filter.Eventually.of_forall hPs
  let Ds (t : ℝ) := (-(α / t) * ‖dx t‖ ^ 2 -
    β * inner ℝ (dx t) (dgradf t)) / S t
  have hSD (t : ℝ) (ht : t₀ ≤ t) : HasDerivAt S (Ds t - Ps t) t := by
    have hnum := ((hdx t).norm_sq.const_add 1).add
      (((hobj t).sub_const (sInf (Set.range f))).const_mul (2 : ℝ))
    have hterm : 1 + ‖dx t‖ ^ 2 + 2 * gap t ≠ 0 := by
      linarith only [sq_nonneg ‖dx t‖, hgap0 t]
    convert hnum.sqrt hterm using 1
    have hdyn' : ddx t = -(α / t) • dx t - β • dgradf t - G t -
        explicitPerturbation β e de t := by
      have hd := hdu_dyn t ht
      rw [show ddx t = (ddx t + β • dgradf t) - β • dgradf t by abel, hd]
      module
    rw [hdyn']
    change Ds t - Ps t =
      (2 * inner ℝ (dx t) (-(α / t) • dx t - β • dgradf t - G t -
        explicitPerturbation β e de t) + 2 * inner ℝ (G t) (dx t)) / (2 * S t)
    dsimp only [Ds, Ps, F]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (G t) (dx t)]
    field_simp [(hSpos t).ne'] <;> ring
  have hmonoS : AntitoneOn (fun t => S t - ∫ s in A..t, m s) (Set.Ici A) := by
    intro a ha b hb hab
    have hset : Set.Icc a b ⊆ Set.Ici t₀ := fun _ ht => hA.trans (ha.trans ht.1)
    have hDs_c : ContinuousOn Ds (Set.Icc a b) := by
      have hcoeff : ContinuousOn (fun t : ℝ => α / t) (Set.Icc a b) :=
        continuousOn_const.div continuousOn_id (fun t ht => (_ht₀.trans_le (hset ht)).ne')
      exact (((hcoeff.neg.mul (hdx_cont.norm.pow 2).continuousOn).sub
        (continuousOn_const.mul (hdx_cont.inner hgrad_deriv_cont).continuousOn)).div
        hSc.continuousOn (fun t _ => (hSpos t).ne'))
    have hDi : IntervalIntegrable Ds MeasureTheory.volume a b :=
      hDs_c.intervalIntegrable_of_Icc hab
    have hPi : IntervalIntegrable Ps MeasureTheory.volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hPsI.mono_set hset
    have hmi (c d : ℝ) (hc : A ≤ c) (hcd : c ≤ d) :
        IntervalIntegrable m MeasureTheory.volume c d := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
      exact hm.mono_set (fun _ ht => hA.trans (hc.trans ht.1))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (fun t ht => (hSD t (hset ht)).continuousAt.continuousWithinAt)
      (fun t ht => hSD t (hA.trans (ha.trans ht.1.le))) (hDi.sub hPi)
    have hineq : (∫ t in a..b, Ds t - Ps t) ≤ ∫ t in a..b, m t := by
      apply intervalIntegral.integral_mono_on hab (hDi.sub hPi) (hmi a b ha hab)
      intro t ht
      have htpos := _ht₀.trans_le (hset ht)
      have hDs : Ds t ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg _ (hSpos t).le
        have hαt : 0 ≤ α / t := by positivity
        have hβi := mul_nonneg _hβ.le (hcurvature t)
        nlinarith only [hβi, mul_nonneg hαt (sq_nonneg ‖dx t‖)]
      have hn := (neg_le_abs (Ps t)).trans (Real.norm_eq_abs (Ps t) ▸ hPs t)
      linarith only [hDs, hn]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hmi A a le_rfl ha)
      (hmi a b ha hab)
    change S b - (∫ s in A..b, m s) ≤ S a - (∫ s in A..a, m s)
    linarith only [hFTC, hineq, hsplit]
  let Smod (t : ℝ) := S (max A t) - ∫ s in A..max A t, m s
  have hmono : Antitone Smod := fun a b hab => hmonoS
    (show max A a ∈ Set.Ici A from le_max_left A a)
    (show max A b ∈ Set.Ici A from le_max_left A b) (max_le_max le_rfl hab)
  have hSmod_lower : BddBelow (Set.range Smod) := by
    refine ⟨1 - ∫ s in Set.Ici t₀, m s, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hInt : (∫ s in A..max A t, m s) ≤ ∫ s in Set.Ici t₀, m s := by
      rw [intervalIntegral.integral_of_le (le_max_left A t)]
      exact MeasureTheory.setIntegral_mono_set hm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun _ ht => hA.trans ht.1.le)
    dsimp only [Smod]
    linarith only [hInt, hSone (max A t)]
  let Slimit := (⨅ t, Smod t) + ∫ s in Set.Ioi A, m s
  have hS_lim : Filter.Tendsto S Filter.atTop (nhds Slimit) := by
    have hLim := (tendsto_atTop_ciInf hmono hSmod_lower).add
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi A
        (hm.mono_set fun _ ht => hA.trans ht.le) Filter.tendsto_id)
    apply hLim.congr'
    filter_upwards [Filter.eventually_ge_atTop A] with t ht
    simp only [Smod, max_eq_right ht, id_eq, sub_add_cancel]
  have hdx_sq_lim : Filter.Tendsto (fun t => ‖dx t‖ ^ 2) Filter.atTop
      (nhds (Slimit ^ 2 - 1)) := by
    have hLim := ((hS_lim.pow 2).sub_const 1).sub (hgap_lim.const_mul (2 : ℝ))
    convert hLim using 1
    · funext t
      rw [hSsq]
      ring
    · simp
  have hSlimit : Slimit = 1 := by
    have hslo : 1 ≤ Slimit := ge_of_tendsto hS_lim (Filter.Eventually.of_forall hSone)
    by_contra hsne
    have hspos : 0 < Slimit ^ 2 - 1 := by
      have hs := lt_of_le_of_ne hslo (Ne.symm hsne)
      nlinarith only [hs, mul_pos (sub_pos.mpr hs) (show 0 < Slimit + 1 by linarith)]
    let ε := Real.sqrt ((Slimit ^ 2 - 1) / 2) / 2
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
      ((hdx_sq_lim.eventually_const_lt (show (Slimit ^ 2 - 1) / 2 < _ by linarith)).and
        (hdu_lim.eventually_lt_const hε))
    let B := max t₀ T
    have hlow (t : ℝ) (ht : B ≤ t) : (ε / β) ^ 2 ≤ ‖G t‖ ^ 2 := by
      obtain ⟨hdx', hdu'⟩ := hT t ((le_max_right t₀ T).trans ht)
      have hsε : (2 * ε) ^ 2 = (Slimit ^ 2 - 1) / 2 := by
        dsimp [ε]
        rw [show 2 * (Real.sqrt ((Slimit ^ 2 - 1) / 2) / 2) =
          Real.sqrt ((Slimit ^ 2 - 1) / 2) by ring, Real.sq_sqrt (by positivity)]
      have hlarge : 2 * ε ≤ ‖dx t‖ := by
        by_contra hh
        have hc := pow_le_pow_left₀ (norm_nonneg (dx t)) (le_of_lt (lt_of_not_ge hh)) 2
        linarith only [hc, hsε, hdx']
      have htri : ‖dx t‖ ≤ ‖du t‖ + β * ‖G t‖ := by
        have heq : dx t = du t - β • G t := by rw [hdu_eq]; dsimp [G]; abel
        rw [heq]
        simpa only [norm_smul, Real.norm_of_nonneg _hβ.le] using norm_sub_le (du t) (β • G t)
      apply pow_le_pow_left₀ (div_nonneg hε.le _hβ.le) _ 2
      exact (div_le_iff₀ _hβ).2 (by linarith only [hlarge, hdu', htri])
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => (ε / β) ^ 2) (Set.Ici B) := by
      apply MeasureTheory.Integrable.mono' (hqg.mono_set (fun t ht => (le_max_left t₀ T).trans ht))
        MeasureTheory.aestronglyMeasurable_const
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hlow t ht
    have hneq : (ε / β) ^ 2 ≠ 0 := by positivity
    have hfinite := (MeasureTheory.integrable_const_iff.mp hconst).resolve_left hneq
    simp [MeasureTheory.isFiniteMeasure_restrict] at hfinite
  have hdx_lim : Filter.Tendsto (fun t => ‖dx t‖) Filter.atTop (nhds 0) := by
    have hLim := Real.continuous_sqrt.continuousAt.tendsto.comp hdx_sq_lim
    simpa [Function.comp_def, hSlimit, Real.sqrt_sq (norm_nonneg _)] using hLim
  have hG_lim : Filter.Tendsto (fun t => ‖G t‖) Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun t => (‖du t‖ + ‖dx t‖) / β) Filter.atTop (nhds 0) := by
      simpa only [zero_add, zero_div] using (hdu_lim.add hdx_lim).div_const β
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t => norm_nonneg (G t))
    intro t
    apply (le_div_iff₀ _hβ).2
    have heq : du t - dx t = β • G t := by rw [hdu_eq]; dsimp [G]; abel
    have htri := norm_sub_le (du t) (dx t)
    rw [heq, norm_smul, Real.norm_of_nonneg _hβ.le, mul_comm] at htri
    exact htri
  exact ⟨hdu_lim, hdx_lim, hG_lim, hf_lim⟩

private theorem extend_ray_derivative {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} {x dx p dp : ℝ → H}
    (hx : ∀ t ≥ a, HasDerivWithinAt x (dx t) (Set.Ici a) t)
    (hp : ∀ t ≤ a, HasDerivAt p (dp t) t)
    (hval : p a = x a) (hder : dp a = dx a) (t : ℝ) :
    HasDerivAt ((Set.Ici a).piecewise x p) ((Set.Ici a).piecewise dx dp t) t := by
  rcases lt_trichotomy t a with ht | ht | ht
  · rw [Set.piecewise_eq_of_notMem (Set.Ici a) dx dp (not_le.mpr ht)]
    apply (hp t ht.le).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Set.piecewise_eq_of_notMem (Set.Ici a) x p (not_le.mpr (show s < a from hs))
  · subst t
    rw [Set.piecewise_eq_of_mem (Set.Ici a) dx dp (le_refl a : a ∈ Set.Ici a)]
    have hr := (hx a le_rfl).congr_of_mem
      (fun s hs => Set.piecewise_eq_of_mem (Set.Ici a) x p hs) (le_refl a : a ∈ Set.Ici a)
    have hl : HasDerivWithinAt ((Set.Ici a).piecewise x p) (dx a) (Set.Iic a) a := by
      rw [← hder]
      have hpLeft := (hp a le_rfl).hasDerivWithinAt (s := Set.Iic a)
      apply hpLeft.congr_of_mem _ (le_refl a : a ∈ Set.Iic a)
      intro s hs
      rcases lt_or_eq_of_le (show s ≤ a from hs) with h | hs_eq
      · exact Set.piecewise_eq_of_notMem (Set.Ici a) x p (not_le.mpr h)
      · subst s
        rw [Set.piecewise_eq_of_mem (Set.Ici a) x p (le_refl a : a ∈ Set.Ici a)]
        exact hval.symm
    apply hasDerivWithinAt_univ.mp
    rw [← Set.Iic_union_Ici (a := a)]
    exact hl.union hr
  · rw [Set.piecewise_eq_of_mem (Set.Ici a) dx dp (ht.le : t ∈ Set.Ici a)]
    exact ((hx t ht.le).congr_of_mem (fun s hs => Set.piecewise_eq_of_mem (Set.Ici a) x p hs)
      (ht.le : t ∈ Set.Ici a)).hasDerivAt (Ici_mem_nhds ht)

/-- Theorem 3.1 with the convexity used in its comparison argument. -/
theorem theorem_3_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (e de x dx u du : ℝ → H)
    (hα : 0 < α) (hβ : 0 < β) (hf : ContDiff ℝ 2 f) (hinf : BddBelow (Set.range f))
    (ht₀ : 0 < t₀) (hconvex : ConvexOn ℝ Set.univ f)
    (hu : Set.EqOn u (explicitAuxiliaryVariableOf β t₀ x f) (Set.Ici t₀))
    (hdu : ∀ t ≥ t₀, HasDerivWithinAt u (du t) (Set.Ici t₀) t)
    (htrajectory : ∃ ddx dforce, IsExplicitPerturbedTrajectory α β t₀ f e x dx ddx dforce de)
    (he_C1 : ContDiffOn ℝ 1 e (Set.Ici t₀))
    (he : MeasureTheory.IntegrableOn (fun t => ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => ‖de t‖) (Set.Ici t₀)) :
    BddAbove ((fun t => ‖du t‖) '' Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖dx t‖ ^ 2 / t) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖gradient f (x t)‖ ^ 2) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖du t‖ ^ 2 / t) (Set.Ici t₀) ∧
    Filter.Tendsto (fun t => ‖du t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖dx t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => ‖gradient f (x t)‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (sInf (Set.range f))) := by
  classical
  obtain ⟨ddx, dforce, htr⟩ := htrajectory
  let R := Set.Ici t₀
  let X (t : ℝ) := x t₀ + (t - t₀) • dx t₀ + ((t - t₀)^2 / 2) • ddx t₀
  let V (t : ℝ) := dx t₀ + (t - t₀) • ddx t₀
  let E (t : ℝ) := e t₀ + (t - t₀) • de t₀
  let x' := R.piecewise x X
  let dx' := R.piecewise dx V
  let ddx' := R.piecewise ddx (fun _ => ddx t₀)
  let e' := R.piecewise e E
  let de' := R.piecewise de (fun _ => de t₀)
  have hx' (t : ℝ) : HasDerivAt x' (dx' t) t := by
    apply extend_ray_derivative (fun s hs => (htr.2 s hs).1) _ (by simp [X]) (by simp [V])
    intro s _
    have hi := (hasDerivAt_id s).sub_const t₀
    have hq : HasDerivAt (fun r : ℝ => (r - t₀)^2 / 2) (s - t₀) s := by
      convert (hi.pow 2).div_const 2 using 1
      simp [id]
    simpa only [X, V, Pi.add_apply, one_smul] using
      ((hi.smul_const (dx t₀)).const_add (x t₀)).add
      (hq.smul_const (ddx t₀))
  have hdx' (t : ℝ) : HasDerivAt dx' (ddx' t) t := by
    apply extend_ray_derivative (dp := fun _ => ddx t₀)
      (fun s hs => (htr.2 s hs).2.1) _ (by simp [V]) rfl
    intro s _
    simpa [V] using (((hasDerivAt_id s).sub_const t₀).smul_const (ddx t₀)).const_add (dx t₀)
  have he' (t : ℝ) : HasDerivAt e' (de' t) t := by
    apply extend_ray_derivative (dp := fun _ => de t₀)
      (fun s hs => (htr.2 s hs).2.2.2.2.1) _ (by simp [E]) rfl
    intro s _
    simpa [E] using (((hasDerivAt_id s).sub_const t₀).smul_const (de t₀)).const_add (e t₀)
  have hgC : ContDiff ℝ 1 (gradient f) := by
    let A := (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact A.contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
  let g' := fun t => gradient f (x' t)
  let dg' := deriv g'
  have hg' (t : ℝ) : HasDerivAt g' (dg' t) t :=
    ((hgC.differentiable (by norm_num) (x' t)).comp t (hx' t).differentiableAt).hasDerivAt
  have hcont : Continuous g' := continuous_iff_continuousAt.2 fun t => (hg' t).continuousAt
  let u' := explicitAuxiliaryVariable β t₀ x' g'
  let du' := fun t => dx' t + β • g' t
  have hdu' (t : ℝ) : HasDerivAt u' (du' t) t := by
    have hI := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable t₀ t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    exact (hx' t).add (hI.const_smul β)
  have hx_eq : Set.EqOn x' x R := fun _ ht => Set.piecewise_eq_of_mem _ _ _ ht
  have hdx_eq : Set.EqOn dx' dx R := fun _ ht => Set.piecewise_eq_of_mem _ _ _ ht
  have hddx_eq : Set.EqOn ddx' ddx R := fun _ ht => Set.piecewise_eq_of_mem _ _ _ ht
  have he_eq : Set.EqOn e' e R := fun _ ht => Set.piecewise_eq_of_mem _ _ _ ht
  have hde_eq : Set.EqOn de' de R := fun _ ht => Set.piecewise_eq_of_mem _ _ _ ht
  have hdu_eq : Set.EqOn du' du R := by
    intro t ht
    have h := (htr.hasExplicitAuxiliaryDerivative t ht).congr_of_mem hu ht
    have hUnique := uniqueDiffOn_Ici t₀ t ht
    simpa only [du', g', hdx_eq ht, hx_eq ht] using
      (h.derivWithin hUnique).symm.trans ((hdu t ht).derivWithin hUnique)
  have hdyn' (t : ℝ) (ht : t ≥ t₀) :
      ddx' t + (α / t) • dx' t + β • (dg' t + de' t) + g' t + e' t = 0 := by
    obtain ⟨_, _, _, hforce, _, hEq⟩ := htr.2 t ht
    have h := ((hg' t).add (he' t)).hasDerivWithinAt (s := R)
    have hc : Set.EqOn (fun s => gradient f (x s) + e s) (fun s => g' s + e' s) R := by
      intro s hs
      simp only [g', hx_eq hs, he_eq hs]
    have hUnique := uniqueDiffOn_Ici t₀ t ht
    have hder := ((h.congr_of_mem hc ht).derivWithin hUnique).symm.trans
      (hforce.derivWithin hUnique)
    simpa only [hddx_eq ht, hdx_eq ht, hder, g', hx_eq ht, he_eq ht] using hEq
  have heI := (MeasureTheory.integrableOn_congr_fun
    (fun t ht => congrArg norm (he_eq ht)) measurableSet_Ici).mpr he
  have hdeI := (MeasureTheory.integrableOn_congr_fun
    (fun t ht => congrArg norm (hde_eq ht)) measurableSet_Ici).mpr hde
  obtain ⟨hb, hi₁, hi₂, hi₃, hl₁, hl₂, hl₃, hl₄⟩ :=
    theorem_3_1_extended t₀ α β f (gradient f) e' de' x' dx' u' du'
      hα hβ hf hinf ht₀ hconvex (hf.differentiable (by norm_num) · |>.hasGradientAt)
      rfl hdu' ⟨ddx', dg', hx', hdx', hg', he', hdyn'⟩ heI hdeI
  have hnorm_du (t : ℝ) (ht : t ∈ R) : ‖du' t‖ = ‖du t‖ := congrArg norm (hdu_eq ht)
  have hnorm_dx (t : ℝ) (ht : t ∈ R) : ‖dx' t‖ = ‖dx t‖ := congrArg norm (hdx_eq ht)
  have hnorm_g (t : ℝ) (ht : t ∈ R) : ‖gradient f (x' t)‖ = ‖gradient f (x t)‖ := by
    rw [hx_eq ht]
  have transfer {p q : ℝ → ℝ} (h : Set.EqOn p q R) :
      p =ᶠ[Filter.atTop] q := (Filter.eventually_ge_atTop t₀).mono (fun t ht => h ht)
  refine ⟨?_, ?_, ?_, ?_, hl₁.congr' (transfer hnorm_du), hl₂.congr' (transfer hnorm_dx),
    hl₃.congr' (transfer hnorm_g), hl₄.congr' (transfer (fun t ht => congrArg f (hx_eq ht)))⟩
  · obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change ‖du t‖ ≤ M
    rw [← hnorm_du t ht]
    exact hM ⟨t, ht, rfl⟩
  · exact (MeasureTheory.integrableOn_congr_fun (fun t ht => by rw [hnorm_dx t ht])
      measurableSet_Ici).mp hi₁
  · exact (MeasureTheory.integrableOn_congr_fun (fun t ht => by rw [hnorm_g t ht])
      measurableSet_Ici).mp hi₂
  · exact (MeasureTheory.integrableOn_congr_fun (fun t ht => by rw [hnorm_du t ht])
      measurableSet_Ici).mp hi₃
end AttouchFadiliKungurtsevHessianDamping2023
