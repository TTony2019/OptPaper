import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_3

open ERealFunction
namespace AttouchFadiliKungurtsevHessianDamping2023

open Set MeasureTheory

private theorem nonsmooth_ac_norm {H : Type*} [NormedAddCommGroup H]
    {z : ℝ → H} {a b : ℝ} (hz : AbsolutelyContinuousOnInterval z a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖z t‖) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hz ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hz ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt (Finset.sum_le_sum ?_) (h E hE hlen)⟩
  intro i _
  simpa only [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le (z (E.2 i).1) (z (E.2 i).2)

private theorem nonsmooth_ac_norm_sq {H : Type*} [NormedAddCommGroup H]
    {z : ℝ → H} {a b : ℝ} (hz : AbsolutelyContinuousOnInterval z a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖z t‖ ^ 2) a b := by
  simpa only [pow_two] using (nonsmooth_ac_norm hz).mul (nonsmooth_ac_norm hz)

private theorem nonsmooth_ac_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {z w : ℝ → H} {a b : ℝ}
    (hz : AbsolutelyContinuousOnInterval z a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t => inner ℝ (z t) (w t)) a b := by
  have h := ((nonsmooth_ac_norm_sq (hz.add hw)).sub
    (nonsmooth_ac_norm_sq (hz.sub hw))).const_mul (1 / 4)
  convert h using 1
  funext t
  change inner ℝ (z t) (w t) =
    (1 / 4 : ℝ) * (‖z t + w t‖ ^ 2 - ‖z t - w t‖ ^ 2)
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

private theorem nonsmooth_auxiliary_derivative
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t₀ α β : ℝ} (ht₀ : 0 < t₀) (hβ : 0 < β)
    {x y e dx dy de : ℝ → H} {t : ℝ} (ht : t₀ < t)
    (hx : HasDerivAt x (dx t) t) (hy : HasDerivAt y (dy t) t)
    (he : HasDerivAt e (de t) t)
    (hsecond : dy t - (1 / β - α / t + α * β / t ^ 2) • x t +
      (1 / β) • y t = 0) :
    let V := fun s => (1 / β - α / s) • x s - (1 / β) • y s - β • e s
    HasDerivAt V ((1 / β - α / t) • dx t - (1 / β) • V t -
      explicitPerturbation β e de t) t := by
  dsimp only
  have htpos : 0 < t := ht₀.trans ht
  have hc : HasDerivAt (fun s : ℝ => 1 / β - α / s) (α / t ^ 2) t := by
    convert (hasDerivAt_const t (1 / β)).sub
      ((hasDerivAt_const t α).div (hasDerivAt_id t) htpos.ne') using 1
    simp <;> ring
  have hy' : dy t = (1 / β - α / t + α * β / t ^ 2) • x t - (1 / β) • y t := by
    have h : dy t - ((1 / β - α / t + α * β / t ^ 2) • x t - (1 / β) • y t) = 0 := by
      rw [← hsecond]
      abel
    exact sub_eq_zero.mp h
  convert ((hc.smul hx).sub (hy.const_smul (1 / β))).sub (he.const_smul β) using 1
  rw [hy']
  simp only [explicitPerturbation]
  have hβcancel : 1 / β * β = 1 := by field_simp [hβ.ne']
  simp only [smul_sub, smul_smul, hβcancel, one_smul, add_smul]
  match_scalars <;> field_simp [hβ.ne', htpos.ne'] <;> ring

set_option maxHeartbeats 800000 in
/-- Theorem 5.1: nonsmooth asymptotic estimates and cluster-point property. -/
theorem theorem_5_1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α β : ℝ) (f : H → ℝ) (e de x dx y dy ξ : ℝ → H) (W : ℝ → ℝ)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hβ : 0 < β) (hf : IsGamma0 f)
    (hinf : BddBelow (Set.range f))
    (hglobal : ∀ T, t₀ < T → ContinuousOn x (Set.Icc t₀ T) ∧
      ContinuousOn y (Set.Icc t₀ T) ∧
      (∀ a b, t₀ < a → b < T → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
      (∀ a b, t₀ < a → b < T → a ≤ b → AbsolutelyContinuousOnInterval y a b))
    (hdx : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t₀)), HasDerivAt x (dx t) t)
    (hdy : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t₀)), HasDerivAt y (dy t) t)
    (he_local : ∀ T, t₀ < T → ContinuousOn e (Set.Icc t₀ T) ∧
      AbsolutelyContinuousOnInterval e t₀ T ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc t₀ T)), HasDerivAt e (de t) t)
    (he : MeasureTheory.IntegrableOn (fun t => ‖e t‖) (Set.Ici t₀))
    (hde : MeasureTheory.IntegrableOn (fun t => ‖de t‖) (Set.Ici t₀))
    (hdx_local_sq : ∀ T, t₀ < T →
      IntervalIntegrable (fun t => ‖dx t‖ ^ 2) MeasureTheory.volume t₀ T)
    (hξ_local_sq : ∀ T, t₀ < T →
      IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) MeasureTheory.volume t₀ T)
    (hsolution : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi t₀)),
      ξ t ∈ subdifferential f (x t) ∧
      dx t + β • ξ t + β • e t - (1 / β - α / t) • x t + (1 / β) • y t = 0 ∧
      dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0)
    (hW : ∀ t ≥ t₀, W t = (1 / 2 : ℝ) *
      ‖(1 / β - α / t) • x t - (1 / β) • y t - β • e t‖^2 + f (x t) -
      ∫ τ in Set.Ici t, inner ℝ
        ((1 / β - α / τ) • x τ - (1 / β) • y τ - β • e τ) (e τ + β • de τ)) :
    (∃ t₁, t₀ ≤ t₁ ∧ ∀ s t, t₁ ≤ s → s ≤ t → W t ≤ W s) ∧
    MeasureTheory.IntegrableOn (fun t => ‖dx t‖^2 / t) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => ‖ξ t‖^2 / t) (Set.Ici t₀) ∧
    Filter.Tendsto W Filter.atTop (nhds (sInf (Set.range f))) ∧
    Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds (sInf (Set.range f))) ∧
    Filter.Tendsto
      (fun t => ‖(1 / β - α / t) • x t - (1 / β) • y t - β • e t‖)
      Filter.atTop (nhds 0) ∧
    (∀ xbar, (∃ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => toWeakSpace ℝ H (x (t n))) Filter.atTop
          (nhds (toWeakSpace ℝ H xbar))) → f xbar = sInf (Set.range f)) ∧
    ((∃ z, f z = sInf (Set.range f)) →
      MeasureTheory.IntegrableOn (fun t => Real.log t * ‖e t‖) (Set.Ici t₀) →
      MeasureTheory.IntegrableOn (fun t => Real.log t * ‖de t‖) (Set.Ici t₀) →
      (∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ 1 < T ∧ ∀ t ≥ T,
        f (x t) - sInf (Set.range f) ≤ C / Real.log t) ∧
      (∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ 1 < T ∧ ∀ t ≥ T,
        ‖(1 / β - α / t) • x t - (1 / β) • y t - β • e t‖ ≤ C / Real.sqrt (Real.log t)) ∧
      MeasureTheory.IntegrableOn (fun t => (f (x t) - sInf (Set.range f)) / t) (Set.Ici t₀)) := by
  let V (t : ℝ) := (1 / β - α / t) • x t - (1 / β) • y t - β • e t
  have hV_deriv (T : ℝ) (hT : t₀ < T) :
      ∀ᵐ t ∂volume.restrict (Ioc t₀ T),
        HasDerivAt V ((1 / β - α / t) • dx t - (1 / β) • V t -
          explicitPerturbation β e de t) t := by
    have hmono : volume.restrict (Ioc t₀ T) ≤ volume.restrict (Ioi t₀) :=
      Measure.restrict_mono (fun _ ht => ht.1) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hmono hdx,
      ae_mono hmono hdy, (he_local T hT).2.2, ae_mono hmono hsolution] with
      t ht hxt hyt het hst
    exact nonsmooth_auxiliary_derivative ht₀ hβ ht.1 hxt hyt het hst.2.2
  have hclosed : IsClosed {p : H × ℝ | p.1 ∈ (univ : Set H) ∧ f p.1 ≤ p.2} := by
    have hc := (ERealFunction.lowerSemicontinuous_iff_isClosed_epigraph
      (fun z => (f z : EReal))).1 hf.2.1
    simpa [ERealFunction.epigraph] using hc
  have hf_lsc : LowerSemicontinuous f := by
    apply lowerSemicontinuous_iff_isClosed_epigraph.2
    simpa only [mem_univ, true_and] using hclosed
  have hf_conv : ConvexOn ℝ univ f := by
    apply convexOn_iff_convex_epigraph.2
    have hc := hf.2.2
    change Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} at hc
    simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using hc
  have hchain (a b : ℝ) (ha : t₀ < a) (hab : a < b) :
      AbsolutelyContinuousOnInterval (fun t => f (x t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Ioc a b),
          HasDerivAt (fun s => f (x s)) (inner ℝ (ξ t) (dx t)) t := by
    have hsub (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ Ioi t₀ := ha.trans ht.1
    have hμ : volume.restrict (Ioc a b) ≤ volume.restrict (Ioi t₀) :=
      Measure.restrict_mono hsub le_rfl
    have hb : t₀ < b := ha.trans hab
    have get_sq (q : ℝ → ℝ) (hq : IntervalIntegrable q volume t₀ b) :
        IntervalIntegrable q volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact hq.1.mono_set (fun _ ht => ⟨ha.trans ht.1, ht.2⟩)
    have hsubdiff : ∀ᵐ t ∂volume.restrict (Ioc a b), ξ t ∈ subdifferential f (x t) := by
      have hs : ∀ᵐ t ∂volume.restrict (Ioc a b),
          ξ t ∈ subdifferential f (x t) ∧
          dx t + β • ξ t + β • e t - (1 / β - α / t) • x t + (1 / β) • y t = 0 ∧
          dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0 :=
        ae_mono hμ hsolution
      exact hs.mono fun _ ht => ht.1
    exact explicit_hessian_damping_chain_rule a b hab f hf_conv hf_lsc x dx ξ
      ((hglobal (b + 1) (hb.trans (lt_add_one b))).2.2.1 a b ha (lt_add_one b) hab.le)
      (ae_mono hμ hdx) (get_sq _ (hdx_local_sq b hb)) (get_sq _ (hξ_local_sq b hb))
      hsubdiff
  let K (t : ℝ) := ‖V t‖ ^ 2 / 2 + f (x t)
  have hK_diss (a b : ℝ) (ha : t₀ < a) (hab : a < b) (htail : α * β ≤ a) :
      ∀ᵐ t ∂volume.restrict (Ioc a b), ∃ dK : ℝ,
        HasDerivAt K dK t ∧ dK + inner ℝ (V t) (explicitPerturbation β e de t) ≤
          -(α / (2 * t)) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2) := by
    have hb : t₀ < b := ha.trans hab
    have hμ : volume.restrict (Ioc a b) ≤ volume.restrict (Ioi t₀) :=
      Measure.restrict_mono (fun _ ht => ha.trans ht.1) le_rfl
    have hsub' : Ioc a b ⊆ Ioc t₀ b := fun _ ht => ⟨ha.trans ht.1, ht.2⟩
    have hμ' : volume.restrict (Ioc a b) ≤ volume.restrict (Ioc t₀ b) :=
      Measure.restrict_mono hsub' le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hμ' (hV_deriv b hb),
      (hchain a b ha hab).2, ae_mono hμ hsolution] with t ht hV hF hsys
    let g := explicitPerturbation β e de t
    let dV := (1 / β - α / t) • dx t - (1 / β) • V t - g
    refine ⟨inner ℝ (V t) dV + inner ℝ (ξ t) (dx t),
      by simpa only [K, dV, g, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
        ((hV.norm_sq.div_const 2).add hF), ?_⟩
    have haux : V t = dx t + β • ξ t := by
      have hh := hsys.2.1
      dsimp [V]
      have hzero : dx t + β • ξ t -
          ((1 / β - α / t) • x t - (1 / β) • y t - β • e t) = 0 := by
        convert hh using 1 <;> abel
      exact (sub_eq_zero.mp hzero).symm
    have hξ : inner ℝ (ξ t) (dx t) =
        (1 / β) * (inner ℝ (V t) (dx t) - ‖dx t‖ ^ 2) := by
      rw [haux, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, add_sub_cancel_left]
      field_simp [hβ.ne']
    have htpos : 0 < t := ht₀.trans ((ha.trans ht.1))
    have hcoef : 0 ≤ 2 / β - α / t := by
      have heq : 2 / β - α / t = (2 * t - α * β) / (β * t) := by
        field_simp [hβ.ne', htpos.ne'] <;> ring
      rw [heq]
      exact div_nonneg (by linarith [htail.trans ht.1.le]) (mul_nonneg hβ.le htpos.le)
    have hyoung : inner ℝ (V t) (dx t) ≤ (‖dx t‖ ^ 2 + ‖V t‖ ^ 2) / 2 := by
      have hcs := real_inner_le_norm (V t) (dx t)
      nlinarith only [hcs, sq_nonneg (‖dx t‖ - ‖V t‖)]
    have hmult := mul_le_mul_of_nonneg_left hyoung hcoef
    dsimp only [dV]
    simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hξ]
    change (1 / β - α / t) * inner ℝ (V t) (dx t) -
      (1 / β) * ‖V t‖ ^ 2 - inner ℝ (V t) g +
      (1 / β) * (inner ℝ (V t) (dx t) - ‖dx t‖ ^ 2) + inner ℝ (V t) g ≤ _
    calc
      _ = (2 / β - α / t) * inner ℝ (V t) (dx t) -
          (1 / β) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2) := by ring
      _ ≤ (2 / β - α / t) * ((‖dx t‖ ^ 2 + ‖V t‖ ^ 2) / 2) -
          (1 / β) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2) := sub_le_sub_right hmult _
      _ = _ := by ring
  have hV_ac (a b : ℝ) (ha : t₀ < a) (hab : a < b) :
      AbsolutelyContinuousOnInterval V a b := by
    have hb := ha.trans hab
    have hxy := (hglobal (b + 1) (hb.trans (lt_add_one b))).2.2
    have heSub : AbsolutelyContinuousOnInterval e a b := (he_local b hb).2.1.mono
      (by simpa only [uIcc_of_le hab.le, uIcc_of_le hb.le] using
        (Icc_subset_Icc_left ha.le : Icc a b ⊆ Icc t₀ b))
    have hc : AbsolutelyContinuousOnInterval (fun t : ℝ => 1 / β - α / t) a b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      rw [uIcc_of_le hab.le]
      exact contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
        fun t ht => (ht₀.trans (ha.trans_le ht.1)).ne')
    exact ((hc.smul (hxy.1 a b ha (lt_add_one b) hab.le)).sub
      ((hxy.2 a b ha (lt_add_one b) hab.le).const_smul (1 / β))).sub (heSub.const_smul β)
  have hK_ac (a b : ℝ) (ha : t₀ < a) (hab : a < b) :
      AbsolutelyContinuousOnInterval K a b := by
    have hnorm := nonsmooth_ac_norm (hV_ac a b ha hab)
    simpa only [K, pow_two, div_eq_mul_inv, mul_comm ((2 : ℝ)⁻¹)] using
      ((hnorm.mul hnorm).const_mul ((2 : ℝ)⁻¹)).add (hchain a b ha hab).1
  let G := explicitPerturbation β e de
  let P (t : ℝ) := inner ℝ (V t) (G t)
  let Q (t : ℝ) := (α / (2 * t)) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2)
  have hVC : ContinuousOn V (Ici t₀) := by
    intro t ht
    have hT : t₀ < t + 1 := ht.trans_lt (lt_add_one t)
    have hxy := hglobal (t + 1) hT
    have hc : ContinuousOn (fun t : ℝ => 1 / β - α / t) (Icc t₀ (t + 1)) :=
      continuousOn_const.sub (continuousOn_const.div continuousOn_id
        fun r hr => (ht₀.trans_le hr.1).ne')
    have hcV : ContinuousOn V (Icc t₀ (t + 1)) :=
      ((hc.smul hxy.1).sub (continuousOn_const.smul hxy.2.1)).sub
        (continuousOn_const.smul (he_local (t + 1) hT).1)
    apply (hcV t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))]
      with r hr hr'
    exact ⟨hr, hr'.le⟩
  have heC : ContinuousOn e (Ici t₀) := by
    intro t ht
    have hT : t₀ < t + 1 := ht.trans_lt (lt_add_one t)
    apply ((he_local (t + 1) hT).1 t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))]
      with r hr hr'
    exact ⟨hr, hr'.le⟩
  have hdeAE : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt e (de t) t := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    have hcover : (⋃ n : ℕ, Ioc t₀ (t₀ + (n : ℝ) + 1)) = Ioi t₀ := by
      ext t
      simp only [mem_iUnion, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨_, h, _⟩
        exact h
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt (t - t₀)
        exact ⟨n, ht, by linarith⟩
    rw [← hcover, ae_restrict_iUnion_iff]
    intro n
    exact (he_local _ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)).2.2
  have hGI : IntegrableOn G (Ici t₀) := by
    have hdemeas : AEStronglyMeasurable de (volume.restrict (Ici t₀)) :=
      (aestronglyMeasurable_deriv e _).congr (hdeAE.mono fun _ hd => hd.deriv)
    have hei : IntegrableOn e (Ici t₀) :=
      (integrable_norm_iff (heC.aestronglyMeasurable measurableSet_Ici)).1 he
    have hdei : IntegrableOn de (Ici t₀) := (integrable_norm_iff hdemeas).1 hde
    exact hei.add (Integrable.smul β hdei)
  have hEnergy (a b : ℝ) (ha : t₀ < a) (hab : a < b) (htail : α * β ≤ a) :
      K b - K a +
        (∫ t in a..b, inner ℝ (V t) (explicitPerturbation β e de t)) ≤
        ∫ t in a..b, -(α / (2 * t)) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2) := by
    have hb := ha.trans hab
    have hμ : volume.restrict (Ioc a b) ≤ volume.restrict (Ioc t₀ b) :=
      Measure.restrict_mono (show Ioc a b ⊆ Ioc t₀ b from fun _ ht =>
        ⟨ha.trans ht.1, ht.2⟩) le_rfl
    have hdeDeriv : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt e (de t) t :=
      ae_mono hμ (he_local b hb).2.2
    have hdeMeas : AEStronglyMeasurable de (volume.restrict (Ioc a b)) :=
      (aestronglyMeasurable_deriv e _).congr
        (hdeDeriv.mono fun _ hd => hd.deriv)
    have heVec : IntegrableOn e (Ioc a b) := by
      have heC : ContinuousOn e (Ioc a b) :=
        (he_local b hb).1.mono (fun _ ht => ⟨(ha.trans ht.1).le, ht.2⟩)
      exact (integrable_norm_iff (heC.aestronglyMeasurable measurableSet_Ioc)).1
        (he.mono_set (fun _ ht => (ha.trans ht.1).le))
    have hdeVec : IntegrableOn de (Ioc a b) :=
      (integrable_norm_iff hdeMeas).1 (hde.mono_set (fun _ ht => (ha.trans ht.1).le))
    have hg : IntegrableOn (explicitPerturbation β e de) (Ioc a b) :=
      heVec.add (Integrable.smul β hdeVec)
    have hVc := (hV_ac a b ha hab).continuousOn
    rw [uIcc_of_le hab.le] at hVc
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc
    have hVmeas : AEStronglyMeasurable V (volume.restrict (Ioc a b)) :=
      (hVc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hpair : IntervalIntegrable (fun t => inner ℝ (V t) (explicitPerturbation β e de t))
        volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      refine (hg.norm.const_mul M).mono' (hVmeas.inner hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
    have hdxq : IntervalIntegrable (fun t => ‖dx t‖ ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      exact (hdx_local_sq b hb).1.mono_set (fun _ ht => ⟨ha.trans ht.1, ht.2⟩)
    have hVq : IntervalIntegrable (fun t => ‖V t‖ ^ 2) volume a b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab.le]
      exact hVc.norm.pow 2
    have hc : ContinuousOn (fun t : ℝ => -(α / (2 * t))) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      exact (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        fun t ht => mul_ne_zero (by norm_num) (ht₀.trans (ha.trans_le ht.1)).ne').neg
    have hR := (hdxq.add hVq).continuousOn_mul hc
    have hKac := hK_ac a b ha hab
    have hKi := hKac.intervalIntegrable_deriv
    rw [← hKac.integral_deriv_eq_sub, ← intervalIntegral.integral_add hKi hpair]
    apply intervalIntegral.integral_mono_ae_restrict hab.le (hKi.add hpair) hR
    rw [← restrict_Ioc_eq_restrict_Icc]
    filter_upwards [hK_diss a b ha hab htail] with t ht
    obtain ⟨d, hd, hle⟩ := ht
    simpa only [hd.deriv] using hle
  let A := max (t₀ + 1) (α * β)
  have hA : t₀ < A := (lt_add_one t₀).trans_le (le_max_left _ _)
  have hAtail : α * β ≤ A := le_max_right _ _
  have hfinite {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b) :
      K b - K a + (∫ t in a..b, P t) + (∫ t in a..b, Q t) ≤ 0 := by
    rcases hab.eq_or_lt with h | h
    · subst b
      simp
    · have hE := hEnergy a b (hA.trans_le ha) h (hAtail.trans ha)
      have hneg : (fun t => -(α / (2 * t)) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2)) =
          (fun t => -Q t) := by
        funext t
        dsimp [Q]
        rw [neg_mul]
      rw [hneg] at hE
      change K b - K a + (∫ t in a..b, P t) ≤ ∫ t in a..b, -Q t at hE
      rw [intervalIntegral.integral_neg] at hE
      linarith only [hE]
  have hQ0 (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ Q t := by
    have := ht₀.trans_le ht
    dsimp [Q]
    positivity
  have hPab {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) : IntervalIntegrable P volume a b := by
    have hsub : Icc a b ⊆ Ici t₀ := fun _ ht => ha.trans ht.1
    have hVc := hVC.mono hsub
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hG := hGI.mono_set hsub
    refine (hG.norm.const_mul M).mono'
      ((hVc.aestronglyMeasurable measurableSet_Icc).inner hG.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
  let m (t : ℝ) := ‖G t‖
  let v (t : ℝ) := ‖V t‖
  let fmin := sInf (range f)
  have hK0 (t : ℝ) : fmin ≤ K t := by
    have h := csInf_le hinf (mem_range_self (x t))
    dsimp [K, fmin]
    nlinarith only [h, sq_nonneg ‖V t‖]
  have hVm_bound (t : ℝ) (ht : A ≤ t) :
      v t ≤ Real.sqrt (2 * (K A - fmin)) + ∫ s in Ici t₀, m s := by
    have hm : IntegrableOn m (Ici t₀) := hGI.norm
    have hm_int {r : ℝ} (hr : A ≤ r) : IntervalIntegrable m volume A r := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr]
      exact hm.mono_set (fun _ hs => hA.le.trans hs.1)
    have hvc : ContinuousOn v (Icc A t) := (hVC.mono (fun _ hs => hA.le.trans hs.1)).norm
    have hineq (r : ℝ) (hr : A ≤ r) (_ : r ≤ t) :
        v r ^ 2 / 2 ≤ (Real.sqrt (2 * (K A - fmin))) ^ 2 / 2 +
          ∫ s in A..r, m s * v s := by
      have hQint : 0 ≤ ∫ s in A..r, Q s :=
        intervalIntegral.integral_nonneg hr (fun s hs => hQ0 s (hA.le.trans hs.1))
      have hmv : IntervalIntegrable (fun s => m s * v s) volume A r :=
        (hm_int hr).mul_continuousOn (by
          rw [uIcc_of_le hr]
          exact (hVC.mono (fun _ hs => hA.le.trans hs.1)).norm)
      have hp : (∫ s in A..r, -P s) ≤ ∫ s in A..r, m s * v s := by
        apply intervalIntegral.integral_mono_on hr (hPab hA.le hr).neg hmv
        intro s _
        calc
          -P s ≤ ‖P s‖ := neg_le_abs _
          _ ≤ v s * m s := norm_inner_le_norm _ _
          _ = _ := mul_comm _ _
      rw [intervalIntegral.integral_neg] at hp
      have hmin := csInf_le hinf (mem_range_self (x r))
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr (hK0 A)))]
      have hf := hfinite le_rfl hr
      dsimp only [v, K, fmin] at *
      linarith only [hQint, hp, hf, hmin]
    have hgr := gronwall_lemma A t _ m v (Real.sqrt_nonneg (2 * (K A - fmin)))
      (fun _ _ _ => norm_nonneg _) (hm_int ht) hvc hineq t ht le_rfl
    rw [abs_of_nonneg (show 0 ≤ v t from norm_nonneg _),
      intervalIntegral.integral_of_le ht] at hgr
    exact hgr.trans (add_le_add_right (setIntegral_mono_set hm
      (Filter.Eventually.of_forall (fun t => norm_nonneg (G t)))
      (Filter.Eventually.of_forall (fun _ hs => hA.le.trans hs.1.le) :
        Ioc A t ≤ᵐ[volume] Ici t₀)) _)
  have hVbound : ∃ M : ℝ, ∀ t ≥ t₀, ‖V t‖ ≤ M := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hVC.mono (show Icc t₀ A ⊆ Ici t₀ from Icc_subset_Ici_self))
    refine ⟨max C (Real.sqrt (2 * (K A - fmin)) + ∫ s in Ici t₀, m s), fun t ht => ?_⟩
    rcases le_total t A with h | h
    · exact (hC t ⟨ht, h⟩).trans (le_max_left _ _)
    · exact (hVm_bound t h).trans (le_max_right _ _)
  obtain ⟨M, hM⟩ := hVbound
  have hPI : IntegrableOn P (Ici t₀) := by
    refine (hGI.norm.const_mul M).mono' ((hVC.aestronglyMeasurable measurableSet_Ici).inner
      hGI.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))
  have hW' (t : ℝ) (ht : t₀ ≤ t) : W t = K t - ∫ s in Ici t, P s := by
    rw [hW t ht]
    change 1 / 2 * ‖V t‖ ^ 2 + f (x t) - (∫ s in Ici t, P s) =
      ‖V t‖ ^ 2 / 2 + f (x t) - (∫ s in Ici t, P s)
    ring
  have hWmono : ∀ a b, A ≤ a → a ≤ b → W b ≤ W a := by
    intro a b ha hab
    have ha₀ := hA.le.trans ha
    have hb₀ := ha₀.trans hab
    rw [hW' a ha₀, hW' b hb₀]
    have hsplit : (∫ s in Ici a, P s) = (∫ s in a..b, P s) + ∫ s in Ici b, P s := by
      have hi : IntegrableOn P (Ioi a) := hPI.mono_set (fun _ ht => ha₀.trans ht.le)
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
        ← intervalIntegral.integral_Ioi_sub_Ioi hi hab]
      abel
    have hQint : 0 ≤ ∫ s in a..b, Q s :=
      intervalIntegral.integral_nonneg hab (fun s hs => hQ0 s (ha₀.trans hs.1))
    linarith only [hsplit, hQint, hfinite ha hab]
  have hQab {b : ℝ} (hb : t₀ ≤ b) : IntervalIntegrable Q volume t₀ b := by
    rcases hb.eq_or_lt with h | h
    · subst b
      exact IntervalIntegrable.refl
    · have hvq : IntervalIntegrable (fun t => ‖V t‖ ^ 2) volume t₀ b := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hb]
        exact (hVC.mono Icc_subset_Ici_self).norm.pow 2
      have hc : ContinuousOn (fun t : ℝ => α / (2 * t)) (uIcc t₀ b) := by
        rw [uIcc_of_le hb]
        exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht => mul_ne_zero (by norm_num) (ht₀.trans_le ht.1).ne'
      exact ((hdx_local_sq b h).add hvq).continuousOn_mul hc
  have hQprefix (b : ℝ) (hb : A ≤ b) :
      (∫ s in A..b, Q s) ≤ K A - fmin + ∫ s in Ici t₀, ‖P s‖ := by
    have hp : -(∫ t in A..b, P t) ≤ ∫ s in Ici t₀, ‖P s‖ := by
      rw [intervalIntegral.integral_of_le hb]
      refine (neg_le_abs _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set hPI.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun _ ht => hA.le.trans ht.1.le))
    linarith only [hfinite le_rfl hb, hK0 b, hp]
  have hQtail : IntegrableOn Q (Ici A) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
      (K A - fmin + ∫ s in Ici t₀, ‖P s‖) A (b := fun n : ℕ => A + n)
    · intro n
      have hn : A ≤ A + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      exact (hQab (hA.le.trans hn)).1.mono_set
        (show Ioc A (A + (n : ℝ)) ⊆ Ioc t₀ (A + n) from fun _ ht => ⟨hA.trans ht.1, ht.2⟩)
    · simpa [add_comm] using
        Filter.tendsto_atTop_add_const_right Filter.atTop A tendsto_natCast_atTop_atTop
    · filter_upwards [] with n
      have hn : A ≤ A + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      have heq : (∫ s : ℝ in A..A + (n : ℝ), ‖Q s‖) =
          ∫ s : ℝ in A..A + (n : ℝ), Q s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [] with s hs
        rw [uIoc_of_le hn] at hs
        exact Real.norm_of_nonneg (hQ0 s (hA.le.trans hs.1.le))
      rw [heq]
      exact hQprefix _ hn
  have hQI : IntegrableOn Q (Ici t₀) := by
    have hu : Ici t₀ = Icc t₀ A ∪ Ici A := by
      ext t
      constructor
      · intro ht
        exact (le_total t A).elim (fun h => Or.inl ⟨ht, h⟩) Or.inr
      · rintro (h | h)
        · exact h.1
        · exact hA.le.trans h
    rw [hu]
    exact integrableOn_union.mpr
      ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hA.le).1 (hQab hA.le), hQtail⟩
  let qx (t : ℝ) := ‖dx t‖ ^ 2 / t
  let qV (t : ℝ) := ‖V t‖ ^ 2 / t
  let qξ (t : ℝ) := ‖ξ t‖ ^ 2 / t
  have hdxAE : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt x (dx t) t := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact hdx
  have hdxM : AEStronglyMeasurable dx (volume.restrict (Ici t₀)) :=
    (aestronglyMeasurable_deriv x _).congr (hdxAE.mono fun _ hd => hd.deriv)
  have hVM := hVC.aestronglyMeasurable (μ := volume) measurableSet_Ici
  have haux : ∀ᵐ t ∂volume.restrict (Ici t₀), V t = dx t + β • ξ t := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [hsolution] with t ht
    symm
    apply sub_eq_zero.mp
    convert ht.2.1 using 1
    dsimp [V]
    abel
  have haux' : ∀ᵐ t ∂volume.restrict (Ici t₀), β⁻¹ • (V t - dx t) = ξ t := by
    filter_upwards [haux] with t ht
    have hid : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ.ne'
    rw [ht, add_sub_cancel_left, smul_smul, hid, one_smul]
  have hξM : AEStronglyMeasurable ξ (volume.restrict (Ici t₀)) :=
    (aestronglyMeasurable_const.smul (hVM.sub hdxM)).congr haux'
  have hQeq (t : ℝ) : (2 / α) * Q t = qx t + qV t := by
    dsimp [Q, qx, qV]
    rw [← add_div]
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [hα.ne', ht]
  have hInvM : AEStronglyMeasurable (fun t : ℝ => t⁻¹) (volume.restrict (Ici t₀)) :=
    measurable_inv.aestronglyMeasurable
  have hqx : IntegrableOn qx (Ici t₀) := by
    have hM : AEStronglyMeasurable qx (volume.restrict (Ici t₀)) := by
      simpa only [qx, div_eq_mul_inv] using (hdxM.norm.pow 2).mul hInvM
    apply (hQI.const_mul (2 / α)).mono' hM
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have htpos := ht₀.trans_le ht
    rw [Real.norm_of_nonneg (show 0 ≤ qx t by dsimp [qx]; positivity), hQeq]
    exact le_add_of_nonneg_right (show 0 ≤ qV t by dsimp [qV]; positivity)
  have hqV : IntegrableOn qV (Ici t₀) := by
    have hM : AEStronglyMeasurable qV (volume.restrict (Ici t₀)) := by
      simpa only [qV, div_eq_mul_inv] using (hVM.norm.pow 2).mul hInvM
    apply (hQI.const_mul (2 / α)).mono' hM
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have htpos := ht₀.trans_le ht
    rw [Real.norm_of_nonneg (show 0 ≤ qV t by dsimp [qV]; positivity), hQeq]
    exact le_add_of_nonneg_left (show 0 ≤ qx t by dsimp [qx]; positivity)
  have hqξ : IntegrableOn qξ (Ici t₀) := by
    have hξqM : AEStronglyMeasurable qξ (volume.restrict (Ici t₀)) := by
      simpa only [qξ, div_eq_mul_inv] using (hξM.norm.pow 2).mul hInvM
    apply ((hqx.add hqV).const_mul (2 * β⁻¹ ^ 2)).mono' hξqM
    filter_upwards [ae_restrict_mem measurableSet_Ici, haux'] with t ht hξ
    have htpos := ht₀.trans_le ht
    have hnorm : ‖ξ t‖ ≤ β⁻¹ * (‖V t‖ + ‖dx t‖) := by
      rw [← hξ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hβ.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg (ξ t)) hnorm 2
    have hcomp : ‖ξ t‖ ^ 2 ≤ (2 * β⁻¹ ^ 2) * (‖dx t‖ ^ 2 + ‖V t‖ ^ 2) := by
      nlinarith only [hsq, mul_nonneg (sq_nonneg β⁻¹) (sq_nonneg (‖V t‖ - ‖dx t‖))]
    rw [Real.norm_of_nonneg (show 0 ≤ qξ t by dsimp [qξ]; positivity)]
    change ‖ξ t‖ ^ 2 / t ≤ (2 * β⁻¹ ^ 2) * (‖dx t‖ ^ 2 / t + ‖V t‖ ^ 2 / t)
    rw [← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcomp htpos.le
  refine ⟨⟨A, hA.le, hWmono⟩, hqx, hqξ, ?_⟩
  have hm : IntegrableOn m (Ici t₀) := hGI.norm
  let T (q : ℝ → ℝ) (t : ℝ) := ∫ s in Ici t, q s
  have htail (q : ℝ → ℝ) (hq : IntegrableOn q (Ici t₀)) (t : ℝ) (ht : t₀ ≤ t) :
      T q t = T q t₀ - ∫ s in t₀..t, q s := by
    dsimp only [T]
    rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
      ← intervalIntegral.integral_Ioi_sub_Ioi (hq.mono_set Ioi_subset_Ici_self) ht]
    abel
  have htail_lim (q : ℝ → ℝ) (hq : IntegrableOn q (Ici t₀)) :
      Filter.Tendsto (T q) Filter.atTop (nhds 0) := by
    have h := intervalIntegral_tendsto_integral_Ioi t₀
      (hq.mono_set Ioi_subset_Ici_self) Filter.tendsto_id
    rw [← integral_Ici_eq_integral_Ioi] at h
    have hl := tendsto_const_nhds (x := T q t₀) |>.sub h
    rw [show (∫ s in Ici t₀, q s) = T q t₀ from rfl, sub_self] at hl
    apply hl.congr'
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    exact (htail q hq t ht).symm
  have hmnonneg (t : ℝ) : 0 ≤ T m t := integral_nonneg (fun _ => norm_nonneg _)
  have hMt : 0 ≤ M := (norm_nonneg _).trans (hM t₀ le_rfl)
  have hTm_mono : AntitoneOn (T m) (Ici t₀) := by
    intro a ha b hb hab
    have ha' : t₀ ≤ a := ha
    have hsub : Ici a ⊆ Ici t₀ := fun r hr => mem_Ici.mpr (ha'.trans (show a ≤ r from hr))
    exact setIntegral_mono_set (hm.mono_set hsub)
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
      (Filter.Eventually.of_forall (show ∀ r, r ∈ Ici b → r ∈ Ici a from fun r hr =>
        mem_Ici.mpr (hab.trans hr)))
  have hTp_le (t : ℝ) (ht : t₀ ≤ t) : ‖T P t‖ ≤ M * T m t := by
    have hsub : Ici t ⊆ Ici t₀ := fun _ hs => ht.trans hs
    dsimp only [T]
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae (hPI.mono_set hsub).norm ((hm.mono_set hsub).const_mul M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hM s (ht.trans hs)) (norm_nonneg _))
  let F (t : ℝ) := W t + M * T m t
  have hFmono : AntitoneOn F (Ici A) := by
    intro a ha b hb hab
    exact add_le_add (hWmono a b ha hab)
      (mul_le_mul_of_nonneg_left (hTm_mono (hA.le.trans ha) (hA.le.trans hb) hab) hMt)
  have hFK (t : ℝ) (ht : t₀ ≤ t) : K t ≤ F t ∧ F t ≤ K t + 2 * M * T m t := by
    have h := hTp_le t ht
    rw [Real.norm_eq_abs, abs_le] at h
    dsimp only [F, T] at *
    rw [hW' t ht]
    constructor <;> linarith only [h.1, h.2]
  let μ := ⨅ t : ℝ, F (max A t)
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds μ) := by
    have hanti : Antitone (fun t => F (max A t)) := fun a b hab =>
      hFmono (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _))
        (max_le_max le_rfl hab)
    have hbdd : BddBelow (range (fun t => F (max A t))) := by
      refine ⟨fmin, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact (hK0 _).trans (hFK _ (hA.le.trans (le_max_left _ _))).1
    apply (tendsto_atTop_ciInf hanti hbdd).congr'
    filter_upwards [Filter.eventually_ge_atTop A] with t ht
    rw [max_eq_right ht]
  have hW_lim : Filter.Tendsto W Filter.atTop (nhds μ) := by
    have h := hF_lim.sub ((tendsto_const_nhds (x := M)).mul (htail_lim m hm))
    simpa only [F, mul_zero, sub_zero, add_sub_cancel_right] using h
  have hK_lim : Filter.Tendsto K Filter.atTop (nhds μ) := by
    have h := hW_lim.add (htail_lim P hPI)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    rw [hW' t ht]
    exact sub_add_cancel _ _
  let B := max A (2 * α * β)
  have hBA : A ≤ B := le_max_left _ _
  have hB₀ : t₀ < B := hA.trans_le hBA
  have hB₂ : 2 * α * β ≤ B := le_max_right _ _
  let Vext (t : ℝ) := V (max t₀ t)
  have hVext : Continuous Vext := hVC.comp_continuous (continuous_const.max continuous_id)
    (fun t => mem_Ici.mpr (le_max_left t₀ t))
  let U (t : ℝ) := ∫ s in B..t, Vext s
  have hU (t : ℝ) : HasDerivAt U (Vext t) t :=
    intervalIntegral.integral_hasDerivAt_right (hVext.intervalIntegrable _ _)
      hVext.aestronglyMeasurable.stronglyMeasurableAtFilter hVext.continuousAt
  have hUC : ContDiff ℝ 1 U := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun t => (hU t).differentiableAt, hVext.congr fun t => (hU t).deriv.symm⟩
  let J (t : ℝ) := U t - x t
  let a (t : ℝ) := 1 / t - (α * β) / t ^ 2
  let h (z : H) (t : ℝ) := ‖U t - z‖ ^ 2 / 2
  let dh (z : H) (t : ℝ) := inner ℝ (U t - z) (V t)
  let I (t : ℝ) := ‖J t‖ ^ 2 / (2 * β)
  let L (z : H) (t : ℝ) := dh z t / t + (α + 1) * h z t / t^2 + a t * I t
  have ha_bounds (t : ℝ) (ht : B ≤ t) :
      1 / (2 * t) ≤ a t ∧ a t ≤ 1 / t ∧ 0 ≤ (t - 2 * α * β) := by
    have hp := hB₀.trans_le ht
    have htp := ht₀.trans hp
    have hc := hB₂.trans ht
    constructor
    · dsimp [a]
      have h₁ : 1 / t - (α * β) / t^2 - 1 / (2 * t) = (t - 2 * α * β) / (2 * t^2) := by
        field_simp [htp.ne']
        <;> ring
      linarith only [h₁, div_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ 2 * t^2)]
    · exact ⟨sub_le_self _ (by positivity), sub_nonneg.mpr hc⟩
  have hL_ac (z : H) (s t : ℝ) (hs : B ≤ s) (hst : s < t) :
      AbsolutelyContinuousOnInterval (L z) s t := by
    have hUac : AbsolutelyContinuousOnInterval U s t := hUC.contDiffOn.absolutelyContinuousOnInterval
    have hzac : AbsolutelyContinuousOnInterval (fun r => U r - z) s t :=
      hUac.sub (ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const)
    have hs₀ := hB₀.trans_le hs
    have ht' := hs₀.trans hst
    have hxA := (hglobal (t + 1) (ht'.trans (lt_add_one t))).2.2.1 s t hs₀ (lt_add_one t) hst.le
    have hj : AbsolutelyContinuousOnInterval J s t := hUac.sub hxA
    have hI : AbsolutelyContinuousOnInterval I s t := by
      simpa only [I, div_eq_mul_inv, mul_comm ((2 * β)⁻¹)] using
        (nonsmooth_ac_norm_sq hj).const_mul ((2 * β)⁻¹)
    have hh : AbsolutelyContinuousOnInterval (h z) s t := by
      simpa only [h, div_eq_mul_inv, mul_comm ((2 : ℝ)⁻¹)] using
        (nonsmooth_ac_norm_sq hzac).const_mul ((2 : ℝ)⁻¹)
    have hdh := nonsmooth_ac_inner hzac (hV_ac s t hs₀ hst)
    have hp : ∀ r ∈ uIcc s t, r ≠ 0 := by
      rw [uIcc_of_le hst.le]
      exact fun r hr => (ht₀.trans (hs₀.trans_le hr.1)).ne'
    have h_inv : ContDiffOn ℝ 1 (fun r : ℝ => 1 / r) (uIcc s t) :=
      contDiffOn_const.div contDiffOn_id hp
    have h_ai : ContDiffOn ℝ 1 a (uIcc s t) :=
      h_inv.sub (contDiffOn_const.div (contDiffOn_id.pow 2) fun r hr => pow_ne_zero _ (hp r hr))
    have h_c : ContDiffOn ℝ 1 (fun r : ℝ => (α + 1) / r^2) (uIcc s t) :=
      contDiffOn_const.div (contDiffOn_id.pow 2) fun r hr => pow_ne_zero _ (hp r hr)
    have hf := (hdh.mul h_inv.absolutelyContinuousOnInterval).add
      ((h_c.absolutelyContinuousOnInterval.mul hh).add (h_ai.absolutelyContinuousOnInterval.mul hI))
    convert hf using 1
    funext r
    change dh z r / r + (α + 1) * h z r / r^2 + a r * I r =
      dh z r * (1 / r) + ((α + 1) / r^2 * h z r + a r * I r)
    ring
  have hL_deriv (z : H) (s t : ℝ) (hs : B ≤ s) (hst : s < t) :
      ∀ᵐ r ∂volume.restrict (Ioc s t),
        deriv (L z) r + a r * (K r - f z) ≤ (3 / 2) * qV r +
          (‖U r - z‖ / r) * m r := by
    have hs₀ := hB₀.trans_le hs
    have ht₁ := hs₀.trans hst
    have hμ₀ : volume.restrict (Ioc s t) ≤ volume.restrict (Ici t₀) :=
      Measure.restrict_mono (show Ioc s t ⊆ Ici t₀ from fun _ hr => (hs₀.trans hr.1).le) le_rfl
    have hμ₁ : volume.restrict (Ioc s t) ≤ volume.restrict (Ioi t₀) :=
      Measure.restrict_mono (show Ioc s t ⊆ Ioi t₀ from fun _ hr => hs₀.trans hr.1) le_rfl
    have hμ₂ : volume.restrict (Ioc s t) ≤ volume.restrict (Ioc t₀ t) :=
      Measure.restrict_mono (show Ioc s t ⊆ Ioc t₀ t from fun _ hr => ⟨hs₀.trans hr.1, hr.2⟩) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hμ₀ haux,
      ae_mono hμ₁ hsolution, ae_mono hμ₁ hdx, ae_mono hμ₂ (hV_deriv t ht₁)] with r hr hrel hsys hxr hVr
    have hrB := hs.trans hr.1.le
    have hr₀ := ht₀.trans (hB₀.trans_le hrB)
    have hU' : HasDerivAt U (V r) r := by
      simpa only [Vext, max_eq_right (hB₀.le.trans hrB)] using hU r
    have hUz := hU'.sub_const z
    have hJ : HasDerivAt J (β • ξ r) r := by
      have hdJ := hU'.sub hxr
      simpa only [J, hrel, add_sub_cancel_left] using hdJ
    have hI : HasDerivAt I (inner ℝ (J r) (ξ r)) r := by
      convert hJ.norm_sq.div_const (2 * β) using 1
      rw [real_inner_smul_right]
      field_simp [hβ.ne'] <;> ring
    have hh : HasDerivAt (h z) (dh z r) r := by
      simpa only [h, dh, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
        hUz.norm_sq.div_const 2
    let c := 1 - α * β / r
    have hV' : HasDerivAt V (-(α / r) • V r - c • ξ r - G r) r := by
      refine hVr.congr_deriv ?_
      change (1 / β - α / r) • dx r - (1 / β) • V r - G r =
        -(α / r) • V r - c • ξ r - G r
      rw [hrel]
      simp only [c, smul_add, smul_smul, sub_smul, neg_smul, one_smul]
      match_scalars <;> field_simp [hβ.ne', hr₀.ne'] <;> ring
    have hdh' := HasDerivAt.inner ℝ hUz hV'
    have hD : HasDerivAt (dh z)
        (‖V r‖^2 - (α / r) * dh z r -
          c * (inner ℝ (x r - z) (ξ r) + inner ℝ (J r) (ξ r)) -
          inner ℝ (U r - z) (G r)) r := by
      convert hdh' using 1
      have hd : U r - z = (x r - z) + J r := by dsimp [J]; abel
      rw [real_inner_self_eq_norm_sq]
      simp only [inner_sub_right, real_inner_smul_right, neg_mul]
      have hξ : inner ℝ (U r - z) (ξ r) =
          inner ℝ (x r - z) (ξ r) + inner ℝ (J r) (ξ r) := by
        rw [hd, inner_add_left]
      rw [hξ]
      dsimp [dh]
      ring
    have haD : HasDerivAt a ((2 * α * β - r) / r^3) r := by
      convert ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_id r) hr₀.ne').sub
        ((hasDerivAt_const r (α * β)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr₀.ne')) using 1
      simp [id]
      field_simp [hr₀.ne'] <;> ring
    have hD₁ := hD.div (hasDerivAt_id r) hr₀.ne'
    have hh₁ := ((hh.const_mul (α + 1)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr₀.ne'))
    have hdL := (hD₁.add hh₁).add (haD.mul hI)
    have hder : deriv (L z) r =
        qV r - a r * inner ℝ (x r - z) (ξ r) - inner ℝ (U r - z) (G r) / r -
        2 * (α + 1) * h z r / r^3 + ((2 * α * β - r) / r^3) * I r := by
      change HasDerivAt (L z) _ _ at hdL
      rw [hdL.deriv]
      dsimp [qV, a, c, id]
      field_simp [hr₀.ne'] <;> ring
    have hsub : f (x r) - f z ≤ inner ℝ (x r - z) (ξ r) := by
      have hh := hsys.1 z
      change ((inner ℝ (z - x r) (ξ r) : ℝ) : EReal) + (f (x r) : EReal) ≤ (f z : EReal) at hh
      norm_cast at hh
      rw [show z - x r = -(x r - z) by abel, inner_neg_left] at hh
      linarith
    have ha0 := (show 0 ≤ 1 / (2 * r) by positivity).trans (ha_bounds r hrB).1
    have hs₁ := mul_le_mul_of_nonneg_left hsub ha0
    have hs₂ := mul_le_mul_of_nonneg_right (ha_bounds r hrB).2.1
      (show 0 ≤ ‖V r‖ ^ 2 / 2 by positivity)
    have hs₂' : 1 / r * (‖V r‖ ^ 2 / 2) = (1 / 2) * qV r := by dsimp [qV]; ring
    rw [hs₂'] at hs₂
    have hpair : -inner ℝ (U r - z) (G r) / r ≤ (‖U r - z‖ / r) * m r := by
      rw [div_mul_eq_mul_div]
      have hh := real_inner_le_norm (U r - z) (-G r)
      rw [inner_neg_right, norm_neg] at hh
      exact div_le_div_of_nonneg_right hh hr₀.le
    have hs₃ : 0 ≤ 2 * (α + 1) * h z r / r^3 := by dsimp [h]; positivity
    have hs₄ : ((2 * α * β - r) / r^3) * I r ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith [(ha_bounds r hrB).2.2]) (by positivity))
        (show 0 ≤ I r by dsimp [I]; positivity)
    rw [hder]
    have hk : K r - f z = ‖V r‖ ^ 2 / 2 + (f (x r) - f z) := by dsimp [K]; ring
    let c₁ := a r * inner ℝ (x r - z) (ξ r)
    let c₂ := 2 * (α + 1) * h z r / r^3
    let c₃ := ((2 * α * β - r) / r^3) * I r
    let c₄ := -(inner ℝ (U r - z) (G r) / r)
    change 0 ≤ c₂ at hs₃
    change c₃ ≤ 0 at hs₄
    rw [neg_div] at hpair
    change c₄ ≤ _ at hpair
    change _ ≤ c₁ at hs₁
    rw [hk, mul_add (a r) (‖V r‖ ^ 2 / 2) (f (x r) - f z)]
    calc
      _ = qV r - c₁ + c₄ - c₂ + c₃ +
          (a r * (‖V r‖ ^ 2 / 2) + a r * (f (x r) - f z)) := by
        dsimp [c₁, c₂, c₃, c₄]
        ring
      _ ≤ _ := by linarith only [hs₁, hs₂, hpair, hs₃, hs₄]
  have hUa (z : H) (r : ℝ) (hr : B ≤ r) :
      ‖U r - z‖ / r ≤ M + ‖z‖ / B := by
    have hBpos := ht₀.trans hB₀
    have hpos := hBpos.trans_le hr
    have hUeq : ‖U r‖ ≤ M * (r - B) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (f := Vext) hr).trans ?_
      have hconst : (∫ s in B..r, M) = M * (r - B) := by simp [mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hr (hVext.norm.intervalIntegrable _ _)
        (intervalIntegrable_const) ?_
      intro s hs
      simpa only [Vext, max_eq_right (hB₀.le.trans hs.1)] using hM s (hB₀.le.trans hs.1)
    have hnorm := (norm_sub_le (U r) z).trans
      (add_le_add_left (hUeq.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hBpos.le) hMt)) _)
    refine (div_le_div_of_nonneg_right hnorm hpos.le).trans ?_
    rw [add_div]
    rw [mul_div_cancel_right₀ _ hpos.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg z) hBpos hr) _
  have hLlower (z : H) (r : ℝ) (hr : B ≤ r) :
      -(M + ‖z‖ / B) * M ≤ L z r := by
    have hpos := (ht₀.trans hB₀).trans_le hr
    have hd : -(M + ‖z‖ / B) * M ≤ dh z r / r := by
      have hcs := real_inner_le_norm (U r - z) (-V r)
      rw [inner_neg_right, norm_neg] at hcs
      have hh := div_le_div_of_nonneg_right hcs hpos.le
      rw [mul_div_right_comm, neg_div] at hh
      have hh' := mul_le_mul (hUa z r hr) (hM r (hB₀.le.trans hr))
        (norm_nonneg _) (by positivity : 0 ≤ M + ‖z‖ / B)
      dsimp [dh]
      linarith
    have hh : 0 ≤ (α + 1) * h z r / r^2 := by dsimp [h]; positivity
    have ha0 := (show 0 ≤ 1 / (2 * r) by positivity).trans (ha_bounds r hr).1
    have hI : 0 ≤ a r * I r := mul_nonneg ha0 (by dsimp [I]; positivity)
    dsimp only [L]
    linarith
  have haK_interval (z : H) (s t : ℝ) (hs : B ≤ s) (hst : s < t) :
      IntervalIntegrable (fun r => a r * (K r - f z)) volume s t := by
    have hs' := hB₀.trans_le hs
    have hKc := (hK_ac s t hs' hst).continuousOn
    have haC : ContinuousOn a (uIcc s t) := by
      have hpos (r) (hr : r ∈ uIcc s t) : 0 < r := by
        rw [uIcc_of_le hst.le] at hr
        exact ht₀.trans (hs'.trans_le hr.1)
      exact (continuousOn_const.div continuousOn_id (fun r hr => (hpos r hr).ne')).sub
        (continuousOn_const.div (continuousOn_id.pow 2) fun r hr => pow_ne_zero _ (hpos r hr).ne')
    exact (haC.mul (hKc.sub continuousOn_const)).intervalIntegrable
  have hcompare (z : H) (s t : ℝ) (hs : B ≤ s) (hst : s < t) :
      (∫ r in s..t, a r * (K r - f z)) ≤ L z s + (M + ‖z‖ / B) * M +
        (3 / 2) * (∫ r in Ici t₀, qV r) + (M + ‖z‖ / B) * (∫ r in Ici t₀, m r) := by
    have hs' := (hB₀.trans_le hs).le
    have hJ := hL_ac z s t hs hst
    have hsum := hJ.intervalIntegrable_deriv.add (haK_interval z s t hs hst)
    have hsub : Ioc s t ⊆ Ici t₀ := fun _ hr => hs'.trans hr.1.le
    have hQV := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).2 (hqV.mono_set hsub)
    have hmi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le).2 (hm.mono_set hsub)
    let C := M + ‖z‖ / B
    have hR := (hQV.const_mul (3 / 2 : ℝ)).add (hmi.const_mul C)
    have hcomp : (∫ r in s..t, deriv (L z) r + a r * (K r - f z)) ≤
        ∫ r in s..t, (3 / 2) * qV r + C * m r := by
      apply intervalIntegral.integral_mono_ae_restrict hst.le hsum hR
      rw [← restrict_Ioc_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hL_deriv z s t hs hst] with r hr hd
      exact hd.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (hUa z r (hs.trans hr.1.le)) (norm_nonneg _)) _)
    rw [intervalIntegral.integral_add hJ.intervalIntegrable_deriv (haK_interval z s t hs hst),
      hJ.integral_deriv_eq_sub,
      intervalIntegral.integral_add (hQV.const_mul (3 / 2 : ℝ)) (hmi.const_mul C),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcomp
    have hVpre : (∫ r in s..t, qV r) ≤ ∫ r in Ici t₀, qV r := by
      rw [intervalIntegral.integral_of_le hst.le]
      exact setIntegral_mono_set hqV
        (by filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
            exact div_nonneg (sq_nonneg _) (ht₀.trans_le hr).le)
        (Filter.Eventually.of_forall fun r hr => hsub hr)
    have hmpre : (∫ r in s..t, m r) ≤ ∫ r in Ici t₀, m r := by
      rw [intervalIntegral.integral_of_le hst.le]
      exact setIntegral_mono_set hm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun r hr => hsub hr)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    exact le_of_sub_nonpos (by
      dsimp only [C] at hcomp hC
      linarith only [hcomp, hLlower z t (hs.trans hst.le),
        mul_le_mul_of_nonneg_left hVpre (show 0 ≤ (3 / 2 : ℝ) by norm_num),
        mul_le_mul_of_nonneg_left hmpre hC])
  have hμinf : μ = fmin := by
    apply le_antisymm ?_ (ge_of_tendsto hK_lim (Filter.Eventually.of_forall hK0))
    apply le_csInf (range_nonempty f)
    rintro _ ⟨z, rfl⟩
    by_contra! hz
    let ε := (μ - f z) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hεμ : f z + ε < μ := by dsimp [ε]; linarith
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hK_lim).1 _ hεμ)
    let s := max s₀ B
    have hsB : B ≤ s := le_max_right _ _
    have hspos : 0 < s := (ht₀.trans hB₀).trans_le hsB
    let D := L z s + (M + ‖z‖ / B) * M + (3 / 2) * (∫ r in Ici t₀, qV r) +
      (M + ‖z‖ / B) * (∫ r in Ici t₀, m r)
    let p := max 1 (2 * (D + 1) / ε)
    let t := s * Real.exp p
    have hp : 0 < p := zero_lt_one.trans_le (le_max_left _ _)
    have hst : s < t := by
      simpa only [t, mul_one] using
        mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.2 hp) hspos
    have hinv : IntervalIntegrable (fun r : ℝ => r⁻¹) volume s t := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hst.le]
      exact continuousOn_id.inv₀ (fun r hr => (hspos.trans_le hr.1).ne')
    have hlow : (∫ r in s..t, (ε / 2) * r⁻¹) ≤ ∫ r in s..t, a r * (K r - f z) := by
      apply intervalIntegral.integral_mono_on hst.le (hinv.const_mul _) (haK_interval z s t hsB hst)
      intro r hr
      have hrB := hsB.trans hr.1
      have hrpos := hspos.trans_le hr.1
      have hKr : ε ≤ K r - f z := by
        have hh := hs₀ r ((le_max_left _ _).trans hr.1)
        linarith
      have hc := (ha_bounds r hrB).1
      have hh := mul_le_mul hc hKr hε.le
        ((show 0 ≤ 1 / (2 * r) by positivity).trans hc)
      have hid : 1 / (2 * r) * ε = (ε / 2) * r⁻¹ := by ring
      rwa [hid] at hh
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hspos (hspos.trans hst)] at hlow
    have hlog : Real.log (t / s) = p := by
      rw [show t / s = Real.exp p by dsimp [t]; field_simp, Real.log_exp]
    rw [hlog] at hlow
    have hp' := (div_le_iff₀ hε).1 (le_max_right (1 : ℝ) (2 * (D + 1) / ε))
    have hh := hcompare z s t hsB hst
    change _ ≤ D at hh
    nlinarith only [hlow, hh, hp']
  have hmin (t : ℝ) : fmin ≤ f (x t) := csInf_le hinf (mem_range_self _)
  have hf_lim : Filter.Tendsto (fun t => f (x t)) Filter.atTop (nhds fmin) := by
    rw [hμinf] at hK_lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK_lim hmin
    intro t
    dsimp [K]
    linarith only [sq_nonneg ‖V t‖]
  have hv_lim : Filter.Tendsto (fun t => ‖V t‖) Filter.atTop (nhds 0) := by
    rw [hμinf] at hK_lim
    have hh := (hK_lim.sub hf_lim).const_mul (2 : ℝ)
    rw [sub_self, mul_zero] at hh
    have hsq : Filter.Tendsto (fun t => ‖V t‖ ^ 2) Filter.atTop (nhds 0) := by
      apply hh.congr
      intro t
      dsimp [K]
      ring
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hh
    exact hh.congr fun t => Real.sqrt_sq (norm_nonneg (V t))
  have hWinf : Filter.Tendsto W Filter.atTop (nhds fmin) := hμinf ▸ hW_lim
  refine ⟨hWinf, hf_lim, hv_lim, ?_, ?_⟩
  · intro xbar hxbar
    obtain ⟨t, ht, hx⟩ := hxbar
    apply le_antisymm ?_ (csInf_le hinf (mem_range_self xbar))
    by_contra! hlt
    let r := (f xbar + fmin) / 2
    have hr : fmin < r := by dsimp [r]; linarith
    let S := {v | f v ≤ r}
    have hS : IsClosed S := hf_lsc.isClosed_preimage r
    have hconv : Convex ℝ S := by simpa only [mem_univ, true_and] using hf_conv.convex_le r
    have hSweak : IsClosed ((toWeakSpace ℝ H) '' S) := by
      have hh := hconv.toWeakSpace_closure ℝ
      rw [hS.closure_eq] at hh
      rw [hh]
      exact isClosed_closure
    have hfx := (tendsto_order.1 (hf_lim.comp ht)).2 r hr
    have hxmem : ∀ᶠ n in Filter.atTop, toWeakSpace ℝ H (x (t n)) ∈ (toWeakSpace ℝ H) '' S :=
      hfx.mono fun n hn => ⟨x (t n), hn.le, rfl⟩
    obtain ⟨w, hw, hw'⟩ := hSweak.mem_of_tendsto hx hxmem
    have hw₀ := (toWeakSpace ℝ H).injective hw'
    subst w
    change f xbar ≤ r at hw
    dsimp [r] at hw
    linarith
  · rintro ⟨z, hz⟩ helog hdelog
    have hz' : f z = fmin := hz
    let C := max B 2
    have hCB : B ≤ C := le_max_left _ _
    have hC₀ : t₀ < C := hB₀.trans_le hCB
    have hC₁ : 1 < C := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_right _ _)
    have hCa : A ≤ C := hBA.trans hCB
    have hlm : IntegrableOn (fun t => Real.log t * m t) (Ici C) := by
      have hh : Ici C ⊆ Ici t₀ := fun t ht => hC₀.le.trans (show C ≤ t from ht)
      refine ((helog.add (hdelog.const_mul β)).mono_set hh).mono'
        (Real.measurable_log.aestronglyMeasurable.mul (hm.mono_set hh).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hp := Real.log_nonneg (hC₁.le.trans ht)
      have hn : m t ≤ ‖e t‖ + β * ‖de t‖ := by
        simpa only [m, G, explicitPerturbation, norm_smul, Real.norm_of_nonneg hβ.le] using
          norm_add_le (e t) (β • de t)
      rw [Real.norm_of_nonneg (mul_nonneg hp (norm_nonneg _))]
      have hmul := mul_le_mul_of_nonneg_left hn hp
      change Real.log t * m t ≤ Real.log t * ‖e t‖ + β * (Real.log t * ‖de t‖)
      linarith only [hmul, show Real.log t * (‖e t‖ + β * ‖de t‖) =
        Real.log t * ‖e t‖ + β * (Real.log t * ‖de t‖) by ring]
    have hTmAC (b : ℝ) (hb : C ≤ b) : AbsolutelyContinuousOnInterval (T m) C b := by
      have hmab : IntervalIntegrable m volume t₀ b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hC₀.le.trans hb)]
        exact hm.mono_set Icc_subset_Ici_self
      have hh := hmab.absolutelyContinuousOnInterval_intervalIntegral
        (show t₀ ∈ uIcc t₀ b from left_mem_uIcc)
      have hh' : AbsolutelyContinuousOnInterval
          (fun u => T m t₀ - ∫ r in t₀..u, m r) t₀ b :=
        (ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const).sub hh
      rw [absolutelyContinuousOnInterval_iff] at hh' ⊢
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := hh' ε hε
      refine ⟨δ, hδ, fun E he hlen => ?_⟩
      have hf : ∀ r ∈ uIcc C b, T m r = T m t₀ - ∫ s in t₀..r, m s := by
        rw [uIcc_of_le hb]
        exact fun r hr => htail m hm r (hC₀.le.trans hr.1)
      have hs : uIcc C b ⊆ uIcc t₀ b := by
        rw [uIcc_of_le hb, uIcc_of_le (hC₀.le.trans hb)]
        exact Icc_subset_Icc_left hC₀.le
      have he' := AbsolutelyContinuousOnInterval.disjWithin_mono hs he
      convert hd E he' hlen using 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [hf _ (he.1 i hi).1, hf _ (he.1 i hi).2]
    have hTailBound (b : ℝ) (hb : C < b) :
        (∫ r in C..b, T m r / r) ≤ ∫ r in Ici C, Real.log r * m r := by
      have hpos : 0 < C := zero_lt_one.trans hC₁
      have hlogC : ContDiffOn ℝ 1 Real.log (uIcc C b) := by
        rw [uIcc_of_le hb.le]
        exact (contDiffOn_id.log fun r hr => (hpos.trans_le hr.1).ne')
      have hprod := hlogC.absolutelyContinuousOnInterval.mul (hTmAC b hb.le)
      have hmi : IntervalIntegrable m volume t₀ b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hC₀.trans hb).le]
        exact hm.mono_set Icc_subset_Ici_self
      have hder : ∀ᵐ r ∂volume.restrict (uIoc C b),
          deriv (fun t => Real.log t * T m t) r = T m r / r - Real.log r * m r := by
        rw [uIoc_of_le hb.le, ← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono Measure.restrict_le_self hmi.ae_hasDerivAt_integral] with r hr hd
        have hs := hC₀.trans hr.1
        have hrpos := ht₀.trans hs
        have hI : r ∈ uIcc t₀ b := by rw [uIcc_of_le (hC₀.trans hb).le]; exact ⟨hs.le, hr.2.le⟩
        have hlocal : HasDerivAt (T m) (-m r) r := by
          apply ((hd hI t₀ left_mem_uIcc).const_sub (T m t₀)).congr_of_eventuallyEq
          filter_upwards [Ioi_mem_nhds hs] with s hs'
          exact htail m hm s hs'.le
        have hh := ((Real.hasDerivAt_log hrpos.ne').mul hlocal).deriv
        change deriv (fun t => Real.log t * T m t) r = _ at hh
        rw [hh]
        ring
      have hCtail := (hTmAC b hb.le).continuousOn
      have hR : IntervalIntegrable (fun r => T m r / r) volume C b := by
        apply ContinuousOn.intervalIntegrable
        exact hCtail.div continuousOn_id (by
          rw [uIcc_of_le hb.le]
          exact fun r hr => (hpos.trans_le hr.1).ne')
      have hlogi : IntervalIntegrable (fun r => Real.log r * m r) volume C b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.le]
        exact hlm.mono_set Icc_subset_Ici_self
      have heq := hprod.integral_deriv_eq_sub
      change (∫ r in C..b, deriv (fun t => Real.log t * T m t) r) = _ at heq
      rw [intervalIntegral.integral_congr_ae_restrict hder, intervalIntegral.integral_sub hR hlogi] at heq
      have hp : Real.log b * T m b + (∫ r in C..b, Real.log r * m r) ≤
          ∫ r in Ici C, Real.log r * m r := by
        have hlogb := Real.log_nonneg (hC₁.le.trans hb.le)
        have hi : IntegrableOn (fun r => Real.log r * m r) (Ici b) :=
          hlm.mono_set (fun r hr => hb.le.trans (show b ≤ r from hr))
        have hf : Real.log b * T m b ≤ ∫ r in Ici b, Real.log r * m r := by
          dsimp only [T]
          rw [← integral_const_mul]
          apply integral_mono_ae ((hm.mono_set (fun r hr =>
            hC₀.le.trans (hb.le.trans (show b ≤ r from hr)))).const_mul (Real.log b)) hi
          filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
          exact mul_le_mul_of_nonneg_right (Real.log_le_log (hpos.trans hb) hr) (norm_nonneg _)
        rw [integral_Ici_eq_integral_Ioi, intervalIntegral.integral_of_le hb.le]
        have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (hlm.mono_set Ioi_subset_Ici_self) hb.le
        rw [intervalIntegral.integral_of_le hb.le, ← integral_Ici_eq_integral_Ioi (x := b)] at hsplit
        linarith only [hsplit, hf]
      change (∫ x in C..b, T m x / x) - ∫ x in C..b, Real.log x * m x =
        Real.log b * T m b - Real.log C * T m C at heq
      linarith only [heq, hp, mul_nonneg (Real.log_nonneg hC₁.le) (hmnonneg C)]
    have hF0 (r : ℝ) (hr : t₀ ≤ r) : 0 ≤ F r - fmin :=
      sub_nonneg.mpr ((hK0 r).trans (hFK r hr).1)
    have hfC : Continuous f :=
      (explicit_hessian_convex_finite_lsc_locallyLipschitz f hf_conv hf_lsc).continuous
    have hKc (b : ℝ) (hb : t₀ < b) : ContinuousOn K (Icc t₀ b) := by
      exact (((hVC.mono Icc_subset_Ici_self).norm.pow 2).div_const 2).add
        (hfC.comp_continuousOn (hglobal b hb).1)
    have hTc (q : ℝ → ℝ) (hq : IntegrableOn q (Ici t₀)) (b : ℝ) (hb : t₀ ≤ b) :
        ContinuousOn (T q) (Icc t₀ b) := by
      have hqi : IntervalIntegrable q volume t₀ b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hb).2 (hq.mono_set Icc_subset_Ici_self)
      have hAC := hqi.absolutelyContinuousOnInterval_intervalIntegral
        (show t₀ ∈ uIcc t₀ b from left_mem_uIcc)
      have hC := hAC.continuousOn
      rw [uIcc_of_le hb] at hC
      exact (continuousOn_const.sub hC).congr (fun t ht => htail q hq t ht.1)
    have hFc (b : ℝ) (hb : t₀ < b) : ContinuousOn F (Icc t₀ b) := by
      exact (((hKc b hb).sub (hTc P hPI b hb.le)).add
        (continuousOn_const.mul (hTc m hm b hb.le))).congr (fun t ht => by
          dsimp [F]
          rw [hW' t ht.1])
    let qF (r : ℝ) := (F r - fmin) / r
    have hF_int (b : ℝ) (hb : C ≤ b) : IntervalIntegrable qF volume C b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb]
      exact (((hFc b (hC₀.trans_le hb)).mono (Icc_subset_Icc_left hC₀.le)).sub
        continuousOn_const).div continuousOn_id
          (fun r hr => (ht₀.trans (hC₀.trans_le hr.1)).ne')
    let D := L z C + (M + ‖z‖ / B) * M + (3 / 2) * (∫ r in Ici t₀, qV r) +
      (M + ‖z‖ / B) * (∫ r in Ici t₀, m r)
    let Λ := max 0 (2 * (D + (2 * M) * ∫ r in Ici C, Real.log r * m r))
    have hΛ : 0 ≤ Λ := le_max_left _ _
    have hprefix (b : ℝ) (hb : C ≤ b) : (∫ r in C..b, qF r) ≤ Λ := by
      rcases hb.eq_or_lt with h | h
      · subst b
        simpa using hΛ
      have hca := haK_interval z C b hCB h
      have hTi : IntervalIntegrable (fun r => T m r / r) volume C b := by
        apply ContinuousOn.intervalIntegrable
        exact ((hTmAC b hb).continuousOn).div continuousOn_id (by
          rw [uIcc_of_le hb]
          exact fun r hr => (ht₀.trans (hC₀.trans_le hr.1)).ne')
      have hi : (∫ r in C..b, (1 / 2 : ℝ) * qF r) ≤
          ∫ r in C..b, a r * (K r - f z) + (2 * M) * (T m r / r) := by
        apply intervalIntegral.integral_mono_on hb ((hF_int b hb).const_mul _)
          (hca.add (hTi.const_mul _))
        intro r hr
        have ht := hC₀.le.trans hr.1
        have hpos := ht₀.trans_le ht
        have ha := ha_bounds r (hCB.trans hr.1)
        have key := mul_le_mul_of_nonneg_right ha.1 (hF0 r ht)
        have h₁ : 1 / (2 * r) * (F r - fmin) = (1 / 2 : ℝ) * qF r := by
          dsimp [qF]
          ring
        rw [h₁] at key
        have ha0 := (show 0 ≤ 1 / (2 * r) by positivity).trans ha.1
        have hak := mul_le_mul_of_nonneg_left (sub_le_sub_right (hFK r ht).2 fmin) ha0
        have hbnd := mul_le_mul_of_nonneg_right ha.2.1
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hMt) (hmnonneg r))
        have h₂ : 1 / r * (2 * M * T m r) = (2 * M) * (T m r / r) := by ring
        rw [h₂] at hbnd
        rw [hz']
        calc
          _ ≤ a r * (F r - fmin) := key
          _ ≤ a r * (K r + 2 * M * T m r - fmin) := hak
          _ = a r * (K r - fmin) + a r * (2 * M * T m r) := by ring
          _ ≤ _ := add_le_add_right hbnd _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hca
        (hTi.const_mul _), intervalIntegral.integral_const_mul] at hi
      have hc := hcompare z C b hCB h
      change _ ≤ D at hc
      have hTail := mul_le_mul_of_nonneg_left (hTailBound b h)
        (mul_nonneg (by norm_num) hMt : 0 ≤ 2 * M)
      exact (show _ ≤ 2 * (D + (2 * M) * ∫ r in Ici C, Real.log r * m r) by
        linarith only [hi, hc, hTail]).trans (le_max_right _ _)
    have hloggap (b : ℝ) (hb : C ≤ b) : (F b - fmin) * Real.log (b / C) ≤ Λ := by
      have hpos := zero_lt_one.trans hC₁
      have hInv : IntervalIntegrable (fun r : ℝ => r⁻¹) volume C b := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hb]
        exact continuousOn_id.inv₀ (fun r hr => (hpos.trans_le hr.1).ne')
      have hcomp : (∫ r in C..b, (F b - fmin) * r⁻¹) ≤ ∫ r in C..b, qF r := by
        apply intervalIntegral.integral_mono_on hb (hInv.const_mul _) (hF_int b hb)
        intro r hr
        have hm := hFmono (show r ∈ Ici A from hCa.trans hr.1)
          (show b ∈ Ici A from hCa.trans hb) hr.2
        dsimp [qF]
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right hm _) (inv_nonneg.mpr (hpos.trans_le hr.1).le)
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hpos (hpos.trans_le hb)] at hcomp
      exact hcomp.trans (hprefix b hb)
    have hrate (t : ℝ) (ht : C^2 ≤ t) :
        F t - fmin ≤ 2 * Λ / Real.log t := by
      have hCpos := zero_lt_one.trans hC₁
      have hCt : C < t := (by nlinarith [mul_pos hCpos (sub_pos.mpr hC₁)] : C < C^2).trans_le ht
      have hlg := hloggap t hCt.le
      rw [Real.log_div (hCpos.trans hCt).ne' hCpos.ne'] at hlg
      have hc := Real.log_le_log (by positivity : 0 < C^2) ht
      rw [pow_two, Real.log_mul hCpos.ne' hCpos.ne'] at hc
      have hnon := hF0 t (hC₀.le.trans hCt.le)
      have hh := mul_le_mul_of_nonneg_left (show Real.log t / 2 ≤ Real.log t - Real.log C by linarith) hnon
      have hl := Real.log_pos (hC₁.trans hCt)
      exact (le_div_iff₀ hl).2 (by nlinarith only [hh, hlg])
    have hC2 : C < C^2 := by
      nlinarith [mul_pos (zero_lt_one.trans hC₁) (sub_pos.mpr hC₁)]
    refine ⟨⟨2 * Λ, C^2, by positivity, hC₀.le.trans hC2.le, hC₁.trans hC2,
      fun t ht => ?_⟩, ⟨Real.sqrt (4 * Λ), C^2, Real.sqrt_nonneg _,
        hC₀.le.trans hC2.le, hC₁.trans hC2, fun t ht => ?_⟩, ?_⟩
    · have h := (hFK t (hC₀.le.trans (hC2.le.trans ht))).1
      exact (show f (x t) - fmin ≤ F t - fmin by
        dsimp [K] at h
        linarith only [h, sq_nonneg ‖V t‖]).trans (hrate t ht)
    · have h := (hFK t (hC₀.le.trans (hC2.le.trans ht))).1
      have hlog := Real.log_pos (hC₁.trans (hC2.trans_le ht))
      have hsq : ‖V t‖^2 ≤ (4 * Λ) / Real.log t := by
        have hb := hrate t ht
        dsimp [K] at h
        rw [mul_div_assoc] at hb ⊢
        linarith only [h, hb, hmin t]
      rw [← Real.sqrt_div (by positivity : 0 ≤ 4 * Λ)]
      calc
        ‖V t‖ = Real.sqrt (‖V t‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt hsq
    · let q (r : ℝ) := (f (x r) - fmin) / r
      have hqc (b : ℝ) (hb : t₀ < b) : ContinuousOn q (Icc t₀ b) :=
        (((hfC.comp_continuousOn (hglobal b hb).1).sub continuousOn_const).div
          continuousOn_id (fun r hr => (ht₀.trans_le hr.1).ne'))
      have hq0 (r : ℝ) (hr : t₀ ≤ r) : 0 ≤ q r :=
        div_nonneg (sub_nonneg.2 (hmin r)) (ht₀.trans_le hr).le
      have hqI : IntegrableOn q (Ici C) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
          Λ C (b := fun n : ℕ => C + n)
        · intro n
          have hn : C ≤ C + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
          exact (((hqc _ (hC₀.trans_le hn)).mono
            (Icc_subset_Icc_left hC₀.le)).intervalIntegrable_of_Icc hn).1
        · simpa [add_comm] using
            Filter.tendsto_atTop_add_const_right Filter.atTop C tendsto_natCast_atTop_atTop
        · filter_upwards [] with n
          have hn : C ≤ C + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
          refine le_trans ?_ (hprefix _ hn)
          have hq_int : IntervalIntegrable q volume C (C + n) :=
            ((hqc _ (hC₀.trans_le hn)).mono
              (Icc_subset_Icc_left hC₀.le)).intervalIntegrable_of_Icc hn
          apply intervalIntegral.integral_mono_on hn hq_int.norm (hF_int _ hn)
          intro r hr
          have ht := hC₀.le.trans hr.1
          rw [Real.norm_of_nonneg (hq0 r ht)]
          apply div_le_div_of_nonneg_right _ (ht₀.trans_le ht).le
          have h := (hFK r ht).1
          dsimp [K] at h
          linarith only [h, sq_nonneg ‖V r‖]
      have hcover : Ici t₀ = Icc t₀ C ∪ Ici C := by
        ext r
        constructor
        · intro hr
          exact (le_total r C).elim (fun h => Or.inl ⟨hr, h⟩) Or.inr
        · rintro (h | h)
          · exact h.1
          · exact hC₀.le.trans h
      change IntegrableOn q (Ici t₀)
      rw [hcover]
      exact integrableOn_union.mpr ⟨(hqc C hC₀).integrableOn_compact isCompact_Icc, hqI⟩
end AttouchFadiliKungurtsevHessianDamping2023
