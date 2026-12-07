import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_12
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_5
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_1

open ERealFunction
namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory
open scoped Topology

private theorem rate_ac_norm_sq {H : Type*} [NormedAddCommGroup H]
    {z : ℝ → H} {a b : ℝ} (hz : AbsolutelyContinuousOnInterval z a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖z t‖ ^ 2) a b := by
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖z t‖) a b := by
    rw [absolutelyContinuousOnInterval_iff] at hz ⊢
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hz ε hε
    refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt (Finset.sum_le_sum ?_) (h E hE hlen)⟩
    intro i _
    simpa only [Real.dist_eq, dist_eq_norm] using
      abs_norm_sub_norm_le (z (E.2 i).1) (z (E.2 i).2)
  simpa only [pow_two] using hn.mul hn

private theorem rate_aux_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {α β t : ℝ} (ht : 0 < t) (hβ : 0 < β)
    {x y e : ℝ → H} {dx dy de ξ : H}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (he : HasDerivAt e de t)
    (hfirst : dx + β • ξ + β • e t - (1 / β - α / t) • x t + (1 / β) • y t = 0)
    (hsecond : dy - (1 / β - α / t + α * β / t ^ 2) • x t +
      (1 / β) • y t = 0) :
    let V := fun s => (1 / β - α / s) • x s - (1 / β) • y s - β • e s
    V t = dx + β • ξ ∧
      HasDerivAt V (-(α / t) • dx - ξ - (e t + β • de)) t := by
  dsimp only
  have haux : (1 / β - α / t) • x t - (1 / β) • y t - β • e t = dx + β • ξ := by
    symm
    apply sub_eq_zero.mp
    convert hfirst using 1
    abel
  refine ⟨haux, ?_⟩
  have hc : HasDerivAt (fun s : ℝ => 1 / β - α / s) (α / t ^ 2) t := by
    convert (hasDerivAt_const t (1 / β)).sub
      ((hasDerivAt_const t α).div (hasDerivAt_id t) ht.ne') using 1
    simp
    ring
  have hy' : dy = (1 / β - α / t + α * β / t ^ 2) • x t - (1 / β) • y t := by
    apply sub_eq_zero.mp
    convert hsecond using 1
    abel
  have hcancel : 1 / β * β = 1 := by field_simp [hβ.ne']
  have hd := ((hc.smul hx).sub (hy.const_smul (1 / β))).sub (he.const_smul β)
  convert hd using 1
  have hcalc :
      (α / t ^ 2) • x t + (1 / β - α / t) • dx - (1 / β) • dy - β • de =
      (1 / β - α / t) • dx -
        (1 / β) • ((1 / β - α / t) • x t - (1 / β) • y t - β • e t) -
        (e t + β • de) := by
    rw [hy']
    simp only [smul_sub, smul_smul, hcancel, one_smul, add_smul]
    match_scalars <;> field_simp [hβ.ne', ht.ne'] <;> ring
  rw [add_comm ((1 / β - α / t) • dx), hcalc, haux]
  simp only [smul_add, smul_smul, hcancel, one_smul]
  module

private theorem rate_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a β l t : ℝ}
    {q V : ℝ → H} {F : ℝ → ℝ} {dx ξ g : H}
    (ht : 0 < t)
    (hq : HasDerivAt q dx t) (hV : V t = dx + β • ξ)
    (hdV : HasDerivAt V (-(a / t) • dx - ξ - g) t)
    (hF : HasDerivAt F (inner ℝ ξ dx) t) :
    let v := fun s => l • q s + s • V s
    let K := fun s => s * (s - β * (l + 2 - a)) * F s +
      ‖v s‖ ^ 2 / 2 + (l * (a - l - 1)) * (‖q s‖ ^ 2 / 2)
    HasDerivAt K
      ((2 * t - β * (l + 2 - a)) * F t -
        l * (t - β) * inner ℝ (q t) ξ -
        t * (a - l - 1) * ‖dx‖ ^ 2 -
        β * t * (t - β) * ‖ξ‖ ^ 2 - inner ℝ (v t) (t • g)) t := by
  dsimp only
  let v := fun s => l • q s + s • V s
  have hv : HasDerivAt v ((l + 1 - a) • dx - (t - β) • ξ - t • g) t := by
    convert (hq.const_smul l).add ((hasDerivAt_id t).smul hdV) using 1
    change _ = l • dx + (t • (-(a / t) • dx - ξ - g) + (1 : ℝ) • V t)
    rw [hV]
    simp only [one_smul, smul_sub, smul_smul]
    have hc : t * -(a / t) = -a := by field_simp [ht.ne']
    rw [hc]
    module
  have hc : HasDerivAt (fun s : ℝ => s * (s - β * (l + 2 - a)))
      (2 * t - β * (l + 2 - a)) t := by
    convert (hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const (β * (l + 2 - a))) using 1
    simp
    ring
  convert ((hc.mul hF).add (hv.norm_sq.div_const 2)).add
    ((hq.norm_sq.div_const 2).const_mul (l * (a - l - 1))) using 1
  change _ =
    (2 * t - β * (l + 2 - a)) * F t +
      (t * (t - β * (l + 2 - a))) * inner ℝ ξ dx +
      (2 * inner ℝ (v t) ((l + 1 - a) • dx - (t - β) • ξ - t • g) / 2) +
      l * (a - l - 1) * (2 * inner ℝ (q t) dx / 2)
  have hvval : v t = l • q t + t • (dx + β • ξ) := by simp only [v, hV]
  change (2 * t - β * (l + 2 - a)) * F t -
      l * (t - β) * inner ℝ (q t) ξ - t * (a - l - 1) * ‖dx‖ ^ 2 -
      β * t * (t - β) * ‖ξ‖ ^ 2 - inner ℝ (v t) (t • g) = _
  rw [hvval]
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm dx ξ]
  ring

private theorem energy_limit {H : Type*} [NormedAddCommGroup H]
    {R : ℝ} {K m p : ℝ → ℝ} {v : ℝ → H}
    (hm : IntegrableOn m (Ioi R)) (hp : IntegrableOn p (Ioi R))
    (hmn : ∀ t ≥ R, 0 ≤ m t) (hpn : ∀ t ≥ R, 0 ≤ p t)
    (hKlow : ∀ t ≥ R, ‖v t‖ ^ 2 / 2 ≤ K t)
    (hv : ∀ a b, R ≤ a → a ≤ b → ContinuousOn v (uIcc a b))
    (hK : ∀ a b, R ≤ a → a ≤ b → AbsolutelyContinuousOnInterval K a b)
    (hD : ∀ a b, R ≤ a → a ≤ b → ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv K t ≤ p t + m t * ‖v t‖) :
    ∃ L : ℝ, Tendsto K atTop (𝓝 L) := by
  have hmI (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) : IntervalIntegrable m volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hm.mono_set fun _ ht => ha.trans_lt ht.1)
  have hpI (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) : IntervalIntegrable p volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hp.mono_set fun _ ht => ha.trans_lt ht.1)
  have hnormI (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => m t * ‖v t‖) volume a b := by
    simpa only [mul_comm] using (hmI a b ha hab).continuousOn_mul (hv a b ha hab).norm
  have hmonoInt {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi R))
      (hwn : ∀ t ≥ R, 0 ≤ w t) (b : ℝ) (hb : R ≤ b) :
      (∫ t in R..b, w t) ≤ ∫ t in Ioi R, w t := by
    rw [intervalIntegral.integral_of_le hb]
    exact setIntegral_mono_set hw
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hwn t ht.le)
      (Eventually.of_forall fun _ ht => ht.1)
  have hinc (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) :
      K b - K a ≤ ∫ t in a..b, p t + m t * ‖v t‖ := by
    have hk := hK a b ha hab
    rw [← hk.integral_deriv_eq_sub]
    apply intervalIntegral.integral_mono_ae_restrict hab hk.intervalIntegrable_deriv
      ((hpI a b ha hab).add (hnormI a b ha hab))
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hD a b ha hab
  let P := ∫ t in Ioi R, p t
  have hP : 0 ≤ P := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hpn t ht.le)
  have hKR : 0 ≤ K R := (by positivity : 0 ≤ ‖v R‖ ^ 2 / 2).trans (hKlow R le_rfl)
  let c := Real.sqrt (2 * (K R + P))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 / 2 = K R + P := by
    dsimp [c]
    rw [Real.sq_sqrt (by positivity)]
    ring
  let M := c + ∫ t in Ioi R, m t
  have hbound (b : ℝ) (hb : R ≤ b) : ‖v b‖ ≤ M := by
    have hvc := hv R b le_rfl hb
    rw [uIcc_of_le hb] at hvc
    have hg := gronwall_lemma R b c m (fun t => ‖v t‖) hc (fun t ht _ => hmn t ht)
      (hmI R b le_rfl hb) hvc.norm (fun t ht _ => ?_) b hb le_rfl
    · rw [abs_of_nonneg (norm_nonneg _)] at hg
      exact hg.trans (add_le_add_right (hmonoInt hm hmn b hb) c)
    · have h := hinc R t le_rfl ht
      rw [intervalIntegral.integral_add (hpI R t le_rfl ht) (hnormI R t le_rfl ht)] at h
      linarith only [h, hKlow t ht, hc2, hmonoInt hp hpn t ht]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound R le_rfl)
  let w (t : ℝ) := p t + M * m t
  have hw : IntegrableOn w (Ioi R) := hp.add (hm.const_mul M)
  have hwI (a b : ℝ) (ha : R ≤ a) (hab : a ≤ b) : IntervalIntegrable w volume a b :=
    (hpI a b ha hab).add ((hmI a b ha hab).const_mul M)
  let G (t : ℝ) := ∫ s in R..t, w s
  have hG := intervalIntegral_tendsto_integral_Ioi R hw tendsto_id
  -- The cumulative upper bound for the derivative makes the corrected energy monotone.
  let J (t : ℝ) := K (max R t) - G (max R t)
  have hJ : Antitone J := by
    intro a b hab
    have hab' : max R a ≤ max R b := max_le_max (le_refl _) hab
    have ha : R ≤ max R a := le_max_left _ _
    have hb := ha.trans hab'
    have hin := hinc _ _ ha hab'
    have hle : K (max R b) - K (max R a) ≤ ∫ t in max R a..max R b, w t :=
      hin.trans (intervalIntegral.integral_mono_on hab'
        ((hpI _ _ ha hab').add (hnormI _ _ ha hab')) (hwI _ _ ha hab') (by
          intro t ht
          dsimp [w]
          rw [mul_comm M]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (hbound t (ha.trans ht.1)) (hmn t (ha.trans ht.1))) _))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hwI R _ le_rfl ha) (hwI _ _ ha hab')
    dsimp [J, G]
    linarith only [hle, hsplit]
  have hJlow : BddBelow (range J) := by
    refine ⟨-(∫ t in Ioi R, w t), ?_⟩
    rintro _ ⟨t, rfl⟩
    have hr : R ≤ max R t := le_max_left _ _
    have h := hmonoInt hw
      (fun s hs => add_nonneg (hpn s hs) (mul_nonneg hM (hmn s hs))) _ hr
    have hk := hKlow (max R t) hr
    have hn : 0 ≤ ‖v (max R t)‖ ^ 2 / 2 := by positivity
    dsimp [J, G]
    linarith only [h, hk, hn]
  refine ⟨sInf (range J) + ∫ t in Ioi R, w t, ?_⟩
  apply ((tendsto_atTop_ciInf hJ hJlow).add hG).congr'
  filter_upwards [eventually_ge_atTop R] with t ht
  dsimp [J]
  rw [max_eq_right ht, sub_add_cancel]

set_option maxHeartbeats 2000000 in
/-- Theorem 5.3 for finite-valued objectives, using the continuous auxiliary velocity. -/
theorem theorem_5_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ α β : ℝ) (f : H → ℝ) (e de x dx y dy ξ : ℝ → H)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hβ : 0 < β) (hf : IsGamma0 f)
    (hbelow : BddBelow (range f)) (hmin : (minimizers f).Nonempty)
    (hglobal : ∀ T, t₀ < T → AbsolutelyContinuousOnInterval x t₀ T ∧
      AbsolutelyContinuousOnInterval y t₀ T)
    (hdx : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt x (dx t) t)
    (hdy : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt y (dy t) t)
    (he_local : ∀ T, t₀ < T → AbsolutelyContinuousOnInterval e t₀ T)
    (hde : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt e (de t) t)
    (he : IntegrableOn (fun t => t * ‖e t + β • de t‖) (Ici t₀))
    (hdx_sq : ∀ T, t₀ < T → IntervalIntegrable (fun t => ‖dx t‖ ^ 2) volume t₀ T)
    (hξ_sq : ∀ T, t₀ < T → IntervalIntegrable (fun t => ‖ξ t‖ ^ 2) volume t₀ T)
    (hsolution : ∀ᵐ t ∂volume.restrict (Ioi t₀),
      ξ t ∈ subdifferential f (x t) ∧
      dx t + β • ξ t + β • e t - (1 / β - α / t) • x t + (1 / β) • y t = 0 ∧
      dy t - (1 / β - α / t + α * β / t ^ 2) • x t + (1 / β) • y t = 0) :
    (∃ z ∈ minimizers f, Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop
      (𝓝 (toWeakSpace ℝ H z))) ∧
    Tendsto (fun t => t ^ 2 * (f (x t) - sInf (range f))) atTop (𝓝 0) ∧
    Tendsto (fun t => t * ‖(1 / β - α / t) • x t - (1 / β) • y t - β • e t‖)
      atTop (𝓝 0) := by
  let F (t : ℝ) := f (x t) - sInf (range f)
  let V (t : ℝ) := (1 / β - α / t) • x t - (1 / β) • y t - β • e t
  let g (t : ℝ) := e t + β • de t
  let m (t : ℝ) := t * ‖g t‖
  have hFn (t : ℝ) : 0 ≤ F t := sub_nonneg.mpr (csInf_le hbelow (mem_range_self _))
  obtain ⟨_, hFint, hξint, hxint, _⟩ :=
    theorem_5_2 t₀ α β f e de x dx y dy ξ ht₀ hα hβ hf hbelow hmin hglobal
      hdx hdy he_local hde he hdx_sq hξ_sq hsolution
  have hf_lsc : LowerSemicontinuous f := by
    apply lowerSemicontinuous_iff_isClosed_epigraph.2
    simpa [ERealFunction.epigraph] using
      (ERealFunction.lowerSemicontinuous_iff_isClosed_epigraph
        (fun w => (f w : EReal))).1 hf.2.1
  have hf_conv : ConvexOn ℝ univ f := by
    apply convexOn_iff_convex_epigraph.2
    have h := hf.2.2
    change Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} at h
    simpa only [EReal.coe_le_coe_iff, mem_univ, true_and] using h
  have hμ (b : ℝ) : volume.restrict (Ioc t₀ b) ≤ volume.restrict (Ioi t₀) :=
    Measure.restrict_mono (fun _ ht => ht.1) le_rfl
  have hchain (b : ℝ) (hb : t₀ < b) :
      AbsolutelyContinuousOnInterval F t₀ b ∧
      ∀ᵐ t ∂volume.restrict (Ioc t₀ b), HasDerivAt F (inner ℝ (ξ t) (dx t)) t := by
    have hs : ∀ᵐ t ∂volume.restrict (Ioc t₀ b), ξ t ∈ subdifferential f (x t) := by
      filter_upwards [ae_mono (hμ b) hsolution] with t ht
      exact ht.1
    have h := explicit_hessian_damping_chain_rule t₀ b hb f hf_conv hf_lsc x dx ξ
      (hglobal b hb).1 (ae_mono (hμ b) hdx) (hdx_sq b hb) (hξ_sq b hb)
      hs
    refine ⟨?_, h.2.mono fun _ ht => ht.sub_const _⟩
    exact h.1.sub (contDiff_const.contDiffOn.absolutelyContinuousOnInterval)
  let R := max (t₀ + 1) (max 1 β)
  have hR : t₀ < R := (lt_add_one t₀).trans_le (le_max_left _ _)
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRβ : β ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRt {t : ℝ} (ht : R ≤ t) : 0 < t := zero_lt_one.trans_le (hR1.trans ht)
  let p (t : ℝ) := (2 + β * (α - 2)) * (t * F t)
  have hp : IntegrableOn p (Ioi R) :=
    (hFint.mono_set (show Ioi R ⊆ Ici t₀ from fun _ ht => (hR.trans ht).le)).const_mul _
  have hmn (t : ℝ) (ht : R ≤ t) : 0 ≤ m t := mul_nonneg (hRt ht).le (norm_nonneg _)
  have hα2 : 0 ≤ α - 2 := by linarith
  have hpcoef : 0 ≤ 2 + β * (α - 2) := by positivity
  have hpn (t : ℝ) (ht : R ≤ t) : 0 ≤ p t :=
    mul_nonneg hpcoef (mul_nonneg (hRt ht).le (hFn t))
  have hm : IntegrableOn m (Ioi R) := he.mono_set (fun _ ht => (hR.trans ht).le)
  have hV_ac (b : ℝ) (hb : t₀ < b) : AbsolutelyContinuousOnInterval V t₀ b := by
    have hcoord : AbsolutelyContinuousOnInterval (fun t : ℝ => 1 / β - α / t) t₀ b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      rw [uIcc_of_le hb.le]
      exact contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
        fun t ht => (ht₀.trans_le ht.1).ne')
    exact ((hcoord.smul (hglobal b hb).1).sub ((hglobal b hb).2.const_smul _)).sub
      ((he_local b hb).const_smul β)
  have hrestrict {a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b) :
      uIcc a b ⊆ uIcc t₀ b := by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha
  let v (l : ℝ) (z : H) (t : ℝ) := l • (x t - z) + t • V t
  let A (l t : ℝ) := t * (t - β * (l + 2 - α))
  let K (l : ℝ) (z : H) (t : ℝ) :=
    A l t * F t + ‖v l z t‖ ^ 2 / 2 + (l * (α - l - 1)) * (‖x t - z‖ ^ 2 / 2)
  have hLimit (l : ℝ) (hl : 0 ≤ l) (hla : l ≤ α - 1) (z : H)
      (hz : z ∈ minimizers f) : ∃ L, Tendsto (K l z) atTop (𝓝 L) := by
    change f z = sInf (range f) at hz
    have hd : 0 ≤ α - l - 1 := by linarith
    have hq (b : ℝ) (hb : t₀ < b) :
        AbsolutelyContinuousOnInterval (fun t => x t - z) t₀ b :=
      (hglobal b hb).1.sub (contDiff_const.contDiffOn.absolutelyContinuousOnInterval)
    have hv (b : ℝ) (hb : t₀ < b) : AbsolutelyContinuousOnInterval (v l z) t₀ b :=
      ((hq b hb).const_smul l).add
        (contDiff_id.contDiffOn.absolutelyContinuousOnInterval.smul (hV_ac b hb))
    have hK (b : ℝ) (hb : t₀ < b) : AbsolutelyContinuousOnInterval (K l z) t₀ b := by
      have hA : AbsolutelyContinuousOnInterval (A l) t₀ b :=
        (contDiff_id.mul (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
      simpa only [K, div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using
        (((hA.mul (hchain b hb).1).add ((rate_ac_norm_sq (hv b hb)).const_mul (1 / 2))).add
          (((rate_ac_norm_sq (hq b hb)).const_mul (1 / 2)).const_mul (l * (α - l - 1))))
    apply energy_limit (v := v l z) hm hp hmn hpn
    · intro t ht
      have htβ := hRβ.trans ht
      have hcoef := mul_le_mul_of_nonneg_left (show l + 2 - α ≤ 1 by linarith) hβ.le
      have hA : 0 ≤ A l t := mul_nonneg (hRt ht).le (by linarith)
      have hn₁ := mul_nonneg hA (hFn t)
      have hn₂ : 0 ≤ (l * (α - l - 1)) * (‖x t - z‖ ^ 2 / 2) := by positivity
      dsimp only [K]
      linarith only [hn₁, hn₂]
    · intro a b ha hab
      have hb := hR.trans_le (ha.trans hab)
      exact ((hv b hb).mono (hrestrict (hR.le.trans ha) hab)).continuousOn
    · intro a b ha hab
      have hb := hR.trans_le (ha.trans hab)
      exact (hK b hb).mono (hrestrict (hR.le.trans ha) hab)
    · intro a b ha hab
      have ha₀ := hR.trans_le ha
      have hb := ha₀.trans_le hab
      have hμ' : volume.restrict (Ioc a b) ≤ volume.restrict (Ioc t₀ b) :=
        Measure.restrict_mono (show Ioc a b ⊆ Ioc t₀ b from
          fun _ ht => ⟨ha₀.trans ht.1, ht.2⟩) le_rfl
      have hμa := hμ'.trans (hμ b)
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hμa hdx, ae_mono hμa hdy,
        ae_mono hμa hde, ae_mono hμa hsolution, ae_mono hμ' (hchain b hb).2] with
        t ht hxt hyt het hsys hFt
      have htR := ha.trans ht.1.le
      have ht0 := hRt htR
      have htβ := hRβ.trans htR
      obtain ⟨hvt, hdV⟩ := rate_aux_deriv ht0 hβ hxt hyt het hsys.2.1 hsys.2.2
      have hKt := rate_energy_deriv (a := α) (l := l) ht0 (hxt.sub_const z) hvt hdV hFt
      change HasDerivAt (K l z) _ t at hKt
      rw [hKt.deriv]
      have hsubgrad : F t ≤ inner ℝ (x t - z) (ξ t) := by
        have hh := hsys.1 z
        change ((inner ℝ (z - x t) (ξ t) : ℝ) : EReal) +
          (f (x t) : EReal) ≤ (f z : EReal) at hh
        norm_cast at hh
        rw [show z - x t = -(x t - z) by abel, inner_neg_left] at hh
        dsimp [F]
        linarith
      have hqξ := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr htβ)) ((hFn t).trans hsubgrad)
      have hdxn := mul_nonneg (mul_nonneg ht0.le hd) (sq_nonneg ‖dx t‖)
      have hξn := mul_nonneg (mul_nonneg (mul_nonneg hβ.le ht0.le) (sub_nonneg.mpr htβ))
        (sq_nonneg ‖ξ t‖)
      have hobj : (2 * t - β * (l + 2 - α)) * F t ≤ p t := by
        have hcoef := mul_le_mul_of_nonneg_left (show 2 - α ≤ l + 2 - α by linarith) hβ.le
        have hscale := mul_le_mul_of_nonneg_left (hR1.trans htR) (show 0 ≤ β * (α - 2) by positivity)
        dsimp only [p]
        have h := mul_le_mul_of_nonneg_right
          (show 2 * t - β * (l + 2 - α) ≤ (2 + β * (α - 2)) * t by
            nlinarith only [hcoef, hscale]) (hFn t)
        linarith only [h]
      have herr : -inner ℝ (v l z t) (t • g t) ≤ m t * ‖v l z t‖ := by
        calc
          _ ≤ ‖inner ℝ (v l z t) (t • g t)‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
          _ ≤ ‖v l z t‖ * ‖t • g t‖ := norm_inner_le_norm _ _
          _ = _ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]; dsimp [m]; ring
      change (2 * t - β * (l + 2 - α)) * F t - l * (t - β) * inner ℝ (x t - z) (ξ t) -
        t * (α - l - 1) * ‖dx t‖ ^ 2 - β * t * (t - β) * ‖ξ t‖ ^ 2 -
        inner ℝ (v l z t) (t • g t) ≤ p t + m t * ‖v l z t‖
      linarith only [hobj, hqξ, hdxn, hξn, herr]
  obtain ⟨z₀, hz₀⟩ := hmin
  let W := K 0 z₀
  have hW (t : ℝ) : W t = (t * (t + β * (α - 2))) * F t + ‖t • V t‖ ^ 2 / 2 := by
    dsimp only [W, K, A, v]
    simp only [zero_smul, zero_add, zero_mul, add_zero]
    ring_nf
  have hWlow (t : ℝ) (ht : R ≤ t) :
      t ^ 2 * F t + ‖t • V t‖ ^ 2 / 2 ≤ W t := by
    rw [hW]
    have hn := mul_nonneg (mul_nonneg (hRt ht).le (mul_nonneg hβ.le hα2)) (hFn t)
    nlinarith only [hn]
  obtain ⟨L, hL⟩ := hLimit 0 le_rfl (by linarith) z₀ hz₀
  change Tendsto W atTop (𝓝 L) at hL
  have hLn : 0 ≤ L := ge_of_tendsto hL (by
    filter_upwards [eventually_ge_atTop R] with t ht
    exact (add_nonneg (mul_nonneg (sq_nonneg t) (hFn t))
      (by positivity : 0 ≤ ‖t • V t‖ ^ 2 / 2)).trans (hWlow t ht))
  have hLzero : L = 0 := by
    -- A positive energy limit would dominate a multiple of the nonintegrable function 1/t.
    by_contra hne
    have hLp : 0 < L := lt_of_le_of_ne hLn (Ne.symm hne)
    obtain ⟨B, hB⟩ := eventually_atTop.1 (hL.eventually (eventually_gt_nhds (half_lt_self hLp)))
    let D := max R B
    have hDR : R ≤ D := le_max_left _ _
    have hDB : B ≤ D := le_max_right _ _
    have hD : 0 < D := hRt hDR
    have hsub : Ioi D ⊆ Ici t₀ := fun _ ht => (hR.trans_le hDR).trans ht |>.le
    let M (t : ℝ) := (1 + β * (α - 2)) * (t * F t) +
      t * ‖dx t‖ ^ 2 + β ^ 2 * (t ^ 2 * ‖ξ t‖ ^ 2)
    have hM : IntegrableOn M (Ioi D) :=
      (((hFint.mono_set hsub).const_mul (1 + β * (α - 2))).add (hxint.mono_set hsub)).add
        ((hξint.mono_set hsub).const_mul (β ^ 2))
    have hμD : volume.restrict (Ioi D) ≤ volume.restrict (Ioi t₀) :=
      Measure.restrict_mono (show Ioi D ⊆ Ioi t₀ from
        fun _ ht => (hR.trans_le hDR).trans ht) le_rfl
    have hInv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioi D) := by
      apply (hM.const_mul (2 / L)).mono'
      · exact (continuousOn_inv₀.mono (fun t ht => ne_of_gt (hD.trans ht))).aestronglyMeasurable
          measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_mono hμD hsolution] with t ht hsys
        have htR := hDR.trans ht.le
        have ht0 := hRt htR
        have ht1 := hR1.trans htR
        have htB := hDB.trans ht.le
        have hVeq : V t = dx t + β • ξ t := by
          symm
          apply sub_eq_zero.mp
          convert hsys.2.1 using 1
          dsimp [V]
          abel
        have hnv : ‖V t‖ ≤ ‖dx t‖ + β * ‖ξ t‖ := by
          rw [hVeq]
          calc
            _ ≤ ‖dx t‖ + ‖β • ξ t‖ := norm_add_le _ _
            _ = _ := by rw [norm_smul, Real.norm_of_nonneg hβ.le]
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnv
        have hsq' : ‖V t‖ ^ 2 / 2 ≤ ‖dx t‖ ^ 2 + β ^ 2 * ‖ξ t‖ ^ 2 := by
          nlinarith only [hsq, sq_nonneg (‖dx t‖ - β * ‖ξ t‖)]
        have hcF : (t + β * (α - 2)) * F t ≤ (1 + β * (α - 2)) * (t * F t) := by
          have hc := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ β * (α - 2) by positivity)
          exact (mul_le_mul_of_nonneg_right (show t + β * (α - 2) ≤
            (1 + β * (α - 2)) * t by linarith only [hc]) (hFn t)).trans_eq (by ring)
        have hξ : β ^ 2 * (t * ‖ξ t‖ ^ 2) ≤ β ^ 2 * (t ^ 2 * ‖ξ t‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg β)
          exact mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right ht1 ht0.le])
            (sq_nonneg _)
        have hWM : W t ≤ t * M t := by
          rw [hW, norm_smul, Real.norm_of_nonneg ht0.le]
          dsimp only [M]
          have hvbound : t * (‖V t‖ ^ 2 / 2) ≤ t * ‖dx t‖ ^ 2 + β ^ 2 * (t ^ 2 * ‖ξ t‖ ^ 2) := by
            have hscale := mul_le_mul_of_nonneg_left hsq' ht0.le
            nlinarith only [hscale, hξ]
          have hsum := add_le_add hcF hvbound
          nlinarith only [mul_le_mul_of_nonneg_left hsum ht0.le]
        rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
        change t⁻¹ ≤ 2 / L * M t
        rw [inv_eq_one_div, div_le_iff₀ ht0]
        have hle := mul_le_mul_of_nonneg_left ((hB t htB).le.trans hWM)
          (show 0 ≤ 2 / L by positivity)
        calc
          1 = (2 / L) * (L / 2) := by field_simp
          _ ≤ (2 / L * M t) * t := by
            convert hle using 1
            ring
    exact not_integrableOn_Ioi_inv hInv
  rw [hLzero] at hL
  have hFzero : Tendsto (fun t => t ^ 2 * F t) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    · exact Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) (hFn t)
    · filter_upwards [eventually_ge_atTop R] with t ht
      have hh := hWlow t ht
      linarith only [hh, sq_nonneg ‖t • V t‖]
  have hVzero : Tendsto (fun t => ‖t • V t‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t => ‖t • V t‖ ^ 2) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (fun t => 2 * W t) atTop (𝓝 0) by simpa using hL.const_mul 2)
      · exact Eventually.of_forall fun t => sq_nonneg _
      · filter_upwards [eventually_ge_atTop R] with t ht
        linarith only [hWlow t ht, mul_nonneg (sq_nonneg t) (hFn t)]
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have hVrate : Tendsto (fun t => t * ‖V t‖) atTop (𝓝 0) := by
    apply hVzero.congr'
    filter_upwards [eventually_ge_atTop R] with t ht
    rw [norm_smul, Real.norm_of_nonneg (hRt ht).le]
  have hdist (z : H) (hz : z ∈ minimizers f) :
      ∃ L : ℝ, Tendsto (fun t => ‖x t - z‖) atTop (𝓝 L) := by
    -- At this value of l the distance term is recovered from the kinetic term.
    let l := α - 1
    have hl : 0 < l := by dsimp [l]; linarith
    obtain ⟨L, hL⟩ := hLimit l hl.le le_rfl z hz
    have hKval (t : ℝ) : K l z t = A l t * F t + ‖v l z t‖ ^ 2 / 2 := by
      have hzero : α - l - 1 = 0 := by dsimp [l]; ring
      simp only [K, hzero, mul_zero, zero_mul, add_zero]
    have hAzero : Tendsto (fun t => A l t * F t) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFzero
      · filter_upwards [eventually_ge_atTop R] with t ht
        have hA : A l t = t * (t - β) := by dsimp [A, l]; ring
        rw [hA]
        exact mul_nonneg (mul_nonneg (hRt ht).le (sub_nonneg.mpr (hRβ.trans ht))) (hFn t)
      · filter_upwards [eventually_ge_atTop R] with t ht
        have hA : A l t = t * (t - β) := by dsimp [A, l]; ring
        rw [hA]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (sub_le_self t hβ.le) (hRt ht).le).trans_eq (by ring)) (hFn t)
    have hv2 : Tendsto (fun t => ‖v l z t‖ ^ 2) atTop (𝓝 (2 * L)) := by
      convert (hL.sub hAzero).const_mul 2 using 1
      · ext t
        rw [hKval]
        ring
      · simp
    have hvlim : Tendsto (fun t => ‖v l z t‖) atTop (𝓝 (Real.sqrt (2 * L))) := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using hv2.sqrt
    have hscaled : Tendsto (fun t => l * ‖x t - z‖) atTop (𝓝 (Real.sqrt (2 * L))) := by
      have hlo : Tendsto (fun t => ‖v l z t‖ - ‖t • V t‖) atTop (𝓝 (Real.sqrt (2 * L))) := by
        simpa using hvlim.sub hVzero
      have hhi : Tendsto (fun t => ‖v l z t‖ + ‖t • V t‖) atTop (𝓝 (Real.sqrt (2 * L))) := by
        simpa using hvlim.add hVzero
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      · exact Eventually.of_forall fun t => by
          have h := norm_add_le (l • (x t - z)) (t • V t)
          rw [norm_smul, Real.norm_of_nonneg hl.le] at h
          change ‖v l z t‖ ≤ _ at h
          linarith
      · exact Eventually.of_forall fun t => by
          have heq : l • (x t - z) = v l z t - t • V t := by dsimp [v]; abel
          calc
            l * ‖x t - z‖ = ‖l • (x t - z)‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
            _ ≤ ‖v l z t‖ + ‖t • V t‖ := heq ▸ norm_sub_le _ _
    refine ⟨Real.sqrt (2 * L) / l, ?_⟩
    convert hscaled.div_const l using 1
    ext t
    field_simp
  have hobjlim : Tendsto (fun t => f (x t)) atTop (𝓝 (sInf (range f))) := by
    have hgap : Tendsto F atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFzero
      · exact Eventually.of_forall hFn
      · filter_upwards [eventually_ge_atTop R] with t ht
        have ht1 := hR1.trans ht
        have hh : 1 ≤ t ^ 2 := by nlinarith only [ht1, sq_nonneg (t - 1)]
        simpa using mul_le_mul_of_nonneg_right hh (hFn t)
    simpa [F] using hgap.add_const (sInf (range f))
  have hcluster (z : H) (hz : ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ φ : H →L[ℝ] ℝ, Tendsto (fun n => φ (x (u n))) atTop (𝓝 (φ z))) :
      z ∈ minimizers f := by
    obtain ⟨u, hu, hw⟩ := hz
    change f z = sInf (range f)
    apply le_antisymm _ (csInf_le hbelow (mem_range_self _))
    by_contra! hgt
    let c := (sInf (range f) + f z) / 2
    let S := {w : H | f w ≤ c}
    have hc₁ : sInf (range f) < c := by dsimp [c]; linarith
    have hc₂ : c < f z := by dsimp [c]; linarith
    have hSc : Convex ℝ S := by simpa [S] using hf_conv.convex_le c
    have hSs : IsClosed S := (lowerSemicontinuous_iff_isClosed_preimage.1 hf_lsc) c
    have hSz : z ∉ S := not_le_of_gt hc₂
    obtain ⟨φ, a, hsep, hza⟩ := geometric_hahn_banach_closed_point hSc hSs hSz
    have hmem : ∀ᶠ n in atTop, x (u n) ∈ S :=
      ((hobjlim.comp hu).eventually (eventually_lt_nhds hc₁)).mono (fun n hn => hn.le)
    have hφ : ∀ᶠ n in atTop, φ (x (u n)) ≤ a :=
      hmem.mono (fun _ hn => (hsep _ hn).le)
    exact (not_le_of_gt hza) (le_of_tendsto (hw φ) hφ)
  obtain ⟨z, hz, hw⟩ := continuous_time_opial x (minimizers f) ⟨z₀, hz₀⟩ hdist hcluster
  refine ⟨⟨z, hz, ?_⟩, hFzero, hVrate⟩
  have hdual : Function.Injective (topDualPairing ℝ H).flip := by
    intro a b hab
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro φ
    exact DFunLike.congr_fun hab φ
  exact (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ H).flip hdual).2 hw

end AttouchFadiliKungurtsevHessianDamping2023
