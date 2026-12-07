import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_11
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_3

open ERealFunction
namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory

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

set_option maxHeartbeats 1400000 in
/-- Theorem 5.2 in the strict damping regime for finite-valued convex objectives. -/
theorem theorem_5_2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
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
    (∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ ∀ t ≥ T, f (x t) - sInf (range f) ≤ C / t^2) ∧
    IntegrableOn (fun t => t * (f (x t) - sInf (range f))) (Ici t₀) ∧
    IntegrableOn (fun t => t^2 * ‖ξ t‖^2) (Ici t₀) ∧
    IntegrableOn (fun t => t * ‖dx t‖^2) (Ici t₀) ∧
    (∃ C T : ℝ, 0 ≤ C ∧ t₀ ≤ T ∧ ∀ t ≥ T,
      ‖(1 / β - α / t) • x t - (1 / β) • y t - β • e t‖ ≤ C / t) := by
  obtain ⟨z, hz⟩ := hmin
  change f z = sInf (range f) at hz
  let F (t : ℝ) := f (x t) - sInf (range f)
  let q (t : ℝ) := x t - z
  let V (t : ℝ) := (1 / β - α / t) • x t - (1 / β) • y t - β • e t
  let g (t : ℝ) := e t + β • de t
  let m (t : ℝ) := t * ‖g t‖
  let l : ℝ := (α + 1) / 2
  let d : ℝ := α - l - 1
  let c : ℝ := (l - 2) / 2
  let R : ℝ := max (t₀ + 1) (max (2 * β) (β * (α - 2) / c))
  let v (t : ℝ) := l • q t + t • V t
  let A (t : ℝ) := t * (t - β * (l + 2 - α))
  let K (t : ℝ) := A t * F t + ‖v t‖ ^ 2 / 2 + (l * d) * (‖q t‖ ^ 2 / 2)
  let Qf (t : ℝ) := t * F t
  let Qξ (t : ℝ) := t ^ 2 * ‖ξ t‖ ^ 2
  let Qx (t : ℝ) := t * ‖dx t‖ ^ 2
  let D (t : ℝ) := c * Qf t + (β / 2) * Qξ t + d * Qx t
  have hFn (t : ℝ) : 0 ≤ F t := sub_nonneg.mpr (csInf_le hbelow (mem_range_self _))
  have hl : 0 < l := by dsimp [l]; linarith
  have hd : 0 < d := by dsimp [d, l]; linarith
  have hc : 0 < c := by dsimp [c, l]; linarith
  have hR : t₀ < R := by
    exact (lt_add_one t₀).trans_le (le_max_left _ _)
  have hRβ : 2 * β ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRc : β * (α - 2) / c ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hA (t : ℝ) (ht : R ≤ t) : t ^ 2 / 2 ≤ A t := by
    have ht0 := ht₀.trans (hR.trans_le ht)
    have hcoef : l + 2 - α ≤ 1 := by dsimp [d] at hd; linarith
    have hb := mul_le_mul_of_nonneg_left hcoef hβ.le
    have h := mul_le_mul_of_nonneg_left (show t / 2 ≤ t - β * (l + 2 - α) by
      linarith [hRβ.trans ht]) ht0.le
    dsimp [A]
    nlinarith only [h]
  have hKlow (t : ℝ) (ht : R ≤ t) :
      0 ≤ A t * F t ∧ 0 ≤ (l * d) * (‖q t‖ ^ 2 / 2) := by
    exact ⟨mul_nonneg ((by positivity : 0 ≤ t ^ 2 / 2).trans (hA t ht)) (hFn t),
      by positivity⟩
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
  have hAC (b : ℝ) (hb : t₀ < b) :
      AbsolutelyContinuousOnInterval v t₀ b ∧ AbsolutelyContinuousOnInterval K t₀ b := by
    have hcoord : AbsolutelyContinuousOnInterval (fun t : ℝ => 1 / β - α / t) t₀ b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      rw [uIcc_of_le hb.le]
      exact contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id
        fun t ht => (ht₀.trans_le ht.1).ne')
    have hx := (hglobal b hb).1
    have hy := (hglobal b hb).2
    have hq : AbsolutelyContinuousOnInterval q t₀ b :=
      hx.sub (contDiff_const.contDiffOn.absolutelyContinuousOnInterval)
    have hV : AbsolutelyContinuousOnInterval V t₀ b :=
      ((hcoord.smul hx).sub (hy.const_smul _)).sub ((he_local b hb).const_smul β)
    have hv : AbsolutelyContinuousOnInterval v t₀ b :=
      (hq.const_smul l).add (contDiff_id.contDiffOn.absolutelyContinuousOnInterval.smul hV)
    have hAac : AbsolutelyContinuousOnInterval A t₀ b :=
      (contDiff_id.mul (contDiff_id.sub contDiff_const)).contDiffOn.absolutelyContinuousOnInterval
    refine ⟨hv, ?_⟩
    simpa only [K, div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using
      (((hAac.mul (hchain b hb).1).add ((rate_ac_norm_sq hv).const_mul (1 / 2))).add
        (((rate_ac_norm_sq hq).const_mul (1 / 2)).const_mul (l * d)))
  have hm : IntegrableOn m (Ici t₀) := he
  have hLoc (b : ℝ) (hb : t₀ < b) :
      IntervalIntegrable Qf volume t₀ b ∧ IntervalIntegrable Qξ volume t₀ b ∧
      IntervalIntegrable Qx volume t₀ b := by
    exact ⟨(continuous_id.continuousOn.mul (hchain b hb).1.continuousOn).intervalIntegrable,
      (hξ_sq b hb).continuousOn_mul ((continuous_id.pow 2).continuousOn),
      (hdx_sq b hb).continuousOn_mul continuous_id.continuousOn⟩
  have hLocal {b : ℝ} (hb : R ≤ b) {p : ℝ → ℝ}
      (hp : IntervalIntegrable p volume t₀ b) : IntervalIntegrable p volume R b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact hp.1.mono_set (fun _ ht => ⟨hR.trans ht.1, ht.2⟩)
  have hmi (b : ℝ) (hb : R ≤ b) : IntervalIntegrable m volume R b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact hm.mono_set (fun _ ht => (hR.trans ht.1).le)
  have hmi_bound (b : ℝ) (hb : R ≤ b) : (∫ t in R..b, m t) ≤ ∫ t in Ici t₀, m t := by
    rw [intervalIntegral.integral_of_le hb]
    apply setIntegral_mono_set hm
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact mul_nonneg (ht₀.trans_le ht).le (norm_nonneg _)
    · exact Filter.Eventually.of_forall (fun _ ht => (hR.trans ht.1).le)
  have hEnergy (b : ℝ) (hb : R ≤ b) :
      K b - K R + (∫ t in R..b, D t) ≤ ∫ t in R..b, m t * ‖v t‖ := by
    rcases hb.eq_or_lt with heq | hlt
    · subst b
      simp
    have hb₀ := hR.trans hlt
    have hsub : Ioc R b ⊆ Ioc t₀ b := fun _ h => ⟨hR.trans h.1, h.2⟩
    have hμ' : volume.restrict (Ioc R b) ≤ volume.restrict (Ioc t₀ b) :=
      Measure.restrict_mono hsub le_rfl
    have hKac : AbsolutelyContinuousOnInterval K R b := (hAC b hb₀).2.mono
      (by simpa only [uIcc_of_le hb, uIcc_of_le hb₀.le] using
        (Icc_subset_Icc_left hR.le : Icc R b ⊆ Icc t₀ b))
    have hvC := (hAC b hb₀).1.continuousOn
    rw [uIcc_of_le hb₀.le] at hvC
    have hvCR : ContinuousOn v (uIcc R b) := by
      rw [uIcc_of_le hb]
      exact hvC.mono (Icc_subset_Icc_left hR.le)
    have hmvi : IntervalIntegrable (fun t => m t * ‖v t‖) volume R b := by
      simpa only [mul_comm] using (hmi b hb).continuousOn_mul hvCR.norm
    obtain ⟨Hf, Hξ, Hx⟩ := hLoc b hb₀
    have hDi := (((hLocal hb Hf).const_mul c).add ((hLocal hb Hξ).const_mul (β / 2))).add
      ((hLocal hb Hx).const_mul d)
    have hKi := hKac.intervalIntegrable_deriv
    rw [← hKac.integral_deriv_eq_sub, ← intervalIntegral.integral_add hKi hDi]
    apply intervalIntegral.integral_mono_ae_restrict hb (hKi.add hDi) hmvi
    rw [← restrict_Ioc_eq_restrict_Icc]
    have hμR := hμ'.trans (hμ b)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hμR hdx, ae_mono hμR hdy,
      ae_mono hμR hde, ae_mono hμR hsolution, ae_mono hμ' (hchain b hb₀).2] with
      t ht hxt hyt het hsys hFt
    have htR : R ≤ t := ht.1.le
    have ht0 : 0 < t := ht₀.trans (hR.trans ht.1)
    obtain ⟨hvt, hdV⟩ := rate_aux_deriv ht0 hβ hxt hyt het hsys.2.1 hsys.2.2
    have hKt := rate_energy_deriv (a := α) (l := l) ht0 (hxt.sub_const z) hvt hdV hFt
    change HasDerivAt K _ t at hKt
    rw [hKt.deriv]
    have hsubgrad : F t ≤ inner ℝ (q t) (ξ t) := by
      have hh := hsys.1 z
      change ((inner ℝ (z - x t) (ξ t) : ℝ) : EReal) +
        (f (x t) : EReal) ≤ (f z : EReal) at hh
      norm_cast at hh
      rw [show z - x t = -(x t - z) by abel, inner_neg_left] at hh
      dsimp [F, q]
      linarith
    have htβ := hRβ.trans htR
    have hgrad := mul_le_mul_of_nonneg_left hsubgrad
      (mul_nonneg hl.le (show 0 ≤ t - β by linarith))
    have hcoef : c * t ≤ (l - 2) * t - β * (α - 2) := by
      have hh := (div_le_iff₀ hc).mp (hRc.trans htR)
      dsimp [c] at hh ⊢
      nlinarith only [hh]
    have hfdis := mul_le_mul_of_nonneg_right hcoef (hFn t)
    have hξcoef : β / 2 * t ^ 2 ≤ β * t * (t - β) := by
      have h := mul_le_mul_of_nonneg_left (show t / 2 ≤ t - β by linarith)
        (mul_nonneg hβ.le ht0.le)
      nlinarith only [h]
    have hξdis := mul_le_mul_of_nonneg_right hξcoef (sq_nonneg ‖ξ t‖)
    have hp : -inner ℝ (v t) (t • g t) ≤ m t * ‖v t‖ := by
      calc
        _ ≤ ‖inner ℝ (v t) (t • g t)‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
        _ ≤ ‖v t‖ * ‖t • g t‖ := norm_inner_le_norm _ _
        _ = _ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]; dsimp [m]; ring
    dsimp [D, Qf, Qξ, Qx, d]
    dsimp only [g] at hp
    nlinarith only [hgrad, hfdis, hξdis, hp]
  have hDnonneg (t : ℝ) (ht : R ≤ t) : 0 ≤ D t := by
    have ht0 := ht₀.trans (hR.trans_le ht)
    dsimp [D, Qf, Qξ, Qx]
    exact add_nonneg
      (add_nonneg (mul_nonneg hc.le (mul_nonneg ht0.le (hFn t))) (by positivity))
      (by positivity)
  have hKn (t : ℝ) (ht : R ≤ t) : 0 ≤ K t := by
    obtain ⟨h1, h2⟩ := hKlow t ht
    dsimp only [K]
    positivity
  let c₀ := Real.sqrt (2 * K R)
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have hc₀sq : c₀ ^ 2 / 2 = K R := by
    rw [show c₀ ^ 2 = 2 * K R by
      exact Real.sq_sqrt (mul_nonneg (by norm_num) (hKn R le_rfl))]
    ring
  let M := c₀ + ∫ t in Ici t₀, m t
  have hvBound (b : ℝ) (hb : R ≤ b) : ‖v b‖ ≤ M := by
    rcases hb.eq_or_lt with heq | hlt
    · rw [← heq]
      have h := hKlow R le_rfl
      have hsq : ‖v R‖ ^ 2 ≤ c₀ ^ 2 := by
        have hh := hc₀sq
        dsimp only [K] at hh
        nlinarith only [hh, h.1, h.2]
      have hle := (sq_le_sq₀ (norm_nonneg _) hc₀).mp hsq
      exact hle.trans (le_add_of_nonneg_right (integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact mul_nonneg (ht₀.trans_le ht).le (norm_nonneg _))))
    have hC := (hAC b (hR.trans hlt)).1.continuousOn
    rw [uIcc_of_le (hR.trans hlt).le] at hC
    have hg := gronwall_lemma R b c₀ m (fun t => ‖v t‖) hc₀
      (fun t ht _ => mul_nonneg (ht₀.trans (hR.trans_le ht)).le (norm_nonneg _))
      (hmi b hb) (hC.norm.mono (Icc_subset_Icc_left hR.le)) ?_ b hb le_rfl
    · rw [abs_of_nonneg (norm_nonneg _)] at hg
      exact hg.trans (add_le_add_right (hmi_bound b hb) c₀)
    · intro t ht _
      have hh := hEnergy t ht
      have hDn := intervalIntegral.integral_nonneg (μ := volume) ht
        (fun s hs => hDnonneg s hs.1)
      have hlow := hKlow t ht
      rw [hc₀sq]
      have hkin : ‖v t‖ ^ 2 / 2 ≤ K t := by
        dsimp only [K]
        linarith only [hlow.1, hlow.2]
      linarith only [hh, hDn, hkin]
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hvBound R le_rfl)
  let B := K R + M * (∫ t in Ici t₀, m t)
  have hBound (b : ℝ) (hb : R ≤ b) : K b + (∫ t in R..b, D t) ≤ B := by
    have hh := hEnergy b hb
    rcases hb.eq_or_lt with heq | hlt
    · rw [← heq, intervalIntegral.integral_same, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg hMn (integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        exact mul_nonneg (ht₀.trans_le ht).le (norm_nonneg _))))
    have hC := (hAC b (hR.trans hlt)).1.continuousOn
    have hCv : ContinuousOn v (uIcc R b) := hC.mono (by
      simpa only [uIcc_of_le hb, uIcc_of_le (hR.trans hlt).le] using
        (Icc_subset_Icc_left hR.le : Icc R b ⊆ Icc t₀ b))
    have hInt : (∫ t in R..b, m t * ‖v t‖) ≤ M * (∫ t in Ici t₀, m t) := by
      calc
        _ ≤ ∫ t in R..b, M * m t := by
          have hmvi : IntervalIntegrable (fun t => m t * ‖v t‖) volume R b := by
            simpa only [mul_comm] using (hmi b hb).continuousOn_mul hCv.norm
          apply intervalIntegral.integral_mono_on hb hmvi ((hmi b hb).const_mul M)
          intro t ht
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_left (hvBound t ht.1)
            (mul_nonneg (ht₀.trans (hR.trans_le ht.1)).le (norm_nonneg _))
        _ = M * (∫ t in R..b, m t) := intervalIntegral.integral_const_mul M m
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmi_bound b hb) hMn
    dsimp only [B]
    linarith only [hh, hInt]
  have hB (t : ℝ) (ht : R ≤ t) : K t ≤ B := by
    have hInt := intervalIntegral.integral_nonneg (μ := volume) ht
      (fun s hs => hDnonneg s hs.1)
    linarith only [hBound t ht, hInt]
  have hBn : 0 ≤ B := (hKn R le_rfl).trans (hB R le_rfl)
  have hIntegrable {Q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
      (hQi : ∀ b, t₀ < b → IntervalIntegrable Q volume t₀ b)
      (hQn : ∀ t ≥ R, 0 ≤ Q t) (hQD : ∀ t ≥ R, a * Q t ≤ D t) :
      IntegrableOn Q (Ici t₀) := by
    have hTail : IntegrableOn Q (Ici R) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := Filter.atTop)
        (B / a) R (b := fun n : ℕ => R + n)
      · intro n
        have hn : R ≤ R + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
        exact (hLocal hn (hQi _ (hR.trans_le hn))).1
      · simpa [add_comm] using
          Filter.tendsto_atTop_add_const_right Filter.atTop R tendsto_natCast_atTop_atTop
      · filter_upwards [] with n
        have hn : R ≤ R + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
        have hb := hR.trans_le hn
        obtain ⟨Hf, Hξ, Hx⟩ := hLoc _ hb
        have hDi : IntervalIntegrable D volume R (R + (n : ℝ)) :=
          (((hLocal hn Hf).const_mul c).add ((hLocal hn Hξ).const_mul (β / 2))).add
            ((hLocal hn Hx).const_mul d)
        have hQ := hLocal hn (hQi _ hb)
        have hcomp : (∫ t in R..R + (n : ℝ), a * Q t) ≤
            ∫ t in R..R + (n : ℝ), D t :=
          intervalIntegral.integral_mono_on hn (hQ.const_mul a) hDi (fun t ht => hQD t ht.1)
        have heq : (∫ t in R..R + (n : ℝ), ‖Q t‖) =
            ∫ t in R..R + (n : ℝ), Q t := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [] with t ht
          rw [uIoc_of_le hn] at ht
          exact Real.norm_of_nonneg (hQn t ht.1.le)
        rw [heq, le_div_iff₀ ha, mul_comm, ← intervalIntegral.integral_const_mul]
        exact hcomp.trans (by linarith only [hBound _ hn, hKn _ hn])
    have hu : Ici t₀ = Icc t₀ R ∪ Ici R := by
      ext t
      constructor
      · intro ht
        exact (le_total t R).elim (fun h => Or.inl ⟨ht, h⟩) Or.inr
      · rintro (h | h)
        · exact h.1
        · exact hR.le.trans h
    rw [hu]
    exact integrableOn_union.mpr
      ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).1 (hQi R hR), hTail⟩
  have hQfn (t : ℝ) (ht : R ≤ t) : 0 ≤ Qf t :=
    mul_nonneg (ht₀.trans (hR.trans_le ht)).le (hFn t)
  have hQξn (t : ℝ) : 0 ≤ Qξ t := by dsimp [Qξ]; positivity
  have hQxn (t : ℝ) (ht : R ≤ t) : 0 ≤ Qx t := by
    have := ht₀.trans (hR.trans_le ht)
    dsimp [Qx]
    positivity
  refine ⟨⟨2 * B, R, by positivity, hR.le, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hlow := hKlow t ht
    have hmul := mul_le_mul_of_nonneg_right (hA t ht) (hFn t)
    have hpos := ht₀.trans (hR.trans_le ht)
    rw [le_div_iff₀ (sq_pos_of_pos hpos)]
    change F t * t ^ 2 ≤ _
    have h := hB t ht
    dsimp only [K] at h
    linarith only [h, hmul, hlow.2, sq_nonneg ‖v t‖]
  · apply hIntegrable hc (fun b hb => (hLoc b hb).1) hQfn
    intro t ht
    have h1 := mul_nonneg (show 0 ≤ β / 2 by positivity) (hQξn t)
    have h2 := mul_nonneg hd.le (hQxn t ht)
    dsimp only [D]
    linarith
  · apply hIntegrable (show 0 < β / 2 by positivity)
      (fun b hb => (hLoc b hb).2.1) (fun t _ => hQξn t)
    intro t ht
    have h1 := mul_nonneg hc.le (hQfn t ht)
    have h2 := mul_nonneg hd.le (hQxn t ht)
    dsimp only [D]
    linarith
  · apply hIntegrable hd (fun b hb => (hLoc b hb).2.2) hQxn
    intro t ht
    have h1 := mul_nonneg hc.le (hQfn t ht)
    have h2 := mul_nonneg (show 0 ≤ β / 2 by positivity) (hQξn t)
    dsimp only [D]
    linarith
  · let U := Real.sqrt (2 * B / (l * d))
    have hU : 0 ≤ U := Real.sqrt_nonneg _
    have hU_sq : U ^ 2 = 2 * B / (l * d) :=
      Real.sq_sqrt (by positivity)
    refine ⟨M + l * U, R, by positivity, hR.le, ?_⟩
    intro t ht
    have hlow := hKlow t ht
    have hq_le : ‖q t‖ ≤ U := by
      apply (sq_le_sq₀ (norm_nonneg _) hU).mp
      rw [hU_sq, le_div_iff₀ (mul_pos hl hd)]
      have h := hB t ht
      dsimp only [K] at h
      linarith only [h, hlow.1, sq_nonneg ‖v t‖]
    have hpos := ht₀.trans (hR.trans_le ht)
    change ‖V t‖ ≤ _
    rw [le_div_iff₀ hpos, mul_comm ‖V t‖]
    rw [← show ‖t • V t‖ = t * ‖V t‖ by rw [norm_smul, Real.norm_of_nonneg hpos.le]]
    have hv : t • V t = v t - l • q t := by dsimp [v]; abel
    rw [hv]
    calc
      _ ≤ ‖v t‖ + ‖l • q t‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_of_nonneg hl.le]
        exact add_le_add (hvBound t ht) (mul_le_mul_of_nonneg_left hq_le hl.le)

end AttouchFadiliKungurtsevHessianDamping2023
