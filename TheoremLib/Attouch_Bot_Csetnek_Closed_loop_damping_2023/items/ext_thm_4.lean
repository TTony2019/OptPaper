import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import Foundation.Differentiation.ODE
import Foundation.Convex.WeakClosed
import Foundation.SetValued.Yosida

open ERealFunction
open MeasureTheory Set Filter

private theorem perturbed_subdifferential_eq_of_same_initial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (hφ : ERealFunction.IsProper φ)
    (F : H → H) (K : NNReal) (hF : LipschitzWith K F)
    (x y : ℝ → H) (hinit : x 0 = y 0)
    (hACx : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval x 0 T)
    (hACy : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval y 0 T)
    (hx : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ v w, HasDerivAt x v t ∧ w ∈ subdifferential φ (x t) ∧ v + w + F (x t) = 0)
    (hy : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ v w, HasDerivAt y v t ∧ w ∈ subdifferential φ (y t) ∧ v + w + F (y t) = 0) :
    ∀ t, 0 ≤ t → x t = y t := by
  let D : ℝ → ℝ := fun t ↦ ‖x t - y t‖ ^ 2
  have hDac (T : ℝ) (hT : 0 < T) : AbsolutelyContinuousOnInterval D 0 T := by
    have hnorm : AbsolutelyContinuousOnInterval (fun t ↦ ‖x t - y t‖) 0 T := by
      apply squeeze_zero _ _ ((hACx T hT).sub (hACy T hT))
      · intro E
        exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      · intro E
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [dist_eq_norm, Pi.sub_apply] using
            (dist_norm_norm_le (x (E.2 i).1 - y (E.2 i).1) (x (E.2 i).2 - y (E.2 i).2))
    simpa [D, pow_two] using hnorm.mul hnorm
  have hineq : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      deriv D t ≤ (fun _ : ℝ ↦ 2 * (K : ℝ)) t * D t + (fun _ : ℝ ↦ 0) t := by
    filter_upwards [hx, hy] with t ht₁ ht₂
    obtain ⟨v, w, hv, hw, h₁⟩ := ht₁
    obtain ⟨v', w', hv', hw', h₂⟩ := ht₂
    have hvdiff : v - v' = -(w - w') - (F (x t) - F (y t)) := by
      have hv_eq : v = -(w + F (x t)) := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h₁)
      have hv'_eq : v' = -(w' + F (y t)) := eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using h₂)
      rw [hv_eq, hv'_eq]
      abel
    have hm := isMonotone_subdifferential φ hφ w hw w' hw'
    have hC := norm_inner_le_norm (𝕜 := ℝ) (F (x t) - F (y t)) (x t - y t)
    rw [Real.norm_eq_abs] at hC
    have hC' := (neg_le_neg hC).trans (neg_abs_le _)
    have hL := mul_le_mul_of_nonneg_right (hF.norm_sub_le (x t) (y t)) (norm_nonneg (x t - y t))
    change deriv (fun s ↦ ‖x s - y s‖ ^ 2) t ≤ 2 * (K : ℝ) * ‖x t - y t‖ ^ 2 + 0
    have hd : HasDerivAt (fun s ↦ ‖x s - y s‖ ^ 2)
        (2 * inner ℝ (x t - y t) (v - v')) t := by
      simpa only [Pi.sub_apply] using (hv.sub hv').norm_sq
    rw [hd.deriv, real_inner_comm (v - v') (x t - y t),
      hvdiff, inner_sub_left, inner_neg_left]
    nlinarith
  intro t ht
  have hbound := gronwall_inequality D (fun _ ↦ 2 * (K : ℝ)) (fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _) hDac (MeasureTheory.locallyIntegrable_const _)
    (MeasureTheory.locallyIntegrable_const _) hineq t ht
  have hinitD : D 0 = 0 := by simp [D, hinit]
  have hnonpos : D t ≤ 0 := by simpa [hinitD] using hbound
  have hzero : ‖x t - y t‖ = 0 := by
    change ‖x t - y t‖ ^ 2 ≤ 0 at hnonpos
    nlinarith [norm_nonneg (x t - y t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-! The monotonicity of the extended-real convex subdifferential, i.e. `0 ≤ ⟪u - v, x - y⟫`
for `u ∈ ∂φ x` and `v ∈ ∂φ y`, is supplied canonically by Foundation as
`isMonotone_subdifferential`; the subdifferential itself is Foundation's `subdifferential`,
recalled in `ext_def_1`. -/

/-- A continuous initial trace of a strong subgradient trajectory lies in the
closure of the subdifferential domain. -/
private theorem perturbed_subdifferential_initial_mem_closure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (x : ℝ → H) (hx : ContinuousWithinAt x (Set.Ici 0) 0)
    (hsub : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      (subdifferential φ (x t)).Nonempty) :
    x 0 ∈ closure {u | (subdifferential φ u).Nonempty} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hnear := hx.tendsto (Metric.ball_mem_nhds (x 0) hε)
  obtain ⟨δ, hδ, hδx⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let s := Set.Ioo (0 : ℝ) δ
  have hs : s ⊆ Set.Ioi 0 := fun _ hu ↦ hu.1
  have hne : MeasureTheory.volume s ≠ 0 := by
    dsimp [s]
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hδ).ne'
  letI : (MeasureTheory.ae (MeasureTheory.volume.restrict s)).NeBot :=
    MeasureTheory.ae_restrict_neBot.mpr hne
  have ha := hsub.filter_mono (MeasureTheory.ae_mono (MeasureTheory.Measure.restrict_mono hs le_rfl))
  have hs_ae : ∀ᵐ t ∂MeasureTheory.volume.restrict s, t ∈ s :=
    MeasureTheory.self_mem_ae_restrict measurableSet_Ioo
  obtain ⟨t, hts, ht⟩ := (hs_ae.and ha).exists
  have htd : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hts.1]
    exact hts.2
  have hxt : x t ∈ Metric.ball (x 0) ε :=
    hδx ⟨Metric.mem_ball.mpr htd, Set.mem_Ici.mpr hts.1.le⟩
  exact ⟨x t, ht, by simpa [Metric.mem_ball, dist_comm] using hxt⟩

/- Brézis (1973), Proposition 3.12. The extract omits the initial-domain
   qualification for the extended-valued formulation. The indicator of
   {0} with zero perturbation has subdifferential domain {0}. A continuous
   strong solution therefore cannot start from x₀ ≠ 0 in that example. -/
private theorem perturbed_yosida_distance_deriv_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → EReal) (hφ : ERealFunction.IsProper φ)
    (F : H → H) (K : NNReal) (hF : LipschitzWith K F)
    (x y : ℝ → H) (t μ ν : ℝ) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (a b : H)
    (ha : a ∈ subdifferential φ (x t - μ • a))
    (hb : b ∈ subdifferential φ (y t - ν • b))
    (hx : HasDerivAt x (-(a + F (x t))) t)
    (hy : HasDerivAt y (-(b + F (y t))) t) :
    deriv (fun s ↦ ‖x s - y s‖ ^ 2) t ≤
      2 * (K : ℝ) * ‖x t - y t‖ ^ 2 + 2 * (μ + ν) * (‖a‖ * ‖b‖) := by
  let d := x t - y t
  have hm := isMonotone_subdifferential φ hφ a ha b hb
  have hpoints : (x t - μ • a) - (y t - ν • b) = d - μ • a + ν • b := by
    dsimp [d]
    abel
  rw [hpoints, inner_add_right, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_sub_left a b a, inner_sub_left a b b,
    real_inner_comm b a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hm
  have hab : inner ℝ b a ≤ ‖a‖ * ‖b‖ :=
    (real_inner_le_norm b a).trans_eq (mul_comm _ _)
  have herror : -inner ℝ (a - b) d ≤ (μ + ν) * (‖a‖ * ‖b‖) := by
    nlinarith only [hm, mul_le_mul_of_nonneg_left hab (add_nonneg hμ hν),
      mul_nonneg hμ (sq_nonneg ‖a‖), mul_nonneg hν (sq_nonneg ‖b‖)]
  have hfield : -inner ℝ (F (x t) - F (y t)) d ≤ (K : ℝ) * ‖d‖ ^ 2 := by
    rw [← inner_neg_left]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg]
    simpa only [pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_right (hF.norm_sub_le (x t) (y t)) (norm_nonneg d)
  have hderiv : HasDerivAt (fun s ↦ ‖x s - y s‖ ^ 2)
      (2 * inner ℝ d (-(a + F (x t)) - -(b + F (y t)))) t := by
    simpa only [d, Pi.sub_apply] using (hx.sub hy).norm_sq
  change deriv (fun s ↦ ‖x s - y s‖ ^ 2) t ≤
    2 * (K : ℝ) * ‖d‖ ^ 2 + 2 * (μ + ν) * (‖a‖ * ‖b‖)
  rw [hderiv.deriv, real_inner_comm _ d,
    show -(a + F (x t)) - -(b + F (y t)) = -(a - b) - (F (x t) - F (y t)) by abel,
    inner_sub_left, inner_neg_left]
  linarith only [herror, hfield]

/-- Continuity and convexity bound the initial Yosida force uniformly in its parameter. -/
private theorem perturbed_yosida_initial_force_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) (x : H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (μ : ℝ) (w : H), 0 < μ →
      w ∈ subdifferential (fun u ↦ (φ u : EReal)) (x - μ • w) → ‖w‖ ≤ B := by
  obtain ⟨r, hr, hrclose⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := x)) 1 zero_lt_one
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  refine ⟨δ⁻¹, inv_nonneg.mpr hδ.le, ?_⟩
  intro μ w hμ hw
  by_cases hw0 : w = 0
  · simpa [hw0] using inv_nonneg.mpr hδ.le
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let c := δ / ‖w‖
  have hc : 0 < c := div_pos hδ hn
  have hsum : 0 < c + μ := add_pos hc hμ
  let j := x - μ • w
  let y := x + c • w
  have hy : dist y x < r := by
    rw [dist_eq_norm, show y - x = c • w by simp [y], norm_smul,
      Real.norm_eq_abs, abs_of_pos hc]
    dsimp [c]
    rw [div_mul_cancel₀ _ hn.ne']
    dsimp [δ]
    linarith
  have hval : φ y - φ x ≤ 1 := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hrclose hy :
      |φ y - φ x| < 1)).2
    exact this.le
  let a := c / (c + μ)
  let b := μ / (c + μ)
  have ha : 0 ≤ a := (div_pos hc hsum).le
  have hb : 0 ≤ b := (div_pos hμ hsum).le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self hsum.ne']
  have hcross : b * c - a * μ = 0 := by
    dsimp [a, b]
    field_simp [hsum.ne']
    ring
  have hcomb : a • j + b • y = x := by
    calc
      a • j + b • y = (a + b) • x + (b * c - a * μ) • w := by
        dsimp [j, y]
        module
      _ = x := by simp [hab, hcross]
  have hcv := hconv.2 (Set.mem_univ j) (Set.mem_univ y) ha hb hab
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
  have hsupport := (show ∀ u : H, (inner ℝ (u - j) w : EReal) + (φ j : EReal) ≤
      (φ u : EReal) from hw) y
  have hyj : y - j = (c + μ) • w := by
    dsimp [y, j]
    module
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, hyj, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hsupport
  have hac : a * (c + μ) = c := div_mul_cancel₀ _ hsum.ne'
  have hlin : c * ‖w‖ ^ 2 ≤ φ y - φ x := by
    have hmul := mul_le_mul_of_nonneg_left hsupport ha
    rw [mul_add, ← mul_assoc, hac] at hmul
    have hby : a * φ y + b * φ y = φ y := by rw [← add_mul, hab, one_mul]
    linarith only [hcv, hmul, hby]
  have hδn : c * ‖w‖ = δ := div_mul_cancel₀ _ hn.ne'
  rw [pow_two, ← mul_assoc, hδn] at hlin
  have h := (le_div_iff₀ hδ).mpr (by simpa [mul_comm] using hlin.trans hval)
  simpa only [div_eq_mul_inv, one_mul] using h

/-- Compare one autonomous regularized solution to its time translates. -/
private theorem perturbed_monotone_ode_speed_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Y F : H → H) (K : NNReal) (hF : LipschitzWith K F)
    (hmono : ∀ u v, 0 ≤ inner ℝ (Y u - Y v) (u - v))
    (z : ℝ → H) (hode : ∀ s, HasDerivAt z (-(Y (z s) + F (z s))) s)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖Y (z t) + F (z t)‖ ≤ Real.exp ((K : ℝ) * t) * ‖Y (z 0) + F (z 0)‖ := by
  let k : ℝ := K
  have hshift (h : ℝ) : ‖z (t + h) - z t‖ ≤ Real.exp (k * t) * ‖z h - z 0‖ := by
    let D : ℝ → ℝ := fun s ↦ ‖z (s + h) - z s‖ ^ 2
    let W : ℝ → ℝ := fun s ↦ Real.exp (-(2 * k) * s)
    let d (s : ℝ) := z (s + h) - z s
    let v (s : ℝ) := -(Y (z (s + h)) + F (z (s + h))) - -(Y (z s) + F (z s))
    have hD (s : ℝ) : HasDerivAt D (2 * inner ℝ (d s) (v s)) s := by
      have htranslate : HasDerivAt (fun u ↦ z (u + h))
          (-(Y (z (s + h)) + F (z (s + h)))) s := by
        simpa [Function.comp_def] using
          (hode (s + h)).scomp s ((hasDerivAt_id s).add_const h)
      simpa only [D, d, v, Pi.sub_apply] using (htranslate.sub (hode s)).norm_sq
    have hDle (s : ℝ) : 2 * inner ℝ (d s) (v s) ≤ (2 * k) * D s := by
      have hm := hmono (z (s + h)) (z s)
      have hfield : inner ℝ (-(F (z (s + h)) - F (z s))) (d s) ≤ k * D s := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [norm_neg]
        simpa [k, D, d, pow_two, mul_assoc] using
          mul_le_mul_of_nonneg_right (hF.norm_sub_le (z (s + h)) (z s)) (norm_nonneg (d s))
      have hv : v s = -(Y (z (s + h)) - Y (z s)) + -(F (z (s + h)) - F (z s)) := by
        dsimp [v]
        abel
      rw [hv, real_inner_comm _ (d s), inner_add_left, inner_neg_left]
      change 0 ≤ inner ℝ (Y (z (s + h)) - Y (z s)) (d s) at hm
      linarith only [hm, hfield]
    have hW (s : ℝ) : HasDerivAt W (-(2 * k) * W s) s := by
      simpa [W, mul_comm] using ((hasDerivAt_id s).const_mul (-(2 * k))).exp
    have hQanti : Antitone (fun s ↦ W s * D s) := by
      apply antitone_of_deriv_nonpos
        (fun s ↦ ((hW s).mul (hD s)).differentiableAt)
      intro s
      rw [((hW s).mul (hD s)).deriv]
      have hw : 0 ≤ W s := (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left (hDle s) hw]
    have hcomp := hQanti ht
    have hprod : Real.exp (2 * k * t) * W t = 1 := by
      rw [show W t = Real.exp (-(2 * k * t)) by simp [W, neg_mul],
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq := mul_le_mul_of_nonneg_left hcomp (Real.exp_pos (2 * k * t)).le
    change Real.exp (2 * k * t) * (W t * D t) ≤ Real.exp (2 * k * t) * (W 0 * D 0) at hsq
    rw [← mul_assoc, hprod, one_mul] at hsq
    have hzero : W 0 = 1 := by simp [W]
    rw [hzero, one_mul] at hsq
    have hexp : Real.exp (2 * k * t) = (Real.exp (k * t)) ^ 2 := by
      rw [show 2 * k * t = k * t + k * t by ring, Real.exp_add, pow_two]
    rw [hexp, ← mul_pow] at hsq
    exact le_of_sq_le_sq (by simpa only [D, zero_add] using hsq)
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hl := (hode t).tendsto_slope_zero.norm
  have hr := (hode 0).tendsto_slope_zero.norm.const_mul (Real.exp (k * t))
  have hle := le_of_tendsto_of_tendsto hl hr (Filter.Eventually.of_forall fun h ↦ by
    simp only [norm_smul, zero_add]
    have hh := mul_le_mul_of_nonneg_left (hshift h) (norm_nonneg (h⁻¹ : ℝ))
    simpa only [mul_left_comm ‖(h⁻¹ : ℝ)‖] using hh)
  simpa only [k, norm_neg] using hle

/-- The Bochner primitive of an integrable Hilbert-valued function has the
given derivative almost everywhere. -/
private theorem perturbed_bochner_primitive_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {v : ℝ → H} (hv : Integrable v volume) :
    ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, v u) (v t) t := by
  have hinterval (a b : ℝ) : IntervalIntegrable v volume a b := hv.intervalIntegrable
  have hinter (a b : ℝ) : ∫ u in Icc a b, v u = ∫ u in Ioc a b, v u :=
    integral_Icc_eq_integral_Ioc
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_average
    hv.locallyIntegrable] with t ht
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine (tendsto_congr' ?_).mpr (ht.comp t.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≤ t := (show s < t from hs).le
    rw [slope, vsub_eq_sub, intervalIntegral.integral_interval_sub_left (hinterval 0 s)
      (hinterval 0 t), intervalIntegral.integral_of_ge hst,
      show s - t = -(t - s) by ring, inv_neg, neg_smul_neg]
    simp [average, hinter, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  · refine (tendsto_congr' ?_).mpr (ht.comp t.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : t ≤ s := (show t < s from hs).le
    rw [slope, vsub_eq_sub, intervalIntegral.integral_interval_sub_left (hinterval 0 s)
      (hinterval 0 t), intervalIntegral.integral_of_le hts]
    simp [average, hinter, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hts)]

/-- Recover a time derivative for a limit of paths by weak compactness of
their uniformly bounded velocities in the Hilbert space of square-integrable functions. -/
private theorem perturbed_limit_ae_differentiable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (z v : ℕ → ℝ → H) (x : ℝ → H) (T B : ℝ) (hT : 0 < T) (hB : 0 ≤ B)
    (hv : ∀ n, Continuous (v n))
    (hderiv : ∀ n t, HasDerivAt (z n) (v n t) t)
    (hbound : ∀ n t, t ∈ Icc 0 T → ‖v n t‖ ≤ B)
    (hlim : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ z n t) atTop (nhds (x t))) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 T → DifferentiableAt ℝ x t := by
  let ρ := volume.restrict (Icc (0 : ℝ) T)
  letI : IsFiniteMeasure ρ :=
    ⟨by simp [ρ, Real.volume_Icc]⟩
  let E := Lp H 2 ρ
  have ha (n : ℕ) : ∀ᵐ t ∂ρ, ‖v n t‖ ≤ B := by
    have hh : ∀ᵐ t ∂ρ, t ∈ Icc 0 T := self_mem_ae_restrict measurableSet_Icc
    exact hh.mono fun t ht ↦ hbound n t ht
  have hvLp (n : ℕ) : MemLp (v n) 2 ρ :=
    MemLp.of_bound (hv n).aestronglyMeasurable B (ha n)
  let u (n : ℕ) : E := (hvLp n).toLp (v n)
  let R : ℝ := measureUnivNNReal ρ ^ ((2 : ENNReal).toReal)⁻¹ * B
  have hu (n : ℕ) : u n ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Lp.norm_le_of_ae_bound hB (by
      filter_upwards [(hvLp n).coeFn_toLp, ha n] with t htu htb
      simpa only [u, htu] using htb)
  obtain ⟨w, -, σ, hσ, hw⟩ :=
    exists_subsequence_tendsto_weakly_mem_of_bounded_isClosed_convex
      Metric.isBounded_closedBall Metric.isClosed_closedBall (convex_closedBall (0 : E) R) u hu
  have hwi : Integrable (fun t ↦ w t) ρ := (Lp.memLp w).integrable (by norm_num)
  let W : ℝ → H := (Icc (0 : ℝ) T).indicator w
  have hWi : Integrable W volume := (integrable_indicator_iff measurableSet_Icc).mpr hwi
  have hprim (t : ℝ) (ht : t ∈ Icc 0 T) : x t = x 0 + ∫ s in (0 : ℝ)..t, W s := by
    have hρt : ρ.restrict (Icc 0 t) = volume.restrict (Icc 0 t) := by
      dsimp [ρ]
      rw [Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr
        (Icc_subset_Icc_right ht.2)]
    have hpair (p : E) (q : H) (hp : Integrable (fun s ↦ p s) ρ)
        (hψ : MemLp ((Icc (0 : ℝ) t).indicator fun _ ↦ q) 2 ρ) :
        inner ℝ p (hψ.toLp _) =
          inner ℝ (∫ s in Icc 0 t, p s) q := by
      let ψ : ℝ → H := (Icc (0 : ℝ) t).indicator fun _ ↦ q
      change inner ℝ p (hψ.toLp ψ) = _
      rw [L2.inner_def]
      have hcongr : ∫ s, inner ℝ (p s) ((hψ.toLp ψ) s) ∂ρ =
          ∫ s in Icc 0 t, inner ℝ (p s) q ∂ρ := by
        rw [← integral_indicator (measurableSet_Icc (a := (0 : ℝ)) (b := t))]
        apply integral_congr_ae
        filter_upwards [hψ.coeFn_toLp] with s hs
        rw [hs]
        by_cases hs' : s ∈ Icc (0 : ℝ) t <;> simp [hs']
      rw [hcongr, hρt]
      have hint : Integrable (fun s ↦ p s) (volume.restrict (Icc 0 t)) :=
        hρt ▸ hp.mono_measure (Measure.restrict_le_self)
      simpa only [real_inner_comm q] using (innerSL ℝ q).integral_comp_comm hint
    have hxpair (q : H) : inner ℝ (x t - x 0) q = inner ℝ (∫ s in (0 : ℝ)..t, W s) q := by
      let ψ : ℝ → H := (Icc (0 : ℝ) t).indicator fun _ ↦ q
      have hψ : MemLp ψ 2 ρ := (memLp_const q).indicator measurableSet_Icc
      let Q := hψ.toLp ψ
      have htest := (weakSpace_continuous_inner_right Q).continuousAt.tendsto.comp hw
      have htest' : Tendsto (fun n ↦ inner ℝ (u (σ n)) Q) atTop (nhds (inner ℝ w Q)) := htest
      have huI (n : ℕ) : Integrable (fun s ↦ u n s) ρ :=
        (Lp.memLp (u n)).integrable (by norm_num)
      have hint (n : ℕ) : (∫ s in Icc 0 t, u n s) = z n t - z n 0 := by
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv n r)
          ((hv n).intervalIntegrable 0 t), intervalIntegral.integral_of_le ht.1,
          ← integral_Icc_eq_integral_Ioc]
        apply integral_congr_ae
        rw [← hρt]
        exact (hvLp n).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
      have hent : ∫ s in Icc 0 t, w s = ∫ s in (0 : ℝ)..t, W s := by
        rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        exact (indicator_of_mem (Icc_subset_Icc_right ht.2 hs) w).symm
      have htest'' : Tendsto (fun n ↦ inner ℝ (z (σ n) t - z (σ n) 0) q)
          atTop (nhds (inner ℝ (∫ s in (0 : ℝ)..t, W s) q)) := by
        change Tendsto (fun n ↦ inner ℝ (u (σ n)) (hψ.toLp ψ)) atTop
          (nhds (inner ℝ w (hψ.toLp ψ))) at htest'
        rw [hpair w q hwi hψ, hent] at htest'
        exact htest'.congr fun n ↦ by rw [hpair (u (σ n)) q (huI _) hψ, hint]
      have hc : Continuous (fun y : H ↦ inner ℝ y q) := continuous_id.inner continuous_const
      exact tendsto_nhds_unique
        (hc.continuousAt.tendsto.comp
          (((hlim t ht).sub (hlim 0 ⟨le_rfl, hT.le⟩)).comp hσ.tendsto_atTop)) htest''
    have heq : x t - x 0 = ∫ s in (0 : ℝ)..t, W s := by
      let d := x t - x 0 - ∫ s in (0 : ℝ)..t, W s
      have hd : inner ℝ d d = 0 := by
        change inner ℝ (x t - x 0 - ∫ s in (0 : ℝ)..t, W s) d = 0
        rw [inner_sub_left, hxpair, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)
    exact sub_eq_iff_eq_add'.mp heq
  filter_upwards [perturbed_bochner_primitive_hasDerivAt hWi] with t ht hti
  have hd := ht.const_add (x 0)
  apply (hd.congr_of_eventuallyEq ?_).differentiableAt
  exact Filter.mem_of_superset (Ioo_mem_nhds hti.1 hti.2)
    (fun s hs ↦ hprim s ⟨hs.1.le, hs.2.le⟩)

set_option maxHeartbeats 600000 in
theorem lipschitz_perturbed_subdifferential_well_posed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (F : H → H) (x0 : H)
    (hφ_convex : Convex ℝ (ERealFunction.epigraph (fun x => (φ x : EReal))))
    (hφ_cont : Continuous φ)
    (K : NNReal) (hF : LipschitzWith K F) :
    ∃! x : Set.Ici (0 : ℝ) → H,
      x ⟨0, Set.mem_Ici.mpr le_rfl⟩ = x0 ∧
      (∀ T : ℝ, 0 < T →
        AbsolutelyContinuousOnInterval (fun s : ℝ => x ⟨max s 0, by simp⟩) 0 T) ∧
      ∃ v : ℝ → H,
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
          HasDerivAt (fun s : ℝ => x ⟨max s 0, by simp⟩) (v t) t ∧
            ∃ w ∈ subdifferential (fun x => (φ x : EReal)) (x ⟨max t 0, by simp⟩),
              v t + w + F (x ⟨max t 0, by simp⟩) = 0 := by
  let extend (x : Set.Ici (0 : ℝ) → H) (t : ℝ) : H := x ⟨max t 0, by simp⟩
  let P (x : Set.Ici (0 : ℝ) → H) : Prop :=
    x ⟨0, Set.mem_Ici.mpr le_rfl⟩ = x0 ∧
      (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval (extend x) 0 T) ∧
      ∃ v : ℝ → H,
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
          HasDerivAt (extend x) (v t) t ∧
            ∃ w ∈ subdifferential (fun u ↦ (φ u : EReal)) (extend x t),
              v t + w + F (extend x t) = 0
  change ∃! x, P x
  have hexists : ∃ x, P x := by
    let Φ : H → Set.Ioi (⊥ : EReal) :=
      fun u ↦ ⟨(φ u : EReal), bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)⟩
    have hproper : ERealFunction.IsProper (fun u ↦ (φ u : EReal)) :=
      ⟨fun u ↦ EReal.coe_ne_bot _, ⟨x0, EReal.coe_lt_top _⟩⟩
    have hΓ : Φ ∈ Γ₀(H) := by
      apply mem_gammaZero_iff.mpr
      refine ⟨(continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous, ?_⟩
      refine ⟨⟨x0, EReal.coe_lt_top _⟩, fun _ h ↦ h, ?_⟩
      intro a _ b _ c hc₀ hc₁
      exact isConvex_of_convex_epigraph hproper hφ_convex hc₀.le hc₁.le
    let A : SetValuedOperator H H := fun u ↦ subdifferential (fun y ↦ (φ y : EReal)) u
    have hA : A.IsMaximalMonotone := subdifferential_isMaximalMonotone_of_mem_gammaZero hΓ
    let μ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hμ (n : ℕ) : 0 < μ n := by dsimp [μ]; positivity
    let Y : ℕ → H → H := fun n ↦ A.yosidaRegularization hA (μ n) (hμ n)
    have hreg (n : ℕ) := A.yosidaRegularization_properties hA (μ n) (hμ n)
    have happrox (n : ℕ) : ∃ z : ℝ → H, z 0 = x0 ∧
        (∀ t, HasDerivAt z (-(Y n (z t) + F (z t))) t) ∧
        ∀ t, Y n (z t) ∈ A (z t - μ n • Y n (z t)) := by
      have hnonneg : 0 ≤ 1 / μ n := by positivity
      have hLip : LipschitzWith ⟨1 / μ n, hnonneg⟩ (Y n) := by
        apply LipschitzWith.of_dist_le_mul
        intro a b
        change dist (Y n a) (Y n b) ≤ (1 / μ n) * dist a b
        simpa [dist_eq_norm] using (hreg n).2.1 b a
      have hfield := (hLip.add hF).neg
      obtain ⟨z, hz, hode⟩ :=
        exists_global_solution_of_lipschitz (fun u ↦ -(Y n u + F u)) hfield x0
      exact ⟨z, hz, hode, fun t ↦ (hreg n).2.2.1 (z t)⟩
    choose z hz₀ hz_ode hz_graph using happrox
    have hconv : ConvexOn ℝ Set.univ φ := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      have hx : (x, φ x) ∈ ERealFunction.epigraph (fun u ↦ (φ u : EReal)) := by
        change (φ x : EReal) ≤ (φ x : EReal)
        exact le_rfl
      have hy : (y, φ y) ∈ ERealFunction.epigraph (fun u ↦ (φ u : EReal)) := by
        change (φ y : EReal) ≤ (φ y : EReal)
        exact le_rfl
      have hh := hφ_convex hx hy ha hb hab
      exact EReal.coe_le_coe_iff.mp hh
    obtain ⟨B, hB, hBforce⟩ := perturbed_yosida_initial_force_bound φ hconv hφ_cont x0
    have hY₀ (n : ℕ) : ‖Y n x0‖ ≤ B :=
      hBforce (μ n) (Y n x0) (hμ n) ((hreg n).2.2.1 x0)
    have hspeed (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
        ‖Y n (z n t) + F (z n t)‖ ≤ Real.exp ((K : ℝ) * t) * (B + ‖F x0‖) := by
      have hmono (u v : H) : 0 ≤ inner ℝ (Y n u - Y n v) (u - v) :=
        (mul_nonneg (hμ n).le (sq_nonneg _)).trans ((hreg n).1 v u)
      refine (perturbed_monotone_ode_speed_le (Y n) F K hF hmono
        (z n) (hz_ode n) t ht).trans ?_
      rw [hz₀ n]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add_left (hY₀ n) _)) (Real.exp_pos _).le
    have hcomparison (n m : ℕ) (t : ℝ) :
        deriv (fun s ↦ ‖z n s - z m s‖ ^ 2) t ≤
          2 * (K : ℝ) * ‖z n t - z m t‖ ^ 2 +
            2 * (μ n + μ m) * (‖Y n (z n t)‖ * ‖Y m (z m t)‖) :=
      perturbed_yosida_distance_deriv_le _ hproper F K hF (z n) (z m) t
        (μ n) (μ m) (hμ n).le (hμ m).le _ _ (hz_graph n t) (hz_graph m t)
        (hz_ode n t) (hz_ode m t)
    let C (T : ℝ) := Real.exp ((K : ℝ) * T) * (B + ‖F x0‖)
    have hC (T : ℝ) : 0 ≤ C T := by dsimp [C]; positivity
    have hspeedT (n : ℕ) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
        ‖Y n (z n t) + F (z n t)‖ ≤ C T := by
      apply (hspeed n t ht).trans
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT K.coe_nonneg)) (by positivity)
    have hmove (n : ℕ) (s t T : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
        ‖z n t - z n s‖ ≤ C T * (t - s) := by
      apply norm_image_sub_le_of_norm_deriv_le_segment'
        (fun r _ ↦ (hz_ode n r).hasDerivWithinAt) _ t ⟨hst, le_rfl⟩
      intro r hr
      rw [norm_neg]
      exact hspeedT n (hs.trans hr.1) (hr.2.le.trans htT)
    let M (T : ℝ) := C T + ‖F x0‖ + (K : ℝ) * C T * T
    have hM (T : ℝ) (hT : 0 ≤ T) : 0 ≤ M T := by dsimp [M]; positivity
    have hforce (n : ℕ) (t T : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
        ‖Y n (z n t)‖ ≤ M T := by
      have hf := hF.norm_sub_le (z n t) x0
      have hm := hmove n 0 t T le_rfl ht htT
      rw [hz₀ n, sub_zero] at hm
      have hb := hf.trans (mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_left htT (hC T))) K.coe_nonneg)
      have htri₁ := norm_sub_le_norm_sub_add_norm_sub
        (Y n (z n t) + F (z n t)) (0 : H) (F (z n t))
      rw [sub_zero, add_sub_cancel_right, zero_sub, norm_neg] at htri₁
      have htri₂ := norm_sub_le_norm_sub_add_norm_sub (F (z n t)) (F x0) (0 : H)
      rw [sub_zero, sub_zero] at htri₂
      dsimp [M]
      linarith only [htri₁, htri₂, hb, hspeedT n ht htT]
    have hsq (n m : ℕ) (t T : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
        ‖z n t - z m t‖ ^ 2 ≤
          Real.exp (2 * (K : ℝ) * t) * (2 * (μ n + μ m) * (M T * M T)) * t := by
      let D : ℝ → ℝ := fun s ↦ ‖z n s - z m s‖ ^ 2
      let W : ℝ → ℝ := fun s ↦ Real.exp (-(2 * (K : ℝ)) * s)
      let A := 2 * (μ n + μ m) * (M T * M T)
      have hA : 0 ≤ A :=
        mul_nonneg (by positivity) (mul_nonneg (hM T (ht.trans htT)) (hM T (ht.trans htT)))
      have hD : Differentiable ℝ D := fun s ↦
        ((hz_ode n s).sub (hz_ode m s)).norm_sq.differentiableAt
      have hW (s : ℝ) : HasDerivAt W (-(2 * (K : ℝ)) * W s) s := by
        simpa [W, mul_comm] using
          ((hasDerivAt_id s).const_mul (-(2 * (K : ℝ)))).exp
      have hQ (s : ℝ) : HasDerivAt (fun r ↦ W r * D r - A * r)
          (-(2 * (K : ℝ)) * W s * D s + W s * deriv D s - A) s := by
        simpa using ((hW s).mul (hD s).hasDerivAt).sub ((hasDerivAt_id s).const_mul A)
      have hanti : AntitoneOn (fun s ↦ W s * D s - A * s) (Set.Icc 0 t) := by
        have hdiff : Differentiable ℝ (fun s ↦ W s * D s - A * s) :=
          fun s ↦ (hQ s).differentiableAt
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuous.continuousOn
          hdiff.differentiableOn
        intro s hs
        have hs' := interior_subset hs
        have hsT := hs'.2.trans htT
        have hprod := mul_le_mul (hforce n s T hs'.1 hsT) (hforce m s T hs'.1 hsT)
          (norm_nonneg _) (hM T (ht.trans htT))
        have hder := (hcomparison n m s).trans (add_le_add_right
          (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * (μ n + μ m))) _)
        have hWle : W s ≤ 1 := by
          dsimp [W]
          rw [← Real.exp_zero, Real.exp_le_exp]
          exact mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity : 0 ≤ 2 * (K : ℝ))) hs'.1
        have hWpos : 0 ≤ W s := (Real.exp_pos _).le
        rw [(hQ s).deriv]
        linarith only [mul_le_mul_of_nonneg_left hder hWpos,
          mul_le_mul_of_nonneg_right hWle hA]
      have hweighted := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      have hD₀ : D 0 = 0 := by simp [D, hz₀]
      have hle : W t * D t ≤ A * t := by simpa [hD₀, sub_nonpos] using hweighted
      have hprod : Real.exp (2 * (K : ℝ) * t) * W t = 1 := by
        rw [show W t = Real.exp (-(2 * (K : ℝ) * t)) by simp [W, neg_mul],
          ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hle' := mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * (K : ℝ) * t)).le
      rwa [← mul_assoc, hprod, one_mul, ← mul_assoc] at hle'
    have hμanti : Antitone μ := by
      intro n m hnm
      apply inv_anti₀ (by positivity : 0 < (n : ℝ) + 1)
      exact add_le_add_left (Nat.cast_le.mpr hnm) 1
    have hμlim : Filter.Tendsto μ Filter.atTop (nhds 0) := by
      apply tendsto_inv_atTop_zero.comp
      exact Filter.tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    let R (T : ℝ) := Real.exp (2 * (K : ℝ) * T) * (4 * (M T * M T)) * T
    have hR (T : ℝ) (hT : 0 ≤ T) : 0 ≤ R T :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by norm_num) (mul_nonneg (hM T hT) (hM T hT)))) hT
    have hdist (n m N : ℕ) (hn : N ≤ n) (hm : N ≤ m) (t T : ℝ)
        (ht : 0 ≤ t) (htT : t ≤ T) :
        dist (z n t) (z m t) ≤ Real.sqrt (R T * μ N) := by
      have hT := ht.trans htT
      have hexp := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htT (by positivity : 0 ≤ 2 * (K : ℝ)))
      have hμsum : 2 * (μ n + μ m) ≤ 4 * μ N := by
        linarith [hμanti hn, hμanti hm]
      have hprod := mul_le_mul
        (mul_le_mul hexp
          (mul_le_mul_of_nonneg_right hμsum (mul_nonneg (hM T hT) (hM T hT)))
          (by positivity : 0 ≤ 2 * (μ n + μ m) * (M T * M T)) (Real.exp_pos _).le)
        htT ht (by positivity : 0 ≤ Real.exp (2 * (K : ℝ) * T) * (4 * μ N * (M T * M T)))
      have hh := (hsq n m t T ht htT).trans hprod
      have heq : Real.exp (2 * (K : ℝ) * T) * (4 * μ N * (M T * M T)) * T =
          R T * μ N := by dsimp [R]; ring
      rw [heq] at hh
      rw [dist_eq_norm]
      exact le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt
        (mul_nonneg (hR T hT) (hμ N).le)).symm) (Real.sqrt_nonneg _)
    have hboundlim (T : ℝ) : Filter.Tendsto (fun N ↦ Real.sqrt (R T * μ N))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp (hμlim.const_mul (R T))
    have hlimit (t : Set.Ici (0 : ℝ)) :
        ∃ x : H, Filter.Tendsto (fun n ↦ z n t) Filter.atTop (nhds x) :=
      cauchySeq_tendsto_of_complete
        (cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm ↦
          hdist n m N hn hm t t t.property le_rfl) (hboundlim t))
    choose x hx using hlimit
    have hx₀ : x ⟨0, Set.mem_Ici.mpr le_rfl⟩ = x0 :=
      tendsto_nhds_unique (hx _) (tendsto_const_nhds.congr fun n ↦ (hz₀ n).symm)
    have hxlim (t : ℝ) (ht : 0 ≤ t) :
        Filter.Tendsto (fun n ↦ z n t) Filter.atTop (nhds (extend x t)) := by
      simpa [extend, max_eq_left ht] using hx ⟨t, ht⟩
    have huniform (T : ℝ) : TendstoUniformlyOn z (extend x) Filter.atTop (Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hboundlim T).eventually (gt_mem_nhds hε))
      filter_upwards [Filter.eventually_ge_atTop N] with n hn t ht
      have hle : dist (extend x t) (z n t) ≤ Real.sqrt (R T * μ N) :=
        le_of_tendsto ((hxlim t ht.1).dist tendsto_const_nhds)
          ((Filter.eventually_ge_atTop N).mono fun m hm ↦ hdist m n N hm hn t T ht.1 ht.2)
      exact hle.trans_lt (hN N le_rfl)
    have hxLip (T : ℝ) : LipschitzOnWith ⟨C T, hC T⟩ (extend x) (Icc 0 T) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      have hle {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
          dist (extend x t) (extend x s) ≤ C T * dist t s := by
        apply le_of_tendsto ((hxlim t (hs.trans hst)).dist (hxlim s hs))
        exact Filter.Eventually.of_forall fun n ↦ by
          rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
          exact hmove n s t T hs hst htT
      change dist (extend x s) (extend x t) ≤ C T * dist s t
      rcases le_total s t with hst | hts
      · rw [dist_comm (extend x s), dist_comm s t]
        exact hle hs.1 hst ht.2
      · exact hle ht.1 hts hs.2
    refine ⟨x, hx₀, fun T hT ↦ ?_, deriv (extend x), ?_⟩
    · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨C T, hC T⟩)
      simpa only [uIcc_of_le hT.le] using hxLip T
    · let V (n : ℕ) (t : ℝ) := -(Y n (z n t) + F (z n t))
      have hzcont (n : ℕ) : Continuous (z n) :=
        continuous_iff_continuousAt.mpr fun t ↦ (hz_ode n t).continuousAt
      have hVcont (n : ℕ) : Continuous (V n) := by
        have hLip : LipschitzWith ⟨1 / μ n, by positivity⟩ (Y n) :=
          LipschitzWith.of_dist_le_mul fun a b ↦ by
            simpa [dist_eq_norm] using (hreg n).2.1 b a
        exact ((hLip.continuous.comp (hzcont n)).add (hF.continuous.comp (hzcont n))).neg
      have hd (T : ℝ) (hT : 0 < T) :
          ∀ᵐ t ∂volume, t ∈ Ioo 0 T → DifferentiableAt ℝ (extend x) t :=
        perturbed_limit_ae_differentiable z V (extend x) T (C T) hT (hC T) hVcont hz_ode
          (fun n t ht ↦ by simpa only [V, norm_neg] using hspeedT n ht.1 ht.2)
          (fun _ ht ↦ (huniform T).tendsto_at ht)
      have hdiff : ∀ᵐ t ∂volume, 0 < t → DifferentiableAt ℝ (extend x) t := by
        have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ∈ Ioo 0 ((n : ℝ) + 1) →
            DifferentiableAt ℝ (extend x) t := ae_all_iff.mpr fun n ↦ hd _ (by positivity)
        filter_upwards [hall] with t ht ht₀
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact ht n ⟨ht₀, hn.trans (lt_add_one _)⟩
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hdiff] with t hdt ht
      have ht₀ : 0 < t := ht
      have hv := (hdt ht₀).hasDerivAt
      let p := extend x t
      let a := -deriv (extend x) t - F p
      refine ⟨hv, a, ?_, by dsimp [a, p]; abel⟩
      have hrelated (y w : H) (hw : w ∈ A y) : 0 ≤ inner ℝ (a - w) (p - y) := by
        let T := t + 1
        have hT : 0 < T := by dsimp [T]; positivity
        have htT : t < T := lt_add_one _
        let xT (s : ℝ) := extend x (min T (max s 0))
        have hxT_eq (s : ℝ) (hs : s ∈ Icc 0 T) : xT s = extend x s := by
          simp [xT, max_eq_left hs.1, min_eq_right hs.2]
        have hxT_cont : Continuous xT := by
          apply (hxLip T).continuousOn.comp_continuous
            (continuous_const.min (continuous_id.max continuous_const))
          intro s
          exact ⟨le_min hT.le (le_max_right _ _), min_le_left _ _⟩
        let g (s : ℝ) := 2 * inner ℝ (F (xT s) + w) (xT s - y)
        let gₙ (n : ℕ) (s : ℝ) := 2 * inner ℝ (F (z n s) + w) (z n s - y)
        have hg : Continuous g := (((hF.continuous.comp hxT_cont).add_const w).inner
          (hxT_cont.sub continuous_const)).const_mul 2
        have hgₙ (n : ℕ) : Continuous (gₙ n) := (((hF.continuous.comp (hzcont n)).add_const w).inner
          ((hzcont n).sub continuous_const)).const_mul 2
        have hG (s : ℝ) : HasDerivAt (fun r ↦ ∫ q in 0..r, g q) (g s) s :=
          intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 s)
            hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
        have hGₙ (n : ℕ) (s : ℝ) : HasDerivAt (fun r ↦ ∫ q in 0..r, gₙ n q) (gₙ n s) s :=
          intervalIntegral.integral_hasDerivAt_right ((hgₙ n).intervalIntegrable 0 s)
            (hgₙ n).aestronglyMeasurable.stronglyMeasurableAtFilter (hgₙ n).continuousAt
        let err (n : ℕ) := 2 * (μ n * ((M T + ‖w‖) * M T))
        let Qₙ (n : ℕ) (s : ℝ) := ‖z n s - y‖ ^ 2 + (∫ q in 0..s, gₙ n q) - err n * s
        have hQₙ (n : ℕ) : AntitoneOn (Qₙ n) (Icc 0 T) := by
          have hder (s : ℝ) : HasDerivAt (Qₙ n)
              (2 * inner ℝ (z n s - y) (V n s) + gₙ n s - err n) s := by
            simpa only [Qₙ, mul_one] using (((hz_ode n s).sub_const y).norm_sq.add
              (hGₙ n s)).sub ((hasDerivAt_id s).const_mul (err n))
          have hD : Differentiable ℝ (Qₙ n) := fun s ↦ (hder s).differentiableAt
          apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hD.continuous.continuousOn
            hD.differentiableOn
          intro s hs
          have hs' : s ∈ Icc 0 T := interior_subset hs
          let b := Y n (z n s)
          let d := z n s - y
          have hm := hA.1 b (hz_graph n s) w hw
          rw [show z n s - μ n • b - y = d - μ n • b by dsimp [d]; abel,
            inner_sub_right, real_inner_smul_right] at hm
          have hb : ‖b‖ ≤ M T := hforce n s T hs'.1 hs'.2
          have hnorm : ‖b - w‖ ≤ M T + ‖w‖ := by
            simpa only [sub_eq_add_neg, norm_neg] using
              (norm_add_le b (-w)).trans (add_le_add_left hb ‖-w‖)
          have hlow : -((M T + ‖w‖) * M T) ≤ inner ℝ (b - w) b := by
            have hh := real_inner_le_norm (-(b - w)) b
            rw [inner_neg_left, norm_neg] at hh
            linarith only [hh, mul_le_mul hnorm hb (norm_nonneg _) (by positivity : 0 ≤ M T + ‖w‖)]
          rw [(hder s).deriv]
          have heq : V n s = -(b + F (z n s)) := rfl
          rw [heq, real_inner_comm _ d]
          simp only [gₙ, err, inner_neg_left, inner_add_left]
          change _ ≤ 0
          rw [inner_sub_left] at hm
          linarith only [hm, mul_le_mul_of_nonneg_left hlow (hμ n).le]
        let Q (s : ℝ) := ‖extend x s - y‖ ^ 2 + ∫ q in 0..s, g q
        have hposition (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
            ‖z n s - x0‖ ≤ C T * T := by
          have hh := hmove n 0 s T le_rfl hs.1 hs.2
          rw [hz₀ n, sub_zero] at hh
          exact hh.trans (mul_le_mul_of_nonneg_left hs.2 (hC T))
        have hbound (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
            ‖gₙ n s‖ ≤ 2 * ((‖F x0 + w‖ + (K : ℝ) * (C T * T)) *
              (‖x0 - y‖ + C T * T)) := by
          have hFdist := (hF.norm_sub_le (z n s) x0).trans
            (mul_le_mul_of_nonneg_left (hposition n s hs) K.coe_nonneg)
          have hf := norm_sub_le_norm_sub_add_norm_sub (F (z n s) + w) (F x0 + w) (0 : H)
          rw [sub_zero, sub_zero, add_sub_add_right_eq_sub] at hf
          have hx := norm_sub_le_norm_sub_add_norm_sub (z n s) x0 y
          have hh := norm_inner_le_norm (𝕜 := ℝ) (F (z n s) + w) (z n s - y)
          have hFbound : ‖F (z n s) + w‖ ≤ ‖F x0 + w‖ + (K : ℝ) * (C T * T) := by
            linarith only [hf, hFdist]
          have hxbound : ‖z n s - y‖ ≤ ‖x0 - y‖ + C T * T := by
            linarith only [hx, hposition n s hs]
          rw [show gₙ n s = 2 * inner ℝ (F (z n s) + w) (z n s - y) by rfl, norm_mul]
          norm_num
          simpa only [Real.norm_eq_abs] using
            hh.trans (mul_le_mul hFbound hxbound (norm_nonneg _) (by positivity))
        have hInt (s : ℝ) (hs : s ∈ Icc 0 T) :
            Tendsto (fun n ↦ ∫ q in 0..s, gₙ n q) atTop (nhds (∫ q in 0..s, g q)) := by
          simp only [intervalIntegral.integral_of_le hs.1]
          apply tendsto_integral_of_dominated_convergence
            (fun _ ↦ 2 * ((‖F x0 + w‖ + (K : ℝ) * (C T * T)) * (‖x0 - y‖ + C T * T)))
          · exact fun n ↦ (hgₙ n).aestronglyMeasurable
          · exact integrable_const _
          · intro n
            rw [ae_restrict_iff' measurableSet_Ioc]
            exact Eventually.of_forall fun r hr ↦ hbound n r ⟨hr.1.le, hr.2.trans hs.2⟩
          · rw [ae_restrict_iff' measurableSet_Ioc]
            refine Eventually.of_forall fun r hr ↦ ?_
            have hrT : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
            have hlim := hxlim r hrT.1
            have hc : Continuous (fun u : H ↦ 2 * inner ℝ (F u + w) (u - y)) :=
              ((hF.continuous.add_const w).inner (continuous_id.sub continuous_const)).const_mul 2
            simpa only [g, gₙ, hxT_eq r hrT] using hc.continuousAt.tendsto.comp hlim
        have hQlim (s : ℝ) (hs : s ∈ Icc 0 T) :
            Tendsto (fun n ↦ Qₙ n s) atTop (nhds (Q s)) := by
          have herr := ((hμlim.mul_const ((M T + ‖w‖) * M T)).const_mul 2).mul_const s
          have hnorm := ((hxlim s hs.1).sub_const y).norm.pow 2
          simpa only [Q, Qₙ, err, zero_mul, mul_zero, sub_zero] using
            (hnorm.add (hInt s hs)).sub herr
        have hQ : AntitoneOn Q (Icc 0 T) := fun s hs r hr hsr ↦
          le_of_tendsto_of_tendsto (hQlim r hr) (hQlim s hs)
            (Eventually.of_forall fun n ↦ hQₙ n hs hr hsr)
        have hQder : HasDerivAt Q (2 * inner ℝ (p - y) (deriv (extend x) t) + g t) t :=
          ((hv.sub_const y).norm_sq).add (hG t)
        have hnonpos := hQ.derivWithin_nonpos (x := t)
        rw [hQder.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds ht₀ htT))] at hnonpos
        rw [show g t = 2 * inner ℝ (F p + w) (p - y) by
          simp only [g, p, hxT_eq t ⟨ht₀.le, htT.le⟩],
          real_inner_comm _ (p - y), inner_add_left] at hnonpos
        rw [show a - w = -deriv (extend x) t - F p - w by rfl,
          inner_sub_left, inner_sub_left, inner_neg_left]
        linarith only [hnonpos]
      let A' : SetValuedOperator H H := fun u ↦ A u ∪ {v | u = p ∧ v = a}
      have hmono : A'.IsMonotone := by
        intro u v b hb c hc
        rcases hb with hb | ⟨rfl, rfl⟩
        · rcases hc with hc | ⟨rfl, rfl⟩
          · exact hA.1 b hb c hc
          · rw [← neg_sub a b, ← neg_sub p u, inner_neg_left, inner_neg_right, neg_neg]
            exact hrelated u b hb
        · rcases hc with hc | ⟨rfl, rfl⟩
          · exact hrelated v c hc
          · simp
      have hsub : A.graph ⊆ A'.graph := fun pair hp ↦
        show pair.2 ∈ A' pair.1 from Or.inl hp
      have ha : (p, a) ∈ A'.graph := by
        change a ∈ A p ∪ {v | p = p ∧ v = a}
        exact Or.inr ⟨rfl, rfl⟩
      exact (SetValuedOperator.mem_graph A p a).mp (hA.2 A' hmono hsub ha)
  obtain ⟨x, hx⟩ := hexists
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hproper : ERealFunction.IsProper (fun u ↦ (φ u : EReal)) := by
    refine ⟨fun u ↦ EReal.coe_ne_bot _, ⟨x0, ?_⟩⟩
    simp [ERealFunction.dom]
  have hin (z : Set.Ici (0 : ℝ) → H) (hz : P z) :
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
        ∃ v w, HasDerivAt (extend z) v t ∧
          w ∈ subdifferential (fun u ↦ (φ u : EReal)) (extend z t) ∧
          v + w + F (extend z t) = 0 := by
    obtain ⟨v, hv⟩ := hz.2.2
    filter_upwards [hv] with t ht
    obtain ⟨hd, w, hw, heq⟩ := ht
    exact ⟨v t, w, hd, hw, heq⟩
  have hi : extend y 0 = extend x 0 := by simpa [extend] using hy.1.trans hx.1.symm
  funext t
  have ht₀ : 0 ≤ (t : ℝ) := t.property
  have ht := perturbed_subdifferential_eq_of_same_initial _ hproper F K hF
    (extend y) (extend x) hi hy.2.1 hx.2.1 (hin y hy) (hin x hx) t ht₀
  simpa [extend, max_eq_left ht₀] using ht
