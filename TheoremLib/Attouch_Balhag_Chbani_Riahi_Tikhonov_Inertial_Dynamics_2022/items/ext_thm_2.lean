import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_2

namespace AttouchBalhagChbaniRiahi2022

/- Theorem 2 (Attouch--László).  The paper cites this result from
`arXiv:2104.11987v1`; the full Lyapunov analysis is reproduced here, so no external
dependency remains. -/
private theorem minimum_eq_sInf_range
    {H : Type*} (f : H → ℝ) (xstar : H)
    (hmin : ∀ y : H, f xstar ≤ f y) :
    sInf (Set.range f) = f xstar := by
  apply le_antisymm
  · exact csInf_le ⟨f xstar, by rintro _ ⟨y, rfl⟩; exact hmin y⟩ ⟨xstar, rfl⟩
  · exact le_csInf ⟨f xstar, xstar, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact hmin y)

private theorem tikhonov_strong_convex_support
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (x grad : ℝ → H) (xstar : H)
    (hf : ConvexOn ℝ Set.univ f)
    {t : ℝ} (hgrad : ∀ h : H,
      HasDerivAt (fun s : ℝ => f (x t + s • h)) (inner ℝ (grad t) h) 0) :
    -(inner ℝ (grad t + ε t • x t) (x t - xstar)) ≤
      -(f (x t) - f xstar) + ε t / 2 * ‖xstar‖ ^ 2 -
        ε t / 2 * ‖x t‖ ^ 2 - ε t / 2 * ‖x t - xstar‖ ^ 2 := by
  let d : H := xstar - x t
  let line : ℝ → H := fun s => x t + s • d
  have hline_conv : ConvexOn ℝ Set.univ (fun s => f (line s)) := by
    refine ⟨convex_univ, ?_⟩
    intro r _ s _ a b ha hb hab
    have hline : line (a * r + b * s) = a • line r + b • line s := by
      dsimp [line]
      calc
        x t + (a * r + b * s) • d = (a + b) • x t + (a * r + b * s) • d := by
          rw [hab, one_smul]
        _ = a • (x t + r • d) + b • (x t + s • d) := by module
    change f (line (a * r + b * s)) ≤ a * f (line r) + b * f (line s)
    rw [hline]
    exact hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hline_deriv : HasDerivAt (fun s => f (line s)) (inner ℝ (grad t) d) 0 := by
    simpa [line] using hgrad d
  have hslope := hline_conv.le_slope_of_hasDerivAt
    (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hline_deriv
  simp only [slope_def_field] at hslope
  have hline_zero : line 0 = x t := by simp [line]
  have hline_one : line 1 = xstar := by
    dsimp [line, d]
    module
  have hslope' : inner ℝ (grad t) d ≤ f xstar - f (x t) := by
    rw [hline_zero, hline_one] at hslope
    norm_num at hslope
    exact hslope
  have hsupport : f (x t) - f xstar ≤ inner ℝ (grad t) (x t - xstar) := by
    dsimp [d] at hslope'
    rw [show x t - xstar = -(xstar - x t) by abel, inner_neg_right]
    linarith
  have hnorm_expand : ‖x t - xstar‖ ^ 2 =
      ‖x t‖ ^ 2 - 2 * inner ℝ (x t) xstar + ‖xstar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm xstar (x t)]
    ring
  have hinter : inner ℝ (x t) (x t - xstar) =
      (‖x t‖ ^ 2 - ‖xstar‖ ^ 2 + ‖x t - xstar‖ ^ 2) / 2 := by
    rw [hnorm_expand]
    simp only [inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  simp only [inner_add_left, inner_smul_left]
  rw [hinter]
  have hstar : (starRingEnd ℝ) (ε t) = ε t := by simp
  rw [hstar]
  nlinarith

private theorem reciprocal_sqrt_deriv_data
    (ε : ℝ → ℝ) (hpos : ∀ s, 0 < ε s) (hC1 : ContDiff ℝ 1 ε)
    {s : ℝ}
    (hρ : HasDerivAt (fun u => 1 / Real.sqrt (ε u))
      (deriv (fun u => 1 / Real.sqrt (ε u)) s) s) :
    HasDerivAt (fun u => Real.sqrt (ε u))
        (-(deriv (fun u => 1 / Real.sqrt (ε u)) s) * (Real.sqrt (ε s)) ^ 2) s ∧
      deriv ε s = -2 * deriv (fun u => 1 / Real.sqrt (ε u)) s *
        (Real.sqrt (ε s)) ^ 3 := by
  have hε : HasDerivAt ε (deriv ε s) s :=
    (hC1.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hsqrt : HasDerivAt (fun u => Real.sqrt (ε u))
      (deriv ε s / (2 * Real.sqrt (ε s))) s := by
    convert (Real.hasDerivAt_sqrt (ne_of_gt (hpos s))).comp s hε using 1
    field_simp
  have hsqrt_ne : Real.sqrt (ε s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hpos s))
  have hinv := hsqrt.inv hsqrt_ne
  have hinv' : HasDerivAt (fun u => 1 / Real.sqrt (ε u))
      (-(deriv ε s / (2 * Real.sqrt (ε s))) / (Real.sqrt (ε s)) ^ 2) s := by
    simpa only [one_div] using hinv
  have hderiv : deriv (fun u => 1 / Real.sqrt (ε u)) s =
      -(deriv ε s / (2 * Real.sqrt (ε s))) / (Real.sqrt (ε s)) ^ 2 := by
    rw [hρ.deriv, hinv'.deriv]
  have hsquare : (Real.sqrt (ε s)) ^ 2 = ε s := Real.sq_sqrt (hpos s).le
  constructor
  · rw [hderiv]
    convert hsqrt using 1
    field_simp
  · rw [hderiv]
    field_simp

private theorem controlled_decay_parameter_quadratic {δ ell : ℝ}
    (h : ControlledDecayParameter δ ell) :
    0 < ell ∧ ell < δ ∧ ell * (δ - ell) ≤ 1 := by
  rcases h with hsmall | hlarge
  · rcases hsmall with ⟨hδ, hδtwo, hell, helld⟩
    have hsquare : 0 ≤ (2 * ell - δ) ^ 2 := sq_nonneg _
    have hδsquare : δ ^ 2 ≤ 4 := by nlinarith
    constructor
    · nlinarith
    constructor
    · exact helld
    · nlinarith
  · rcases hlarge with ⟨hδtwo, hell, helld⟩
    have hrad : 0 ≤ δ ^ 2 - 4 := by nlinarith
    have hsqrt : (Real.sqrt (δ ^ 2 - 4)) ^ 2 = δ ^ 2 - 4 :=
      Real.sq_sqrt hrad
    have hq : 0 < 2 * ell - δ := by
      have : 0 ≤ Real.sqrt (δ ^ 2 - 4) := Real.sqrt_nonneg _
      nlinarith
    have hdiff : 0 < 2 * ell - δ - Real.sqrt (δ ^ 2 - 4) := by
      nlinarith
    have hsum : 0 < 2 * ell - δ + Real.sqrt (δ ^ 2 - 4) := by
      have : 0 ≤ Real.sqrt (δ ^ 2 - 4) := Real.sqrt_nonneg _
      nlinarith
    have hqsq : (Real.sqrt (δ ^ 2 - 4)) ^ 2 < (2 * ell - δ) ^ 2 := by
      have hprod := mul_pos hdiff hsum
      nlinarith
    constructor
    · nlinarith
    constructor
    · exact helld
    · nlinarith

private theorem directional_gradient_chain_rule
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x dx grad : ℝ → H) (hC1 : ContDiff ℝ 1 f)
    {s : ℝ} (hgrad : ∀ h : H,
      HasDerivAt (fun u : ℝ => f (x s + u • h)) (inner ℝ (grad s) h) 0)
    (hdx : HasDerivAt x (dx s) s) :
    HasDerivAt (fun u => f (x u)) (inner ℝ (grad s) (dx s)) s := by
  have hf : HasFDerivAt f (fderiv ℝ f (x s)) (x s) :=
    ((hC1.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hDf : ∀ z : H, fderiv ℝ f (x s) z = inner ℝ (grad s) z := by
    intro z
    have hline : HasDerivAt (fun u : ℝ => x s + u • z) z 0 := by
      convert (hasDerivAt_const (0 : ℝ) (x s)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const z) using 1 <;> simp
    have hf' : HasFDerivAt f (fderiv ℝ f (x s)) (x s + (0 : ℝ) • z) := by
      simpa using hf
    exact (hf'.comp_hasDerivAt 0 hline).unique (hgrad z)
  have hcomp := hf.comp_hasDerivAt s hdx
  simpa [Function.comp_apply, hDf] using hcomp

private theorem exp_intervalIntegral_hasDerivAt
    (μ : ℝ → ℝ) (t1 s : ℝ) (hμ : Continuous μ) :
    HasDerivAt (fun u => Real.exp (∫ z in t1..u, μ z))
      (μ s * Real.exp (∫ z in t1..s, μ z)) s := by
  have hI : HasDerivAt (fun u => ∫ z in t1..u, μ z) (μ s) s :=
    intervalIntegral.integral_hasDerivAt_right (hμ.intervalIntegrable t1 s)
      (hμ.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hμ.continuousAt
  simpa [Function.comp_apply, mul_comm] using (Real.hasDerivAt_exp _).comp s hI

/-- The integrating-factor estimate from Attouch--Laszlo. -/
theorem attouch_laszlo_value_estimate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε γ : ℝ → ℝ) (x dx ddx grad : ℝ → H) (t0 t1 δ ell C : ℝ) (xstar : H)
    (hf : ConvexOn ℝ Set.univ f) (hC1 : ContDiff ℝ 1 f)
    (hell : 0 < ell) (hε : ∀ t, 0 < ε t)
    (hεC1 : ContDiff ℝ 1 ε) (hcd : ControlledDecay t0 δ ell ε)
    (ht1 : t0 ≤ t1)
    (hcdAt : ∀ t ≥ t1, HasDerivAt (fun s => 1 / Real.sqrt (ε s))
      (deriv (fun s => 1 / Real.sqrt (ε s)) t) t ∧
      deriv (fun s => 1 / Real.sqrt (ε s)) t ≤ min (2 * ell - δ) (δ - ell))
    (hmin : ∀ y : H, f xstar ≤ f y)
    (hgrad : ∀ t ≥ t0, ∀ h : H, HasDerivAt (fun s : ℝ => f (x t + s • h)) (inner ℝ (grad t) h) 0)
    (hdx : ∀ t ≥ t0, HasDerivAt x (dx t) t)
    (hddx : ∀ t ≥ t0, HasDerivAt dx (ddx t) t)
    (hode : ∀ t ≥ t0, ddx t + (δ * Real.sqrt (ε t)) • dx t + grad t + ε t • x t = 0)
    (hγ : ∀ t, γ t = Real.exp (∫ s in t1..t, (-deriv ε s / (2 * ε s) + (δ - ell) * Real.sqrt (ε s))))
    (hC : C = (f (x t1) - sInf (Set.range f)) + ε t1 / 2 * ‖x t1‖ ^ 2 +
      ‖(ell * Real.sqrt (ε t1)) • (x t1 - xstar) + dx t1‖ ^ 2 / 2) :
    ∀ t ≥ t1, f (x t) - sInf (Set.range f) ≤
      ell * ‖xstar‖ ^ 2 / 2 / γ t *
        (∫ s in t1..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + C / γ t := by
  have hsInf : sInf (Set.range f) = f xstar := minimum_eq_sInf_range f xstar hmin
  have hvalue_nonneg : ∀ t, 0 ≤ f (x t) - f xstar := fun t => sub_nonneg.mpr (hmin (x t))
  have henergy_remainder_nonneg : ∀ t ≥ t1,
      0 ≤ ε t / 2 * ‖x t‖ ^ 2 +
        ‖(ell * Real.sqrt (ε t)) • (x t - xstar) + dx t‖ ^ 2 / 2 := by
    intro t ht
    have hεnonneg : 0 ≤ ε t := (hε t).le
    positivity
  have hgamma_pos : ∀ t, 0 < γ t := fun t => by
    rw [hγ]
    exact Real.exp_pos _
  have hC_nonneg : 0 ≤ C := by
    rw [hC, hsInf]
    have hεt1 : 0 ≤ ε t1 := (hε t1).le
    have hft1 : 0 ≤ f (x t1) - f xstar := hvalue_nonneg t1
    positivity
  let q : ℝ → H := fun s => x s - xstar
  let c : ℝ → ℝ := fun s => ell * Real.sqrt (ε s)
  let μ : ℝ → ℝ := fun s =>
    -deriv ε s / (2 * ε s) + (δ - ell) * Real.sqrt (ε s)
  let E : ℝ → ℝ := fun s =>
    f (x s) - f xstar + ε s / 2 * ‖x s‖ ^ 2 + ‖c s • q s + dx s‖ ^ 2 / 2
  have hμ_cont : Continuous μ := by
    dsimp [μ]
    apply Continuous.add
    · exact (hεC1.continuous_deriv_one.neg).div
        (continuous_const.mul hεC1.continuous)
        (fun s => mul_ne_zero (by norm_num) (ne_of_gt (hε s)))
    · exact (continuous_const.sub continuous_const).mul hεC1.continuous.sqrt
  have hγderiv : ∀ s, HasDerivAt γ (μ s * γ s) s := by
    intro s
    convert exp_intervalIntegral_hasDerivAt μ t1 s hμ_cont using 1
    · ext u
      exact hγ u
    · rw [hγ s]
  have hchain : ∀ s ≥ t1,
      HasDerivAt (fun u => f (x u)) (inner ℝ (grad s) (dx s)) s := by
    intro s hs
    apply directional_gradient_chain_rule f x dx grad hC1
    · exact hgrad s (ht1.trans hs)
    · exact hdx s (ht1.trans hs)
  have hE_nonneg : ∀ s ≥ t1, 0 ≤ E s := by
    intro s hs
    have hεs : 0 ≤ ε s := (hε s).le
    dsimp [E, c, q]
    exact add_nonneg (add_nonneg (hvalue_nonneg s) (by positivity)) (by positivity)
  have hE_initial : E t1 = C := by
    dsimp [E, c, q]
    rw [hC, hsInf]
  have hsupport : ∀ s ≥ t1,
      -(inner ℝ (grad s + ε s • x s) (x s - xstar)) ≤
        -(f (x s) - f xstar) + ε s / 2 * ‖xstar‖ ^ 2 -
          ε s / 2 * ‖x s‖ ^ 2 - ε s / 2 * ‖x s - xstar‖ ^ 2 := by
    intro s hs
    apply tikhonov_strong_convex_support f ε x grad xstar hf
    intro h
    exact hgrad s (ht1.trans hs) h
  have hscalar_data : ∀ s ≥ t1,
      HasDerivAt (fun u => Real.sqrt (ε u))
        (-(deriv (fun u => 1 / Real.sqrt (ε u)) s) * (Real.sqrt (ε s)) ^ 2) s ∧
      deriv ε s = -2 * deriv (fun u => 1 / Real.sqrt (ε u)) s *
        (Real.sqrt (ε s)) ^ 3 := by
    intro s hs
    exact reciprocal_sqrt_deriv_data ε hε hεC1 (hcdAt s hs).1
  have hparameter : 0 < ell ∧ ell < δ ∧ ell * (δ - ell) ≤ 1 :=
    controlled_decay_parameter_quadratic hcd.2.1
  have hEderiv_raw : ∀ s ≥ t1, HasDerivAt E
      (inner ℝ (grad s) (dx s) +
        (deriv ε s / 2 * ‖x s‖ ^ 2 + ε s / 2 * (2 * inner ℝ (x s) (dx s))) +
        (inner ℝ (c s • q s + dx s)
          (c s • dx s +
            (ell * (-(deriv (fun u => 1 / Real.sqrt (ε u)) s) *
              (Real.sqrt (ε s)) ^ 2)) • q s + ddx s))) s := by
    intro s hs
    have hεder : HasDerivAt ε (deriv ε s) s :=
      (hεC1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hcder : HasDerivAt c
        (ell * (-(deriv (fun u => 1 / Real.sqrt (ε u)) s) *
          (Real.sqrt (ε s)) ^ 2)) s := by
      simpa [c] using (hscalar_data s hs).1.const_mul ell
    have hqder : HasDerivAt q (dx s) s := by
      change HasDerivAt (fun u => x u - xstar) (dx s) s
      simpa only [Pi.sub_apply, sub_zero] using
        (hdx s (ht1.trans hs)).sub (hasDerivAt_const s xstar)
    have hyder : HasDerivAt (fun u => c u • q u + dx u)
        (c s • dx s +
          (ell * (-(deriv (fun u => 1 / Real.sqrt (ε u)) s) *
            (Real.sqrt (ε s)) ^ 2)) • q s + ddx s) s := by
      simpa [add_assoc, add_left_comm, add_comm] using
        (hcder.smul hqder).add (hddx s (ht1.trans hs))
    have hquadratic : HasDerivAt (fun u => ε u / 2 * ‖x u‖ ^ 2)
        (deriv ε s / 2 * ‖x s‖ ^ 2 + ε s / 2 * (2 * inner ℝ (x s) (dx s))) s := by
      simpa using (hεder.div_const 2).mul (hdx s (ht1.trans hs)).norm_sq
    convert ((hchain s hs).sub (hasDerivAt_const s (f xstar))).add hquadratic |>.add
      (hyder.norm_sq.div_const 2) using 1
    ring
  have hρmono : MonotoneOn (fun u => 1 / Real.sqrt (ε u)) (Set.Ici t0) := by
    intro u hu v hv huv
    apply one_div_le_one_div_of_le
    · exact Real.sqrt_pos.2 (hε v)
    · exact Real.sqrt_le_sqrt (hcd.1 hu hv huv)
  have hρnonneg : ∀ s ≥ t1, 0 ≤ deriv (fun u => 1 / Real.sqrt (ε u)) s := by
    intro s hs
    exact deriv_nonneg_of_monoOn_Ici (hcdAt s hs).1.differentiableAt
      (fun y hy => hρmono (ht1.trans hs) (ht1.trans hs |>.trans hy) hy)
  have hEeq : ∀ s ≥ t1, deriv E s =
      deriv ε s / 2 * ‖x s‖ ^ 2 -
        ell * deriv (fun u => 1 / Real.sqrt (ε u)) s * (Real.sqrt (ε s)) ^ 2 *
          inner ℝ (c s • q s + dx s) (q s) -
        (δ - ell) * Real.sqrt (ε s) * inner ℝ (c s • q s + dx s) (dx s) -
        ell * Real.sqrt (ε s) * inner ℝ (grad s + ε s • x s) (q s) := by
    intro s hs
    rw [(hEderiv_raw s hs).deriv]
    have hode' : ddx s = -((δ * Real.sqrt (ε s)) • dx s + grad s + ε s • x s) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_assoc] using hode s (ht1.trans hs)
    rw [hode']
    dsimp [c, q]
    simp [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_neg_right]
    simp only [real_inner_comm xstar (x s), real_inner_comm xstar (grad s),
      real_inner_comm xstar (dx s), real_inner_comm (x s) (grad s),
      real_inner_comm (dx s) (grad s), real_inner_comm (dx s) (x s)]
    ring
  have hEbound : ∀ s ≥ t1,
      deriv E s + μ s * E s ≤ ell * (ε s) ^ (3 / 2 : ℝ) * ‖xstar‖ ^ 2 / 2 := by
    intro s hs
    set a : ℝ := Real.sqrt (ε s)
    set r : ℝ := deriv (fun u => 1 / Real.sqrt (ε u)) s
    have ha : 0 < a := by simpa [a] using Real.sqrt_pos.2 (hε s)
    have ha0 : 0 ≤ a := ha.le
    have hsq : a ^ 2 = ε s := by simpa [a] using Real.sq_sqrt (hε s).le
    have hrpow : (ε s) ^ (3 / 2 : ℝ) = a ^ 3 := by
      rw [show (3 / 2 : ℝ) = 3 / 2 by norm_num,
        Real.rpow_div_two_eq_sqrt 3 (hε s).le]
      simp [a]
    have hr0 : 0 ≤ r := by simpa [r] using hρnonneg s hs
    have hrleft : r ≤ 2 * ell - δ := by
      simpa [r] using (hcdAt s hs).2.trans (min_le_left _ _)
    have hrright : r ≤ δ - ell := by
      simpa [r] using (hcdAt s hs).2.trans (min_le_right _ _)
    have hell0 : 0 ≤ ell := hell.le
    have hquad : ell * (δ - ell) ≤ 1 := hparameter.2.2
    have hsupportScaled :
        -ell * a * inner ℝ (grad s + ε s • x s) (x s - xstar) ≤
          -ell * a * (f (x s) - f xstar) + ell * a * ε s / 2 * ‖xstar‖ ^ 2 -
            ell * a * ε s / 2 * ‖x s‖ ^ 2 - ell * a * ε s / 2 * ‖x s - xstar‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (hsupport s hs)
        (show 0 ≤ ell * a by positivity)
      convert h using 1 <;> ring
    have hsquare : ‖(ell * a) • (x s - xstar) + dx s‖ ^ 2 =
        ell ^ 2 * a ^ 2 * ‖x s - xstar‖ ^ 2 +
          2 * ell * a * inner ℝ (x s - xstar) (dx s) + ‖dx s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm (dx s) (x s - xstar)]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hFinner : r + δ - 2 * ell ≤ 0 := by linarith only [hrleft]
    have hFcoef : a * (r + δ - 2 * ell) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha0 hFinner
    have hxcoef : a ^ 3 / 2 * (δ - 2 * ell - r) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · linarith only [hrleft, hr0]
    have hvcoef : a / 2 * (r - (δ - ell)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      · linarith only [hrright]
    have hqinner : ell * (δ - ell) - 1 - ell * r ≤ 0 := by
      have : 0 ≤ ell * r := mul_nonneg hell0 hr0
      linarith only [hquad, this]
    have hqcoef : ell * a ^ 3 / 2 * (ell * (δ - ell) - 1 - ell * r) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos
      · positivity
      exact hqinner
    have hterms :
        a * (r + δ - 2 * ell) * (f (x s) - f xstar) +
          a ^ 3 / 2 * (δ - 2 * ell - r) * ‖x s‖ ^ 2 +
          a / 2 * (r - (δ - ell)) * ‖dx s‖ ^ 2 +
          ell * a ^ 3 / 2 * (ell * (δ - ell) - 1 - ell * r) *
            ‖x s - xstar‖ ^ 2 ≤ 0 := by
      repeat' apply add_nonpos
      · exact mul_nonpos_of_nonpos_of_nonneg hFcoef (hvalue_nonneg s)
      · exact mul_nonpos_of_nonpos_of_nonneg hxcoef (sq_nonneg _)
      · exact mul_nonpos_of_nonpos_of_nonneg hvcoef (sq_nonneg _)
      · exact mul_nonpos_of_nonpos_of_nonneg hqcoef (sq_nonneg _)
    rw [hEeq s hs, (hscalar_data s hs).2, hrpow]
    dsimp [μ, E, c, q]
    rw [show Real.sqrt (ε s) = a by simp [a],
      show deriv (fun u => 1 / Real.sqrt (ε u)) s = r by simp [r], hsquare]
    rw [(hscalar_data s hs).2]
    rw [show Real.sqrt (ε s) = a by simp [a],
      show deriv (fun u => 1 / Real.sqrt (ε u)) s = r by simp [r]]
    have hmu : -(-2 * r * a ^ 3) / (2 * ε s) + (δ - ell) * a =
        (r + δ - ell) * a := by
      rw [← hsq]
      field_simp
      ring
    rw [hmu]
    have hsupportExpanded :
        -ell * a * (inner ℝ (grad s) (x s - xstar) +
          ε s * inner ℝ (x s) (x s - xstar)) ≤
          -ell * a * (f (x s) - f xstar) + ell * a * ε s / 2 * ‖xstar‖ ^ 2 -
            ell * a * ε s / 2 * ‖x s‖ ^ 2 - ell * a * ε s / 2 * ‖x s - xstar‖ ^ 2 := by
      simpa only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial] using
        hsupportScaled
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [real_inner_comm (dx s) (x s - xstar)]
    rw [real_inner_self_eq_norm_sq (x s - xstar), real_inner_self_eq_norm_sq (dx s)]
    rw [← hsq] at hsupportExpanded ⊢
    calc
      _ ≤ -2 * r * a ^ 3 / 2 * ‖x s‖ ^ 2 -
          ell * r * a ^ 2 * (ell * a * ‖x s - xstar‖ ^ 2 +
            inner ℝ (dx s) (x s - xstar)) -
          (δ - ell) * a * (ell * a * inner ℝ (dx s) (x s - xstar) + ‖dx s‖ ^ 2) +
          (-ell * a * (f (x s) - f xstar) + ell * a * a ^ 2 / 2 * ‖xstar‖ ^ 2 -
            ell * a * a ^ 2 / 2 * ‖x s‖ ^ 2 - ell * a * a ^ 2 / 2 * ‖x s - xstar‖ ^ 2) +
          (r + δ - ell) * a * (f (x s) - f xstar + a ^ 2 / 2 * ‖x s‖ ^ 2 +
            (ell ^ 2 * a ^ 2 * ‖x s - xstar‖ ^ 2 +
              2 * ell * a * inner ℝ (dx s) (x s - xstar) + ‖dx s‖ ^ 2) / 2) := by
        linarith only [hsupportExpanded]
      _ = ell * a ^ 3 * ‖xstar‖ ^ 2 / 2 +
          (a * (r + δ - 2 * ell) * (f (x s) - f xstar) +
            a ^ 3 / 2 * (δ - 2 * ell - r) * ‖x s‖ ^ 2 +
            a / 2 * (r - (δ - ell)) * ‖dx s‖ ^ 2 +
            ell * a ^ 3 / 2 * (ell * (δ - ell) - 1 - ell * r) *
              ‖x s - xstar‖ ^ 2) := by ring
      _ ≤ _ := by linarith only [hterms]
  have hGbound : ∀ t ≥ t1,
      γ t * E t - γ t1 * E t1 ≤
        ∫ s in t1..t, ell * ‖xstar‖ ^ 2 / 2 * (ε s) ^ (3 / 2 : ℝ) * γ s := by
    intro t ht
    have hγcont : Continuous γ := continuous_iff_continuousAt.2 fun s =>
      (hγderiv s).continuousAt
    have hpows : ∀ s : ℝ, (ε s) ^ (3 / 2 : ℝ) = (Real.sqrt (ε s)) ^ 3 := by
      intro s
      rw [show (3 / 2 : ℝ) = 3 / 2 by norm_num,
        Real.rpow_div_two_eq_sqrt 3 (hε s).le]
      exact Real.rpow_natCast _ 3
    have hRcont : Continuous (fun s =>
        ell * ‖xstar‖ ^ 2 / 2 * (Real.sqrt (ε s)) ^ 3 * γ s) := by
      fun_prop
    have hRint : MeasureTheory.IntegrableOn (fun s =>
        ell * ‖xstar‖ ^ 2 / 2 * (ε s) ^ (3 / 2 : ℝ) * γ s) (Set.Icc t1 t) := by
      refine (hRcont.continuousOn.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
      intro s _
      exact congrArg (fun z => ell * ‖xstar‖ ^ 2 / 2 * z * γ s) (hpows s).symm
    have hGderiv : ∀ s ≥ t1, HasDerivAt (fun u => γ u * E u)
        (γ s * (deriv E s + μ s * E s)) s := by
      intro s hs
      convert (hγderiv s).mul (hEderiv_raw s hs) using 1
      rw [(hEderiv_raw s hs).deriv]
      ring
    have hGle : ∀ s ≥ t1, γ s * (deriv E s + μ s * E s) ≤
        ell * ‖xstar‖ ^ 2 / 2 * (ε s) ^ (3 / 2 : ℝ) * γ s := by
      intro s hs
      have h := mul_le_mul_of_nonneg_left (hEbound s hs) (hgamma_pos s).le
      nlinarith
    exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
      (fun s hs => (hGderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hGderiv s hs.1.le).hasDerivWithinAt)
      hRint
      (fun s hs => hGle s hs.1.le)
  intro t ht
  have hγt1 : γ t1 = 1 := by
    rw [hγ]
    simp
  have hG := hGbound t ht
  rw [hγt1, hE_initial] at hG
  have hgap : f (x t) - f xstar ≤ E t := by
    dsimp [E, c, q]
    linarith [henergy_remainder_nonneg t ht]
  have hmain : γ t * (f (x t) - f xstar) ≤
      (∫ s in t1..t, ell * ‖xstar‖ ^ 2 / 2 * (ε s) ^ (3 / 2 : ℝ) * γ s) + C := by
    have hscaled := mul_le_mul_of_nonneg_left hgap (hgamma_pos t).le
    nlinarith
  have hfactor : (∫ s in t1..t,
      ell * ‖xstar‖ ^ 2 / 2 * (ε s) ^ (3 / 2 : ℝ) * γ s) =
      ell * ‖xstar‖ ^ 2 / 2 * ∫ s in t1..t, (ε s) ^ (3 / 2 : ℝ) * γ s := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hmain' : γ t * (f (x t) - f xstar) ≤
      ell * ‖xstar‖ ^ 2 / 2 * (∫ s in t1..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + C := by
    rw [← hfactor]
    exact hmain
  have hdiv : ell * ‖xstar‖ ^ 2 / 2 / γ t *
      (∫ s in t1..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + C / γ t =
      (ell * ‖xstar‖ ^ 2 / 2 *
        (∫ s in t1..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + C) /
        γ t := by
    field_simp [ne_of_gt (hgamma_pos t)]
  rw [hsInf]
  calc
    f (x t) - f xstar ≤
        (ell * ‖xstar‖ ^ 2 / 2 *
          (∫ s in t1..t, (ε s) ^ (3 / 2 : ℝ) * γ s) + C) / γ t := by
      apply (le_div_iff₀ (hgamma_pos t)).2
      nlinarith
    _ = _ := by
      field_simp [ne_of_gt (hgamma_pos t)]

end AttouchBalhagChbaniRiahi2022
