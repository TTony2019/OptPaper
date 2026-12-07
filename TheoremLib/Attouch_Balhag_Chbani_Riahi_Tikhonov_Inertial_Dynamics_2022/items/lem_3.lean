import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_3
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_5
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.def_6
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Tikhonov_Inertial_Dynamics_2022.items.lem_2

namespace AttouchBalhagChbaniRiahi2022

open scoped Topology

private theorem norm_le_of_sq_le_inner_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (c : ℝ) (hc : 0 ≤ c)
    (hs : ‖u‖ ^ 2 ≤ c * inner ℝ u v) :
    ‖u‖ ≤ c * ‖v‖ := by
  have hinter : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hscaled : c * inner ℝ u v ≤ c * (‖u‖ * ‖v‖) :=
    mul_le_mul_of_nonneg_left hinter hc
  have hcombined : ‖u‖ ^ 2 ≤ c * (‖u‖ * ‖v‖) := le_trans hs hscaled
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  by_contra h
  have hlt : c * ‖v‖ < ‖u‖ := lt_of_not_ge h
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_lt (mul_nonneg hc hv) hlt
  have hstrict : (c * ‖v‖) * ‖u‖ < ‖u‖ * ‖u‖ :=
    mul_lt_mul_of_pos_right hlt hu_pos
  have hcombined' : ‖u‖ * ‖u‖ ≤ (c * ‖v‖) * ‖u‖ := by
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hcombined
  exact (not_lt_of_ge hcombined') hstrict

/-- The viscosity curve `ε ↦ x_ε` is continuous at every `ε > 0`: the paper's local
Lipschitz continuity on the compact intervals of `]0, +∞[` gives it. -/
theorem viscosityCurve_continuousAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (curve : ℝ → H)
    (hcurve : IsViscosityCurve f grad curve) {r : ℝ} (hr : 0 < r) :
    ContinuousAt curve r := by
  obtain ⟨L, hL, hlip⟩ := hcurve.2.2.2 (r / 2) (r + 1) (by linarith) (by linarith)
  have hL1 : 0 < L + 1 := by linarith
  rw [Metric.continuousAt_iff]
  intro η hη
  refine ⟨min (r / 2) (min 1 (η / (L + 1))), ?_, ?_⟩
  · exact lt_min (by linarith) (lt_min one_pos (div_pos hη hL1))
  · intro y hy
    have hδ1 : min (r / 2) (min 1 (η / (L + 1))) ≤ r / 2 := min_le_left _ _
    have hδ2 : min (r / 2) (min 1 (η / (L + 1))) ≤ 1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ3 : min (r / 2) (min 1 (η / (L + 1))) ≤ η / (L + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hry : dist y r < min (r / 2) (min 1 (η / (L + 1))) := hy
    rw [Real.dist_eq] at hry
    have hy_lt : y < r + 1 := by
      have : |y - r| < 1 := lt_of_lt_of_le hry hδ2
      rw [abs_lt] at this
      linarith [this.2]
    have hy_gt : r / 2 < y := by
      have : |y - r| < r / 2 := lt_of_lt_of_le hry hδ1
      rw [abs_lt] at this
      linarith [this.1]
    have hmem_y : y ∈ Set.Icc (r / 2) (r + 1) := ⟨hy_gt.le, hy_lt.le⟩
    have hmem_r : r ∈ Set.Icc (r / 2) (r + 1) := ⟨by linarith, by linarith⟩
    have hdist : dist (curve y) (curve r) ≤ L * |y - r| := by
      simpa [dist_eq_norm] using hlip ⟨y, hmem_y⟩ ⟨r, hmem_r⟩
    have hbound : L * |y - r| ≤ L * (η / (L + 1)) :=
      mul_le_mul_of_nonneg_left (lt_of_lt_of_le hry hδ3).le hL
    calc dist (curve y) (curve r) ≤ L * |y - r| := hdist
      _ ≤ L * (η / (L + 1)) := hbound
      _ = L * η / (L + 1) := by ring
      _ < η := by
        rw [div_lt_iff₀ hL1]
        nlinarith

/-- **Lemma 2 (i)**: at every `t` with `ε t > 0`, the regularized value along the viscosity
curve satisfies `d/dt (φ_t(x_{ε(t)})) = ε̇(t)/2 * ‖x_{ε(t)}‖²`.

The proof is the paper's: comparing the value at the two parameters `ε t` and `ε (t + h)`,
each being the argmin of its own regularized objective, sandwiches the difference quotient
between the two bounds, and the two bounds agree in the limit. -/
theorem lemma2_regularized_value_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (ε : ℝ → ℝ) (xe : ℝ → H) (t : ℝ)
    (hεpos : 0 < ε t)
    (hεcont : ContinuousAt ε t) (hεdiff : HasDerivAt ε (deriv ε t) t)
    (hmin : ∀ r : ℝ, 0 < r → ∀ ξ : H,
      f (xe r) + r / 2 * ‖xe r‖ ^ 2 ≤ f ξ + r / 2 * ‖ξ‖ ^ 2)
    (hxc : ContinuousAt xe (ε t)) :
    HasDerivAt (fun s => f (xe (ε s)) + ε s / 2 * ‖xe (ε s)‖ ^ 2)
      (deriv ε t / 2 * ‖xe (ε t)‖ ^ 2) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set X0 : ℝ := ‖xe (ε t)‖ ^ 2 with hX0
  have hεshift : Filter.Tendsto (fun h : ℝ => ε (t + h)) (𝓝 0) (𝓝 (ε t)) :=
    hεcont.tendsto.comp (by
      have h1 : Filter.Tendsto (fun h : ℝ => t + h) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add Filter.tendsto_id
      simpa using h1)
  have hevpos : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < ε (t + h) :=
    hεshift.eventually (isOpen_Ioi.mem_nhds hεpos)
  -- the sandwich on the increment
  have hsand : ∀ᶠ h in 𝓝 (0 : ℝ),
      (ε (t + h) - ε t) / 2 * ‖xe (ε (t + h))‖ ^ 2 ≤
          (f (xe (ε (t + h))) + ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2) -
            (f (xe (ε t)) + ε t / 2 * ‖xe (ε t)‖ ^ 2) ∧
      (f (xe (ε (t + h))) + ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2) -
            (f (xe (ε t)) + ε t / 2 * ‖xe (ε t)‖ ^ 2) ≤
        (ε (t + h) - ε t) / 2 * ‖xe (ε t)‖ ^ 2 := by
    filter_upwards [hevpos] with h hpos
    have h1 := hmin (ε (t + h)) hpos (xe (ε t))
    have h2 := hmin (ε t) hεpos (xe (ε (t + h)))
    have key1 : ε (t + h) / 2 * ‖xe (ε t)‖ ^ 2 =
        ε t / 2 * ‖xe (ε t)‖ ^ 2 + (ε (t + h) - ε t) / 2 * ‖xe (ε t)‖ ^ 2 := by ring
    have key2 : ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2 =
        ε t / 2 * ‖xe (ε (t + h))‖ ^ 2 +
          (ε (t + h) - ε t) / 2 * ‖xe (ε (t + h))‖ ^ 2 := by ring
    constructor <;> linarith
  -- limits
  have hA : Filter.Tendsto (fun h : ℝ => (ε (t + h) - ε t) / h) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv ε t)) := by
    simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using hεdiff.tendsto_slope_zero
  have hGdiv : Filter.Tendsto (fun h : ℝ => (ε (t + h) - ε t) / h / 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (deriv ε t / 2)) := hA.div_const 2
  have hXshift : Filter.Tendsto (fun h : ℝ => xe (ε (t + h))) (𝓝 0) (𝓝 (xe (ε t))) :=
    hxc.tendsto.comp hεshift
  have hX : Filter.Tendsto (fun h : ℝ => ‖xe (ε (t + h))‖ ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 X0) := by
    have h := ((hXshift.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).norm).pow 2
    exact h
  -- the error term tends to zero
  have hmajor : Filter.Tendsto
      (fun h : ℝ => |(ε (t + h) - ε t) / h / 2| * |‖xe (ε (t + h))‖ ^ 2 - X0|)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := hGdiv.abs.mul (hX.sub_const X0).abs
    simpa using h
  have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ * ((f (xe (ε (t + h))) + ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2) -
          (f (xe (ε t)) + ε t / 2 * ‖xe (ε t)‖ ^ 2)) -
        ((ε (t + h) - ε t) / h / 2) * X0‖ ≤
      |(ε (t + h) - ε t) / h / 2| * |‖xe (ε (t + h))‖ ^ 2 - X0| := by
    filter_upwards [hsand.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hsand_h hne
    obtain ⟨hs1, hs2⟩ := hsand_h
    have hh : h ≠ 0 := hne
    -- increment lies between `Gh * Xh` and `Gh * X0`
    set Gh : ℝ := (ε (t + h) - ε t) / 2 with hGh'
    set Gd : ℝ := (ε (t + h) - ε t) / h / 2 with hGd'
    set Xh : ℝ := ‖xe (ε (t + h))‖ ^ 2 with hXh
    set Df : ℝ := (f (xe (ε (t + h))) + ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2) -
      (f (xe (ε t)) + ε t / 2 * ‖xe (ε t)‖ ^ 2) with hDf
    have hGh : h * Gd = Gh := by
      simp only [Gd, Gh]
      field_simp
    have hs1' : Gh * Xh ≤ Df := by
      simp only [Gh, Xh, Df] at hs1 ⊢
      exact hs1
    have hs2' : Df ≤ Gh * X0 := by
      simp only [Gh, Df] at hs2 ⊢
      exact hs2
    change ‖h⁻¹ * Df - Gd * X0‖ ≤ |Gd| * |Xh - X0|
    have hDX : |Df - Gh * X0| ≤ |Gh| * |Xh - X0| := by
      have hsub : Df - Gh * X0 ≤ 0 := by linarith
      have hge : Gh * (Xh - X0) ≤ Df - Gh * X0 := by linarith
      have hC : 0 ≤ |Gh| * |Xh - X0| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      refine abs_le.mpr ⟨?_, hsub.trans hC⟩
      calc -(|Gh| * |Xh - X0|) = -|Gh * (Xh - X0)| := by rw [abs_mul]
        _ ≤ Gh * (Xh - X0) := neg_abs_le _
        _ ≤ Df - Gh * X0 := hge
    have hmain : h⁻¹ * Df - Gd * X0 = h⁻¹ * (Df - Gh * X0) := by
      rw [← hGh]
      field_simp
    have habs : ‖h⁻¹ * (Df - Gh * X0)‖ = |h|⁻¹ * |Df - Gh * X0| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv]
    rw [hmain, habs]
    calc |h|⁻¹ * |Df - Gh * X0|
        ≤ |h|⁻¹ * (|Gh| * |Xh - X0|) :=
          mul_le_mul_of_nonneg_left hDX (inv_nonneg.mpr (abs_nonneg _))
      _ = |Gd| * |Xh - X0| := by
          have hm : |h|⁻¹ * |Gh| = |Gd| := by
            have hg : h⁻¹ * Gh = Gd := by
              rw [← hGh]
              field_simp
            rw [← abs_inv, ← abs_mul, hg]
          rw [← mul_assoc, hm]
  have hdiff : Filter.Tendsto
      (fun h : ℝ => h⁻¹ * ((f (xe (ε (t + h))) + ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2) -
          (f (xe (ε t)) + ε t / 2 * ‖xe (ε t)‖ ^ 2)) -
        ((ε (t + h) - ε t) / h / 2) * X0)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero_norm' hbound hmajor
  have hsum := hdiff.add (hGdiv.mul_const X0)
  have hfinal : Filter.Tendsto
      (fun h : ℝ => h⁻¹ * ((f (xe (ε (t + h))) + ε (t + h) / 2 * ‖xe (ε (t + h))‖ ^ 2) -
          (f (xe (ε t)) + ε t / 2 * ‖xe (ε t)‖ ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv ε t / 2 * X0)) := by
    simpa [sub_add_cancel, zero_add] using hsum
  simpa [X0] using hfinal

/-- The restriction of a convex function to an affine line is convex. -/
private theorem convexOn_line
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ) (hf : ConvexOn ℝ Set.univ f) (a d : H) :
    ConvexOn ℝ Set.univ (fun s : ℝ => f (a + s • d)) := by
  refine ⟨convex_univ, ?_⟩
  intro r _ s _ p q hp hq hpq
  have hlin : p • (a + r • d) + q • (a + s • d) = a + (p * r + q * s) • d := by
    have : p • (a + r • d) + q • (a + s • d) = (p + q) • a + (p * r + q * s) • d := by
      module
    rw [this, hpq, one_smul]
  change f (a + (p * r + q * s) • d) ≤ p * f (a + r • d) + q * f (a + s • d)
  rw [← hlin]
  exact hf.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq

/-- The gradient of a convex function is a monotone operator.  This is the "monotonicity of
`∇f`" invoked in the proof of Lemma 2. -/
private theorem convex_grad_mono
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H)
    (hf : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ u : H, ∀ w : H,
      HasDerivAt (fun s : ℝ => f (u + s • w)) (inner ℝ (grad u) w) 0) :
    ∀ u v : H, 0 ≤ inner ℝ (grad u - grad v) (u - v) := by
  intro u v
  set w : H := u - v with hw
  have hs1 := (convexOn_line f hf v w).le_slope_of_hasDerivAt
    (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one (hgrad v w)
  have hs2 := (convexOn_line f hf u (-w)).le_slope_of_hasDerivAt
    (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one (hgrad u (-w))
  simp only [slope_def_field, sub_zero, div_one, one_smul, zero_smul, add_zero] at hs1 hs2
  have hv : v + w = u := by rw [hw]; abel
  have hu : u + (-w) = v := by rw [hw]; abel
  rw [hv] at hs1
  rw [hu] at hs2
  have hle : inner ℝ (grad v) w ≤ inner ℝ (grad u) w := by
    have h3 : inner ℝ (grad u) (-w) = -inner ℝ (grad u) w := inner_neg_right _ _
    linarith
  rw [inner_sub_left, sub_nonneg]
  exact hle

/-- **Lemma 2 (ii)** (pointwise form): at a time `t` where `t ↦ x_{ε(t)}` is differentiable
with derivative `dxe t`, monotonicity of `∇f` gives

`‖dxe t‖² ≤ -ε̇(t)/ε(t) * ⟪dxe t, x_{ε(t)}⟫`.

The proof is the paper's: `∇f(x_{ε(r)}) = -ε(r) x_{ε(r)}` at the two parameters `ε t` and
`ε (t+h)`, so monotonicity of `∇f` bounds the difference quotient from below; dividing by
`h²` and letting `h → 0` gives the claim. -/
theorem lemma2_viscosity_deriv_ineq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (ε : ℝ → ℝ) (xe dxe : ℝ → H) (t : ℝ)
    (hf : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ u : H, ∀ w : H,
      HasDerivAt (fun s : ℝ => f (u + s • w)) (inner ℝ (grad u) w) 0)
    (hstat : ∀ r : ℝ, 0 < r → grad (xe r) + r • xe r = 0)
    (hεpos : 0 < ε t) (hεcont : ContinuousAt ε t)
    (hεdiff : HasDerivAt ε (deriv ε t) t)
    (hxc : ContinuousAt xe (ε t))
    (hxde : HasDerivAt (fun s => xe (ε s)) (dxe t) t) :
    ‖dxe t‖ ^ 2 ≤ -deriv ε t / ε t * inner ℝ (dxe t) (xe (ε t)) := by
  have hεshift : Filter.Tendsto (fun h : ℝ => ε (t + h)) (𝓝 0) (𝓝 (ε t)) :=
    hεcont.tendsto.comp (by
      have h1 : Filter.Tendsto (fun h : ℝ => t + h) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add Filter.tendsto_id
      simpa using h1)
  have hevpos : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < ε (t + h) :=
    hεshift.eventually (isOpen_Ioi.mem_nhds hεpos)
  -- the difference quotient and the two shifted limits
  have hD : Filter.Tendsto (fun h : ℝ => h⁻¹ • (xe (ε (t + h)) - xe (ε t))) (𝓝[≠] (0 : ℝ))
      (𝓝 (dxe t)) := hxde.tendsto_slope_zero
  have hquot : Filter.Tendsto (fun h : ℝ => (ε t - ε (t + h)) / h) (𝓝[≠] (0 : ℝ))
      (𝓝 (-deriv ε t)) := by
    have h := hεdiff.tendsto_slope_zero
    have hfun : (fun h : ℝ => (ε t - ε (t + h)) / h) =
        fun h : ℝ => -(h⁻¹ • (ε (t + h) - ε t)) := by
      funext h
      rw [smul_eq_mul]
      ring
    rw [hfun]
    simpa using h.neg
  have hxs : Filter.Tendsto (fun h : ℝ => xe (ε (t + h))) (𝓝[≠] (0 : ℝ)) (𝓝 (xe (ε t))) :=
    (hxc.tendsto.comp hεshift).mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  -- the monotonicity inequality, in the form produced by dividing by `h²`
  have hineq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      0 ≤ -ε t * ‖h⁻¹ • (xe (ε (t + h)) - xe (ε t))‖ ^ 2 +
        (ε t - ε (t + h)) / h * inner ℝ (xe (ε (t + h))) (h⁻¹ • (xe (ε (t + h)) - xe (ε t))) := by
    filter_upwards [hevpos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hpos hne
    have hh : h ≠ 0 := hne
    have hgu : grad (xe (ε (t + h))) = -(ε (t + h) • xe (ε (t + h))) :=
      eq_neg_of_add_eq_zero_left (hstat (ε (t + h)) hpos)
    have hv' : grad (xe (ε t)) = -(ε t • xe (ε t)) :=
      eq_neg_of_add_eq_zero_left (hstat (ε t) hεpos)
    have hmono := convex_grad_mono f grad hf hgrad (xe (ε (t + h))) (xe (ε t))
    -- the paper's form of the monotonicity inequality
    have hident : inner ℝ (grad (xe (ε (t + h))) - grad (xe (ε t)))
        (xe (ε (t + h)) - xe (ε t)) =
        -ε t * ‖xe (ε (t + h)) - xe (ε t)‖ ^ 2 +
          (ε t - ε (t + h)) * inner ℝ (xe (ε (t + h))) (xe (ε (t + h)) - xe (ε t)) := by
      rw [hgu, hv', ← real_inner_self_eq_norm_sq (xe (ε (t + h)) - xe (ε t))]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_neg_left,
        inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_comm (xe (ε t)) (xe (ε (t + h))), sub_neg_eq_add]
      ring
    rw [hident] at hmono
    -- rescale by `h`
    set Dh : H := h⁻¹ • (xe (ε (t + h)) - xe (ε t)) with hDh
    have hΔ : h • Dh = xe (ε (t + h)) - xe (ε t) := by
      rw [hDh, smul_inv_smul₀ hh]
    have hnorm : ‖xe (ε (t + h)) - xe (ε t)‖ ^ 2 = h ^ 2 * ‖Dh‖ ^ 2 := by
      conv_lhs => rw [← hΔ]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hinn : inner ℝ (xe (ε (t + h))) (xe (ε (t + h)) - xe (ε t)) =
        h * inner ℝ (xe (ε (t + h))) Dh := by
      conv_lhs => rw [← hΔ]
      rw [inner_smul_right]
    rw [hnorm, hinn] at hmono
    have hrescale : -ε t * (h ^ 2 * ‖Dh‖ ^ 2) +
        (ε t - ε (t + h)) * (h * inner ℝ (xe (ε (t + h))) Dh) =
        h ^ 2 * (-ε t * ‖Dh‖ ^ 2 + (ε t - ε (t + h)) / h *
          inner ℝ (xe (ε (t + h))) Dh) := by
      field_simp
    rw [hrescale] at hmono
    rw [hDh] at hmono
    exact (mul_nonneg_iff_of_pos_left (sq_pos_of_ne_zero hh)).mp hmono
  -- pass to the limit
  have hlim : Filter.Tendsto
      (fun h : ℝ => -ε t * ‖h⁻¹ • (xe (ε (t + h)) - xe (ε t))‖ ^ 2 +
        (ε t - ε (t + h)) / h * inner ℝ (xe (ε (t + h))) (h⁻¹ • (xe (ε (t + h)) - xe (ε t))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-ε t * ‖dxe t‖ ^ 2 + (-deriv ε t) * inner ℝ (xe (ε t)) (dxe t))) := by
    have h1 : Filter.Tendsto (fun h : ℝ => -ε t * ‖h⁻¹ • (xe (ε (t + h)) - xe (ε t))‖ ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (-ε t * ‖dxe t‖ ^ 2)) :=
      (hD.norm.pow 2).const_mul (-ε t)
    have h2 : Filter.Tendsto
        (fun h : ℝ => (ε t - ε (t + h)) / h *
          inner ℝ (xe (ε (t + h))) (h⁻¹ • (xe (ε (t + h)) - xe (ε t))))
        (𝓝[≠] (0 : ℝ)) (𝓝 ((-deriv ε t) * inner ℝ (xe (ε t)) (dxe t))) :=
      hquot.mul (hxs.inner hD)
    exact h1.add h2
  have hlim_nonneg : 0 ≤ -ε t * ‖dxe t‖ ^ 2 + (-deriv ε t) * inner ℝ (xe (ε t)) (dxe t) :=
    ge_of_tendsto hlim hineq
  have hfinal : ‖dxe t‖ ^ 2 ≤ -deriv ε t / ε t * inner ℝ (dxe t) (xe (ε t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hεpos]
    have := hlim_nonneg
    rw [← real_inner_comm (xe (ε t)) (dxe t)] at this
    linarith
  exact hfinal

/-- **Lemma 2** (the paper's statement).  For a convex `C¹` function `f` whose viscosity curve
`ε ↦ x_ε` is the one selected by `IsViscosityCurve`:

* (i) `d/dt (φ_t(x_{ε(t)})) = ε̇(t)/2 * ‖x_{ε(t)}‖²` for every `t ≥ t0` with `ε t > 0`;
* (ii) for a.e. `t ≥ t0`, `‖d/dt x_{ε(t)}‖² ≤ -ε̇(t)/ε(t) * ⟪d/dt x_{ε(t)}, x_{ε(t)}⟫`,
  hence `‖d/dt x_{ε(t)}‖ ≤ -ε̇(t)/ε(t) * ‖x_{ε(t)}‖`.

Both are proved above rather than assumed; the only hypothesis of analytic character left is
the a.e. differentiability of `t ↦ x_{ε(t)}`, which the paper obtains from the local Lipschitz
continuity of the viscosity curve (Rademacher). -/
theorem viscosity_curve_estimates
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (ε : ℝ → ℝ) (xe dxe : ℝ → H) (t0 : ℝ)
    (hf : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ u : H, ∀ w : H,
      HasDerivAt (fun s : ℝ => f (u + s • w)) (inner ℝ (grad u) w) 0)
    (hcurve : IsViscosityCurve f grad xe)
    (hε : ∀ t ≥ t0, 0 < ε t) (hεcont : ∀ t ≥ t0, ContinuousAt ε t)
    (hεmono : AntitoneOn ε (Set.Ici t0)) (hεC1 : ContDiff ℝ 1 ε)
    (hdxe : ∀ᶠ t in MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ici t0)),
      HasDerivAt (fun s => xe (ε s)) (dxe t) t) :
    (∀ t ≥ t0, deriv (fun s => regularizedFunction f ε s (xe (ε s))) t =
        deriv ε t / 2 * ‖xe (ε t)‖ ^ 2) ∧
    (∀ᶠ t in MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ici t0)),
        ‖dxe t‖ ^ 2 ≤ -deriv ε t / ε t * inner ℝ (dxe t) (xe (ε t))) ∧
    (∀ᶠ t in MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ici t0)),
        ‖dxe t‖ ≤ -deriv ε t / ε t * ‖xe (ε t)‖) := by
  have hmin := hcurve.2.1
  have hstat := hcurve.2.2.1
  have hlarge : ∀ᶠ t in MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ici t0)),
      t0 ≤ t := by
    simpa only [Set.mem_Ici] using MeasureTheory.ae_restrict_mem measurableSet_Ici
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have h := lemma2_regularized_value_hasDerivAt f ε xe t (hε t ht) (hεcont t ht)
      (((hεC1.differentiable (by norm_num)) t).hasDerivAt) hmin
      (viscosityCurve_continuousAt f grad xe hcurve (hε t ht))
    simpa [regularizedFunction] using h.deriv
  · filter_upwards [hdxe, hlarge] with t hd ht
    exact lemma2_viscosity_deriv_ineq f grad ε xe dxe t hf hgrad hstat (hε t ht)
      (hεcont t ht) (((hεC1.differentiable (by norm_num)) t).hasDerivAt)
      (viscosityCurve_continuousAt f grad xe hcurve (hε t ht)) hd
  · filter_upwards [hdxe, hlarge] with t hd ht
    have hmain := lemma2_viscosity_deriv_ineq f grad ε xe dxe t hf hgrad hstat (hε t ht)
      (hεcont t ht) (((hεC1.differentiable (by norm_num)) t).hasDerivAt)
      (viscosityCurve_continuousAt f grad xe hcurve (hε t ht)) hd
    have hderiv_nonpos : deriv ε t ≤ 0 :=
      deriv_nonpos_of_antitoneOn_Ici ((hεC1.differentiable (by norm_num)) t)
        (fun y hy => hεmono ht (ht.trans hy) hy)
    exact norm_le_of_sq_le_inner_mul (dxe t) (xe (ε t)) (-deriv ε t / ε t)
      (div_nonneg (neg_nonneg.mpr hderiv_nonpos) (hε t ht).le) hmain

end AttouchBalhagChbaniRiahi2022
