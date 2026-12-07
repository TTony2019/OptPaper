import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.def_4
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_1
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_2

namespace AttouchBalhagChbaniRiahi2022

open MeasureTheory

private theorem gamma_square_inv_square (r : ℝ) (hr : r ≠ 0) :
    r ^ 2 * (r⁻¹) ^ 2 = 1 := by
  field_simp

private theorem gamma_inv_inv (r : ℝ) : (r⁻¹)⁻¹ = r := by
  simp

/-- The elementary coefficient computation used in the specialized energy. -/
private theorem weight_deriv (t₀ : ℝ) (Γ b : ℝ → ℝ)
    (hΓ_diff : ContDiffOn ℝ 1 Γ (Set.Ici t₀))
    (hb_diff : ContDiffOn ℝ 1 b (Set.Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    deriv (fun s => Γ s ^ 2 * b s) t =
      2 * Γ t * deriv Γ t * b t + Γ t ^ 2 * deriv b t := by
  have hIci : Set.Ici t₀ ∈ nhds t := Ici_mem_nhds ht
  have hΓ : HasDerivAt Γ (deriv Γ t) t :=
    (hΓ_diff.differentiableOn one_ne_zero t (le_of_lt ht)).differentiableAt hIci |>.hasDerivAt
  have hb : HasDerivAt b (deriv b t) t :=
    (hb_diff.differentiableOn one_ne_zero t (le_of_lt ht)).differentiableAt hIci |>.hasDerivAt
  change deriv (Γ ^ 2 * b) t = _
  rw [(hΓ.pow 2).mul hb |>.deriv]
  simp only [Pi.pow_apply]
  ring

/-- Condition (12) is precisely nonnegativity of the specialized dissipation. -/
private theorem dissipation_nonneg (t₀ : ℝ) (γ b Γ : ℝ → ℝ)
    (hΓ_diff : ContDiffOn ℝ 1 Γ (Set.Ici t₀))
    (hb_diff : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hΓ_ode : ∀ t > t₀, deriv Γ t = γ t * Γ t - 1)
    (hΓ_pos : ∀ t ∈ Set.Ici t₀, 0 < Γ t)
    (hb : ∀ t > t₀,
      Γ t * deriv b t ≤ b t * (3 - 2 * γ t * Γ t))
    {t : ℝ} (ht : t₀ < t) :
    0 ≤ Γ t * b t - deriv (fun s => Γ s ^ 2 * b s) t := by
  rw [weight_deriv t₀ Γ b hΓ_diff hb_diff ht, hΓ_ode t ht]
  have hinner : 0 ≤ b t * (3 - 2 * γ t * Γ t) - Γ t * deriv b t := by
    linarith [hb t ht]
  calc
    0 ≤ Γ t * (b t * (3 - 2 * γ t * Γ t) - Γ t * deriv b t) :=
      mul_nonneg (le_of_lt (hΓ_pos t (le_of_lt ht))) hinner
    _ = Γ t * b t -
        (2 * Γ t * (γ t * Γ t - 1) * b t + Γ t ^ 2 * deriv b t) := by ring

private theorem specialized_energy_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (b Γ : ℝ → ℝ) (z : H)
    (hz : z ∈ Optimization.argminSet f)
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    0 ≤ Γ t ^ 2 * b t * (f (x t) - f z) +
      ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2 := by
  have hgap : 0 ≤ f (x t) - f z := sub_nonneg.mpr (hz (x t))
  have hweight : 0 ≤ Γ t ^ 2 * b t := by
    exact mul_nonneg (sq_nonneg _) (le_of_lt (hb_pos t ht))
  exact add_nonneg (mul_nonneg hweight hgap) (div_nonneg (sq_nonneg _) (by norm_num))

/-- The supporting-hyperplane inequality obtained by restricting to an affine line. -/
private theorem convex_gap_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f) (u v : H) :
    f u - f v ≤ inner ℝ (gradient f u) (u - v) := by
  let L : ℝ → H := AffineMap.lineMap u v
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconv.comp_affineMap (AffineMap.lineMap u v)
  have hLderiv : HasDerivAt L (v - u) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id 0).smul_const (v - u)) using 1
    · ext s
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hderiv : HasDerivAt (fun s : ℝ => f (L s))
      (inner ℝ (gradient f u) (v - u)) 0 := by
    have hfL : HasFDerivAt f (innerSL ℝ (gradient f u)) (L 0) := by
      convert (hdf u).hasFDerivAt using 1
      ext w
      exact inner_gradient_left (hdf u)
      simp [L, AffineMap.lineMap_apply_module']
    simpa [L, AffineMap.lineMap_apply_module'] using hfL.comp_hasDerivAt 0 hLderiv
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradient f u) (v - u) = -inner ℝ (gradient f u) (u - v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

/-- Derivative of the Lyapunov energy along a classical `β = 0` trajectory. -/
private theorem specialized_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ b Γ : ℝ → ℝ) (z : H)
    (hf : Differentiable ℝ f)
    (hx_regular : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (higs : IsClassicalIGSSolution t₀ f x γ 0 b)
    (hΓ_diff : ContDiffOn ℝ 1 Γ (Set.Ici t₀))
    (hb_diff : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hΓ_ode : ∀ t > t₀, deriv Γ t = γ t * Γ t - 1)
    {t : ℝ} (ht : t₀ < t) :
    deriv (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
      ‖x s - z + Γ s • deriv x s‖ ^ 2 / 2) t =
      deriv (fun s => Γ s ^ 2 * b s) t * (f (x t) - f z) -
        Γ t * b t * inner ℝ (gradient f (x t)) (x t - z) := by
  have htIci : t ∈ Set.Ici t₀ := le_of_lt ht
  have hIci : Set.Ici t₀ ∈ nhds t := Ici_mem_nhds ht
  have hx1 : HasDerivAt x (deriv x t) t :=
    (hx_regular.differentiableOn (by norm_num) t htIci).differentiableAt hIci |>.hasDerivAt
  have hxCD : ContDiffAt ℝ 2 x t := (hx_regular t htIci).contDiffAt hIci
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    (hxCD.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasDerivAt
  have hΓ' : HasDerivAt Γ (deriv Γ t) t :=
    (hΓ_diff.differentiableOn one_ne_zero t htIci).differentiableAt hIci |>.hasDerivAt
  have hb' : HasDerivAt b (deriv b t) t :=
    (hb_diff.differentiableOn one_ne_zero t htIci).differentiableAt hIci |>.hasDerivAt
  have hxddot : deriv (deriv x) t = -γ t • deriv x t - b t • gradient f (x t) := by
    have hv : derivWithin x (Set.Ici t₀) =ᶠ[nhds t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact derivWithin_of_mem_nhds (Ici_mem_nhds hu)
    have h := (higs.2.2 t htIci).2.2
    rw [derivWithin_of_mem_nhds hIci, hv.deriv_eq,
      derivWithin_of_mem_nhds hIci] at h
    simp only [Pi.zero_apply, zero_smul, add_zero] at h
    have h' : deriv (deriv x) t + (γ t • deriv x t + b t • gradient f (x t)) = 0 := by
      simpa only [add_assoc] using h
    calc
      deriv (deriv x) t = -(γ t • deriv x t + b t • gradient f (x t)) :=
        eq_neg_of_add_eq_zero_left h'
      _ = -γ t • deriv x t - b t • gradient f (x t) := by module
  have hfx : HasDerivAt (fun s => f (x s))
      (inner ℝ (gradient f (x t)) (deriv x t)) t := by
    have hcomp := (hf (x t)).hasFDerivAt.comp t hx1.hasFDerivAt
    convert hcomp.hasDerivAt using 1
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact inner_gradient_left (hf (x t))
  have hw : HasDerivAt (fun s => Γ s ^ 2 * b s)
      (deriv (fun s => Γ s ^ 2 * b s) t) t := by
    convert ((hΓ'.pow 2).mul hb') using 1
    rw [weight_deriv t₀ Γ b hΓ_diff hb_diff ht]
    simp only [Pi.pow_apply]
    ring
  have hu : HasDerivAt (fun s => x s - z + Γ s • deriv x s)
      (-(Γ t * b t) • gradient f (x t)) t := by
    convert (hx1.sub_const z).add (hΓ'.smul hx2) using 1
    rw [hΓ_ode t ht, hxddot]
    module
  have henergy := (hw.mul (hfx.sub_const (f z))).add ((hu.norm_sq.div_const 2))
  convert henergy.deriv using 1
  rw [inner_smul_right, inner_add_left, inner_smul_left,
    real_inner_comm (x t - z) (gradient f (x t)),
    real_inner_comm (deriv x t) (gradient f (x t))]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- A nonnegative locally integrable function with bounded tail primitives is
integrable on that tail.  Local integrability is only needed away from the
left endpoint. -/
private theorem integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local
    {a : ℝ} {g : ℝ → ℝ} (hlocal : ∀ R > a, MeasureTheory.IntegrableOn g (Set.Ioc a R))
    (hnonneg : ∀ t > a, 0 ≤ g t) (B : ℝ)
    (hbound : ∀ R ≥ a, ∫ t in a..R, g t ≤ B) :
    MeasureTheory.IntegrableOn g (Set.Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded B a
    (b := fun t : ℝ => t) ?_ Filter.tendsto_id ?_
  · intro R
    rcases lt_or_ge a R with hR | hR
    · exact hlocal R hR
    · rw [Set.Ioc_eq_empty_of_le hR]
      exact MeasureTheory.integrableOn_empty
  · filter_upwards [Filter.eventually_ge_atTop a] with R hR
    have hnorm : (∫ t in a..R, ‖g t‖) = ∫ t in a..R, g t := by
      rw [intervalIntegral.integral_of_le hR]
      rw [intervalIntegral.integral_of_le hR]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.norm_of_nonneg (hnonneg t ht.1)
    rw [hnorm]
    exact hbound R hR

/-- Energy and dissipation bounds before taking the distance to the minimizer set. -/
private theorem theorem_3_1_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ b Γ : ℝ → ℝ) (z : H)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f)
    (hx : IsClassicalIGSSolution t₀ f x γ 0 b) (hz : z ∈ Optimization.argminSet f)
    (hΓ : SatisfiesGammaScaleIdentity t₀ γ Γ (pGamma t₀ γ))
    (hΓ_pos : ∀ t ∈ Set.Ici t₀, 0 < Γ t)
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t)
    (hΓ_diff : ContDiffOn ℝ 1 Γ (Set.Ici t₀))
    (hb_diff : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hgamma_cont : ContinuousOn γ (Set.Ici t₀))
    (hb_right : ∀ t ∈ Set.Ici t₀,
      Γ t * derivWithin b (Set.Ici t₀) t ≤ b t * (3 - 2 * γ t * Γ t)) :
    AntitoneOn (fun t => Γ t ^ 2 * b t * (f (x t) - f z) + ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2) (Set.Ici t₀) ∧
      HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => (Γ t ^ 2 * b t)⁻¹) ∧
      (∀ t ∈ Set.Ici t₀, Γ t ^ 2 * b t * (f (x t) - f z) ≤
        Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) + ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2) ∧
      TailIntegrable t₀ (fun t => Γ t *
        (b t * (3 - 2 * γ t * Γ t) - Γ t * derivWithin b (Set.Ici t₀) t) *
        (f (x t) - Optimization.minimumValue f)) := by
  have hx_regular := hx.1
  have hfx_cont : ContinuousOn (fun t => f (x t)) (Set.Ici t₀) :=
    hf.2.continuous.continuousOn.comp hx_regular.continuousOn (Set.mapsTo_univ x _)
  have hΓ_ode : ∀ t > t₀, deriv Γ t = γ t * Γ t - 1 := by
    intro t ht
    have h := hΓ.2.1 t ht.le
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at h
    linarith
  have hb : ∀ t > t₀, Γ t * deriv b t ≤ b t * (3 - 2 * γ t * Γ t) := by
    intro t ht
    simpa only [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] using hb_right t ht.le
  have hE_ac (u v : ℝ) (hu : t₀ ≤ u) (huv : u ≤ v) :
      AbsolutelyContinuousOnInterval
        (fun t => Γ t ^ 2 * b t * (f (x t) - f z) +
          ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2) u v := by
    have hv := hx_regular.derivWithin (m := 1) (uniqueDiffOn_Ici t₀) (by norm_num)
    have hxf : ContDiffOn ℝ 1 x (Set.Ici t₀) := hx_regular.of_le (by norm_num)
    have hcomp : ContDiffOn ℝ 1 (fun t => f (x t)) (Set.Ici t₀) := by
      apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).2
      refine ⟨hf.2.comp_differentiableOn (hxf.differentiableOn one_ne_zero), ?_⟩
      refine (ContinuousOn.inner (𝕜 := ℝ) hx.2.1.continuousOn hv.continuousOn).congr ?_
      intro t ht
      have hdx := (hxf.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      change derivWithin (f ∘ x) (Set.Ici t₀) t =
        inner ℝ (gradient f (x t)) (derivWithin x (Set.Ici t₀) t)
      rw [((hf.2 (x t)).hasFDerivAt.comp_hasDerivWithinAt t hdx).derivWithin
        (uniqueDiffOn_Ici t₀ t ht)]
      exact (inner_gradient_left (hf.2 (x t))).symm
    have hfx : ContDiffOn ℝ 1 (fun t => f (x t) - f z) (Set.Ici t₀) :=
      hcomp.sub contDiffOn_const
    have huu : ContDiffOn ℝ 1
        (fun t => x t - z + Γ t • derivWithin x (Set.Ici t₀) t) (Set.Ici t₀) :=
      (hxf.sub contDiffOn_const).add (hΓ_diff.smul hv)
    have hk : ContDiffOn ℝ 1
        (fun t => ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2)
        (Set.Ici t₀) := by
      simpa only [div_eq_mul_inv] using
        (huu.norm_sq ℝ).mul (contDiffOn_const (𝕜 := ℝ) (c := (2 : ℝ)⁻¹))
    have hE : ContDiffOn ℝ 1
        (fun t => Γ t ^ 2 * b t * (f (x t) - f z) +
          ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2) (Set.Ici t₀) :=
      (((hΓ_diff.pow 2).mul hb_diff).mul hfx).add hk
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply hE.mono
    rw [Set.uIcc_of_le huv]
    exact Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hu)
  have hE_deriv (t : ℝ) (ht : t₀ < t) :
      deriv (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
        ‖x s - z + Γ s • derivWithin x (Set.Ici t₀) s‖ ^ 2 / 2) t =
      deriv (fun s => Γ s ^ 2 * b s) t * (f (x t) - f z) -
        Γ t * b t * inner ℝ (gradient f (x t)) (x t - z) := by
    have he : (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
        ‖x s - z + Γ s • derivWithin x (Set.Ici t₀) s‖ ^ 2 / 2) =ᶠ[nhds t]
        (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
          ‖x s - z + Γ s • deriv x s‖ ^ 2 / 2) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hu)]
    rw [he.deriv_eq]
    exact specialized_energy_deriv t₀ f x γ b Γ z hf.2 hx_regular hx
      hΓ_diff hb_diff hΓ_ode ht
  have hminimum : Optimization.minimumValue f = f z :=
    Optimization.minimumValue_eq_of_mem_argminSet f hz
  have hdissipation : ∀ ⦃t : ℝ⦄, t₀ < t →
      0 ≤ Γ t * b t - deriv (fun s => Γ s ^ 2 * b s) t := by
    intro t ht
    exact dissipation_nonneg t₀ γ b Γ hΓ_diff hb_diff hΓ_ode hΓ_pos hb ht
  have henergy_nonneg : ∀ ⦃t : ℝ⦄, t ∈ Set.Ici t₀ →
      0 ≤ Γ t ^ 2 * b t * (f (x t) - f z) +
        ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2 := by
    intro t ht
    exact specialized_energy_nonneg t₀ f x b Γ z hz hb_pos ht
  have hderiv_nonpos : ∀ ⦃t : ℝ⦄, t₀ < t →
      deriv (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
        ‖x s - z + Γ s • derivWithin x (Set.Ici t₀) s‖ ^ 2 / 2) t ≤ 0 := by
    intro t ht
    have hgap : 0 ≤ f (x t) - f z := sub_nonneg.mpr (hz (x t))
    have hcoef : 0 ≤ Γ t * b t - deriv (fun s => Γ s ^ 2 * b s) t := hdissipation ht
    have hsupport := convex_gap_le_inner_gradient f hf.1 hf.2 (x t) z
    have hΓb : 0 ≤ Γ t * b t :=
      mul_nonneg (le_of_lt (hΓ_pos t (le_of_lt ht))) (le_of_lt (hb_pos t (le_of_lt ht)))
    have hinter : Γ t * b t * (f (x t) - f z) ≤
        Γ t * b t * inner ℝ (gradient f (x t)) (x t - z) :=
      mul_le_mul_of_nonneg_left hsupport hΓb
    have hweight : deriv (fun s => Γ s ^ 2 * b s) t * (f (x t) - f z) ≤
        Γ t * b t * (f (x t) - f z) := by
      apply mul_le_mul_of_nonneg_right
      · linarith
      · exact hgap
    rw [hE_deriv t ht]
    linarith
  have hmono : AntitoneOn (fun t => Γ t ^ 2 * b t * (f (x t) - f z) +
      ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2) (Set.Ici t₀) := by
    intro s hs t ht hst
    have hAC := hE_ac s t hs hst
    have hderiv_int := hAC.intervalIntegrable_deriv
    have haederiv : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.Icc s t)),
        deriv (fun q => Γ q ^ 2 * b q * (f (x q) - f z) +
          ‖x q - z + Γ q • derivWithin x (Set.Ici t₀) q‖ ^ 2 / 2) r ≤ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ r : ℝ, r ≠ t₀ := MeasureTheory.Measure.ae_ne _ t₀
      filter_upwards [hne] with r hr hrs
      exact hderiv_nonpos (lt_of_le_of_ne (hs.trans hrs.1) (Ne.symm hr))
    have hint := intervalIntegral.integral_mono_ae_restrict hst hderiv_int
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume s t)
      haederiv
    rw [hAC.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
    linarith
  have hpointwise : ∀ t ∈ Set.Ici t₀, Γ t ^ 2 * b t * (f (x t) - f z) ≤
      Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) +
        ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2 := by
    intro t ht
    have hkin : 0 ≤ ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2 :=
      div_nonneg (sq_nonneg _) (by norm_num)
    have hE := hmono (show t₀ ∈ Set.Ici t₀ by simp) ht ht
    linarith
  have hrate : HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => (Γ t ^ 2 * b t)⁻¹) := by
    rw [HasRate, Asymptotics.isBigO_iff]
    refine ⟨Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) +
      ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2, ?_⟩
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    have htIci : t ∈ Set.Ici t₀ := ht
    have hgap : 0 ≤ f (x t) - f z := sub_nonneg.mpr (hz (x t))
    have hweight : 0 < Γ t ^ 2 * b t :=
      mul_pos (sq_pos_of_pos (hΓ_pos t htIci)) (hb_pos t htIci)
    have hE0 : 0 ≤ Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) +
        ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2 :=
      henergy_nonneg (show t₀ ∈ Set.Ici t₀ by simp)
    rw [hminimum, Real.norm_eq_abs, abs_of_nonneg hgap,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hweight.le)]
    rw [show (Γ t ^ 2 * b t)⁻¹ = 1 / (Γ t ^ 2 * b t) by field_simp]
    calc
      f (x t) - f z ≤
          (Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) + ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2) /
            (Γ t ^ 2 * b t) :=
        (le_div_iff₀ hweight).2 (by simpa [mul_comm] using hpointwise t htIci)
      _ = (Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) + ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2) *
            (1 / (Γ t ^ 2 * b t)) := by field_simp
  refine ⟨hmono, hrate, hpointwise, ?_⟩
  rw [TailIntegrable, hminimum]
  have hdissipation_explicit : ∀ ⦃t : ℝ⦄, t₀ < t →
      0 ≤ Γ t * (b t * (3 - 2 * γ t * Γ t) - Γ t * deriv b t) := by
    intro t ht
    apply mul_nonneg (le_of_lt (hΓ_pos t (le_of_lt ht)))
    linarith [hb t ht]
  have hdissipation_eq : ∀ ⦃t : ℝ⦄, t₀ < t →
      Γ t * (b t * (3 - 2 * γ t * Γ t) - Γ t * deriv b t) =
        Γ t * b t - deriv (fun s => Γ s ^ 2 * b s) t := by
    intro t ht
    rw [weight_deriv t₀ Γ b hΓ_diff hb_diff ht, hΓ_ode t ht]
    ring
  have hdissipation_deriv_bound : ∀ ⦃t : ℝ⦄, t₀ < t →
      Γ t * (b t * (3 - 2 * γ t * Γ t) - Γ t * deriv b t) * (f (x t) - f z) ≤
        -deriv (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
          ‖x s - z + Γ s • derivWithin x (Set.Ici t₀) s‖ ^ 2 / 2) t := by
    intro t ht
    have hsupport := convex_gap_le_inner_gradient f hf.1 hf.2 (x t) z
    have hcoef : 0 ≤ Γ t * b t - deriv (fun s => Γ s ^ 2 * b s) t := hdissipation ht
    have hΓb : 0 ≤ Γ t * b t :=
      mul_nonneg (le_of_lt (hΓ_pos t (le_of_lt ht))) (le_of_lt (hb_pos t (le_of_lt ht)))
    have hinter : Γ t * b t * (f (x t) - f z) ≤
        Γ t * b t * inner ℝ (gradient f (x t)) (x t - z) :=
      mul_le_mul_of_nonneg_left hsupport hΓb
    rw [hdissipation_eq ht,
      hE_deriv t ht]
    linarith
  let E : ℝ → ℝ := fun t => Γ t ^ 2 * b t * (f (x t) - f z) +
    ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2
  let D : ℝ → ℝ := fun t =>
    Γ t * (b t * (3 - 2 * γ t * Γ t) - Γ t * deriv b t) * (f (x t) - f z)
  have hD_nonneg : ∀ t > t₀, 0 ≤ D t := by
    intro t ht
    exact mul_nonneg (hdissipation_explicit ht) (sub_nonneg.mpr (hz (x t)))
  have hD_local : ∀ R > t₀, MeasureTheory.IntegrableOn D (Set.Ioc t₀ R) := by
    intro R hR
    let Dwithin : ℝ → ℝ := fun t => Γ t *
      (b t * (3 - 2 * γ t * Γ t) - Γ t * derivWithin b (Set.Ici t₀) t) *
        (f (x t) - f z)
    have hΓcont : ContinuousOn Γ (Set.Icc t₀ R) :=
      hΓ_diff.continuousOn.mono Set.Icc_subset_Ici_self
    have hbcont : ContinuousOn b (Set.Icc t₀ R) :=
      hb_diff.continuousOn.mono Set.Icc_subset_Ici_self
    have hγcont : ContinuousOn γ (Set.Icc t₀ R) :=
      hgamma_cont.mono Set.Icc_subset_Ici_self
    have hbderivcont : ContinuousOn (derivWithin b (Set.Ici t₀)) (Set.Icc t₀ R) :=
      (hb_diff.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)).mono
        Set.Icc_subset_Ici_self
    have hfxcont : ContinuousOn (fun t => f (x t)) (Set.Icc t₀ R) :=
      hfx_cont.mono Set.Icc_subset_Ici_self
    have hinnercont : ContinuousOn (fun t => b t * (3 - 2 * γ t * Γ t) -
        Γ t * derivWithin b (Set.Ici t₀) t) (Set.Icc t₀ R) := by
      exact (hbcont.mul
        ((continuousOn_const : ContinuousOn (fun _ : ℝ => (3 : ℝ)) (Set.Icc t₀ R)).sub
          (((continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Icc t₀ R)).mul hγcont).mul
            hΓcont))).sub (hΓcont.mul hbderivcont)
    have hgapcont : ContinuousOn (fun t => f (x t) - f z) (Set.Icc t₀ R) :=
      hfxcont.sub (continuousOn_const : ContinuousOn (fun _ : ℝ => f z) (Set.Icc t₀ R))
    have hDwithincont : ContinuousOn Dwithin (Set.Icc t₀ R) := by
      dsimp [Dwithin]
      simpa only [Pi.mul_apply] using (hΓcont.mul hinnercont).mul hgapcont
    have hDwithin : MeasureTheory.IntegrableOn Dwithin (Set.Ioc t₀ R) :=
      hDwithincont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine hDwithin.congr_fun ?_ measurableSet_Ioc
    intro t ht
    dsimp [D, Dwithin]
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
  have hD_bound : ∀ R ≥ t₀, ∫ t in t₀..R, D t ≤ E t₀ := by
    intro R hR
    have hACR := hE_ac t₀ R le_rfl hR
    have hderivInt := hACR.intervalIntegrable_deriv
    have hDInt : IntervalIntegrable D MeasureTheory.volume t₀ R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      rcases hR.eq_or_lt with rfl | hR
      · rw [Set.Ioc_self]
        exact MeasureTheory.integrableOn_empty
      · exact hD_local R hR
    have hAEraw : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc t₀ R)),
        D t ≤ -deriv (fun s => Γ s ^ 2 * b s * (f (x s) - f z) +
          ‖x s - z + Γ s • derivWithin x (Set.Ici t₀) s‖ ^ 2 / 2) t := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have hne : ∀ᵐ t : ℝ, t ≠ t₀ := MeasureTheory.Measure.ae_ne _ t₀
      filter_upwards [hne] with t hne ht
      exact hdissipation_deriv_bound (lt_of_le_of_ne ht.1 (Ne.symm hne))
    have hAE : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc t₀ R)), D t ≤ -deriv E t := by
      simpa [E] using hAEraw
    have hle := intervalIntegral.integral_mono_ae_restrict hR hDInt hderivInt.neg hAE
    have hER : 0 ≤ E R := henergy_nonneg hR
    dsimp [D, E] at hle hER ⊢
    rw [intervalIntegral.integral_neg, hACR.integral_deriv_eq_sub] at hle
    linarith
  have hD_int := integrableOn_Ici_of_nonneg_intervalIntegral_bounded_local
    hD_local hD_nonneg (E t₀) hD_bound
  rw [integrableOn_Ici_iff_integrableOn_Ioi] at hD_int ⊢
  apply hD_int.congr_fun _ measurableSet_Ioi
  intro t ht
  dsimp [D]
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

private theorem gammaScale_positive_and_c1_for31 {t₀ : ℝ} {γ Γ : ℝ → ℝ}
    (hΓ : SatisfiesGammaScaleIdentity t₀ γ Γ (pGamma t₀ γ))
    (hγ : ContinuousOn γ (Set.Ici t₀)) :
    (∀ t ∈ Set.Ici t₀, 0 < Γ t) ∧ ContDiffOn ℝ 1 Γ (Set.Ici t₀) := by
  have h₀ := hΓ.1.1
  rw [hΓ.1.2.2]
  let p := pGamma t₀ γ
  let q : ℝ → ℝ := fun t => (p t)⁻¹
  have hp (t : ℝ) : 0 < p t := Real.exp_pos _
  have hq (t : ℝ) : 0 < q t := inv_pos.mpr (hp t)
  have hprimitive (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Ici t₀)) :
      ContDiffOn ℝ 1 (fun t => ∫ s in t₀..t, g s) (Set.Ici t₀) := by
    let g' : ℝ → ℝ := fun t => g (max t t₀)
    have hg' : Continuous g' :=
      hg.comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t t₀)
    have hd (t : ℝ) (ht : t ∈ Set.Ici t₀) :
        HasDerivWithinAt (fun u => ∫ s in t₀..u, g s) (g t) (Set.Ici t₀) t := by
      have hderiv := intervalIntegral.integral_hasDerivAt_right (hg'.intervalIntegrable t₀ t)
        hg'.stronglyMeasurable.stronglyMeasurableAtFilter hg'.continuousAt
      have heq : Set.EqOn (fun u => ∫ s in t₀..u, g s)
          (fun u => ∫ s in t₀..u, g' s) (Set.Ici t₀) := by
        intro u hu
        apply intervalIntegral.integral_congr
        intro s hs
        rw [Set.uIcc_of_le (Set.mem_Ici.mp hu)] at hs
        simp [g', max_eq_left hs.1]
      simpa only [g', max_eq_left (Set.mem_Ici.mp ht)] using
        hderiv.hasDerivWithinAt.congr heq (heq ht)
    apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).2
    refine ⟨fun t ht => (hd t ht).differentiableWithinAt, hg.congr ?_⟩
    exact fun t ht => (hd t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hpC1 : ContDiffOn ℝ 1 p (Set.Ici t₀) := (hprimitive γ hγ).exp
  have hqcont : ContinuousOn q (Set.Ici t₀) :=
    hpC1.continuousOn.inv₀ (fun t _ => (hp t).ne')
  constructor
  · intro t ht
    have hint : MeasureTheory.IntegrableOn q (Set.Ici t) :=
      h₀.mono_set (Set.Ici_subset_Ici.mpr ht)
    have hsupp : Function.support q = Set.univ := by
      ext s
      simp [(hq s).ne']
    have htail : 0 < ∫ s in Set.Ici t, q s := by
      apply (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall (fun s => (hq s).le)) hint).2
      rw [hsupp, Set.univ_inter, Real.volume_Ici]
      exact ENNReal.zero_lt_top
    exact mul_pos (hp t) htail
  · have heq : Set.EqOn
        (fun t => (∫ s in Set.Ici t₀, q s) - ∫ s in t₀..t, q s)
        (fun t => ∫ s in Set.Ici t, q s) (Set.Ici t₀) := by
      intro t ht
      change (∫ s in Set.Ici t₀, q s) - (∫ s in t₀..t, q s) =
        ∫ s in Set.Ici t, q s
      rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
        ← intervalIntegral.integral_Ioi_sub_Ioi (h₀.mono_set Set.Ioi_subset_Ici_self) ht]
      ring
    exact hpC1.mul ((contDiffOn_const.sub (hprimitive q hqcont)).congr fun t ht => (heq ht).symm)

/-- Theorem 3.1, including the initial-distance bound in (15). -/
theorem theorem_3_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (f : H → ℝ) (x : ℝ → H) (γ b Γ : ℝ → ℝ) (z : H)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f)
    (hmin : (Optimization.argminSet f).Nonempty)
    (hx : IsClassicalIGSSolution t₀ f x γ 0 b) (hz : z ∈ Optimization.argminSet f)
    (hΓ : SatisfiesGammaScaleIdentity t₀ γ Γ (pGamma t₀ γ))
    (hb_pos : ∀ t ∈ Set.Ici t₀, 0 < b t)
    (hb_diff : ContDiffOn ℝ 1 b (Set.Ici t₀))
    (hgamma_cont : ContinuousOn γ (Set.Ici t₀))
    (hb : ∀ t ∈ Set.Ici t₀,
      Γ t * derivWithin b (Set.Ici t₀) t ≤ b t * (3 - 2 * γ t * Γ t)) :
    AntitoneOn (fun t => Γ t ^ 2 * b t * (f (x t) - f z) +
      ‖x t - z + Γ t • derivWithin x (Set.Ici t₀) t‖ ^ 2 / 2) (Set.Ici t₀) ∧
    HasRate (fun t => f (x t) - Optimization.minimumValue f) (fun t => (Γ t ^ 2 * b t)⁻¹) ∧
    (∀ t ∈ Set.Ici t₀, Γ t ^ 2 * b t * (f (x t) - f z) ≤
      Γ t₀ ^ 2 * b t₀ * (f (x t₀) - f z) +
        ‖x t₀ - z + Γ t₀ • derivWithin x (Set.Ici t₀) t₀‖ ^ 2 / 2) ∧
    (∀ t ∈ Set.Ici t₀, Γ t ^ 2 * b t * (f (x t) - Optimization.minimumValue f) ≤
      Γ t₀ ^ 2 * b t₀ * (f (x t₀) - Optimization.minimumValue f) +
        Metric.infDist (x t₀) (Optimization.argminSet f) ^ 2 +
        Γ t₀ ^ 2 * ‖derivWithin x (Set.Ici t₀) t₀‖ ^ 2) ∧
    TailIntegrable t₀ (fun t => Γ t *
      (b t * (3 - 2 * γ t * Γ t) - Γ t * derivWithin b (Set.Ici t₀) t) *
        (f (x t) - Optimization.minimumValue f)) := by
  obtain ⟨hΓ_pos, hΓ_diff⟩ := gammaScale_positive_and_c1_for31 hΓ hgamma_cont
  have henergy (y : H) (hy : y ∈ Optimization.argminSet f) :=
    theorem_3_1_energy t₀ f x γ b Γ y hf hx hy hΓ hΓ_pos hb_pos hΓ_diff hb_diff
      hgamma_cont hb
  obtain ⟨hmono, hrate, hpointwise, hint⟩ := henergy z hz
  refine ⟨hmono, hrate, hpointwise, ?_, hint⟩
  intro t ht
  let v := derivWithin x (Set.Ici t₀) t₀
  let R := Γ t ^ 2 * b t * (f (x t) - Optimization.minimumValue f) -
    Γ t₀ ^ 2 * b t₀ * (f (x t₀) - Optimization.minimumValue f) - Γ t₀ ^ 2 * ‖v‖ ^ 2
  let δ := Metric.infDist (x t₀) (Optimization.argminSet f)
  suffices R ≤ δ ^ 2 by dsimp [R, δ, v] at this; linarith
  have hδ : 0 ≤ δ := Metric.infDist_nonneg
  by_contra! hlt
  have hR : 0 ≤ R := (sq_nonneg δ).trans hlt.le
  have hsqrt : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR
  have hroot : δ < Real.sqrt R := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg R) h 2
    linarith
  obtain ⟨y, hy, hdist⟩ := (Metric.infDist_lt_iff hmin).mp hroot
  have hbound := (henergy y hy).2.2.1 t ht
  have hminy := Optimization.minimumValue_eq_of_mem_argminSet f hy
  rw [← hminy] at hbound
  have hnorm := norm_add_le (x t₀ - y) (Γ t₀ • v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [norm_smul] at hsq
  have hcross := sq_nonneg (‖x t₀ - y‖ - ‖Γ t₀‖ * ‖v‖)
  have hscale : ‖Γ t₀‖ ^ 2 = Γ t₀ ^ 2 := by
    rw [Real.norm_of_nonneg (hΓ_pos t₀ (by simp)).le]
  have hsmall : R ≤ dist (x t₀) y ^ 2 := by
    rw [dist_eq_norm]
    have hb' : ‖x t₀ - y + Γ t₀ • v‖ ^ 2 / 2 ≤
        ‖x t₀ - y‖ ^ 2 + ‖Γ t₀‖ ^ 2 * ‖v‖ ^ 2 := by nlinarith only [hsq, hcross]
    rw [hscale] at hb'
    change _ ≤ _ + ‖x t₀ - y + Γ t₀ • v‖ ^ 2 / 2 at hbound
    dsimp only [R]
    linarith only [hbound, hb']
  have hsqdist := pow_lt_pow_left₀ hdist dist_nonneg (by decide : (2 : ℕ) ≠ 0)
  linarith

end AttouchBalhagChbaniRiahi2022
