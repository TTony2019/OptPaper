import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.lem_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
namespace AttouchFadiliKungurtsevHessianDamping2023

open Set Filter MeasureTheory
open scoped Topology

private theorem implicit_rates_tail_derivative {q : ℝ → ℝ} {t₀ t : ℝ} (ht : t ∈ Ici t₀)
    (hq : ContinuousOn q (Ici t₀)) (hint : IntegrableOn q (Ioi t₀)) :
    HasDerivWithinAt (fun s ↦ ∫ r in Ioi s, q r) (-q t) (Ici t₀) t := by
  let qExt : ℝ → ℝ := fun s ↦ q (max t₀ s)
  have hqExt : Continuous qExt :=
    hq.comp_continuous (continuous_const.max continuous_id) (fun s ↦ le_max_left t₀ s)
  have hprim : HasDerivAt (fun s ↦ ∫ r in t₀..s, qExt r) (qExt t) t :=
    intervalIntegral.integral_hasDerivAt_right (hqExt.intervalIntegrable t₀ t)
      hqExt.aestronglyMeasurable.stronglyMeasurableAtFilter hqExt.continuousAt
  have hderiv : HasDerivWithinAt
      (fun s ↦ (∫ r in Ioi t₀, q r) - ∫ r in t₀..s, qExt r) (-q t) (Ici t₀) t := by
    simpa only [qExt, max_eq_right (show t₀ ≤ t from ht)] using
      (hprim.const_sub (∫ r in Ioi t₀, q r)).hasDerivWithinAt (s := Ici t₀)
  apply hderiv.congr_of_mem _ ht
  intro s hs
  have hdisj : Disjoint (Ioc t₀ s) (Ioi s) :=
    Set.disjoint_left.mpr fun _ hu hv ↦ (not_lt_of_ge hu.2) hv
  have hsum := setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set (fun _ hu ↦ hu.1))
    (hint.mono_set (show Ioi s ⊆ Ioi t₀ from Ioi_subset_Ioi (show t₀ ≤ s from hs)))
  rw [Ioc_union_Ioi_eq_Ioi hs, ← intervalIntegral.integral_of_le hs] at hsum
  have heq : (∫ r in t₀..s, qExt r) = ∫ r in t₀..s, q r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs] at hr
    exact congrArg q (max_eq_right hr.1)
  rw [heq, hsum, add_sub_cancel_left]

private def implicitRatesNumerator (b γ κ u : ℝ) : ℝ :=
  1 - b * γ * u - b * κ * u ^ 2

private def implicitRatesDenominator (α γ κ u : ℝ) : ℝ :=
  1 - α * γ * u - (α + 1) * κ * u ^ 2

private noncomputable def implicitRatesCoefficient (α b γ κ t : ℝ) : ℝ :=
  t ^ 2 * (implicitRatesNumerator b γ κ t⁻¹ / implicitRatesDenominator α γ κ t⁻¹)

private theorem implicit_rates_coefficients
    (t₀ α b γ κ : ℝ) (ht₀ : 0 < t₀) (hb : 2 < b) (hγ : 0 < γ)
    (hκ : 0 ≤ κ) (hba : b < α - 1) :
    ∃ s ≥ t₀, ∃ da dβ : ℝ → ℝ, ∀ t ∈ Set.Ici s,
      let a := implicitRatesCoefficient α b γ κ
      let β := fun t : ℝ ↦ γ + κ / t
      HasDerivWithinAt a (da t) (Set.Ici s) t ∧
      HasDerivWithinAt β (dβ t) (Set.Ici s) t ∧
      t ^ 2 ≤ a t ∧ γ ≤ β t ∧ da t - b * t ≤ -(b - 2) / 2 * t ∧
      a t * (1 + dβ t - α * (β t / t)) - t ^ 2 + b * t * β t = 0 := by
  let N := implicitRatesNumerator b γ κ
  let D := implicitRatesDenominator α γ κ
  let dN (u : ℝ) := -b * γ - b * κ * (2 * u)
  let dD (u : ℝ) := -α * γ - (α + 1) * κ * (2 * u)
  let A (u : ℝ) := N u / D u
  let dA (u : ℝ) := (dN u * D u - N u * dD u) / D u ^ 2
  have hN : Continuous N := by unfold N implicitRatesNumerator; fun_prop
  have hD : Continuous D := by unfold D implicitRatesDenominator; fun_prop
  have hdN : Continuous dN := by unfold dN; fun_prop
  have hdD : Continuous dD := by unfold dD; fun_prop
  have hD0 : D 0 = 1 := by simp [D, implicitRatesDenominator]
  have hA : ContinuousAt A 0 := hN.continuousAt.div hD.continuousAt (by rw [hD0]; norm_num)
  have hdA : ContinuousAt dA 0 :=
    ((hdN.continuousAt.mul hD.continuousAt).sub (hN.continuousAt.mul hdD.continuousAt)).div
      (hD.continuousAt.pow 2) (by rw [hD0]; norm_num)
  have hDlim : Tendsto (fun t : ℝ ↦ D t⁻¹) atTop (𝓝 1) := by
    rw [← hD0]
    exact hD.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hAlim : Tendsto (fun t : ℝ ↦ A t⁻¹) atTop (𝓝 1) := by
    have hA0 : A 0 = 1 := by simp [A, N, implicitRatesNumerator, hD0]
    rw [← hA0]
    exact hA.tendsto.comp tendsto_inv_atTop_zero
  have hlim : Tendsto (fun t : ℝ ↦ 2 * A t⁻¹ - t⁻¹ * dA t⁻¹) atTop (𝓝 2) := by
    have hconst : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have h := (hconst.mul hAlim).sub
      (tendsto_inv_atTop_zero.mul (hdA.tendsto.comp tendsto_inv_atTop_zero))
    simpa only [mul_one, zero_mul, sub_zero, Function.comp_apply] using h
  have hmid : 2 < (b + 2) / 2 := by linarith
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hDlim.eventually_const_lt zero_lt_one).and
      ((hAlim.eventually_const_lt zero_lt_one).and (hlim.eventually_lt_const hmid)))
  let s := max t₀ T
  refine ⟨s, le_max_left _ _, (fun t ↦ t * (2 * A t⁻¹ - t⁻¹ * dA t⁻¹)),
    (fun t ↦ -(κ / t ^ 2)), ?_⟩
  intro t ht
  have htpos : 0 < t := ht₀.trans_le ((le_max_left t₀ T).trans ht)
  have ht0 := ne_of_gt htpos
  obtain ⟨hDt, hAt, hlt⟩ := hT t ((le_max_right t₀ T).trans ht)
  have hda : HasDerivAt A (dA t⁻¹) t⁻¹ := by
    let u := t⁻¹
    have hu : HasDerivAt (fun u : ℝ ↦ u) 1 u := hasDerivAt_id u
    have hNu : HasDerivAt N (dN u) u := by
      convert ((hu.const_mul (b * γ)).const_sub 1).sub
        ((hu.pow 2).const_mul (b * κ)) using 1 <;>
        simp [N, dN, implicitRatesNumerator, Nat.cast_ofNat, pow_one] <;> ring
    have hDu : HasDerivAt D (dD u) u := by
      convert ((hu.const_mul (α * γ)).const_sub 1).sub
        ((hu.pow 2).const_mul ((α + 1) * κ)) using 1 <;>
        simp [D, dD, implicitRatesDenominator, Nat.cast_ofNat, pow_one] <;> ring
    exact hNu.div hDu (ne_of_gt hDt)
  have hi := (hasDerivAt_id t).inv ht0
  have ha : HasDerivAt (implicitRatesCoefficient α b γ κ)
      (t * (2 * A t⁻¹ - t⁻¹ * dA t⁻¹)) t := by
    have hcomp := hda.comp t hi
    have hmul := ((hasDerivAt_id t).pow 2).mul hcomp
    convert hmul using 1
    simp only [id_eq, Nat.cast_ofNat, mul_one, Function.comp_apply, Pi.pow_apply]
    field_simp [ht0] <;> ring
  have hβ : HasDerivAt (fun t : ℝ ↦ γ + κ / t) (-(κ / t ^ 2)) t := by
    convert (hi.const_mul κ).const_add γ using 1
    simp only [id_eq, div_eq_mul_inv]
    ring
  refine ⟨ha.hasDerivWithinAt, hβ.hasDerivWithinAt, ?_, ?_, ?_, ?_⟩
  · change t ^ 2 ≤ t ^ 2 * (N t⁻¹ / D t⁻¹)
    have hαb : 0 ≤ α - b := by linarith
    have hαb' : 0 ≤ α + 1 - b := by linarith
    have hnd : D t⁻¹ ≤ N t⁻¹ := by
      dsimp [N, D, implicitRatesNumerator, implicitRatesDenominator]
      have h₁ : 0 ≤ (α - b) * γ * t⁻¹ := by positivity
      have h₂ : 0 ≤ (α + 1 - b) * κ * t⁻¹ ^ 2 := by positivity
      nlinarith only [h₁, h₂]
    exact le_mul_of_one_le_right (sq_nonneg t) ((one_le_div hDt).2 hnd)
  · exact le_add_of_nonneg_right (div_nonneg hκ htpos.le)
  · have hmul := mul_le_mul_of_nonneg_left hlt.le htpos.le
    nlinarith only [hmul]
  · have hcoef : 1 + -(κ / t ^ 2) - α * ((γ + κ / t) / t) = D t⁻¹ := by
      dsimp [D, implicitRatesDenominator]
      field_simp [ht0] <;> ring
    rw [hcoef]
    change t ^ 2 * (N t⁻¹ / D t⁻¹) * D t⁻¹ - t ^ 2 + b * t * (γ + κ / t) = 0
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hDt)]
    dsimp [N, implicitRatesNumerator]
    field_simp [ht0] <;> ring

/-- A bounded nonnegative continuous prefix integral is integrable on a tail. -/
private theorem implicit_integrableOn_Ici_of_nonneg_prefix_bound (a K : ℝ) (q : ℝ → ℝ)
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
private theorem implicit_integrableOn_Ici_join_compact (t₀ a : ℝ) (h : t₀ ≤ a)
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

/-- The usual upper quadratic estimate for a function with a Lipschitz gradient. -/
private theorem implicit_lipschitz_gradient_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (gradf : H → H) (L : ℝ)
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hlip : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) (u v : H) :
    f u - f v ≤ inner ℝ (gradf v) (u - v) + L / 2 * ‖u - v‖ ^ 2 := by
  let d : H := u - v
  let φ : ℝ → ℝ := fun t => f (v + t • d)
  let r : ℝ → ℝ := fun t => φ t - t * inner ℝ (gradf v) d -
    (L / 2) * t ^ 2 * ‖d‖ ^ 2
  have hφderiv (t : ℝ) : HasDerivAt φ (inner ℝ (gradf (v + t • d)) d) t := by
    have hline : HasFDerivAt (fun t : ℝ => v + t • d)
        ((1 : ℝ →L[ℝ] ℝ).smulRight d) t := by fun_prop
    have houter : HasFDerivAt f (innerSL ℝ (gradf (v + t • d))) (v + t • d) := by
      simpa [innerSL] using (hgradf (v + t • d)).hasFDerivAt
    convert HasFDerivAt.comp_hasDerivAt t houter hline.hasDerivAt using 1
    simp [innerSL]
  have hrderiv (t : ℝ) : HasDerivAt r
      (inner ℝ (gradf (v + t • d)) d - inner ℝ (gradf v) d - L * t * ‖d‖ ^ 2) t := by
    change HasDerivAt (fun z => φ z - z * inner ℝ (gradf v) d -
      (L / 2) * z ^ 2 * ‖d‖ ^ 2) _ t
    convert ((hφderiv t).sub ((hasDerivAt_id t).mul_const (inner ℝ (gradf v) d))).sub
      (((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖d‖ ^ 2)) using 1
    · ext z
      simp only [Pi.sub_apply, Pi.pow_apply, id_eq]
      ring
    · simp [id]
      ring
  have hrbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv r t ≤ 0 := by
    intro t ht
    rw [(hrderiv t).deriv]
    have ht0 : 0 ≤ t := ht.1
    have hnorm : 0 ≤ ‖d‖ := norm_nonneg _
    have hl := hlip (v + t • d) v
    have hdist : ‖(v + t • d) - v‖ = t * ‖d‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    rw [hdist] at hl
    calc
      inner ℝ (gradf (v + t • d)) d - inner ℝ (gradf v) d - L * t * ‖d‖ ^ 2
          ≤ ‖gradf (v + t • d) - gradf v‖ * ‖d‖ - L * t * ‖d‖ ^ 2 := by
            rw [← inner_sub_left]
            gcongr
            exact real_inner_le_norm _ _
      _ ≤ 0 := by nlinarith
  have hr := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t _ => (hrderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hrderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht => hrbound t (interior_subset ht)) 0 (by simp) 1 (by simp) (by linarith)
  dsimp [r, φ, d] at hr
  norm_num at hr
  linarith

set_option maxHeartbeats 1000000 in
/-- Theorem 3.4: rates and integral estimates for the implicit dynamics. -/
theorem theorem_3_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α γ κ L b : ℝ) (f : H → ℝ) (gradf : H → H)
    (e x dx ddx : ℝ → H) (xstar : H)
    (hα : 3 < α) (hγ : 0 < γ) (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hb : 2 < b) (hba : b < α - 1)
    (hf : ConvexOn ℝ univ f) (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hxstar : ∀ u, f xstar ≤ f u)
    (htrajectory : IsImplicitPerturbedTrajectory α t₀ (fun t => γ + κ / t) f e x dx ddx)
    (hgrad_lipschitz : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (he_continuous : ContinuousOn e (Ici t₀))
    (hpole : ∀ t ∈ Ici t₀, implicitRatesDenominator α γ κ t⁻¹ ≠ 0)
    (hme_integrable : let a := implicitRatesCoefficient α b γ κ
                     let β := fun t : ℝ => γ + κ / t
          IntegrableOn (fun t => max t (max (L * |a t * β t|) (L * |a t| * β t ^ 2)) • e t)
            (Ici t₀)) :
    let β := fun t : ℝ => γ + κ / t
    (∃ C T, t₀ ≤ T ∧ ∀ t, T ≤ t → f (x t + β t • dx t) - sInf (Set.range f) ≤ C / t^2) ∧
    (∃ C T, t₀ ≤ T ∧ ∀ t, T ≤ t → ‖dx t‖ ≤ C / t) ∧
    MeasureTheory.IntegrableOn (fun t => t * (f (x t) - sInf (Set.range f))) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => t^2 * ‖gradf (x t + β t • dx t)‖^2) (Set.Ici t₀) ∧
    MeasureTheory.IntegrableOn (fun t => t * ‖dx t‖^2) (Set.Ici t₀) := by
  let a := implicitRatesCoefficient α b γ κ
  let β (t : ℝ) := γ + κ / t
  let E (t : ℝ) := a t * (f (x t + β t • dx t) - sInf (Set.range f)) +
    (1 / 2 : ℝ) * ‖b • (x t - xstar) + t • dx t‖ ^ 2 +
    b * (α - 1 - b) / 2 * ‖x t - xstar‖ ^ 2
  have ht₀_pos := htrajectory.1
  obtain ⟨A, ht₀A, da, dβ, hcoeff⟩ :=
    implicit_rates_coefficients t₀ α b γ κ ht₀_pos hb hγ hκ hba
  obtain ⟨⟨CE, hCE⟩, ⟨Cv, hCv⟩, ⟨Cx, hCx⟩⟩ :=
    lemma_3_2_corrected t₀ α γ κ L b f gradf e x dx ddx xstar hα hγ hκ hb hba hL
      hf hgradf hgrad_lipschitz hxstar he_continuous htrajectory hpole hme_integrable
  have hbounded_below : BddBelow (Set.range f) := ⟨f xstar, by
    rintro _ ⟨u, rfl⟩
    exact hxstar u⟩
  have hgap_nonneg : ∀ t, 0 ≤ f (x t + β t • dx t) - sInf (Set.range f) := by
    intro t
    exact sub_nonneg.mpr (csInf_le hbounded_below ⟨x t + β t • dx t, rfl⟩)
  have hE_bound : ∀ t, t₀ ≤ t → E t ≤ CE := by
    intro t ht
    exact hCE ⟨⟨t, ht⟩, rfl⟩
  have hgap_energy : ∀ t, t₀ ≤ t → a t *
      (f (x t + β t • dx t) - sInf (Set.range f)) ≤ CE := by
    intro t ht
    have hq : 0 ≤ (1 / 2 : ℝ) * ‖b • (x t - xstar) + t • dx t‖ ^ 2 := by positivity
    have hbpos : 0 ≤ b := by linarith
    have hdpos : 0 ≤ α - 1 - b := by linarith
    have hquad : 0 ≤ b * (α - 1 - b) / 2 * ‖x t - xstar‖ ^ 2 := by positivity
    have hbound := hE_bound t ht
    change _ + (1 / 2 : ℝ) * ‖b • (x t - xstar) + t • dx t‖ ^ 2 +
      b * (α - 1 - b) / 2 * ‖x t - xstar‖ ^ 2 ≤ CE at hbound
    linarith
  have hx_cont : ContinuousOn x (Ici t₀) := fun t ht =>
    (htrajectory.2 t ht).1.continuousWithinAt
  have hdx_cont : ContinuousOn dx (Ici t₀) := fun t ht =>
    (htrajectory.2 t ht).2.1.continuousWithinAt
  have hf_cont : Continuous f := continuous_iff_continuousAt.2 fun z =>
    (hgradf z).continuousAt
  have hgrad_cont : Continuous gradf := by
    apply LipschitzWith.continuous (K := ⟨L, hL⟩)
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    simpa [dist_eq_norm, Real.norm_of_nonneg hL] using hgrad_lipschitz u v
  have hβ_cont : ContinuousOn β (Ici t₀) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id
      fun _ ht => (ht₀_pos.trans_le ht).ne')
  let gap : ℝ → ℝ := fun t => f (x t + β t • dx t) - sInf (Set.range f)
  let qgap : ℝ → ℝ := fun t => t * gap t
  let qgrad : ℝ → ℝ := fun t => t ^ 2 * ‖gradf (x t + β t • dx t)‖ ^ 2
  let qvel : ℝ → ℝ := fun t => t * ‖dx t‖ ^ 2
  have hgap_nonneg' : ∀ t, 0 ≤ gap t := fun t => by simpa [gap] using hgap_nonneg t
  have hqgrad_cont : ContinuousOn qgrad (Set.Ici t₀) := by
    dsimp [qgrad]
    exact (continuousOn_id.pow 2).mul
      ((hgrad_cont.comp_continuousOn
        (hx_cont.add (hβ_cont.smul hdx_cont))).norm.pow 2)
  have hqgap_cont : ContinuousOn qgap (Set.Ici t₀) := by
    dsimp [qgap, gap]
    exact continuousOn_id.mul
      ((hf_cont.comp_continuousOn
        (hx_cont.add (hβ_cont.smul hdx_cont))).sub continuousOn_const)
  have hqvel_cont : ContinuousOn qvel (Ici t₀) :=
    continuousOn_id.mul (hdx_cont.norm.pow 2)
  have hqgrad_nonneg : ∀ t, 0 ≤ qgrad t := fun t => by
    dsimp [qgrad]
    positivity
  have hqvel_nonneg : ∀ t ∈ Set.Ici A, 0 ≤ qvel t := fun t ht => by
    dsimp [qvel]
    have ht : 0 ≤ t := (ht₀_pos.trans_le (ht₀A.trans ht)).le
    positivity
  have hqgap_nonneg : ∀ t ∈ Set.Ici A, 0 ≤ qgap t := fun t ht => by
    dsimp [qgap]
    exact mul_nonneg (ht₀_pos.trans_le (ht₀A.trans ht)).le (hgap_nonneg' t)
  have hweighted :
      IntegrableOn qgap (Ici t₀) ∧ IntegrableOn qgrad (Ici t₀) ∧
        IntegrableOn qvel (Ici t₀) := by
    let Y (t : ℝ) := x t + β t • dx t
    let q (t : ℝ) := t * inner ℝ (b • (x t - xstar) + t • dx t) (e t) +
      a t * β t * inner ℝ (gradf (Y t)) (e t)
    let m (t : ℝ) := max t (max (L * |a t * β t|) (L * |a t| * β t ^ 2))
    have hsub : Ici A ⊆ Ici t₀ := fun _ ht => ht₀A.trans ht
    have hAa : ContinuousOn a (Ici A) := fun t ht => (hcoeff t ht).1.continuousWithinAt
    have hY : ContinuousOn Y (Ici A) :=
      (hx_cont.add (hβ_cont.smul hdx_cont)).mono hsub
    have hq : ContinuousOn q (Ici A) := by
      have hp := (hx_cont.sub (continuousOn_const (c := xstar))).mono hsub
      have hw := ((continuousOn_const (c := b)).smul hp).add
        (continuousOn_id.smul (hdx_cont.mono hsub))
      exact (continuousOn_id.mul (hw.inner (he_continuous.mono hsub))).add
        ((hAa.mul (hβ_cont.mono hsub)).mul
          ((hgrad_cont.comp_continuousOn hY).inner (he_continuous.mono hsub)))
    have hInt : IntegrableOn q (Ioi A) := by
      let M := |b| * |Cx| + |Cv| + |Cx| + |Cv| / t₀
      have hmake : IntegrableOn (fun t => m t • e t) (Ici t₀) := hme_integrable
      have hsub' : Ioi A ⊆ Ici t₀ := fun _ ht => ht₀A.trans ht.le
      have hmajor := (hmake.mono_set hsub').norm.const_mul M
      apply Integrable.mono' hmajor
        ((hq.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htA : t ∈ Ici A := (show A < t from ht).le
      have ht' : t₀ ≤ t := ht₀A.trans htA
      have htp := ht₀_pos.trans_le ht'
      have ha : 0 ≤ a t := (sq_nonneg t).trans (hcoeff t htA).2.2.1
      have hβ : 0 ≤ β t := hγ.le.trans (hcoeff t htA).2.2.2.1
      have hm₁ : t ≤ m t := le_max_left _ _
      have hm₂ : L * |a t * β t| ≤ m t := (le_max_left _ _).trans (le_max_right _ _)
      have hm₃ : L * |a t| * β t ^ 2 ≤ m t := (le_max_right _ _).trans (le_max_right _ _)
      have hV : t * ‖dx t‖ ≤ |Cv| := (hCv ⟨⟨t, ht'⟩, rfl⟩).trans (le_abs_self _)
      have hX : ‖x t - xstar‖ ≤ |Cx| := (hCx ⟨⟨t, ht'⟩, rfl⟩).trans (le_abs_self _)
      have hv : ‖dx t‖ ≤ |Cv| / t₀ :=
        (le_div_iff₀ ht₀_pos).2 ((mul_comm _ _).le.trans
          ((mul_le_mul_of_nonneg_right ht' (norm_nonneg _)).trans hV))
      have hmin : IsLocalMin f xstar :=
        IsMinOn.isLocalMin (s := univ) (fun u _ => hxstar u) Filter.univ_mem
      have hgzero : gradf xstar = 0 := by
        have heq := hmin.fderiv_eq_zero
        rw [(hgradf xstar).hasFDerivAt.fderiv] at heq
        apply (InnerProductSpace.toDual ℝ H).injective
        simpa only [map_zero] using heq
      have hg : ‖gradf (Y t)‖ ≤ L * (‖x t - xstar‖ + β t * ‖dx t‖) := by
        have hlip := hgrad_lipschitz (Y t) xstar
        rw [hgzero, sub_zero] at hlip
        apply hlip.trans
        apply mul_le_mul_of_nonneg_left _ hL
        have hrewrite : Y t - xstar = (x t - xstar) + β t • dx t := by dsimp [Y]; abel
        rw [hrewrite]
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ] using
          norm_add_le (x t - xstar) (β t • dx t)
      have hW : ‖b • (x t - xstar) + t • dx t‖ ≤ |b| * |Cx| + |Cv| := by
        apply (norm_add_le _ _).trans
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg htp.le]
        exact add_le_add (mul_le_mul_of_nonneg_left hX (abs_nonneg b)) hV
      have hforce₁ : ‖t * inner ℝ (b • (x t - xstar) + t • dx t) (e t)‖ ≤
          (m t * (|b| * |Cx| + |Cv|)) * ‖e t‖ := by
        rw [norm_mul, Real.norm_of_nonneg htp.le]
        calc
          _ ≤ t * (‖b • (x t - xstar) + t • dx t‖ * ‖e t‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) htp.le
          _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hm₁ hW (norm_nonneg _) (htp.le.trans hm₁)) (norm_nonneg _)
      have hforce₂ : ‖a t * β t * inner ℝ (gradf (Y t)) (e t)‖ ≤
          (m t * (|Cx| + |Cv| / t₀)) * ‖e t‖ := by
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg ha hβ)]
        calc
          a t * β t * ‖inner ℝ (gradf (Y t)) (e t)‖ ≤
              (a t * β t * ‖gradf (Y t)‖) * ‖e t‖ := by
            rw [mul_assoc (a t * β t) ‖gradf (Y t)‖]
            exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (mul_nonneg ha hβ)
          _ ≤ (a t * β t * (L * (‖x t - xstar‖ + β t * ‖dx t‖))) * ‖e t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (mul_nonneg ha hβ))
              (norm_nonneg _)
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [abs_of_nonneg (mul_nonneg ha hβ)] at hm₂
            rw [abs_of_nonneg ha] at hm₃
            convert add_le_add
              (mul_le_mul hm₂ hX (norm_nonneg _) (htp.le.trans hm₁))
              (mul_le_mul hm₃ hv (norm_nonneg _) (htp.le.trans hm₁)) using 1 <;> ring
      change ‖q t‖ ≤ M * ‖m t • e t‖
      rw [norm_smul, Real.norm_of_nonneg (htp.le.trans hm₁)]
      exact (norm_add_le _ _).trans
        ((add_le_add hforce₁ hforce₂).trans_eq (by dsimp [M]; ring))
    have htrajA : IsImplicitPerturbedTrajectory α A β f e x dx ddx :=
      ⟨ht₀_pos.trans_le ht₀A, fun t ht =>
        let ⟨h₁, h₂, h₃, h₄⟩ := htrajectory.2 t (hsub ht)
        ⟨h₁.mono hsub, h₂.mono hsub, h₃, h₄⟩⟩
    have hfC : ContDiff ℝ 1 f := by
      rw [contDiff_one_iff_fderiv]
      refine ⟨fun u => (hgradf u).hasFDerivAt.differentiableAt, ?_⟩
      have heq : fderiv ℝ f = fun u => InnerProductSpace.toDual ℝ H (gradf u) := by
        funext u
        exact (hgradf u).hasFDerivAt.fderiv
      rw [heq]
      exact (InnerProductSpace.toDual ℝ H).continuous.comp hgrad_cont
    have hb0 : 0 ≤ b := by linarith
    have hd0 : 0 < α - 1 - b := by linarith
    have hg0 : 0 < (b - 2) / 2 := by linarith
    let W (t : ℝ) := E t - ∫ s in Ioi t, q s
    have hW :
        ∀ t ∈ Ici A, derivWithin W (Ici A) t ≤
          -((b - 2) / 2) * qgap t - γ * qgrad t - (α - 1 - b) * qvel t := by
      intro t ht
      have hc := hcoeff t ht
      have ht₀t := ht₀A.trans ht
      have htp := ht₀_pos.trans_le ht₀t
      have hineq := (lemma_3_1 A α (ht₀_pos.trans_le ht₀A)
        a (fun _ => b) id (fun _ => b * (α - 1 - b)) β
        da (fun _ => 0) (fun _ => 1) (fun _ => 0) dβ f gradf e x dx ddx xstar
        hfC hf hgradf (he_continuous.mono hsub)
        (fun s hs => ⟨(hcoeff s hs).1, (hasDerivAt_const s b).hasDerivWithinAt,
          (hasDerivAt_id s).hasDerivWithinAt, (hasDerivAt_const s _).hasDerivWithinAt,
          (hcoeff s hs).2.1⟩)
        htrajA
        (by
          intro s hs
          have hsp := ht₀_pos.trans_le (ht₀A.trans hs)
          obtain ⟨_, _, ha, hβ, hda, hcancel⟩ := hcoeff s hs
          have ha0 := (sq_nonneg s).trans ha
          have hβ0 := hγ.le.trans hβ
          simp only [id_eq, zero_mul, zero_div, add_zero, zero_add]
          refine ⟨hda.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsp.le),
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha0) hβ0,
            ?_, le_rfl, ?_, ?_⟩
          · linear_combination hcancel
          · field_simp [hsp.ne']
            ring
          · have h := mul_nonneg hsp.le hd0.le
            field_simp [hsp.ne']
            nlinarith only [h, hd0, hsp])
        hxstar (fun s hs => mul_nonneg hb0 (ht₀_pos.trans_le (ht₀A.trans hs)).le)
        hInt t ht).1
      change derivWithin W (Ici A) t ≤ _ at hineq
      apply hineq.trans
      have haβ : γ * t^2 ≤ a t * β t := by
        calc
          γ * t^2 ≤ β t * a t :=
            mul_le_mul hc.2.2.2.1 hc.2.2.1 (sq_nonneg _) (hγ.le.trans hc.2.2.2.1)
          _ = _ := mul_comm _ _
      have hgrad := mul_le_mul_of_nonneg_right haβ
        (sq_nonneg ‖gradf (Y t)‖)
      have hgap := mul_le_mul_of_nonneg_right hc.2.2.2.2.1 (hgap_nonneg t)
      dsimp [qgap, gap, qgrad, qvel, Y] at *
      have hvel : t * (b + 1 - t * (α / t)) = -(α - 1 - b) * t := by
        field_simp [htp.ne']
        ring
      simp only [id_eq, zero_mul, zero_div, add_zero, zero_add, hvel]
      nlinarith only [hgap, hgrad]
    have hWd : DifferentiableOn ℝ W (Ici A) := by
      have haD : DifferentiableOn ℝ a (Ici A) :=
        fun s hs => (hcoeff s hs).1.differentiableWithinAt
      have hβD : DifferentiableOn ℝ β (Ici A) :=
        fun s hs => (hcoeff s hs).2.1.differentiableWithinAt
      have hxD : DifferentiableOn ℝ x (Ici A) :=
        fun s hs => (htrajA.2 s hs).1.differentiableWithinAt
      have hvD : DifferentiableOn ℝ dx (Ici A) :=
        fun s hs => (htrajA.2 s hs).2.1.differentiableWithinAt
      have hYD : DifferentiableOn ℝ Y (Ici A) := hxD.add (hβD.smul hvD)
      have hgapD : DifferentiableOn ℝ gap (Ici A) :=
        ((hfC.differentiable (by norm_num)).comp_differentiableOn hYD).sub_const _
      have hpD := hxD.sub_const xstar
      have hqD := (hpD.const_smul b).add (differentiableOn_id.smul hvD)
      have hqSq : DifferentiableOn ℝ (fun t => ‖b • (x t - xstar) + t • dx t‖ ^ 2) (Ici A) :=
        hqD.norm_sq (𝕜 := ℝ)
      have hpSq : DifferentiableOn ℝ (fun t => ‖x t - xstar‖ ^ 2) (Ici A) :=
        hpD.norm_sq (𝕜 := ℝ)
      have hED : DifferentiableOn ℝ E (Ici A) :=
        ((haD.mul hgapD).add (hqSq.const_mul (1 / 2 : ℝ))).add
          (hpSq.const_mul (b * (α - 1 - b) / 2))
      exact hED.sub (fun s hs => (implicit_rates_tail_derivative hs hq hInt).differentiableWithinAt)
    let J := ∫ t in Ioi A, ‖q t‖
    have hWlo (t : ℝ) (ht : A ≤ t) : -J ≤ W t := by
      have he0 : 0 ≤ E t := by
        have ha := (sq_nonneg t).trans (hcoeff t ht).2.2.1
        have hgap := hgap_nonneg t
        dsimp [E]
        positivity
      have htail := hInt.mono_set (Ioi_subset_Ioi ht)
      have hump : (∫ s in Ioi t, q s) ≤ J :=
        (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
          (setIntegral_mono_set hInt.norm (ae_of_all _ fun s => norm_nonneg (q s))
            (ae_of_all _ (Ioi_subset_Ioi ht))))
      dsimp [W]
      linarith only [he0, hump]
    have integrate_bound {Q : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
        (hQ : ContinuousOn Q (Ici t₀)) (hQ0 : ∀ s ∈ Ici A, 0 ≤ Q s)
        (hle : ∀ s ∈ Ici A, derivWithin W (Ici A) s ≤ -k * Q s) :
        IntegrableOn Q (Ici t₀) := by
      let Qext (t : ℝ) := Q (max A t)
      have hQext : Continuous Qext :=
        (hQ.mono hsub).comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left A s)
      let P (t : ℝ) := ∫ s in A..t, Qext s
      have hP (t : ℝ) : HasDerivAt P (Qext t) t :=
        intervalIntegral.integral_hasDerivAt_right (hQext.intervalIntegrable A t)
          hQext.aestronglyMeasurable.stronglyMeasurableAtFilter hQext.continuousAt
      have hant : AntitoneOn (fun t => W t + k * P t) (Ici A) := by
        have hc : ContinuousOn (fun t => W t + k * P t) (Ici A) :=
          hWd.continuousOn.add (continuousOn_const.mul
            (continuous_iff_continuousAt.2 fun t => (hP t).continuousAt).continuousOn)
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici A) hc
          (f' := fun t => derivWithin W (Ici A) t + k * Qext t)
        · intro t ht
          have ht' : t ∈ Ici A := interior_subset ht
          exact ((hWd t ht').hasDerivWithinAt.add
            ((hP t).hasDerivWithinAt.const_mul k)).mono interior_subset
        · intro t ht
          have ht' : t ∈ Ici A := interior_subset ht
          rw [show Qext t = Q t from congrArg Q (max_eq_right ht')]
          linarith only [hle t ht']
      apply implicit_integrableOn_Ici_join_compact t₀ A ht₀A Q
        ((hQ.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc)
      apply implicit_integrableOn_Ici_of_nonneg_prefix_bound A ((W A + J) / k) Q (hQ.mono hsub) hQ0
      intro R hR
      have hh := hant (self_mem_Ici) hR hR
      change W R + k * P R ≤ W A + k * P A at hh
      have hp_eq : P R = ∫ s in A..R, Q s := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hR] at hs
        exact congrArg Q (max_eq_right hs.1)
      rw [show P A = 0 by simp [P], mul_zero, add_zero, hp_eq] at hh
      apply (le_div_iff₀ hk).2
      nlinarith only [hh, hWlo R hR]
    have hg' (s : ℝ) (hs : s ∈ Ici A) := mul_nonneg hg0.le (hqgap_nonneg s hs)
    have hgrad' (s : ℝ) := mul_nonneg hγ.le (hqgrad_nonneg s)
    have hv' (s : ℝ) (hs : s ∈ Ici A) := mul_nonneg hd0.le (hqvel_nonneg s hs)
    exact ⟨integrate_bound hg0 hqgap_cont hqgap_nonneg (fun s hs => by
      linarith only [hW s hs, hgrad' s, hv' s hs]),
      integrate_bound hγ hqgrad_cont (fun s _ => hqgrad_nonneg s) (fun s hs => by
        linarith only [hW s hs, hg' s hs, hv' s hs]),
      integrate_bound hd0 hqvel_cont hqvel_nonneg (fun s hs => by
        linarith only [hW s hs, hg' s hs, hgrad' s])⟩
  obtain ⟨hqgap, hqgrad, hqvel⟩ := hweighted
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨max CE 0, A, ht₀A, ?_⟩
    intro t ht
    have ht₀t : t₀ ≤ t := ht₀A.trans ht
    have htpos : 0 < t := ht₀_pos.trans_le ht₀t
    have hsq : t ^ 2 * (f (x t + β t • dx t) - sInf (Set.range f)) ≤ max CE 0 := by
      calc
        t ^ 2 * (f (x t + β t • dx t) - sInf (Set.range f)) ≤
            a t * (f (x t + β t • dx t) - sInf (Set.range f)) :=
          mul_le_mul_of_nonneg_right (hcoeff t ht).2.2.1 (hgap_nonneg t)
        _ ≤ CE := hgap_energy t ht₀t
        _ ≤ max CE 0 := le_max_left _ _
    exact (le_div_iff₀ (sq_pos_of_pos htpos)).2 (by simpa [mul_comm] using hsq)
  · refine ⟨max Cv 0, t₀, le_rfl, ?_⟩
    intro t ht
    have htpos : 0 < t := ht₀_pos.trans_le ht
    have hbound : t * ‖dx t‖ ≤ Cv := hCv ⟨⟨t, ht⟩, rfl⟩
    exact (le_div_iff₀ htpos).2 (by simpa [mul_comm] using hbound.trans (le_max_left Cv 0))
  · let μ := MeasureTheory.volume.restrict (Set.Ici t₀)
    let g : ℝ → ℝ := fun t => Real.sqrt t * ‖gradf (x t + β t • dx t)‖
    let v : ℝ → ℝ := fun t => Real.sqrt t * ‖dx t‖
    have hg_cont : ContinuousOn g (Set.Ici t₀) := by
      dsimp [g]
      exact continuousOn_id.sqrt.mul
        ((hgrad_cont.comp_continuousOn
          (hx_cont.add (hβ_cont.smul hdx_cont))).norm)
    have hv_cont : ContinuousOn v (Set.Ici t₀) := by
      dsimp [v]
      exact continuousOn_id.sqrt.mul hdx_cont.norm
    have hgmeas : MeasureTheory.AEStronglyMeasurable g μ :=
      hg_cont.aestronglyMeasurable measurableSet_Ici
    have hvmeas : MeasureTheory.AEStronglyMeasurable v μ :=
      hv_cont.aestronglyMeasurable measurableSet_Ici
    have hv_sq : MeasureTheory.Integrable (fun t => v t ^ 2) μ := by
      apply hqvel.integrable.congr
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      dsimp [v, qvel]
      rw [mul_pow, Real.sq_sqrt (ht₀_pos.trans_le ht).le]
    have hg_sq : MeasureTheory.Integrable (fun t => g t ^ 2) μ := by
      apply MeasureTheory.Integrable.mono' (hqgrad.integrable.const_mul (1 / t₀))
        ((hg_cont.pow 2).aestronglyMeasurable measurableSet_Ici)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      dsimp [g, qgrad]
      rw [mul_pow, Real.sq_sqrt (ht₀_pos.trans_le ht).le]
      have htpos : 0 < t := ht₀_pos.trans_le ht
      rw [abs_of_nonneg (mul_nonneg htpos.le (sq_nonneg _))]
      rw [show (1 / t₀) * (t ^ 2 * ‖gradf (x t + β t • dx t)‖ ^ 2) =
        (t ^ 2 * ‖gradf (x t + β t • dx t)‖ ^ 2) / t₀ by field_simp]
      apply (le_div_iff₀ ht₀_pos).2
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht htpos.le)
        (sq_nonneg ‖gradf (x t + β t • dx t)‖)
      nlinarith
    have hgLp : MeasureTheory.MemLp g 2 μ :=
      (MeasureTheory.memLp_two_iff_integrable_sq hgmeas).mpr hg_sq
    have hvLp : MeasureTheory.MemLp v 2 μ :=
      (MeasureTheory.memLp_two_iff_integrable_sq hvmeas).mpr hv_sq
    have hcross : MeasureTheory.Integrable (fun t => g t * v t) μ :=
      hgLp.integrable_mul hvLp
    let beta0 : ℝ := γ + |κ| / t₀
    have hbeta_bound : ∀ t ∈ Set.Ici t₀, 0 ≤ β t ∧ β t ≤ beta0 := by
      intro t ht
      constructor
      · exact add_nonneg hγ.le (div_nonneg hκ (ht₀_pos.trans_le ht).le)
      · change γ + κ / t ≤ beta0
        have htpos : 0 < t := ht₀_pos.trans_le ht
        have hk : κ / t ≤ |κ| / t :=
          div_le_div_of_nonneg_right (le_abs_self κ) htpos.le
        have htinv : |κ| / t ≤ |κ| / t₀ :=
          div_le_div_of_nonneg_left (abs_nonneg κ) ht₀_pos ht
        dsimp [beta0]
        linarith
    have hdescent54 : ∀ t ∈ Set.Ici t₀,
        f (x t) - f (x t + β t • dx t) ≤
          beta0 * ‖gradf (x t + β t • dx t)‖ * ‖dx t‖ +
            (L / 2 * beta0 ^ 2) * ‖dx t‖ ^ 2 := by
      intro t ht
      rcases hbeta_bound t ht with ⟨hbeta0, hbetale⟩
      have hd := implicit_lipschitz_gradient_descent f gradf L hgradf hgrad_lipschitz
        (x t) (x t + β t • dx t)
      have hsub : x t - (x t + β t • dx t) = -β t • dx t := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hbeta0] at hd
      have hinner := real_inner_le_norm (gradf (x t + β t • dx t)) (-β t • dx t)
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hbeta0] at hinner
      have hinner_bound : inner ℝ (gradf (x t + β t • dx t)) (-β t • dx t) ≤
          beta0 * ‖gradf (x t + β t • dx t)‖ * ‖dx t‖ := by
        calc
          inner ℝ (gradf (x t + β t • dx t)) (-β t • dx t) ≤
              ‖gradf (x t + β t • dx t)‖ * (β t * ‖dx t‖) := hinner
          _ ≤ ‖gradf (x t + β t • dx t)‖ * (beta0 * ‖dx t‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hbetale (norm_nonneg _)) (norm_nonneg _)
          _ = beta0 * ‖gradf (x t + β t • dx t)‖ * ‖dx t‖ := by ring
      have hLterm : L / 2 * (β t * ‖dx t‖) ^ 2 ≤
          (L / 2 * beta0 ^ 2) * ‖dx t‖ ^ 2 := by
        have hLhalf : 0 ≤ L / 2 := by positivity
        have hsq : β t ^ 2 ≤ beta0 ^ 2 := by
          nlinarith [mul_nonneg hbeta0 (sub_nonneg.mpr hbetale)]
        calc
          L / 2 * (β t * ‖dx t‖) ^ 2 = (L / 2) * (β t ^ 2 * ‖dx t‖ ^ 2) := by ring
          _ ≤ (L / 2) * (beta0 ^ 2 * ‖dx t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) hLhalf
          _ = (L / 2 * beta0 ^ 2) * ‖dx t‖ ^ 2 := by ring
      exact hd.trans (add_le_add hinner_bound hLterm)
    let p : ℝ → ℝ := fun t => t * (f (x t) - sInf (Set.range f))
    set_option maxHeartbeats 800000 in
    have hp_le : ∀ t ∈ Set.Ici t₀,
        p t ≤ qgap t + beta0 * (g t * v t) +
          (L / 2 * beta0 ^ 2) * qvel t := by
      intro t ht
      have htpos : 0 < t := ht₀_pos.trans_le ht
      have h54 := hdescent54 t ht
      have hsqrtmul :
          (Real.sqrt t * ‖gradf (x t + β t • dx t)‖) *
              (Real.sqrt t * ‖dx t‖) =
            t * (‖gradf (x t + β t • dx t)‖ * ‖dx t‖) := by
        calc
          (Real.sqrt t * ‖gradf (x t + β t • dx t)‖) *
              (Real.sqrt t * ‖dx t‖) =
            (Real.sqrt t * Real.sqrt t) *
              (‖gradf (x t + β t • dx t)‖ * ‖dx t‖) := by ring
          _ = t * (‖gradf (x t + β t • dx t)‖ * ‖dx t‖) := by
            rw [show Real.sqrt t * Real.sqrt t = t by
              nlinarith [Real.sq_sqrt htpos.le]]
      dsimp [p, qgap, gap, g, v, qvel]
      have h54mul := mul_le_mul_of_nonneg_left h54 htpos.le
      calc
        t * (f (x t) - sInf (Set.range f)) =
            t * (f (x t + β t • dx t) - sInf (Set.range f)) +
              t * (f (x t) - f (x t + β t • dx t)) := by ring
        _ ≤ t * (f (x t + β t • dx t) - sInf (Set.range f)) +
              t * (beta0 * ‖gradf (x t + β t • dx t)‖ * ‖dx t‖ +
                (L / 2 * beta0 ^ 2) * ‖dx t‖ ^ 2) :=
          add_le_add_right h54mul _
        _ = t * (f (x t + β t • dx t) - sInf (Set.range f)) +
              beta0 * ((Real.sqrt t * ‖gradf (x t + β t • dx t)‖) *
                (Real.sqrt t * ‖dx t‖)) +
              (L / 2 * beta0 ^ 2) * (t * ‖dx t‖ ^ 2) := by
          rw [hsqrtmul]
          ring
    have hmajor : MeasureTheory.Integrable
        (fun t => qgap t + beta0 * (g t * v t) +
          (L / 2 * beta0 ^ 2) * qvel t) μ := by
      simpa [μ, Pi.add_apply, add_assoc] using hqgap.integrable.add
        ((hcross.const_mul beta0).add
          (hqvel.integrable.const_mul (L / 2 * beta0 ^ 2)))
    have hpmeas : MeasureTheory.AEStronglyMeasurable p μ := by
      dsimp [p]
      simpa [μ] using ContinuousOn.aestronglyMeasurable
        (continuousOn_id.mul
          ((hf_cont.comp_continuousOn hx_cont).sub continuousOn_const))
        measurableSet_Ici
    apply MeasureTheory.Integrable.mono' hmajor hpmeas
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
    have hpnonneg : 0 ≤ p t := by
      dsimp [p]
      exact mul_nonneg (ht₀_pos.trans_le ht).le
        (sub_nonneg.mpr (csInf_le hbounded_below ⟨x t, rfl⟩))
    rw [Real.norm_of_nonneg hpnonneg]
    exact hp_le t ht
  · exact hqgrad
  · exact hqvel
end AttouchFadiliKungurtsevHessianDamping2023
