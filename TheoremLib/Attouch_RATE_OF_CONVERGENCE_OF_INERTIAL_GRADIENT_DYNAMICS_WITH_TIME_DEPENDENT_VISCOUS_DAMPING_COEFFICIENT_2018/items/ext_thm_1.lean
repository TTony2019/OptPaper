import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_4
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_2
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_def_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.ext_thm_2
import Mathlib
import Foundation.Hilbert.WeakConvergence

open Filter

/- Scalar expressions used to preserve the existing interior derivative
calculations. The canonical domain-restricted objects are imported, and the
representation lemmas below identify these expressions with them on the domain. -/
noncomputable def attouchTailExpression (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Set.Ici t, (p s)⁻¹) * p t

noncomputable def attouchEnergyExpression {H : Type*} [NormedAddCommGroup H]
    (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v : ℝ → H) (t : ℝ) : ℝ :=
  Φ (x t) - minimumValue Φ hmin + (1 / 2 : ℝ) * ‖v t‖ ^ 2

/-- Well-definedness input for the canonical tail factor. -/
private lemma attouch_damping_intervalIntegrable {t₀ : ℝ} {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Set.Ici t₀)) :
    ∀ u, t₀ ≤ u → IntervalIntegrable γ MeasureTheory.volume t₀ u := by
  intro u hu
  exact (hγ.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hu

/-- Transport the reciprocal-tail assumption to the exponential representative. -/
private lemma attouch_reciprocal_exp_integrable {t₀ : ℝ} {γ p : ℝ → ℝ}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀)) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ => (Real.exp (∫ u in t₀..s, γ u))⁻¹) (Set.Ici t₀) := by
  apply hp.congr_fun _ measurableSet_Ici
  intro s hs
  dsimp only
  rw [hpdef s hs, dampingIntegratingFactor]

/-- The canonical tail factor, coerced to real and extended by zero before t₀. -/
noncomputable def attouchTailExtension {t₀ : ℝ} {γ p : ℝ → ℝ}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (t : ℝ) : ℝ :=
  if ht : t₀ ≤ t then
    (dampingTailFactor t₀ γ (attouch_damping_intervalIntegrable hγ)
      (attouch_reciprocal_exp_integrable hpdef hp) ⟨t, ht⟩ : ℝ)
  else 0

/-- The canonical energy extended by zero before its time domain. -/
noncomputable def attouchEnergyExtension {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v : ℝ → H)
    (hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    (t : ℝ) : ℝ :=
  if ht : t₀ ≤ t then globalEnergy t₀ Φ hmin x v hvel t ht else 0

/-- Representation of the canonical tail factor on the half-line. -/
private lemma attouch_canonical_tail_eq {t₀ : ℝ} {γ p : ℝ → ℝ}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    {t : ℝ} (ht : t₀ ≤ t) :
    attouchTailExtension hpdef hγ hp t = attouchTailExpression p t := by
  simp only [attouchTailExtension, dif_pos ht, dampingTailFactor,
    attouchTailExpression, hpdef t ht]
  change (∫ s in Set.Ici t, (Real.exp (∫ u in t₀..s, γ u))⁻¹) *
      dampingIntegratingFactor t₀ γ t ht =
    (∫ s in Set.Ici t, (p s)⁻¹) * dampingIntegratingFactor t₀ γ t ht
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ici
  intro s hs
  dsimp only
  rw [hpdef s (ht.trans hs), dampingIntegratingFactor]

/-- Representation of canonical energy, including the right endpoint derivative. -/
private lemma attouch_canonical_energy_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x v : ℝ → H)
    (hvel : ∀ s, t₀ ≤ s → HasDerivWithinAt x (v s) (Set.Ici t₀) s)
    {t : ℝ} (ht : t₀ ≤ t) :
    attouchEnergyExtension t₀ Φ hmin x v hvel t = attouchEnergyExpression Φ hmin x v t := by
  simp [attouchEnergyExtension, ht, globalEnergy, attouchEnergyExpression]

/-- Interior transport of the trajectory's endpoint-compatible witnesses. -/
private lemma attouch_interior_derivative_witnesses
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {t₀ : ℝ} {x v a : ℝ → H}
    (hvel : ∀ t, t₀ ≤ t → HasDerivWithinAt x (v t) (Set.Ici t₀) t)
    (hacc : ∀ t, t₀ ≤ t → HasDerivWithinAt v (a t) (Set.Ici t₀) t)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t := by
  exact ⟨(hvel t ht.le).hasDerivAt (Ici_mem_nhds ht),
    (hacc t ht.le).hasDerivAt (Ici_mem_nhds ht)⟩

/- The next two elementary facts expose the normalizations used by the
   Attouch--Cabot argument.  They are kept public because later items use the
   same integrating factor and minimizer convention. -/
theorem attouch_mem_argminSet_of_eq_minimumValue {H : Type*} (Φ : H → ℝ)
    (hmin0 : ∃ z, ∀ y, Φ z ≤ Φ y) {z : H}
    (hz : Φ z = minimumValue Φ hmin0) : z ∈ argminSet Φ hmin0 := by
  exact hz

theorem attouch_dampingIntegratingFactor_pos (t₀ : ℝ) (γ : ℝ → ℝ) (t : ℝ)
    (ht : t₀ ≤ t) :
    0 < dampingIntegratingFactor t₀ γ t ht := by
  simp [dampingIntegratingFactor, Real.exp_pos]

theorem attouch_dampingTailFactor_nonneg {t₀ : ℝ} {p : ℝ → ℝ}
    (hp : ∀ s, t₀ ≤ s → 0 < p s) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ attouchTailExpression p t := by
  unfold attouchTailExpression
  apply mul_nonneg
  · exact MeasureTheory.setIntegral_nonneg measurableSet_Ici fun s hs =>
      inv_nonneg.mpr (le_of_lt (hp s (ht.trans hs)))
  · exact le_of_lt (hp t ht)

/-- The directional derivative of a convex potential supports the potential
at every point.  This is the convexity input in the weighted energy estimate.
The line-segment formulation avoids assuming a separately packaged gradient
or Fréchet derivative. -/
private theorem attouch_convex_gap_le_inner_gradient
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → ℝ) (gradΦ : H → H) (hconv : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    (y z : H) : Φ y - Φ z ≤ inner ℝ (gradΦ y) (y - z) := by
  let ℓ : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y z
  have hℓ : ∀ q : ℝ, ℓ q = y + q • (z - y) := by
    intro q
    simp [ℓ, AffineMap.lineMap_apply, add_comm]
  have hlineconv : ConvexOn ℝ Set.univ (fun q : ℝ => Φ (ℓ q)) := by
    simpa [Function.comp_def] using hconv.comp_affineMap ℓ
  have hderiv : HasDerivAt (fun q : ℝ => Φ (ℓ q))
      (inner ℝ (gradΦ y) (z - y)) 0 := by
    simpa [hℓ] using hgrad y (z - y)
  have hslope := hlineconv.le_slope_of_hasDerivAt (Set.mem_univ 0)
    (Set.mem_univ 1) zero_lt_one hderiv
  rw [slope_def_field] at hslope
  have hforward : inner ℝ (gradΦ y) (z - y) ≤ Φ z - Φ y := by
    simpa [hℓ] using hslope
  calc
    Φ y - Φ z = -(Φ z - Φ y) := by ring
    _ ≤ -(inner ℝ (gradΦ y) (z - y)) := neg_le_neg hforward
    _ = inner ℝ (gradΦ y) (y - z) := by
      rw [← inner_neg_right]
      congr 1
      abel

/-- The integrating factor has the expected logarithmic derivative in the
interior of its time interval.  This is the first differential certificate
needed by the `Γ`-Lyapunov calculation. -/
private theorem attouch_dampingIntegratingFactor_hasDerivAt
    {t₀ : ℝ} {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Set.Ici t₀))
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun u => Real.exp (∫ s in t₀..u, γ s))
      (γ t * dampingIntegratingFactor t₀ γ t (le_of_lt ht)) t := by
  have hcont : ContinuousAt γ t :=
    hγ.continuousAt (mem_interior_iff_mem_nhds.1 (by simpa using ht))
  have hint : IntervalIntegrable γ MeasureTheory.volume t₀ t := by
    apply ContinuousOn.intervalIntegrable
    exact hγ.mono (by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt ht)] at hu
      exact hu.1)
  have hmeas : StronglyMeasurableAtFilter γ (nhds t) MeasureTheory.volume :=
    (hγ.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hprimitive : HasDerivAt (fun u => ∫ s in t₀..u, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  simpa [dampingIntegratingFactor, mul_comm] using hprimitive.exp

/-- Differentiating an integrable tail reduces to the ordinary interval FTC.
The `Ici`/`Ioi` conversion is harmless for Lebesgue measure and lets us use
Mathlib's ready-made tail splitting identity. -/
private theorem attouch_integral_Ici_hasDerivAt {t₀ : ℝ} {f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Ici t₀))
    (hcont : ContinuousOn f (Set.Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun u : ℝ => ∫ s in Set.Ici u, f s) (-f t) t := by
  have hcontAt : ContinuousAt f t :=
    hcont.continuousAt (mem_interior_iff_mem_nhds.1 (by simpa using ht))
  have hint : IntervalIntegrable f MeasureTheory.volume t₀ t := by
    apply ContinuousOn.intervalIntegrable
    exact hcont.mono (by
      intro u hu
      rw [Set.uIcc_of_le (le_of_lt ht)] at hu
      exact hu.1)
  have hmeas : StronglyMeasurableAtFilter f (nhds t) MeasureTheory.volume :=
    (hcont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hprimitive : HasDerivAt (fun u : ℝ => ∫ s in t₀..u, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have htail : (fun u : ℝ => ∫ s in Set.Ici u, f s) =ᶠ[nhds t]
      fun u => (∫ s in Set.Ici t₀, f s) - ∫ s in t₀..u, f s := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    have hsplit := intervalIntegral.integral_Ioi_sub_Ioi
      (f := f) (μ := MeasureTheory.volume)
      (hf.mono_set Set.Ioi_subset_Ici_self) hu.le
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
      MeasureTheory.integral_Ici_eq_integral_Ioi]
    linarith
  exact (hprimitive.const_sub (∫ s in Set.Ici t₀, f s)).congr_of_eventuallyEq htail

/-- The tail factor satisfies the elementary identity
`Γ' = γ Γ - 1` away from the initial endpoint.  Keeping the continuity of
`p⁻¹` explicit makes this certificate useful independently of the particular
integrating-factor presentation of `p`. -/
private theorem attouch_dampingTailFactor_hasDerivAt
    {t₀ : ℝ} {γ p : ℝ → ℝ}
    (hpdef : ∀ t (ht : t₀ ≤ t),
      p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (attouchTailExpression p)
      (γ t * attouchTailExpression p t - 1) t := by
  have hp' := attouch_dampingIntegratingFactor_hasDerivAt hγ ht
  have htail' := attouch_integral_Ici_hasDerivAt hp hpinv ht
  have hpderiv : HasDerivAt p (γ t * p t) t := by
    have hpderiv0 := hp'.congr_of_eventuallyEq (show p =ᶠ[nhds t]
        fun u => Real.exp (∫ s in t₀..u, γ s) by
      filter_upwards [eventually_gt_nhds ht] with u hu
      simpa [hpdef u hu.le, dampingIntegratingFactor])
    simpa [hpdef t (le_of_lt ht), dampingIntegratingFactor] using hpderiv0
  have hprod := htail'.mul hpderiv
  unfold attouchTailExpression
  convert hprod using 1
  field_simp [hpdef t (le_of_lt ht), dampingIntegratingFactor]
  ring

theorem attouch_globalEnergy_nonneg {H : Type*} [NormedAddCommGroup H]
    (Φ : H → ℝ) (x v : ℝ → H)
    (hmin0 : ∃ z, ∀ y, Φ z ≤ Φ y)
    (hminimum : ∀ y, minimumValue Φ hmin0 ≤ Φ y) (t : ℝ) :
    0 ≤ attouchEnergyExpression Φ hmin0 x v t := by
  unfold attouchEnergyExpression
  exact add_nonneg (sub_nonneg.mpr (hminimum (x t)))
    (mul_nonneg (by norm_num) (sq_nonneg ‖v t‖))

/-- Along a classical inertial-gradient trajectory, the source-normalized
energy has derivative `-γ(t)‖x'(t)‖²`. -/
theorem attouch_globalEnergy_hasDerivAt_of_IGS_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → ℝ) (hmin : ∃ z, ∀ y, Φ z ≤ Φ y)
    (x : ℝ → H) (γ : ℝ → ℝ) (gradΦ : H → H) (s : ℝ)
    (hΦ : ContDiff ℝ 1 Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    (hx1 : HasDerivAt x (deriv x s) s)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) s) s)
    (hode : deriv (deriv x) s + γ s • deriv x s + gradΦ (x s) = 0) :
    HasDerivAt (fun u => attouchEnergyExpression Φ hmin x (deriv x) u)
      (-γ s * ‖deriv x s‖ ^ 2) s := by
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x s)) (x s) :=
    (hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun q : ℝ => x s + q • deriv x s) (deriv x s) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x s)).add
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const (deriv x s))) using 1 <;> simp
  have hdir : fderiv ℝ Φ (x s) (deriv x s) =
      inner ℝ (gradΦ (x s)) (deriv x s) := by
    have hleft : HasDerivAt (fun q : ℝ => Φ (x s + q • deriv x s))
        (fderiv ℝ Φ (x s) (deriv x s)) 0 := by
      have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x s))
          (x s + (0 : ℝ) • deriv x s) := by simpa using hΦ'
      simpa using hΦzero.comp_hasDerivAt 0 hline
    exact hleft.unique (hgrad (x s) (deriv x s))
  have hpot : HasDerivAt (fun u => Φ (x u))
      (inner ℝ (gradΦ (x s)) (deriv x s)) s := by
    simpa [Function.comp_def, hdir] using hΦ'.comp_hasDerivAt s hx1
  have hkin : HasDerivAt (fun u => (1 / 2 : ℝ) * ‖deriv x u‖ ^ 2)
      (inner ℝ (deriv x s) (deriv (deriv x) s)) s := by
    have hnorm : HasDerivAt (fun u => ‖deriv x u‖ ^ 2)
        (2 * inner ℝ (deriv x s) (deriv (deriv x) s)) s := hx2.norm_sq
    convert (hnorm.const_mul (1 / 2 : ℝ)) using 1 <;> ring
  have henergy := (hpot.sub_const (minimumValue Φ hmin)).add hkin
  have hode_inner := congrArg (fun q => inner ℝ (deriv x s) q) hode
  have hscalar : inner ℝ (gradΦ (x s)) (deriv x s) +
      inner ℝ (deriv x s) (deriv (deriv x) s) = -γ s * ‖deriv x s‖ ^ 2 := by
    dsimp at hode_inner
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_zero_right] at hode_inner
    rw [real_inner_self_eq_norm_sq] at hode_inner
    rw [real_inner_comm (gradΦ (x s)) (deriv x s)] at hode_inner
    linarith
  simpa [attouchEnergyExpression, hscalar] using henergy

/-- The exact differential identity behind the Attouch--Cabot weighted
Lyapunov calculation. This full-energy-plus-distance form retains a
velocity--gradient cross term. The potential-gap form below is the one used
for the convexity estimate. -/
private theorem attouch_lyapunov_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ : ℝ} {Φ : H → ℝ} {x : ℝ → H} {γ p : ℝ → ℝ} {gradΦ : H → H}
    {hmin : ∃ z, ∀ y, Φ z ≤ Φ y} {z : H}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΦ : ContDiff ℝ 1 Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    {t : ℝ} (ht : t₀ < t)
    (hx1 : HasDerivAt x (deriv x t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = 0) :
    HasDerivAt
      (fun s => attouchTailExpression p s ^ 2 * attouchEnergyExpression Φ hmin x (deriv x) s +
        (1 / 2 : ℝ) * ‖(x s - z) + attouchTailExpression p s • deriv x s‖ ^ 2)
      (2 * attouchTailExpression p t * (γ t * attouchTailExpression p t - 1) *
          attouchEnergyExpression Φ hmin x (deriv x) t -
        γ t * attouchTailExpression p t ^ 2 * ‖deriv x t‖ ^ 2 -
        attouchTailExpression p t * inner ℝ
          ((x t - z) + attouchTailExpression p t • deriv x t) (gradΦ (x t))) t := by
  have hΓ := attouch_dampingTailFactor_hasDerivAt hpdef hγ hp hpinv ht
  have hW := attouch_globalEnergy_hasDerivAt_of_IGS_local Φ hmin x γ gradΦ t
    hΦ hgrad hx1 hx2 hode
  have hfirst := (hΓ.pow 2).mul hW
  have hfirst' : HasDerivAt
      (fun s => attouchTailExpression p s ^ 2 * attouchEnergyExpression Φ hmin x (deriv x) s)
      (2 * attouchTailExpression p t * (γ t * attouchTailExpression p t - 1) *
          attouchEnergyExpression Φ hmin x (deriv x) t -
        γ t * attouchTailExpression p t ^ 2 * ‖deriv x t‖ ^ 2) t := by
    convert hfirst using 1 <;> simp only [Pi.pow_apply] <;> ring
  have hode' : deriv (deriv x) t = -γ t • deriv x t - gradΦ (x t) := by
    calc
      deriv (deriv x) t = -(γ t • deriv x t + gradΦ (x t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode)
      _ = -γ t • deriv x t - gradΦ (x t) := by module
  have hu0 := (hx1.sub_const z).add (hΓ.smul hx2)
  have hu : HasDerivAt
      (fun s => (x s - z) + attouchTailExpression p s • deriv x s)
      (-attouchTailExpression p t • gradΦ (x t)) t := by
    convert hu0 using 1
    rw [hode']
    module
  have hsecond0 := (hu.norm_sq).const_mul (1 / 2 : ℝ)
  have hsecond : HasDerivAt
      (fun s => (1 / 2 : ℝ) * ‖(x s - z) + attouchTailExpression p s • deriv x s‖ ^ 2)
      (-attouchTailExpression p t * inner ℝ
        ((x t - z) + attouchTailExpression p t • deriv x t) (gradΦ (x t))) t := by
    convert hsecond0 using 1
    rw [neg_smul, inner_neg_right, real_inner_smul_right]
    ring
  convert hfirst'.add hsecond using 1 <;> ring

/-- The source Lyapunov functional uses the potential gap rather than the
full energy.  This is the form in which the velocity--gradient terms cancel. -/
private theorem attouch_sourceLyapunov_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ : ℝ} {Φ : H → ℝ} {x : ℝ → H} {γ p : ℝ → ℝ} {gradΦ : H → H}
    {hmin : ∃ z, ∀ y, Φ z ≤ Φ y} {z : H}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΦ : ContDiff ℝ 1 Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    {t : ℝ} (ht : t₀ < t)
    (hx1 : HasDerivAt x (deriv x t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = 0) :
    HasDerivAt
      (fun s => attouchTailExpression p s ^ 2 * (Φ (x s) - minimumValue Φ hmin) +
        (1 / 2 : ℝ) * ‖(x s - z) + attouchTailExpression p s • deriv x s‖ ^ 2)
      (2 * attouchTailExpression p t * (γ t * attouchTailExpression p t - 1) *
          (Φ (x t) - minimumValue Φ hmin) -
        attouchTailExpression p t * inner ℝ (x t - z) (gradΦ (x t))) t := by
  have hΓ := attouch_dampingTailFactor_hasDerivAt hpdef hγ hp hpinv ht
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) :=
    (hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun q : ℝ => x t + q • deriv x t) (deriv x t) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const (deriv x t))) using 1 <;> simp
  have hdir : fderiv ℝ Φ (x t) (deriv x t) =
      inner ℝ (gradΦ (x t)) (deriv x t) := by
    have hleft : HasDerivAt (fun q : ℝ => Φ (x t + q • deriv x t))
        (fderiv ℝ Φ (x t) (deriv x t)) 0 := by
      have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x t))
          (x t + (0 : ℝ) • deriv x t) := by simpa using hΦ'
      simpa using hΦzero.comp_hasDerivAt 0 hline
    exact hleft.unique (hgrad (x t) (deriv x t))
  have hpot : HasDerivAt (fun s => Φ (x s) - minimumValue Φ hmin)
      (inner ℝ (gradΦ (x t)) (deriv x t)) t := by
    simpa [Function.comp_def, hdir] using
      (hΦ'.comp_hasDerivAt t hx1).sub_const (minimumValue Φ hmin)
  have hfirst := (hΓ.pow 2).mul hpot
  have hode' : deriv (deriv x) t = -γ t • deriv x t - gradΦ (x t) := by
    calc
      deriv (deriv x) t = -(γ t • deriv x t + gradΦ (x t)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hode)
      _ = -γ t • deriv x t - gradΦ (x t) := by module
  have hu0 := (hx1.sub_const z).add (hΓ.smul hx2)
  have hu : HasDerivAt
      (fun s => (x s - z) + attouchTailExpression p s • deriv x s)
      (-attouchTailExpression p t • gradΦ (x t)) t := by
    convert hu0 using 1
    rw [hode']
    module
  have hsecond0 := (hu.norm_sq).const_mul (1 / 2 : ℝ)
  have hsecond : HasDerivAt
      (fun s => (1 / 2 : ℝ) * ‖(x s - z) + attouchTailExpression p s • deriv x s‖ ^ 2)
      (-attouchTailExpression p t * inner ℝ
        ((x t - z) + attouchTailExpression p t • deriv x t) (gradΦ (x t))) t := by
    convert hsecond0 using 1
    rw [neg_smul, inner_neg_right, real_inner_smul_right]
    ring
  have hsum := hfirst.add hsecond
  convert hsum using 1 <;> simp only [Pi.pow_apply] <;>
    rw [inner_add_left, real_inner_smul_left,
      real_inner_comm (deriv x t) (gradΦ (x t))] <;> ring

/-- Convexity turns the exact source Lyapunov derivative into its useful
upper bound. -/
private theorem attouch_sourceLyapunov_deriv_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ : ℝ} {Φ : H → ℝ} {x : ℝ → H} {γ p : ℝ → ℝ} {gradΦ : H → H}
    {hmin : ∃ z, ∀ y, Φ z ≤ Φ y} {z : H}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΦ : ContDiff ℝ 1 Φ) (hconv : ConvexOn ℝ Set.univ Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    (hz : Φ z = minimumValue Φ hmin)
    {t : ℝ} (ht : t₀ < t)
    (hx1 : HasDerivAt x (deriv x t) t)
    (hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t)
    (hode : deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = 0) :
    ∃ d, HasDerivAt
      (fun s => attouchTailExpression p s ^ 2 * (Φ (x s) - minimumValue Φ hmin) +
        (1 / 2 : ℝ) * ‖(x s - z) + attouchTailExpression p s • deriv x s‖ ^ 2) d t ∧
      d ≤ (2 * γ t * attouchTailExpression p t - 3) * attouchTailExpression p t *
        (Φ (x t) - minimumValue Φ hmin) := by
  let Γ := attouchTailExpression p t
  let F := Φ (x t) - minimumValue Φ hmin
  have hp_pos : 0 < p t := by
    rw [hpdef t (le_of_lt ht), dampingIntegratingFactor]
    exact Real.exp_pos _
  have hΓ : 0 ≤ Γ := attouch_dampingTailFactor_nonneg
    (fun s hs => by
      rw [hpdef s hs, dampingIntegratingFactor]
      exact Real.exp_pos _) (le_of_lt ht)
  have hgap : F ≤ inner ℝ (gradΦ (x t)) (x t - z) := by
    simpa [F, hz] using attouch_convex_gap_le_inner_gradient Φ gradΦ hconv hgrad (x t) z
  let d := 2 * Γ * (γ t * Γ - 1) * F - Γ * inner ℝ (x t - z) (gradΦ (x t))
  refine ⟨d, ?_, ?_⟩
  · simpa [d, Γ, F] using
      attouch_sourceLyapunov_hasDerivAt hpdef hγ hp hpinv hΦ hgrad ht hx1 hx2 hode
  · have hinner : F ≤ inner ℝ (x t - z) (gradΦ (x t)) := by
      simpa [real_inner_comm] using hgap
    have hmul : -Γ * inner ℝ (x t - z) (gradΦ (x t)) ≤ -Γ * F := by
      nlinarith [mul_le_mul_of_nonpos_left hinner (neg_nonpos.mpr hΓ)]
    dsimp [d]
    nlinarith

/-- A continuous nonnegative tail with uniformly bounded partial integrals is
integrable.  This packages the `Ici`/`Ioi` conversion used by the weighted
Lyapunov estimate. -/
private theorem attouch_integrable_of_continuous_nonneg_partials
    {f : ℝ → ℝ} {a C : ℝ} (hcont : ContinuousOn f (Set.Ici a))
    (hnonneg : ∀ t, a ≤ t → 0 ≤ f t)
    (hpartial : ∀ R, a ≤ R → ∫ t in a..R, f t ≤ C) :
    MeasureTheory.IntegrableOn f (Set.Ici a) := by
  have hlocal : ∀ R : ℝ, MeasureTheory.IntegrableOn f (Set.Ioc a R) := by
    intro R
    by_cases hR : a ≤ R
    · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      apply ContinuousOn.intervalIntegrable
      exact hcont.mono (by
        intro t ht
        simpa [min_eq_left hR] using ht.1)
    · rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hR)]
      exact MeasureTheory.integrableOn_empty
  have hIoi : MeasureTheory.IntegrableOn f (Set.Ioi a) := by
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded C a hlocal
      Filter.tendsto_id ?_
    filter_upwards [Filter.eventually_ge_atTop a] with R hR
    calc
      ∫ t in a..R, ‖f t‖ = ∫ t in a..R, f t := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht
        have hta : a ≤ t := by
          rw [Set.uIoc_of_le hR] at ht
          exact ht.1.le
        exact Real.norm_of_nonneg (hnonneg t hta)
      _ ≤ C := hpartial R hR
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi

/-- The two scalar distance identities used in the Attouch--Cabot kinetic
estimate.  Keeping the certificate public makes the same FTC calculation
available to later continuous-time items. -/
theorem attouch_distance_energy_derivatives {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x v a : ℝ → H) (z : H) (t : ℝ)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ‖x s - z‖ ^ 2)
      (inner ℝ (x t - z) (v t)) t ∧
    HasDerivAt (fun s => inner ℝ (x s - z) (v s))
      (‖v t‖ ^ 2 + inner ℝ (x t - z) (a t)) t := by
  have hsub : HasDerivAt (fun s => x s - z) (v t) t := hx.sub_const z
  constructor
  · have h := hsub.norm_sq.const_mul (1 / 2 : ℝ)
    convert h using 1 <;> simp [real_inner_self_eq_norm_sq] <;> ring
  · have h := hsub.inner ℝ hv
    convert h using 1 <;> simp [real_inner_self_eq_norm_sq] <;> ring

/-- The finite-interval dissipation calculation used by the source Lyapunov
argument.  It is stated separately so that the analytic FTC step is not
entangled with the (subsequent) dynamical estimates needed for the full
Attouch--Cabot theorem. -/
private theorem attouch_finite_weighted_gap_bound
    {L d g : ℝ → ℝ} {t₁ T c : ℝ} (hT : t₁ ≤ T)
    (hLcont : ContinuousOn L (Set.Icc t₁ T))
    (hdcont : ContinuousOn d (Set.Icc t₁ T))
    (hgcont : ContinuousOn g (Set.Icc t₁ T))
    (hderiv : ∀ s ∈ Set.Ioo t₁ T, HasDerivAt L (d s) s)
    (hdiss : ∀ s ∈ Set.Icc t₁ T, d s ≤ -c * g s)
    (hLnonneg : 0 ≤ L T) :
    c * (∫ s in t₁..T, g s) ≤ L t₁ := by
  have hdint : IntervalIntegrable d MeasureTheory.volume t₁ T :=
    hdcont.intervalIntegrable_of_Icc hT
  have hcgint : IntervalIntegrable (fun s => -c * g s)
      MeasureTheory.volume t₁ T :=
    (hgcont.const_mul (-c)).intervalIntegrable_of_Icc hT
  have hftc : (∫ s in t₁..T, d s) = L T - L t₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hLcont hderiv hdint
  have hmono : (∫ s in t₁..T, d s) ≤ ∫ s in t₁..T, -c * g s :=
    intervalIntegral.integral_mono_on hT hdint hcgint hdiss
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [hftc] at hmono
  nlinarith

/-- Dissipation comparison using only existence of bounded derivatives in the
interior. No continuity of the derivative is assumed. -/
private lemma attouch_finite_dissipation_comparison
    {L g : ℝ → ℝ} {a T c : ℝ} (hT : a ≤ T)
    (hLcont : ContinuousOn L (Set.Icc a T))
    (hgcont : ContinuousOn g (Set.Icc a T))
    (hderiv : ∀ t ∈ Set.Ioo a T,
      ∃ d, HasDerivAt L d t ∧ d ≤ -c * g t)
    (hLnonneg : 0 ≤ L T) :
    c * (∫ t in a..T, g t) ≤ L a := by
  have hgint : IntervalIntegrable g MeasureTheory.volume a T :=
    hgcont.intervalIntegrable_of_Icc hT
  have hprimitive : ContinuousOn (fun u => ∫ t in a..u, g t) (Set.Icc a T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hgint
        (show a ∈ Set.uIcc a T by simp [Set.uIcc_of_le hT, hT])
  let q : ℝ → ℝ := fun u => L u + c * ∫ t in a..u, g t
  have hqcont : ContinuousOn q (Set.Icc a T) := hLcont.add (hprimitive.const_mul c)
  have hqderiv : ∀ t ∈ Set.Ioo a T, ∃ d, HasDerivAt q d t ∧ d ≤ 0 := by
    intro t ht
    rcases hderiv t ht with ⟨d, hd, hle⟩
    have hgint' : IntervalIntegrable g MeasureTheory.volume a t := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht.1.le]
      exact hgcont.mono (by intro s hs; exact ⟨hs.1, hs.2.trans ht.2.le⟩)
    have hgat : ContinuousAt g t := hgcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hgmeas : StronglyMeasurableAtFilter g (nhds t) MeasureTheory.volume :=
      (hgcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hpderiv := intervalIntegral.integral_hasDerivAt_right hgint' hgmeas hgat
    exact ⟨d + c * g t, hd.add (hpderiv.const_mul c), by linarith⟩
  have hmono : AntitoneOn q (Set.Icc a T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a T) hqcont
    · intro t ht
      rcases hqderiv t (by simpa using ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      rcases hqderiv t (by simpa using ht) with ⟨d, hd, hle⟩
      rw [hd.deriv]
      exact hle
  have hle := hmono (show a ∈ Set.Icc a T from ⟨le_rfl, hT⟩)
    (show T ∈ Set.Icc a T from ⟨hT, le_rfl⟩) hT
  dsimp [q] at hle
  simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hle
  linarith

/-- Product identity for the weighted full energy, with an arbitrary genuine
velocity witness. This is the differential input to the kinetic estimate. -/
private lemma attouch_weighted_energy_hasDerivAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ : ℝ} {Φ : H → ℝ} {x v a : ℝ → H} {γ p : ℝ → ℝ} {gradΦ : H → H}
    {hmin : ∃ z, ∀ y, Φ z ≤ Φ y}
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΦ : ContDiff ℝ 1 Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    {t : ℝ} (ht : t₀ < t)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t)
    (hode : a t + γ t • v t + gradΦ (x t) = 0) :
    HasDerivAt (fun s => attouchTailExpression p s ^ 2 *
        attouchEnergyExpression Φ hmin x v s)
      (2 * attouchTailExpression p t * (γ t * attouchTailExpression p t - 1) *
          (Φ (x t) - minimumValue Φ hmin) -
        attouchTailExpression p t * ‖v t‖ ^ 2) t := by
  have hΓ := attouch_dampingTailFactor_hasDerivAt hpdef hγ hp hpinv ht
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t) :=
    (hΦ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun q : ℝ => x t + q • v t) (v t) 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const (v t))) using 1 <;> simp
  have hdir : fderiv ℝ Φ (x t) (v t) = inner ℝ (gradΦ (x t)) (v t) := by
    have hleft : HasDerivAt (fun q : ℝ => Φ (x t + q • v t))
        (fderiv ℝ Φ (x t) (v t)) 0 := by
      have hΦzero : HasFDerivAt Φ (fderiv ℝ Φ (x t)) (x t + (0 : ℝ) • v t) := by
        simpa using hΦ'
      simpa using hΦzero.comp_hasDerivAt 0 hline
    exact hleft.unique (hgrad (x t) (v t))
  have hpot : HasDerivAt (fun s => Φ (x s) - minimumValue Φ hmin)
      (inner ℝ (gradΦ (x t)) (v t)) t := by
    simpa [Function.comp_def, hdir] using
      (hΦ'.comp_hasDerivAt t hx).sub_const (minimumValue Φ hmin)
  have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      (inner ℝ (v t) (a t)) t := by
    convert hv.norm_sq.const_mul (1 / 2 : ℝ) using 1 <;> ring
  have hinner := congrArg (fun q => inner ℝ (v t) q) hode
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at hinner
  have hscalar : inner ℝ (gradΦ (x t)) (v t) + inner ℝ (v t) (a t) =
      -γ t * ‖v t‖ ^ 2 := by
    linarith [real_inner_comm (gradΦ (x t)) (v t)]
  have hW : HasDerivAt (attouchEnergyExpression Φ hmin x v)
      (-γ t * ‖v t‖ ^ 2) t := by
    change HasDerivAt (fun s => Φ (x s) - minimumValue Φ hmin +
      (1 / 2 : ℝ) * ‖v s‖ ^ 2) (-γ t * ‖v t‖ ^ 2) t
    simpa only [hscalar] using hpot.add hkin
  convert (hΓ.pow 2).mul hW using 1 <;>
    simp only [Pi.pow_apply, attouchEnergyExpression] <;> ring

/-- Finite weighted kinetic estimate; only local trajectory data are needed.
The coefficient bound is the theorem's eventual damping hypothesis. -/
private lemma attouch_finite_kinetic_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t₀ a T m : ℝ} {Φ : H → ℝ} {x v acc : ℝ → H}
    {γ p : ℝ → ℝ} {gradΦ : H → H} {hmin : ∃ z, ∀ y, Φ z ≤ Φ y}
    (ha : t₀ < a) (hT : a ≤ T)
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΦ : ContDiff ℝ 1 Φ)
    (hgrad : ∀ y h, HasDerivAt (fun q : ℝ => Φ (y + q • h))
      (inner ℝ (gradΦ y) h) 0)
    (hxcont : ContinuousOn x (Set.Icc a T))
    (hvcont : ContinuousOn v (Set.Icc a T))
    (hx : ∀ t ∈ Set.Ioo a T, HasDerivAt x (v t) t)
    (hv : ∀ t ∈ Set.Ioo a T, HasDerivAt v (acc t) t)
    (hode : ∀ t ∈ Set.Ioo a T, acc t + γ t • v t + gradΦ (x t) = 0)
    (hbound : ∀ t ∈ Set.Icc a T, γ t * attouchTailExpression p t ≤ m) :
    (∫ t in a..T, attouchTailExpression p t * ‖v t‖ ^ 2) ≤
      attouchTailExpression p a ^ 2 * attouchEnergyExpression Φ hmin x v a +
        2 * max (m - 1) 0 *
          (∫ t in a..T, attouchTailExpression p t * (Φ (x t) - minimumValue Φ hmin)) := by
  let Γ := attouchTailExpression p
  let F : ℝ → ℝ := fun t => Φ (x t) - minimumValue Φ hmin
  let k : ℝ → ℝ := fun t => ‖v t‖ ^ 2
  let W := attouchEnergyExpression Φ hmin x v
  let C := 2 * max (m - 1) 0
  have hΓcont : ContinuousOn Γ (Set.Icc a T) := by
    intro t ht
    exact (attouch_dampingTailFactor_hasDerivAt hpdef hγ hp hpinv
      (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hFcont : ContinuousOn F (Set.Icc a T) :=
    (hΦ.continuous.comp_continuousOn hxcont).sub continuousOn_const
  have hkcont : ContinuousOn k (Set.Icc a T) := hvcont.norm.pow 2
  have hWcont : ContinuousOn W (Set.Icc a T) :=
    hFcont.add (hkcont.const_mul (1 / 2 : ℝ))
  have hp_pos : ∀ t, t₀ ≤ t → 0 < p t := by
    intro t ht
    rw [hpdef t ht, dampingIntegratingFactor]
    exact Real.exp_pos _
  have hFnonneg : ∀ t, 0 ≤ F t := fun t => sub_nonneg.mpr (hmin.choose_spec (x t))
  have hΓnonneg : ∀ t ∈ Set.Icc a T, 0 ≤ Γ t := by
    intro t ht
    exact attouch_dampingTailFactor_nonneg hp_pos (ha.le.trans ht.1)
  have hcomparison :
      (∫ t in a..T, Γ t * k t - C * (Γ t * F t)) ≤ Γ a ^ 2 * W a := by
    have h := attouch_finite_dissipation_comparison (c := 1) hT
      ((hΓcont.pow 2).mul hWcont)
      ((hΓcont.mul hkcont).sub ((hΓcont.mul hFcont).const_mul C)) ?_ ?_
    · simpa only [one_mul] using h
    · intro t ht
      let d := 2 * Γ t * (γ t * Γ t - 1) * F t - Γ t * k t
      refine ⟨d, ?_, ?_⟩
      · exact attouch_weighted_energy_hasDerivAt hpdef hγ hp hpinv hΦ hgrad
          (ha.trans ht.1) (hx t ht) (hv t ht) (hode t ht)
      · have hGF : 0 ≤ Γ t * F t := mul_nonneg (hΓnonneg t ⟨ht.1.le, ht.2.le⟩)
          (hFnonneg t)
        have hcoeff : 2 * (γ t * Γ t - 1) ≤ C := by
          dsimp [C]
          linarith [hbound t ⟨ht.1.le, ht.2.le⟩, le_max_left (m - 1) 0]
        calc
          d = (2 * (γ t * Γ t - 1)) * (Γ t * F t) - Γ t * k t := by dsimp [d]; ring
          _ ≤ C * (Γ t * F t) - Γ t * k t :=
            sub_le_sub_right (mul_le_mul_of_nonneg_right hcoeff hGF) _
          _ = -1 * (Γ t * k t - C * (Γ t * F t)) := by ring
    · exact mul_nonneg (sq_nonneg _) (attouch_globalEnergy_nonneg Φ x v hmin
        hmin.choose_spec T)
  have hkint : IntervalIntegrable (fun t => Γ t * k t) MeasureTheory.volume a T :=
    (hΓcont.mul hkcont).intervalIntegrable_of_Icc hT
  have hGFint : IntervalIntegrable (fun t => Γ t * F t) MeasureTheory.volume a T :=
    (hΓcont.mul hFcont).intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_sub hkint (hGFint.const_mul C),
    intervalIntegral.integral_const_mul] at hcomparison
  change (∫ t in a..T, Γ t * k t) ≤ Γ a ^ 2 * W a + C * (∫ t in a..T, Γ t * F t)
  linarith

/-- Uniform finite kinetic bounds and integrable weighted gap imply integrable
weighted kinetic energy. Here k is the squared speed in the application. -/
private lemma attouch_kinetic_integrable_of_finite_bounds
    {Γ F k : ℝ → ℝ} {a B m : ℝ}
    (hcont : ContinuousOn (fun t => Γ t * k t) (Set.Ici a))
    (hnonneg : ∀ t, a ≤ t → 0 ≤ Γ t * k t)
    (hgapnonneg : ∀ t, a ≤ t → 0 ≤ Γ t * F t)
    (hgap : MeasureTheory.IntegrableOn (fun t => Γ t * F t) (Set.Ici a))
    (hfinite : ∀ T, a ≤ T → (∫ t in a..T, Γ t * k t) ≤
      B + 2 * max (m - 1) 0 * (∫ t in a..T, Γ t * F t)) :
    MeasureTheory.IntegrableOn (fun t => Γ t * k t) (Set.Ici a) := by
  apply attouch_integrable_of_continuous_nonneg_partials (C :=
    B + 2 * max (m - 1) 0 * (∫ t in Set.Ici a, Γ t * F t)) hcont hnonneg
  intro T hT
  have hle : (∫ t in a..T, Γ t * F t) ≤ ∫ t in Set.Ici a, Γ t * F t := by
    rw [intervalIntegral.integral_of_le hT]
    exact MeasureTheory.setIntegral_mono_set hgap
      ((MeasureTheory.ae_restrict_mem measurableSet_Ici).mono fun t ht => hgapnonneg t ht)
      (show Set.Ioc a T ⊆ Set.Ici a from fun t ht => ht.1.le).eventuallyLE
  have hmul := mul_le_mul_of_nonneg_left hle
    (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_max_right (m - 1) 0))
  linarith [hfinite T hT]

/-- Nonintegrability of a continuous nonnegative weight forces its primitive
to diverge, by the bounded-partial-integrals criterion above. -/
private lemma attouch_nonintegrable_primitive_tendsto_atTop
    {f : ℝ → ℝ} {b : ℝ} (hcont : ContinuousOn f (Set.Ici b))
    (hnonneg : ∀ t, b ≤ t → 0 ≤ f t)
    (hnot : ¬ MeasureTheory.IntegrableOn f (Set.Ici b)) :
    Tendsto (fun t => ∫ s in b..t, f s) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  have hex : ∃ T, b ≤ T ∧ C ≤ ∫ s in b..T, f s := by
    by_contra h
    push_neg at h
    apply hnot
    exact attouch_integrable_of_continuous_nonneg_partials hcont hnonneg
      (fun T hT => (h T hT).le)
  rcases hex with ⟨T, hbT, hCT⟩
  filter_upwards [eventually_ge_atTop T] with t hTt
  apply hCT.trans
  apply intervalIntegral.integral_mono_interval le_rfl hbT hTt
  · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono
      (fun s hs => hnonneg s hs.1.le)
  · exact (hcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc (hbT.trans hTt)

/- EXTERNAL DEPENDENCY: Theorem 1.1 (Attouch and Cabot [2])
   Source: H. Attouch and A. Cabot, J. Differential Equations 263 (2017), 5412--5458.
   The proof below reconstructs the Lyapunov estimates and applies the
   continuous-time Opial lemma from Foundation.
-/
/-- External weak-convergence and energy-decay theorem. -/
theorem attouch_cabot_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ : ℝ) (Φ : H → ℝ) (x v a : ℝ → H) (γ p : ℝ → ℝ) (gradΦ : H → H)
    (hconv : ConvexOn ℝ Set.univ Φ) (hΦ : ContDiff ℝ 1 Φ)
    (hgrad : ∀ y h, HasDerivAt (fun s : ℝ => Φ (y + s • h)) (inner ℝ (gradΦ y) h) 0)
    (hpdef : ∀ t (ht : t₀ ≤ t), p t = dampingIntegratingFactor t₀ γ t ht)
    (hγ : ContinuousOn γ (Set.Ici t₀))
    (hγ_nonneg : ∀ t, t₀ ≤ t → 0 ≤ γ t)
    (hx : ContDiffOn ℝ 2 x (Set.Ici t₀))
    (hvel : ∀ t, t₀ ≤ t → HasDerivWithinAt x (v t) (Set.Ici t₀) t)
    (hacc : ∀ t, t₀ ≤ t → HasDerivWithinAt v (a t) (Set.Ici t₀) t)
    (hode : ∀ t, t₀ ≤ t → a t + γ t • v t + gradΦ (x t) = 0)
    (hmin0 : ∃ z, ∀ y, Φ z ≤ Φ y)
    (hp : MeasureTheory.IntegrableOn (fun s => (p s)⁻¹) (Set.Ici t₀))
    (hΓ : ∃ t₁ m, t₀ ≤ t₁ ∧ m < 3 / 2 ∧ ∀ t, t₁ ≤ t → γ t * attouchTailExtension hpdef hγ hp t ≤ m)
    (hdiv : ¬ MeasureTheory.IntegrableOn (attouchTailExtension hpdef hγ hp) (Set.Ici t₀)) :
    ∃ xstar ∈ argminSet Φ hmin0,
      Tendsto (fun t => toWeakSpace ℝ H (x t)) Filter.atTop (nhds (toWeakSpace ℝ H xstar)) ∧
      IsLittleOAtTop (attouchEnergyExtension t₀ Φ hmin0 x v hvel)
        (fun t => (∫ s in t₀..t, attouchTailExtension hpdef hγ hp s)⁻¹) := by
  let z := hmin0.choose
  have hz : ∀ y, Φ z ≤ Φ y := hmin0.choose_spec
  have hmin_lower : ∀ y, minimumValue Φ hmin0 ≤ Φ y := hmin0.choose_spec
  have hzmin : Φ z = minimumValue Φ hmin0 := by
    simp [minimumValue, z]
  have hp_pos : ∀ t, t₀ ≤ t → 0 < p t := by
    intro t ht
    rw [hpdef t ht, dampingIntegratingFactor]
    exact Real.exp_pos _
  have hgap_nonneg : ∀ t, 0 ≤ Φ (x t) - minimumValue Φ hmin0 := by
    intro t
    exact sub_nonneg.mpr (hmin_lower (x t))
  have hW_nonneg : ∀ t, 0 ≤ attouchEnergyExpression Φ hmin0 x (deriv x) t := by
    intro t
    exact attouch_globalEnergy_nonneg Φ x (deriv x) hmin0 hmin_lower t
  have hG_nonneg : ∀ t, t₀ ≤ t → 0 ≤ attouchTailExpression p t := by
    intro t ht
    exact attouch_dampingTailFactor_nonneg hp_pos ht
  have hpinv : ContinuousOn (fun s => (p s)⁻¹) (Set.Ici t₀) := by
    intro t ht
    let T := max (t + 1) t₀
    have htT : t < T := lt_of_lt_of_le (lt_add_one t) (le_max_left _ _)
    have ht₀T : t₀ ≤ T := le_max_right _ _
    have hint : IntervalIntegrable γ MeasureTheory.volume t₀ T := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht₀T]
      exact hγ.mono Set.Icc_subset_Ici_self
    have hprimitive : ContinuousWithinAt (fun u => ∫ s in t₀..u, γ s)
        (Set.Icc t₀ T) t := by
      have hint' : IntervalIntegrable γ MeasureTheory.volume (min t₀ t₀) (max t₀ T) := by
        simpa [min_self, max_eq_right ht₀T] using hint
      simpa [min_self, max_eq_right ht₀T] using
        (intervalIntegral.continuousWithinAt_primitive (f := γ) (a := t₀)
          (b₀ := t) (b₁ := t₀) (b₂ := T) (by simp) hint')
    have hexp : ContinuousWithinAt
        (fun u => (Real.exp (∫ s in t₀..u, γ s))⁻¹) (Set.Icc t₀ T) t := by
      exact (Real.continuous_exp.continuousAt.comp_continuousWithinAt hprimitive).inv₀
        (by simp)
    have hsets : Set.Icc t₀ T =ᶠ[nhds t] Set.Ici t₀ := by
      filter_upwards [eventually_lt_nhds htT] with u hu
      apply propext
      change (t₀ ≤ u ∧ u ≤ T) ↔ t₀ ≤ u
      constructor
      · exact And.left
      · intro hu₀
        exact ⟨hu₀, hu.le⟩
    refine (hexp.congr_set hsets).congr ?_ ?_
    · intro u hu
      rw [hpdef u hu]
      rfl
    · rw [hpdef t ht]
      rfl
  have hvelocity : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) := by
    apply (hx.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  have hx_deriv : ∀ t, t₀ < t → HasDerivAt x (deriv x t) t := by
    intro t ht
    exact ((hx.contDiffAt (Ici_mem_nhds ht)).of_le (by norm_num)).differentiableAt_one.hasDerivAt
  have hv_deriv : ∀ t, t₀ < t →
      HasDerivAt (deriv x) (deriv (deriv x) t) t := by
    intro t ht
    exact ((hvelocity.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le
      (by norm_num)).differentiableAt_one.hasDerivAt
  have hvel_eq : ∀ t, t₀ < t → v t = deriv x t := by
    intro t ht
    exact ((attouch_interior_derivative_witnesses hvel hacc ht).1.unique (hx_deriv t ht))
  have hode_interior : ∀ t, t₀ < t →
      deriv (deriv x) t + γ t • deriv x t + gradΦ (x t) = 0 := by
    intro t ht
    have hv0 := (attouch_interior_derivative_witnesses hvel hacc ht).2
    have hv' : HasDerivAt (deriv x) (a t) t := by
      apply hv0.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact (hvel_eq s hs).symm
    have haeq := hv'.unique (hv_deriv t ht)
    simpa only [haeq, hvel_eq t ht] using hode t ht.le
  rcases hΓ with ⟨t₁, m, ht₁, hm, hγΓ⟩
  have hLyapunov_coeff_neg : ∀ t, t₁ ≤ t →
      2 * γ t * attouchTailExtension hpdef hγ hp t - 3 < 0 := by
    intro t ht
    nlinarith [hγΓ t ht]
  let b := max t₁ t₀ + 1
  have hb0 : t₀ < b := by dsimp [b]; linarith [le_max_right t₁ t₀]
  have hb1 : t₁ ≤ b := by dsimp [b]; linarith [le_max_left t₁ t₀]
  let G := attouchTailExpression p
  let F : ℝ → ℝ := fun t => Φ (x t) - minimumValue Φ hmin0
  let L : ℝ → ℝ := fun t => G t ^ 2 * F t +
    (1 / 2 : ℝ) * ‖x t - z + G t • deriv x t‖ ^ 2
  let c := 3 - 2 * m
  have hc : 0 < c := by dsimp [c]; linarith
  have hGcont : ContinuousOn G (Set.Ici b) := by
    intro t ht
    exact (attouch_dampingTailFactor_hasDerivAt hpdef hγ hp hpinv
      (hb0.trans_le ht)).continuousAt.continuousWithinAt
  have hxcont : ContinuousOn x (Set.Ici b) :=
    hx.continuousOn.mono (fun t ht => hb0.le.trans ht)
  have hvcont : ContinuousOn (deriv x) (Set.Ici b) :=
    hvelocity.continuousOn.mono (fun t ht => hb0.trans_le ht)
  have hFcont : ContinuousOn F (Set.Ici b) :=
    (hΦ.continuous.comp_continuousOn hxcont).sub continuousOn_const
  have hLcont : ContinuousOn L (Set.Ici b) :=
    ((hGcont.pow 2).mul hFcont).add
      ((((hxcont.sub continuousOn_const).add (hGcont.smul hvcont)).norm.pow 2).const_mul _)
  have hLnonneg : ∀ t, 0 ≤ L t := by
    intro t
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap_nonneg t))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hbound : ∀ t, b ≤ t → γ t * G t ≤ m := by
    intro t ht
    have h := hγΓ t (hb1.trans ht)
    rw [attouch_canonical_tail_eq hpdef hγ hp (hb0.le.trans ht)] at h
    exact h
  have hgap_partial : ∀ T, b ≤ T → c * (∫ t in b..T, G t * F t) ≤ L b := by
    intro T hT
    refine attouch_finite_dissipation_comparison hT
      (hLcont.mono Set.Icc_subset_Ici_self)
      ((hGcont.mul hFcont).mono Set.Icc_subset_Ici_self) ?_ (hLnonneg T)
    intro t ht
    have ht0 := hb0.trans ht.1
    rcases attouch_sourceLyapunov_deriv_le hpdef hγ hp hpinv hΦ hconv hgrad
      hzmin ht0 (hx_deriv t ht0) (hv_deriv t ht0) (hode_interior t ht0) with ⟨d, hd, hle⟩
    refine ⟨d, hd, hle.trans ?_⟩
    have hcoeff : 2 * γ t * G t - 3 ≤ -c := by
      dsimp [c]
      nlinarith [hbound t ht.1.le]
    have hGF : 0 ≤ G t * F t := mul_nonneg (hG_nonneg t ht0.le) (hgap_nonneg t)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hGF]
  have hgap_integrable : MeasureTheory.IntegrableOn (fun t => G t * F t) (Set.Ici b) := by
    apply attouch_integrable_of_continuous_nonneg_partials (C := L b / c)
      (hGcont.mul hFcont)
      (fun t ht => mul_nonneg (hG_nonneg t (hb0.le.trans ht)) (hgap_nonneg t))
    intro T hT
    apply (le_div_iff₀ hc).mpr
    change (∫ t in b..T, G t * F t) * c ≤ L b
    nlinarith only [hgap_partial T hT]
  have hkinetic_integrable : MeasureTheory.IntegrableOn
      (fun t => G t * ‖deriv x t‖ ^ 2) (Set.Ici b) := by
    apply attouch_kinetic_integrable_of_finite_bounds
      (F := F) (B := G b ^ 2 * attouchEnergyExpression Φ hmin0 x (deriv x) b) (m := m)
      (hGcont.mul (hvcont.norm.pow 2))
      (fun t ht => mul_nonneg (hG_nonneg t (hb0.le.trans ht)) (sq_nonneg _))
      (fun t ht => mul_nonneg (hG_nonneg t (hb0.le.trans ht)) (hgap_nonneg t)) hgap_integrable
    intro T hT
    exact attouch_finite_kinetic_bound hb0 hT hpdef hγ hp hpinv hΦ hgrad
      (hxcont.mono Set.Icc_subset_Ici_self) (hvcont.mono Set.Icc_subset_Ici_self)
      (fun t ht => hx_deriv t (hb0.trans ht.1))
      (fun t ht => hv_deriv t (hb0.trans ht.1))
      (fun t ht => hode_interior t (hb0.trans ht.1))
      (fun t ht => hbound t ht.1)
  have hweighted_energy : MeasureTheory.IntegrableOn
      (fun t => G t * attouchEnergyExpression Φ hmin0 x (deriv x) t) (Set.Ici b) := by
    convert hgap_integrable.add (hkinetic_integrable.const_mul (1 / 2 : ℝ)) using 1
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, attouchEnergyExpression, F]
    ring
  have hpcont : ContinuousOn p (Set.Ici t₀) := by
    simpa only [inv_inv] using
      hpinv.inv₀ (fun t ht => inv_ne_zero (hp_pos t ht).ne')
  have hGcont0 : ContinuousOn G (Set.Ici t₀) :=
    hp.continuousOn_Ici_primitive_Ici.mul hpcont
  have hGnot : ¬ MeasureTheory.IntegrableOn G (Set.Ici b) := by
    intro hint
    have hcompact : MeasureTheory.IntegrableOn G (Set.Icc t₀ b) :=
      (hGcont0.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have hfull : MeasureTheory.IntegrableOn G (Set.Ici t₀) := by
      apply (hcompact.union hint).mono_set
      intro t ht
      by_cases htb : t ≤ b
      · exact Or.inl ⟨ht, htb⟩
      · exact Or.inr (le_of_not_ge htb)
    apply hdiv
    apply hfull.congr_fun _ measurableSet_Ici
    intro t ht
    exact (attouch_canonical_tail_eq hpdef hγ hp ht).symm
  let Ab : ℝ → ℝ := fun t => ∫ s in b..t, G s
  have hAb : Tendsto Ab atTop atTop :=
    attouch_nonintegrable_primitive_tendsto_atTop hGcont
      (fun t ht => hG_nonneg t (hb0.le.trans ht)) hGnot
  let W := attouchEnergyExpression Φ hmin0 x (deriv x)
  have hWcont : ContinuousOn W (Set.Ici b) :=
    hFcont.add ((hvcont.norm.pow 2).const_mul (1 / 2 : ℝ))
  have hWderiv : ∀ t, b < t → HasDerivAt W (-γ t * ‖deriv x t‖ ^ 2) t := by
    intro t ht
    exact attouch_globalEnergy_hasDerivAt_of_IGS_local Φ hmin0 x γ gradΦ t hΦ hgrad
      (hx_deriv t (hb0.trans ht)) (hv_deriv t (hb0.trans ht))
      (hode_interior t (hb0.trans ht))
  have hWmono : AntitoneOn W (Set.Ici b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici b) hWcont
    · intro t ht
      exact (hWderiv t (by simpa using ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htb : b < t := by simpa using ht
      rw [(hWderiv t htb).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγ_nonneg t (hb0.trans htb).le))
        (sq_nonneg _)
  have hrate_tail : IsLittleOAtTop W (fun t => (Ab t)⁻¹) := by
    apply weighted_monotone_decay G W (fun t ht => hG_nonneg t (hb0.le.trans ht))
      ?_ (fun t _ => hW_nonneg t) hWmono hAb hweighted_energy
    intro u w hbu huw
    exact (hGcont.mono (fun t ht => hbu.trans ht.1)).intervalIntegrable_of_Icc huw
  have hprod : Tendsto (fun t => W t * Ab t) atTop (nhds 0) := by
    simpa only [div_inv_eq_mul] using hrate_tail.2
  have hWzero : Tendsto W atTop (nhds 0) := by
    have hlim : Tendsto (fun t => W t * Ab t * (Ab t)⁻¹) atTop (nhds 0) := by
      simpa using hprod.mul (tendsto_inv_atTop_zero.comp hAb)
    apply hlim.congr'
    filter_upwards [tendsto_atTop.mp hAb 1] with t ht
    have hne : Ab t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht).ne'
    simp [mul_assoc, hne]
  let A : ℝ → ℝ := fun t => ∫ s in t₀..t, attouchTailExtension hpdef hγ hp s
  let D := ∫ s in t₀..b, G s
  have hAeq : ∀ t, b ≤ t → A t = D + Ab t := by
    intro t ht
    calc
      A t = ∫ s in t₀..t, G s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with s hs
        rw [Set.uIoc_of_le (hb0.le.trans ht)] at hs
        exact attouch_canonical_tail_eq hpdef hγ hp hs.1.le
      _ = D + Ab t := by
        exact (intervalIntegral.integral_add_adjacent_intervals
          ((hGcont0.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hb0.le)
          ((hGcont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)).symm
  have hA : Tendsto A atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [tendsto_atTop.mp hAb (C - D), eventually_ge_atTop b] with t ht htb
    rw [hAeq t htb]
    linarith only [ht]
  have hcanonical_W : ∀ t, b ≤ t → attouchEnergyExtension t₀ Φ hmin0 x v hvel t = W t := by
    intro t ht
    rw [attouch_canonical_energy_eq t₀ Φ hmin0 x v hvel (hb0.le.trans ht)]
    simp only [attouchEnergyExpression, W, hvel_eq t (hb0.trans_le ht)]
  have hprod_full : Tendsto
      (fun t => attouchEnergyExtension t₀ Φ hmin0 x v hvel t * A t) atTop (nhds 0) := by
    have hlim : Tendsto (fun t => D * W t + W t * Ab t) atTop (nhds 0) := by
      simpa using (hWzero.const_mul D).add hprod
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop b] with t ht
    rw [hcanonical_W t ht, hAeq t ht]
    ring
  have hrate : IsLittleOAtTop (attouchEnergyExtension t₀ Φ hmin0 x v hvel)
      (fun t => (A t)⁻¹) := by
    constructor
    · rcases eventually_atTop.mp (tendsto_atTop.mp hA 1) with ⟨N, hN⟩
      refine ⟨max N 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
      intro t ht
      exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (hN t ((le_max_left _ _).trans ht)))
    · simpa only [div_inv_eq_mul] using hprod_full
  suffices hweak : ∃ xstar ∈ argminSet Φ hmin0,
      Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop (nhds (toWeakSpace ℝ H xstar)) by
    rcases hweak with ⟨xstar, hxstar, hlimit⟩
    exact ⟨xstar, hxstar, hlimit, hrate⟩
  let C := 2 * max (m - 1) 0
  have hGsq_bound : ∀ T, b ≤ T → G T ^ 2 ≤ G b ^ 2 + C * Ab T := by
    intro T hT
    have h := attouch_finite_dissipation_comparison (L := fun s => G s ^ 2 - G T ^ 2)
      (c := -C) (g := G) hT
      (((hGcont.pow 2).sub continuousOn_const).mono Set.Icc_subset_Ici_self)
      (hGcont.mono Set.Icc_subset_Ici_self) ?_ (by simp)
    · change -C * Ab T ≤ G b ^ 2 - G T ^ 2 at h
      linarith only [h]
    · intro t ht
      have hder := (attouch_dampingTailFactor_hasDerivAt hpdef hγ hp hpinv
        (hb0.trans ht.1)).pow 2
      refine ⟨2 * G t * (γ t * G t - 1), ?_, ?_⟩
      · simpa [G] using hder.sub_const (G T ^ 2)
      · have hcoeff : 2 * (γ t * G t - 1) ≤ C := by
          dsimp [C]
          linarith only [hbound t ht.1.le, le_max_left (m - 1) 0]
        nlinarith only [mul_le_mul_of_nonneg_right hcoeff (hG_nonneg t (hb0.trans ht.1).le)]
  have hGsqW : Tendsto (fun t => G t ^ 2 * W t) atTop (nhds 0) := by
    have hupper : Tendsto (fun t => G b ^ 2 * W t + C * (W t * Ab t)) atTop (nhds 0) := by
      simpa using (hWzero.const_mul (G b ^ 2)).add (hprod.const_mul C)
    apply squeeze_zero' (Eventually.of_forall (fun t => mul_nonneg (sq_nonneg _) (hW_nonneg t)))
      ?_ hupper
    filter_upwards [eventually_ge_atTop b] with t ht
    nlinarith only [mul_le_mul_of_nonneg_right (hGsq_bound t ht) (hW_nonneg t)]
  have hFW : ∀ t, F t ≤ W t := by
    intro t
    dsimp [F, W, attouchEnergyExpression]
    linarith only [sq_nonneg ‖deriv x t‖]
  have hGsqF : Tendsto (fun t => G t ^ 2 * F t) atTop (nhds 0) :=
    squeeze_zero (fun t => mul_nonneg (sq_nonneg _) (hgap_nonneg t))
      (fun t => mul_le_mul_of_nonneg_left (hFW t) (sq_nonneg _)) hGsqW
  have hscaled_speed_sq : Tendsto (fun t => ‖G t • deriv x t‖ ^ 2) atTop (nhds 0) := by
    apply squeeze_zero (fun t => sq_nonneg _) ?_ (by simpa using hGsqW.const_mul 2)
    intro t
    have hkW : ‖deriv x t‖ ^ 2 ≤ 2 * W t := by
      dsimp [W, attouchEnergyExpression]
      linarith only [hgap_nonneg t]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hkW (sq_nonneg (G t))]
  have hscaled_speed : Tendsto (fun t => ‖G t • deriv x t‖) atTop (nhds 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hscaled_speed_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hdist : ∀ q ∈ argminSet Φ hmin0, ∃ l : ℝ,
      Tendsto (fun t => ‖x t - q‖) atTop (nhds l) := by
    intro q hq
    let Lq : ℝ → ℝ := fun t => G t ^ 2 * F t +
      (1 / 2 : ℝ) * ‖x t - q + G t • deriv x t‖ ^ 2
    have hLqcont : ContinuousOn Lq (Set.Ici b) :=
      ((hGcont.pow 2).mul hFcont).add
        ((((hxcont.sub continuousOn_const).add (hGcont.smul hvcont)).norm.pow 2).const_mul _)
    have hLqnonneg : ∀ t, 0 ≤ Lq t := by
      intro t
      exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap_nonneg t))
        (mul_nonneg (by norm_num) (sq_nonneg _))
    have hLqderiv : ∀ t, b < t → ∃ d, HasDerivAt Lq d t ∧ d ≤ 0 := by
      intro t ht
      have ht0 := hb0.trans ht
      rcases attouch_sourceLyapunov_deriv_le hpdef hγ hp hpinv hΦ hconv hgrad hq ht0
        (hx_deriv t ht0) (hv_deriv t ht0) (hode_interior t ht0) with ⟨d, hd, hle⟩
      refine ⟨d, hd, hle.trans ?_⟩
      have hcoeff : 2 * γ t * G t - 3 ≤ 0 := by
        nlinarith only [hbound t ht.le, hm]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hcoeff (hG_nonneg t ht0.le)) (hgap_nonneg t)
    have hLqmono : AntitoneOn Lq (Set.Ici b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici b) hLqcont
      · intro t ht
        rcases hLqderiv t (by simpa using ht) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rcases hLqderiv t (by simpa using ht) with ⟨d, hd, hle⟩
        rw [hd.deriv]
        exact hle
    let Q : ℝ → ℝ := fun t => Lq (max b t)
    have hQmono : Antitone Q := by
      intro s t hst
      exact hLqmono (show max b s ∈ Set.Ici b from le_max_left b s)
        (show max b t ∈ Set.Ici b from le_max_left b t) (max_le_max_left b hst)
    have hQbdd : BddBelow (Set.range Q) := by
      refine ⟨0, ?_⟩
      rintro y ⟨t, rfl⟩
      exact hLqnonneg _
    let l := ⨅ t, Q t
    have hLqlim : Tendsto Lq atTop (nhds l) := by
      apply (tendsto_atTop_ciInf hQmono hQbdd).congr'
      filter_upwards [eventually_ge_atTop b] with t ht
      simp only [Q, max_eq_right ht]
    have hnormsq : Tendsto (fun t => ‖x t - q + G t • deriv x t‖ ^ 2)
        atTop (nhds (2 * l)) := by
      have heq : (fun t => ‖x t - q + G t • deriv x t‖ ^ 2) =
          (fun t => 2 * (Lq t - G t ^ 2 * F t)) := by
        funext t
        dsimp [Lq]
        ring
      rw [heq]
      simpa using (hLqlim.sub hGsqF).const_mul 2
    have hnorm : Tendsto (fun t => ‖x t - q + G t • deriv x t‖)
        atTop (nhds (Real.sqrt (2 * l))) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto (2 * l)).comp hnormsq
    have hdiff : Tendsto (fun t => ‖x t - q‖ - ‖x t - q + G t • deriv x t‖)
        atTop (nhds 0) := by
      apply squeeze_zero_norm' _ hscaled_speed
      filter_upwards with t
      rw [Real.norm_eq_abs]
      calc
        |‖x t - q‖ - ‖x t - q + G t • deriv x t‖| ≤
            ‖(x t - q) - (x t - q + G t • deriv x t)‖ := abs_norm_sub_norm_le _ _
        _ = ‖G t • deriv x t‖ := by
          simp only [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    refine ⟨Real.sqrt (2 * l), ?_⟩
    have h := hdiff.add hnorm
    simpa only [sub_add_cancel, zero_add] using h
  have hFzero : Tendsto F atTop (nhds 0) :=
    squeeze_zero hgap_nonneg hFW hWzero
  have hcluster : ∀ q, (∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      ∀ f : H →L[ℝ] ℝ, Tendsto (fun n => f (x (u n))) atTop (nhds (f q))) →
      q ∈ argminSet Φ hmin0 := by
    intro q hq
    rcases hq with ⟨u, hu, hfunc⟩
    have hinner : Tendsto (fun n => inner ℝ (gradΦ q) (x (u n))) atTop
        (nhds (inner ℝ (gradΦ q) q)) := by
      simpa only [innerSL_apply] using hfunc (innerSL ℝ (gradΦ q))
    have hlim : Tendsto (fun n => F (u n) +
        (inner ℝ (gradΦ q) q - inner ℝ (gradΦ q) (x (u n)))) atTop (nhds 0) := by
      have hconst : Tendsto (fun _ : ℕ => inner ℝ (gradΦ q) q) atTop
          (nhds (inner ℝ (gradΦ q) q)) := tendsto_const_nhds
      simpa using (hFzero.comp hu).add (hconst.sub hinner)
    have hle : Φ q - minimumValue Φ hmin0 ≤ 0 := by
      apply ge_of_tendsto hlim
      filter_upwards with n
      have hsupport := attouch_convex_gap_le_inner_gradient Φ gradΦ hconv hgrad q (x (u n))
      rw [inner_sub_right] at hsupport
      dsimp [F]
      linarith only [hsupport]
    exact le_antisymm (by linarith only [hle]) (hmin_lower q)
  rcases opial_lemma_continuous_weak x (argminSet Φ hmin0) ⟨z, hzmin⟩ hdist hcluster with
    ⟨xstar, hxstar, hlimit⟩
  refine ⟨xstar, hxstar, ?_⟩
  apply (weakConvergence_iff_forall_tendsto_inner_right x xstar).mpr
  intro y
  simpa only [innerSL_apply, real_inner_comm] using hlimit (innerSL ℝ y)
