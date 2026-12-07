import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_3
import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Proposition (2.3): a smooth restricted variation inequality

The public target below follows the authorized round-one revision. It uses the
inherited left unit-normal motion and a supplied tangent-angle lift; under this
convention the dissipative endpoint estimate requires `F'(0) ≥ 0`. Joint C³
regularity, spatial quasi-periodicity and finite spatial zero sets restrict the
claim to a smooth class. Only interior times are asserted, with actual time
differentiability. The original BV claim is not established by this variant.

`SpaceTimeBV` is retained as the original distributional BV definition. The
local lemmas below establish the smooth analytic steps used in the proof.
-/

namespace OsherSethian1988

open MeasureTheory

private lemma spatial_deriv_eq (f : (ℝ × ℝ) → ℝ) (s t : ℝ)
    (hf : DifferentiableAt ℝ f (s, t)) :
    deriv (fun r => f (r, t)) s = fderiv ℝ f (s, t) (1, 0) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv

private lemma temporal_deriv_eq (f : (ℝ × ℝ) → ℝ) (s t : ℝ)
    (hf : DifferentiableAt ℝ f (s, t)) :
    deriv (fun u => f (s, u)) t = fderiv ℝ f (s, t) (0, 1) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv

private lemma periodic_spatial_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (S : ℝ) (h : Function.Periodic f S) :
    Function.Periodic (deriv f) S := by
  intro s
  rw [← deriv_comp_add_const f S s]
  exact congrArg (fun g : ℝ → E => deriv g s) (funext h)

/-- Distributional BV on `(0,S) × (0,T)`. The common finite bound for the
two scalar distributional derivatives is equivalent to their both having
finite total variation; no differentiability of `theta` is required. -/
structure SpaceTimeBV (theta : ℝ → ℝ → ℝ) (S T : ℝ) : Prop where
  integrable : IntegrableOn (fun z : ℝ × ℝ => theta z.1 z.2)
    ((Set.Ioo 0 S).prod (Set.Ioo 0 T))
  distributional_variation_bound :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ test : (ℝ × ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
        tsupport test ⊆ (Set.Ioo 0 S).prod (Set.Ioo 0 T) →
        (∀ z, |test z| ≤ 1) →
        (|∫ z : ℝ × ℝ in (Set.Ioo 0 S).prod (Set.Ioo 0 T),
            theta z.1 z.2 * deriv (fun s => test (s, z.2)) z.1| ≤ C) ∧
        (|∫ z : ℝ × ℝ in (Set.Ioo 0 S).prod (Set.Ioo 0 T),
            theta z.1 z.2 * deriv (fun t => test (z.1, t)) z.2| ≤ C)

/-- Inventory `smooth-flux-and-seam`: use ambient spatial derivatives so
that the auxiliary fields are smooth across the endpoints. The open set `U`
contains the whole fixed-time slice. The PDE and zero-value formula are
conclusions to be derived from geometric motion, never extra assumptions.
The dependency `metric_angle_variation_evolution` supplies the within-domain
angle evolution and variation identity needed for this derivation. -/
lemma variation_smooth_flux_and_seam
    (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (lift : SmoothTangentAngleLift c θ)
    (position_c3 : ContDiff ℝ 3 (fun p : ℝ × ℝ => c.X p.1 p.2))
    (angle_c3 : ContDiff ℝ 3 (fun p : ℝ × ℝ => θ p.1 p.2))
    (speed_c2 : ContDiff ℝ 2 c.speed)
    (T : ℝ) (hT : 0 < T)
    (turning : ∃ n : ℤ, ∀ s : ℝ, ∀ u ∈ Set.Icc 0 T,
      θ (s + c.period) u = θ s u + 2 * Real.pi * (n : ℝ))
    (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
    let m : ℝ → ℝ → ℝ := fun s u => ‖deriv (fun r => c.X r u) s‖
    let w : ℝ → ℝ → ℝ := fun s u => deriv (fun r => θ r u) s
    let q : ℝ → ℝ → ℝ := fun s u => (m s u)⁻¹ *
      deriv (fun r => c.speed (w r u / m r u)) s
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧
      (Set.Icc 0 c.period ×ˢ ({t} : Set ℝ)) ⊆ U ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ => m p.1 p.2) U ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ => w p.1 p.2) U ∧
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => q p.1 p.2) U) ∧
    (∀ s ∈ Set.Icc 0 c.period,
      0 < m s t ∧ m s t = curveMetric c s t ∧
      w s t = derivWithin (fun r => θ r t) (Set.Icc 0 c.period) s ∧
      deriv (w s) t = deriv (fun r => q r t) s ∧
      (w s t = 0 → q s t =
        deriv c.speed 0 * deriv (fun r => w r t) s / (m s t) ^ 2)) ∧
    w 0 t = w c.period t ∧ q 0 t = q c.period t := by
  let A : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun p =>
    fderiv ℝ (fun z : ℝ × ℝ => c.X z.1 z.2) p (1, 0)
  let m : ℝ → ℝ → ℝ := fun s u => ‖deriv (fun r => c.X r u) s‖
  let w : ℝ → ℝ → ℝ := fun s u => deriv (fun r => θ r u) s
  let q : ℝ → ℝ → ℝ := fun s u => (m s u)⁻¹ *
    deriv (fun r => c.speed (w r u / m r u)) s
  change _ ∧ (∀ s ∈ Set.Icc 0 c.period, 0 < m s t ∧ _ ∧ _ ∧ _ ∧ _) ∧
    w 0 t = w c.period t ∧ q 0 t = q c.period t
  have hA : ContDiff ℝ 2 A :=
    (position_c3.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hmA (s u : ℝ) : m s u = ‖A (s, u)‖ := by
    apply congrArg norm
    exact (((position_c3.differentiable (by norm_num)) (s, u)).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))).deriv
  have hw : ContDiff ℝ 2 (fun p : ℝ × ℝ => w p.1 p.2) := by
    have he : (fun p : ℝ × ℝ => w p.1 p.2) =
        (fun p => fderiv ℝ (fun z : ℝ × ℝ => θ z.1 z.2) p (1, 0)) := by
      funext p
      exact spatial_deriv_eq _ p.1 p.2 (angle_c3.differentiable (by norm_num) p)
    rw [he]
    exact (angle_c3.fderiv_right (by norm_num)).clm_apply contDiff_const
  let U : Set (ℝ × ℝ) := {p | A p ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hA.continuous continuous_const
  have hmetric (s : ℝ) (hs : s ∈ Set.Icc 0 c.period) :
      m s t = ‖c.tangent s t‖ := by
    apply congrArg norm
    have hd : HasDerivAt (fun r => c.X r t) (deriv (fun r => c.X r t) s) s := ((position_c3.comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by norm_num) s).hasDerivAt
    exact ((hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs)).symm.trans
      ((c.tangent_derivative s t hs ht.1.le).derivWithin
        ((uniqueDiffOn_Icc c.period_pos) s hs)))
  have hsub : (Set.Icc 0 c.period ×ˢ ({t} : Set ℝ)) ⊆ U := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    have hut : u = t := Set.mem_singleton_iff.mp hu
    subst u
    change A (s, t) ≠ 0
    apply norm_ne_zero_iff.mp
    rw [← hmA, hmetric s hs]
    exact norm_ne_zero_iff.mpr (c.regular s t hs ht.1.le)
  have hm_at (p : ℝ × ℝ) (hp : p ∈ U) :
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ => m p.1 p.2) p := by
    have he : (fun p : ℝ × ℝ => m p.1 p.2) = fun p => ‖A p‖ := by
      funext p
      exact hmA p.1 p.2
    rw [he]
    exact hA.contDiffAt.norm ℝ hp
  have hD_at (p : ℝ × ℝ) (hp : p ∈ U) :
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ => c.speed (w z.1 z.2 / m z.1 z.2)) p := by
    apply speed_c2.contDiffAt.comp p
    exact hw.contDiffAt.div (hm_at p hp) (by rw [hmA]; exact norm_ne_zero_iff.mpr hp)
  have hq_at (p : ℝ × ℝ) (hp : p ∈ U) :
      ContDiffAt ℝ 1 (fun z : ℝ × ℝ => q z.1 z.2) p := by
    have hmq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ => (m z.1 z.2)⁻¹) p :=
      ((hm_at p hp).of_le (by norm_num)).inv
        (by rw [hmA]; exact norm_ne_zero_iff.mpr hp)
    have hdq := ((hD_at p hp).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1, 0)))
    apply (hmq.mul hdq).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hp] with z hz
    change (m z.1 z.2)⁻¹ * deriv (fun r => c.speed (w r z.2 / m r z.2)) z.1 = _
    rw [spatial_deriv_eq _ z.1 z.2 ((hD_at z hz).differentiableAt (by norm_num))]
  have hmon : ContDiffOn ℝ 2 (fun p : ℝ × ℝ => m p.1 p.2) U :=
    fun p hp => (hm_at p hp).contDiffWithinAt
  have hqon : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => q p.1 p.2) U :=
    fun p hp => (hq_at p hp).contDiffWithinAt
  refine ⟨⟨U, hU, hsub, hmon, hw.contDiffOn, hqon⟩, ?_, ?_, ?_⟩
  · intro s hs
    have hp : (s, t) ∈ U := hsub ⟨hs, rfl⟩
    have hmpos : 0 < m s t := by
      rw [hmetric s hs]
      exact norm_pos_iff.mpr (c.regular s t hs ht.1.le)
    have hmd : DifferentiableAt ℝ (fun r => m r t) s := by
      have H := ((hm_at (s, t) hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      exact H.differentiableAt
    have hwd : DifferentiableAt ℝ (fun r => w r t) s :=
      ((hw.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)) s
    refine ⟨hmpos, (hmetric s hs).trans (curve_metric_frame c s t hs ht.1.le).2.2.1.symm,
      ?_, ?_, ?_⟩
    · exact ((angle_c3.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by norm_num) s).derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs) |>.symm
    · let P : (ℝ × ℝ) → ℝ := fun p => θ p.1 p.2
      let B := fderiv ℝ (fderiv ℝ P) (s, t)
      have hP : ContDiff ℝ 2 P := angle_c3.of_le (by norm_num)
      have hPA : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (by norm_num)
      have hdA := (hPA.differentiable (by norm_num) (s, t)).hasFDerivAt
      have hdt := hdA.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
      have hds := hdA.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
      have hew : (fun u => w s u) = (fun u => fderiv ℝ P (s, u) (1, 0)) := by
        funext u
        exact spatial_deriv_eq P s u (hP.differentiable (by norm_num) (s, u))
      have hev : (fun r => deriv (θ r) t) =
          (fun r => fderiv ℝ P (r, t) (0, 1)) := by
        funext r
        exact temporal_deriv_eq P r t (hP.differentiable (by norm_num) (r, t))
      have hwtime : HasDerivAt (w s) (B (0, 1) (1, 0)) t := by
        rw [show w s = (fun u => w s u) from rfl, hew]
        simpa only [map_zero, add_zero] using
          hdt.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
      have hvspace : HasDerivAt (fun r => deriv (θ r) t) (B (1, 0) (0, 1)) s := by
        rw [hev]
        simpa only [map_zero, add_zero] using
          hds.clm_apply (hasDerivAt_const s ((0, 1) : ℝ × ℝ))
      have hevol : Set.EqOn (fun r => deriv (θ r) t) (fun r => q r t)
          (Set.Icc 0 c.period) := by
        intro r hr
        have hur := (uniqueDiffOn_Icc c.period_pos) r hr
        have hwr : derivWithin (fun z => θ z t) (Set.Icc 0 c.period) r = w r t :=
          ((angle_c3.comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by norm_num) r).derivWithin hur
        have hmr : curveMetric c r t = m r t :=
          (curve_metric_frame c r t hr ht.1.le).2.2.1.trans (hmetric r hr).symm
        have he := (metric_angle_variation_evolution c θ lift).2.2.1 r t hr ht.1.le
        have htd : DifferentiableAt ℝ (θ r) t :=
          (angle_c3.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
        rw [htd.derivWithin ((uniqueDiffOn_Ici 0) t ht.1.le), hmr] at he
        have hEq : Set.EqOn
            (fun z => c.speed (derivWithin (fun u => θ u t) (Set.Icc 0 c.period) z /
              curveMetric c z t))
            (fun z => c.speed (w z t / m z t)) (Set.Icc 0 c.period) := by
          intro z hz
          change c.speed (derivWithin (fun u => θ u t) (Set.Icc 0 c.period) z /
            curveMetric c z t) = c.speed (w z t / m z t)
          have hez : derivWithin (fun u => θ u t) (Set.Icc 0 c.period) z = w z t :=
            ((angle_c3.comp (contDiff_id.prodMk contDiff_const)).differentiable
              (by norm_num) z).derivWithin ((uniqueDiffOn_Icc c.period_pos) z hz)
          rw [hez]
          rw [(curve_metric_frame c z t hz ht.1.le).2.2.1, ← hmetric z hz]
        rw [derivWithin_congr hEq (hEq hr)] at he
        have hDd : DifferentiableAt ℝ (fun z => c.speed (w z t / m z t)) r := by
          have H := ((hD_at (r, t) (hsub ⟨hr, rfl⟩)).differentiableAt
            (by norm_num)).hasFDerivAt.comp_hasDerivAt r
              ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
          exact H.differentiableAt
        rw [hDd.derivWithin hur] at he
        exact he
      have hqdiff : DifferentiableAt ℝ (fun r => q r t) s := by
        have H := ((hq_at (s, t) hp).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
        exact H.differentiableAt
      have he := derivWithin_congr hevol (hevol hs)
      rw [hvspace.differentiableAt.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs),
        hqdiff.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs), hvspace.deriv] at he
      rw [hwtime.deriv]
      exact (second_derivative_symmetric
        (fun p => (hP.differentiable (by norm_num) p).hasFDerivAt)
        hdA (0, 1) (1, 0)).trans he
    · intro hz
      have hd := (speed_c2.differentiable (by norm_num) (w s t / m s t)).hasDerivAt.comp s
        (hwd.hasDerivAt.div hmd.hasDerivAt (ne_of_gt hmpos))
      have he : deriv (fun r => c.speed (w r t / m r t)) s =
          deriv c.speed (w s t / m s t) *
            ((deriv (fun r => w r t) s * m s t - w s t * deriv (fun r => m r t) s) /
              (m s t)^2) := hd.deriv
      change w s t = 0 at hz
      change (m s t)⁻¹ * deriv (fun r => c.speed (w r t / m r t)) s =
        deriv c.speed 0 * deriv (fun r => w r t) s / (m s t)^2
      rw [he, hz]
      simp only [zero_div, zero_mul, sub_zero]
      field_simp
  · obtain ⟨n, hn⟩ := turning
    have he : (fun r => θ (r + c.period) t) =
        (fun r => θ r t + 2 * Real.pi * (n : ℝ)) := funext (fun r => hn r t ⟨ht.1.le, ht.2.le⟩)
    have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) he
    dsimp only at hd
    rw [deriv_comp_add_const (fun r => θ r t), deriv_add_const] at hd
    simpa only [zero_add] using hd.symm
  · have hmper : Function.Periodic (fun s => m s t) c.period := by
      intro s
      exact congrArg norm (periodic_spatial_deriv _ _ (c.periodic t ht.1.le) s)
    have hwper : Function.Periodic (fun s => w s t) c.period := by
      obtain ⟨n, hn⟩ := turning
      intro s
      have he : (fun r => θ (r + c.period) t) =
          (fun r => θ r t + 2 * Real.pi * (n : ℝ)) := funext (fun r => hn r t ⟨ht.1.le, ht.2.le⟩)
      have hd := congrArg (fun f : ℝ → ℝ => deriv f s) he
      dsimp only at hd
      rw [deriv_comp_add_const (fun r => θ r t), deriv_add_const] at hd
      exact hd
    have hdper := periodic_spatial_deriv
      (fun s => c.speed (w s t / m s t)) c.period (by
        intro s
        change c.speed (w (s + c.period) t / m (s + c.period) t) = _
        rw [show w (s + c.period) t = w s t from hwper s,
          show m (s + c.period) t = m s t from hmper s])
    change (m 0 t)⁻¹ * _ = (m c.period t)⁻¹ * _
    simpa only [zero_add] using
      (congrArg₂ (fun a b : ℝ => a⁻¹ * b) (hmper 0) (hdper 0)).symm

/-- Inventory `absolute-integral-derivative`: finite zeros remove the
nondifferentiable points of absolute value almost everywhere on the slice.
The open-neighborhood C¹ hypothesis gives a uniform local time-Lipschitz bound
by compactness. Use the Lipschitz dominated-differentiation API, not a theorem
requiring absolute value to be differentiable at zeros throughout a strip. -/
lemma variation_absolute_integral_derivative
    (S t : ℝ) (hS : 0 < S) (w : ℝ → ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (slice_subset : (Set.Icc 0 S ×ˢ ({t} : Set ℝ)) ⊆ U)
    (smooth : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => w p.1 p.2) U)
    (finite_zeros : {s ∈ Set.Icc 0 S | w s t = 0}.Finite) :
    IntervalIntegrable (fun s => Real.sign (w s t) * deriv (w s) t)
      volume 0 S ∧
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..S, |w s u|)
      (∫ s in (0 : ℝ)..S, Real.sign (w s t) * deriv (w s) t) t := by
  classical
  let W : (ℝ × ℝ) → ℝ := fun p => w p.1 p.2
  have hd (s u : ℝ) (hp : (s, u) ∈ U) :
      HasDerivAt (w s) (deriv (w s) u) u := by
    have H := ((smooth.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt u ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))
    exact H.differentiableAt.hasDerivAt
  have hc : ContinuousOn (fun p : ℝ × ℝ => deriv (w p.1) p.2) U := by
    have H := (smooth.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
      (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))
    apply H.congr
    intro p hp
    exact temporal_deriv_eq W p.1 p.2
      ((smooth.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num))
  obtain ⟨A, B, hA, hB, hIA, htB, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (x := t)) hU slice_subset
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (htB rfl))
  let J := Metric.closedBall t (ε / 2)
  have hJU : (Set.Icc 0 S ×ˢ J) ⊆ U := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    exact hAB ⟨hIA hs, hεB (Metric.closedBall_subset_ball (by linarith) hu)⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall t (ε / 2))).exists_bound_of_continuousOn
    (hc.mono hJU)
  have hJ : J ∈ nhds t := Metric.closedBall_mem_nhds t (by linarith)
  have htJ : t ∈ J := Metric.mem_closedBall_self (by positivity)
  have hcont (u : ℝ) (hu : u ∈ J) : ContinuousOn (fun s => w s u) (Set.Icc 0 S) :=
    smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => hJU ⟨hs, hu⟩)
  have hdc : ContinuousOn (fun s => deriv (w s) t) (Set.Icc 0 S) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => hJU ⟨hs, htJ⟩)
  have hsign : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hI : Set.uIoc 0 S ⊆ Set.Icc 0 S := by
    rw [Set.uIoc_of_le hS.le]
    exact Set.Ioc_subset_Icc_self
  have hmeas : AEStronglyMeasurable
      (fun s => Real.sign (w s t) * deriv (w s) t) (volume.restrict (Set.uIoc 0 S)) := by
    have hwmeas := ((hcont t htJ).mono hI).aestronglyMeasurable (μ := volume) measurableSet_uIoc
    exact ((hsign.comp_aemeasurable hwmeas.aemeasurable).aestronglyMeasurable).mul
      ((hdc.mono hI).aestronglyMeasurable measurableSet_uIoc)
  apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (s := J)
    (bound := fun _ => |C|) hJ
  · filter_upwards [hJ] with u hu
    exact (((hcont u hu).abs).mono hI).aestronglyMeasurable measurableSet_uIoc
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hS.le]
    exact (hcont t htJ).abs
  · exact hmeas
  · apply Filter.Eventually.of_forall
    intro s hs
    have hsI := hI hs
    have hlip : LipschitzOnWith (Real.nnabs C) (w s) J := by
      apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
        (fun u hu => (hd s u (hJU ⟨hsI, hu⟩)).differentiableAt) _ (convex_closedBall t (ε / 2))
      intro u hu
      change ‖deriv (w s) u‖ ≤ |C|
      exact (hC (s, u) ⟨hsI, hu⟩).trans (le_abs_self C)
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    calc
      dist |w s u| |w s v| ≤ dist (w s u) (w s v) := by
        simpa only [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub (w s u) (w s v)
      _ ≤ (Real.nnabs |C| : ℝ) * dist u v := by
        simpa only [Real.coe_nnabs, abs_abs] using hlip.dist_le_mul u hu v hv
  · exact intervalIntegrable_const
  · have hnz : ∀ᵐ s ∂volume, s ∉ {s ∈ Set.Icc 0 S | w s t = 0} := by
      rw [ae_iff]
      simpa only [not_not] using finite_zeros.measure_zero volume
    filter_upwards [hnz] with s hs hsI
    have hz : w s t ≠ 0 := fun hz => hs ⟨hI hsI, hz⟩
    have hds := hd s t (hJU ⟨hI hsI, htJ⟩)
    rcases hz.lt_or_gt with hn | hp
    · rw [Real.sign_of_neg hn, neg_one_mul]
      apply hds.neg.congr_of_eventuallyEq
      filter_upwards [hds.continuousAt (gt_mem_nhds hn)] with u hu
      exact abs_of_neg hu
    · rw [Real.sign_of_pos hp, one_mul]
      apply hds.congr_of_eventuallyEq
      filter_upwards [hds.continuousAt (lt_mem_nhds hp)] with u hu
      exact abs_of_pos hu

private lemma variation_nozero_sign (a b : ℝ) (hab : a < b) (w : ℝ → ℝ)
    (hc : ContinuousOn w (Set.Icc a b))
    (hnz : ∀ s ∈ Set.Ioo a b, w s ≠ 0) :
    (∀ s ∈ Set.Ioo a b, 0 < w s) ∨ (∀ s ∈ Set.Ioo a b, w s < 0) := by
  have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hci := hc.mono Set.Ioo_subset_Icc_self
  rcases (hnz _ hm).lt_or_gt with hmneg | hmpos
  · right
    intro s hs
    by_contra h
    have hp : 0 < w s := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (hnz s hs))
    obtain ⟨z, hz, hzero⟩ := isPreconnected_Ioo.intermediate_value hm hs hci
      (show 0 ∈ Set.Icc (w ((a + b) / 2)) (w s) from ⟨hmneg.le, hp.le⟩)
    exact hnz z hz hzero
  · left
    intro s hs
    by_contra h
    have hn : w s < 0 := lt_of_le_of_ne (le_of_not_gt h) (hnz s hs)
    obtain ⟨z, hz, hzero⟩ := isPreconnected_Ioo.intermediate_value hs hm hci
      (show 0 ∈ Set.Icc (w s) (w ((a + b) / 2)) from ⟨hn.le, hmpos.le⟩)
    exact hnz z hz hzero

private lemma variation_positive_flux_interval
    (S : ℝ) (hS : 0 < S) (w q m : ℝ → ℝ) (A : ℝ)
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 S))
    (hq : ContDiffOn ℝ 1 q (Set.Icc 0 S)) (hA : 0 ≤ A)
    (hz : ∀ z ∈ Set.Icc 0 S, w z = 0 →
      q z = A * derivWithin w (Set.Icc 0 S) z / (m z) ^ 2)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ S) (hab : a < b)
    (hpos : ∀ s ∈ Set.Ioo a b, 0 < w s) :
    (∫ s in a..b, derivWithin q (Set.Icc 0 S) s) ≤
      Real.sign (w b) * q b - Real.sign (w a) * q a := by
  have hsub : Set.Icc a b ⊆ Set.Icc 0 S := Set.Icc_subset_Icc ha hb
  have hwa : a ∈ Set.Icc 0 S := hsub ⟨le_rfl, hab.le⟩
  have hwb : b ∈ Set.Icc 0 S := hsub ⟨hab.le, le_rfl⟩
  have hnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ w s := by
    have H : Set.MapsTo w (Set.Ioo a b) (Set.Ici 0) := fun s hs => (hpos s hs).le
    have hc : ContinuousOn w (closure (Set.Ioo a b)) := by
      rw [closure_Ioo hab.ne]
      exact hw.continuousOn.mono hsub
    have H' := H.closure_of_continuousOn hc
    simpa only [closure_Ioo hab.ne, isClosed_Ici.closure_eq] using H'
  have hleft : Real.sign (w a) * q a ≤ q a := by
    rcases eq_or_lt_of_le (hnonneg a ⟨le_rfl, hab.le⟩) with hzero | hpositive
    · have hzero' : w a = 0 := hzero.symm
      rw [hzero', Real.sign_zero, zero_mul, hz a hwa hzero']
      have hmin : IsLocalMinOn w (Set.Icc a b) a := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simpa only [hzero'] using hnonneg x hx
      have hd := ((hw.differentiableOn (by norm_num) a hwa).hasDerivWithinAt.mono hsub)
      have hdnonneg := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
        (sub_mem_posTangentConeAt_of_segment_subset
          ((convex_Icc a b).segment_subset ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩))
      have hd0 : 0 ≤ derivWithin w (Set.Icc 0 S) a := by
        have H : 0 ≤ (b-a) * derivWithin w (Set.Icc 0 S) a := by simpa using hdnonneg
        exact nonneg_of_mul_nonneg_right H (sub_pos.mpr hab)
      exact div_nonneg (mul_nonneg hA hd0) (sq_nonneg _)
    · rw [Real.sign_of_pos hpositive, one_mul]
  have hright : q b ≤ Real.sign (w b) * q b := by
    rcases eq_or_lt_of_le (hnonneg b ⟨hab.le, le_rfl⟩) with hzero | hpositive
    · have hzero' : w b = 0 := hzero.symm
      rw [hzero', Real.sign_zero, zero_mul, hz b hwb hzero']
      have hmin : IsLocalMinOn w (Set.Icc a b) b := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simpa only [hzero'] using hnonneg x hx
      have hd := ((hw.differentiableOn (by norm_num) b hwb).hasDerivWithinAt.mono hsub)
      have hdnonneg := hmin.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
        (sub_mem_posTangentConeAt_of_segment_subset
          ((convex_Icc a b).segment_subset ⟨hab.le, le_rfl⟩ ⟨le_rfl, hab.le⟩))
      have hd0 : derivWithin w (Set.Icc 0 S) b ≤ 0 := by
        have H : 0 ≤ (a-b) * derivWithin w (Set.Icc 0 S) b := by simpa using hdnonneg
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA hd0) (sq_nonneg _)
    · rw [Real.sign_of_pos hpositive, one_mul]
  have hFTC : (∫ s in a..b, derivWithin q (Set.Icc 0 S) s) = q b - q a := by
    rw [← intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (hq.mono hsub) hab.le]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab.le] using hs
    exact (((hq.differentiableOn (by norm_num) s (hsub hs')).hasDerivWithinAt.mono hsub).derivWithin
      ((uniqueDiffOn_Icc hab) s hs')).symm
  rw [hFTC]
  linarith

private lemma variation_nozero_flux_interval
    (S : ℝ) (hS : 0 < S) (w q m : ℝ → ℝ) (A : ℝ)
    (hw : ContDiffOn ℝ 1 w (Set.Icc 0 S))
    (hq : ContDiffOn ℝ 1 q (Set.Icc 0 S)) (hA : 0 ≤ A)
    (hz : ∀ z ∈ Set.Icc 0 S, w z = 0 →
      q z = A * derivWithin w (Set.Icc 0 S) z / (m z) ^ 2)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ S) (hab : a < b)
    (hnz : ∀ s ∈ Set.Ioo a b, w s ≠ 0) :
    (∫ s in a..b, Real.sign (w s) * derivWithin q (Set.Icc 0 S) s) ≤
      Real.sign (w b) * q b - Real.sign (w a) * q a := by
  have hnotb : ∀ᵐ s ∂volume, s ≠ b := by
    rw [ae_iff]
    simp
  rcases variation_nozero_sign a b hab w
    (hw.continuousOn.mono (Set.Icc_subset_Icc ha hb)) hnz with hpos | hneg
  · have he : (∫ s in a..b, Real.sign (w s) * derivWithin q (Set.Icc 0 S) s) =
        ∫ s in a..b, derivWithin q (Set.Icc 0 S) s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hnotb] with s hsb hs
      have hs' : s ∈ Set.Ioc a b := by simpa only [Set.uIoc_of_le hab.le] using hs
      rw [Real.sign_of_pos (hpos s ⟨hs'.1, lt_of_le_of_ne hs'.2 hsb⟩), one_mul]
    rw [he]
    exact variation_positive_flux_interval S hS w q m A hw hq hA hz a b ha hb hab hpos
  · have hzneg : ∀ z ∈ Set.Icc 0 S, (-w) z = 0 →
        (-q) z = A * derivWithin (-w) (Set.Icc 0 S) z / (m z) ^ 2 := by
      intro z hzi hzw
      have hzw' : w z = 0 := neg_eq_zero.mp hzw
      rw [derivWithin.neg]
      change -q z = _
      rw [hz z hzi hzw']
      ring
    have H := variation_positive_flux_interval S hS (-w) (-q) m A hw.neg hq.neg hA hzneg
      a b ha hb hab (fun s hs => neg_pos.mpr (hneg s hs))
    have he : (∫ s in a..b, Real.sign (w s) * derivWithin q (Set.Icc 0 S) s) =
        ∫ s in a..b, derivWithin (-q) (Set.Icc 0 S) s := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hnotb] with s hsb hs
      have hs' : s ∈ Set.Ioc a b := by simpa only [Set.uIoc_of_le hab.le] using hs
      rw [Real.sign_of_neg (hneg s ⟨hs'.1, lt_of_le_of_ne hs'.2 hsb⟩), neg_one_mul,
        derivWithin.neg]
    rw [he]
    simpa only [Pi.neg_apply, Real.sign_neg, neg_mul_neg] using H

/-- Inventory `finite-sign-flux`: the endpoint estimate after partitioning
at the finitely many zeros. Endpoint derivatives are within the full spatial
interval; the seam cancellation also covers an empty zero set. -/
lemma variation_finite_sign_flux
    (S : ℝ) (hS : 0 < S) (w q m : ℝ → ℝ) (a : ℝ)
    (w_c1 : ContDiffOn ℝ 1 w (Set.Icc 0 S))
    (q_c1 : ContDiffOn ℝ 1 q (Set.Icc 0 S))
    (metric_pos : ∀ s ∈ Set.Icc 0 S, 0 < m s)
    (ha : 0 ≤ a)
    (finite_zeros : {s ∈ Set.Icc 0 S | w s = 0}.Finite)
    (w_seam : w 0 = w S) (q_seam : q 0 = q S)
    (flux_at_zero : ∀ z ∈ Set.Icc 0 S, w z = 0 →
      q z = a * derivWithin w (Set.Icc 0 S) z / (m z) ^ 2) :
    (∫ s in (0 : ℝ)..S,
      Real.sign (w s) * derivWithin q (Set.Icc 0 S) s) ≤ 0 := by
  classical
  let f : ℝ → ℝ := fun s => Real.sign (w s) * derivWithin q (Set.Icc 0 S) s
  have hsign : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const)
  have hqc : ContinuousOn (derivWithin q (Set.Icc 0 S)) (Set.Icc 0 S) :=
    (q_c1.derivWithin (m := 0) (uniqueDiffOn_Icc hS) (by norm_num)).continuousOn
  have hI : Set.uIoc 0 S ⊆ Set.Icc 0 S := by
    rw [Set.uIoc_of_le hS.le]
    exact Set.Ioc_subset_Icc_self
  have hwmeas := (w_c1.continuousOn.mono hI).aestronglyMeasurable (μ := volume) measurableSet_uIoc
  have hfmeas : AEStronglyMeasurable f (volume.restrict (Set.uIoc 0 S)) :=
    ((hsign.comp_aemeasurable hwmeas.aemeasurable).aestronglyMeasurable).mul
      ((hqc.mono hI).aestronglyMeasurable measurableSet_uIoc)
  have hqint : IntervalIntegrable (derivWithin q (Set.Icc 0 S)) volume 0 S := by
    apply ContinuousOn.intervalIntegrable
    simpa only [Set.uIcc_of_le hS.le] using hqc
  have hfint : IntervalIntegrable f volume 0 S := by
    apply hqint.mono_fun hfmeas
    apply Filter.Eventually.of_forall
    intro s
    rcases Real.sign_apply_eq (w s) with H | H | H <;>
      simp [f, H]
  have hsegments : ∀ (Z : Set ℝ), Z.Finite → ∀ l r : ℝ,
      0 ≤ l → r ≤ S → l ≤ r →
      (∀ z ∈ Set.Ioo l r, w z = 0 → z ∈ Z) →
      (∫ s in l..r, f s) ≤ Real.sign (w r) * q r - Real.sign (w l) * q l := by
    intro Z hZ
    induction Z, hZ using Set.Finite.induction_on with
    | empty =>
      intro l r hl hr hlr hzero
      rcases hlr.eq_or_lt with he | hlt
      · subst r
        simp
      · exact variation_nozero_flux_interval S hS w q m a w_c1 q_c1 ha flux_at_zero
          l r hl hr hlt (fun z hz hzw => Set.notMem_empty z (hzero z hz hzw))
    | @insert z Z hz hZ ih =>
      intro l r hl hr hlr hzero
      by_cases hzi : z ∈ Set.Ioo l r
      · have hzl : 0 ≤ z := hl.trans hzi.1.le
        have hzr : z ≤ S := hzi.2.le.trans hr
        have Hleft := ih l z hl hzr hzi.1.le (by
          intro y hy hyw
          have H := hzero y ⟨hy.1, hy.2.trans hzi.2⟩ hyw
          rcases H with he | hmem
          · exact False.elim ((ne_of_lt hy.2) he)
          · exact hmem)
        have Hright := ih z r hzl hr hzi.2.le (by
          intro y hy hyw
          have H := hzero y ⟨hzi.1.trans hy.1, hy.2⟩ hyw
          rcases H with he | hmem
          · exact False.elim ((ne_of_gt hy.1) he)
          · exact hmem)
        have hleftint : IntervalIntegrable f volume l z := hfint.mono_set (by
          rw [Set.uIcc_of_le hzi.1.le, Set.uIcc_of_le hS.le]
          exact Set.Icc_subset_Icc hl hzr)
        have hrightint : IntervalIntegrable f volume z r := hfint.mono_set (by
          rw [Set.uIcc_of_le hzi.2.le, Set.uIcc_of_le hS.le]
          exact Set.Icc_subset_Icc hzl hr)
        rw [← intervalIntegral.integral_add_adjacent_intervals hleftint hrightint]
        linarith
      · apply ih l r hl hr hlr
        intro y hy hyw
        rcases hzero y hy hyw with he | hmem
        · exact False.elim (hzi (he ▸ hy))
        · exact hmem
  have H := hsegments {s ∈ Set.Icc 0 S | w s = 0} finite_zeros 0 S le_rfl le_rfl hS.le
    (fun z hz hzw => ⟨Set.Ioo_subset_Icc_self hz, hzw⟩)
  simpa only [w_seam, q_seam, sub_self] using H

/-- Smooth restricted variant of Proposition (2.3), under the corrected
left-normal convention. The source BV scope and endpoint times are excluded;
no derivative or variation inequality is assumed as a hypothesis. -/
theorem variation_deriv_nonpos
    (c : PlanarMovingCurveSetting) (θ : ℝ → ℝ → ℝ)
    (lift : SmoothTangentAngleLift c θ)
    (position_c3 : ContDiff ℝ 3 (fun p : ℝ × ℝ => c.X p.1 p.2))
    (angle_c3 : ContDiff ℝ 3 (fun p : ℝ × ℝ => θ p.1 p.2))
    (speed_c2 : ContDiff ℝ 2 c.speed)
    (T : ℝ) (hT : 0 < T)
    (speed_deriv_nonneg : 0 ≤ deriv c.speed 0)
    (turning : ∃ n : ℤ, ∀ s : ℝ, ∀ t ∈ Set.Icc 0 T,
      θ (s + c.period) t = θ s t + 2 * Real.pi * (n : ℝ))
    (finite_zeros : ∀ t ∈ Set.Ioo 0 T,
      {s ∈ Set.Icc 0 c.period | deriv (fun r => θ r t) s = 0}.Finite) :
    ∀ t ∈ Set.Ioo 0 T,
      DifferentiableAt ℝ (frontVariation c) t ∧
      deriv (frontVariation c) t ≤ 0 := by
  intro t ht
  let m : ℝ → ℝ → ℝ := fun s u => ‖deriv (fun r => c.X r u) s‖
  let w : ℝ → ℝ → ℝ := fun s u => deriv (fun r => θ r u) s
  let q : ℝ → ℝ → ℝ := fun s u => (m s u)⁻¹ *
    deriv (fun r => c.speed (w r u / m r u)) s
  obtain ⟨⟨U, hU, hslice, hm, hw, hq⟩, hfields, hwseam, hqseam⟩ :=
    variation_smooth_flux_and_seam c θ lift position_c3 angle_c3 speed_c2 T hT turning t ht
  change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => w p.1 p.2) U at hw
  change ContDiffOn ℝ 1 (fun p : ℝ × ℝ => q p.1 p.2) U at hq
  have hmap : ContDiffOn ℝ 1 (fun s : ℝ => (s, t)) (Set.Icc 0 c.period) :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have hmapU : Set.MapsTo (fun s : ℝ => (s, t)) (Set.Icc 0 c.period) U :=
    fun s hs => hslice ⟨hs, rfl⟩
  have hws := (hw.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).comp hmap hmapU
  have hqs := hq.comp hmap hmapU
  have hwD (s : ℝ) (hs : s ∈ Set.Icc 0 c.period) :
      derivWithin (fun r => w r t) (Set.Icc 0 c.period) s = deriv (fun r => w r t) s := by
    have hp : (s, t) ∈ U := hmapU hs
    have hd := ((hw.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    exact hd.differentiableAt.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs)
  have hqD (s : ℝ) (hs : s ∈ Set.Icc 0 c.period) :
      derivWithin (fun r => q r t) (Set.Icc 0 c.period) s = deriv (fun r => q r t) s := by
    have hp : (s, t) ∈ U := hmapU hs
    have hd := ((hq.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    exact hd.differentiableAt.derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs)
  have hflux : (∫ s in (0 : ℝ)..c.period,
      Real.sign (w s t) * derivWithin (fun r => q r t) (Set.Icc 0 c.period) s) ≤ 0 := by
    apply variation_finite_sign_flux c.period c.period_pos (fun s => w s t)
      (fun s => q s t) (fun s => m s t) (deriv c.speed 0) hws hqs
      (fun s hs => (hfields s hs).1) speed_deriv_nonneg (finite_zeros t ht) hwseam hqseam
    intro z hz hzw
    rw [hwD z hz]
    exact (hfields z hz).2.2.2.2 hzw
  obtain ⟨_, hderiv⟩ := variation_absolute_integral_derivative c.period t c.period_pos w
    U hU hslice (hw.of_le (by norm_num)) (finite_zeros t ht)
  have heint : (∫ s in (0 : ℝ)..c.period, Real.sign (w s t) * deriv (w s) t) =
      ∫ s in (0 : ℝ)..c.period,
        Real.sign (w s t) * derivWithin (fun r => q r t) (Set.Icc 0 c.period) s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 c.period := by
      simpa only [Set.uIcc_of_le c.period_pos.le] using hs
    have hpde : deriv (w s) t = deriv (fun r => q r t) s := (hfields s hs').2.2.2.1
    exact congrArg (fun x : ℝ => Real.sign (w s t) * x) (hpde.trans (hqD s hs').symm)
  have hevar : frontVariation c =ᶠ[nhds t] (fun u => ∫ s in (0 : ℝ)..c.period, |w s u|) := by
    filter_upwards [lt_mem_nhds ht.1] with u hu
    rw [(metric_angle_variation_evolution c θ lift).2.2.2 u hu.le]
    change (∫ s in (0 : ℝ)..c.period,
      |derivWithin (fun r => θ r u) (Set.Icc 0 c.period) s|) = _
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 c.period := by
      simpa only [Set.uIcc_of_le c.period_pos.le] using hs
    have he : derivWithin (fun r => θ r u) (Set.Icc 0 c.period) s = w s u :=
      ((angle_c3.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by norm_num) s).derivWithin ((uniqueDiffOn_Icc c.period_pos) s hs')
    exact congrArg abs he
  have hmain := hderiv.congr_of_eventuallyEq hevar
  refine ⟨hmain.differentiableAt, ?_⟩
  rw [hmain.deriv, heint]
  exact hflux

end OsherSethian1988
