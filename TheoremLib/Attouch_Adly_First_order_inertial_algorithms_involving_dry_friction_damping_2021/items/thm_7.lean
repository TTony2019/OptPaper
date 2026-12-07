import Mathlib
import Foundation.Differentiation.ODE
import Foundation.Convex.Subdifferential
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_4
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_thm_5

open ERealFunction

/-- The position-dependent forcing used in the HBDF Picard iteration inherits
the integral Lipschitz estimate from the gradient. -/
theorem hbdf_integral_forcing_difference_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (grad : H → H) (x0 : H) (L : ℝ) (hL : 0 ≤ L)
    (hLip : LipschitzWith ⟨L, hL⟩ grad) (u v : ℝ → H) {t0 t : ℝ}
    (ht : t0 ≤ t) (hu : IntervalIntegrable u MeasureTheory.volume t0 t)
    (hv : IntervalIntegrable v MeasureTheory.volume t0 t) :
    ‖grad (x0 + ∫ s in t0..t, u s) - grad (x0 + ∫ s in t0..t, v s)‖ ≤
      L * ∫ s in t0..t, ‖u s - v s‖ := by
  calc
    ‖grad (x0 + ∫ s in t0..t, u s) - grad (x0 + ∫ s in t0..t, v s)‖ ≤
        L * ‖(x0 + ∫ s in t0..t, u s) - (x0 + ∫ s in t0..t, v s)‖ :=
      hLip.norm_sub_le _ _
    _ = L * ‖∫ s in t0..t, (u s - v s)‖ := by
      rw [intervalIntegral.integral_sub hu hv]
      congr 2
      abel
    _ ≤ L * ∫ s in t0..t, ‖u s - v s‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht) hL

/-- Public unpacking of the finite-interval subdifferential evolution theorem.
This interface does not expose the private predicate used by the external item. -/
theorem hbdf_frozen_solution_from_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi : H → ℝ) (gamma : ℝ → ℝ)
    (b : ℝ → H) (u0 : H) (hconvex : ConvexOn ℝ Set.univ phi)
    (hcont : Continuous phi) (hgamma_nonneg : ∀ t, 0 ≤ gamma t)
    (hgamma_locint : ∀ T > 0, MeasureTheory.IntegrableOn gamma (Set.Icc 0 T))
    (hb : ∃ K : ℝ, ∃ hK : 0 ≤ K, LipschitzWith ⟨K, hK⟩ b) :
    ∀ T > 0, ∃ u : ℝ → H, u 0 = u0 ∧ ContinuousOn u (Set.Icc 0 T) ∧
      (∀ a c, 0 ≤ a → a ≤ c → c ≤ T → AbsolutelyContinuousOnInterval u a c) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), ∃ du : H,
        HasDerivAt u du t ∧
          -(du + gamma t • u t + b t) ∈ subdifferential (fun x => (phi x : EReal)) (u t)) := by
  intro T hT
  rcases subdifferential_evolution_well_posed phi gamma b u0 hconvex hcont
      hgamma_nonneg hgamma_locint hb T hT with ⟨u, hu, -⟩
  rcases hu with ⟨hu0, hcontinuous, hac, hdynamics⟩
  exact ⟨u, hu0, hcontinuous, hac, hdynamics⟩

/-- The a.e. strong-solution formulation appropriate for locally integrable
damping.  The position is explicitly recovered by integrating the velocity. -/
private def HBDFStrongSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ)
    (t0 : ℝ) (x u : ℝ → H) (x0 u0 : H) : Prop :=
  x t0 = x0 ∧ u t0 = u0 ∧
    ContinuousOn x (Set.Ici t0) ∧ ContinuousOn u (Set.Ici t0) ∧
    (∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval x a b) ∧
    (∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b) ∧
    (∀ t, t0 ≤ t → x t = x0 + ∫ s in t0..t, u s) ∧
    (∀ t, t < t0 → x t = x0) ∧
    (∀ t, t < t0 → u t = u0) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∃ acceleration : H,
      HasDerivAt x (u t) t ∧ HasDerivAt u acceleration t ∧
        -(acceleration + gamma t • u t + grad (x t)) ∈
          subdifferential (fun x => (phi x : EReal)) (u t))

/-- The graph of a continuous real-valued convex subdifferential is closed
for strongly convergent sequences. -/
theorem hbdf_subdifferential_closed_of_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {phi : H → ℝ}
    (hphi : Continuous phi) {u p : H} {uSeq pSeq : ℕ → H}
    (hu : Filter.Tendsto uSeq Filter.atTop (nhds u))
    (hp : Filter.Tendsto pSeq Filter.atTop (nhds p))
    (hmem : ∀ n, pSeq n ∈ subdifferential (fun x => (phi x : EReal)) (uSeq n)) :
    p ∈ subdifferential (fun x => (phi x : EReal)) u := by
  rw [subdifferential]
  intro y
  have hright : Filter.Tendsto
      (fun n => phi (uSeq n) + inner ℝ (pSeq n) (y - uSeq n)) Filter.atTop
      (nhds (phi u + inner ℝ p (y - u))) := by
    exact (hphi.tendsto u).comp hu |>.add
      (hp.inner (tendsto_const_nhds.sub hu))
  have hreal : phi u + inner ℝ p (y - u) ≤ phi y :=
    le_of_tendsto' hright fun n => by
      have hmem' : (phi y : EReal) ≥ (phi (uSeq n) : EReal) +
          (inner ℝ (pSeq n) (y - uSeq n) : EReal) := by
        have hn := hmem n y
        change (inner ℝ (y - uSeq n) (pSeq n) : EReal) + (phi (uSeq n) : EReal) ≤
          (phi y : EReal) at hn
        rw [real_inner_comm, add_comm] at hn
        exact hn
      exact_mod_cast hmem'
  change (inner ℝ (y - u) p : EReal) + (phi u : EReal) ≤ (phi y : EReal)
  simpa [real_inner_comm, add_comm, ← EReal.coe_add] using hreal

/-- A dry-friction potential dominates the norm by a positive linear constant. -/
theorem hbdf_dry_friction_linear_lower_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {phi : H → ℝ} (hDF : HasDryFriction phi) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : H, r * ‖v‖ ≤ phi v := by
  have hinterior := hDF.interior_subdifferential
  rw [mem_interior_iff_mem_nhds] at hinterior
  rcases Metric.mem_nhds_iff.mp hinterior with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv, hDF.value_at_zero]
  let s : ℝ := r / 2
  let g : H := (s / ‖v‖) • v
  have hs : 0 < s := half_pos hr
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hvnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hgnorm : ‖g‖ = s := by
    dsimp [g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hvnorm_pos)]
    field_simp
  have hgball : g ∈ Metric.ball (0 : H) r := by
    rw [Metric.mem_ball, dist_zero_right, hgnorm]
    dsimp [s]
    linarith
  have hg := hball hgball
  rw [subdifferential] at hg
  have hineq : (phi v : EReal) ≥ (phi 0 : EReal) + (inner ℝ g (v - 0) : EReal) := by
    have hv' := hg v
    change (inner ℝ (v - 0) g : EReal) + (phi 0 : EReal) ≤ (phi v : EReal) at hv'
    rw [real_inner_comm, add_comm] at hv'
    change (phi v : EReal) ≥ (phi 0 : EReal) + (inner ℝ g (v - 0) : EReal) at hv'
    exact hv'
  have hinner : @inner ℝ H _ g v = s * ‖v‖ := by
    dsimp [g]
    rw [inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    field_simp
  norm_cast at hineq
  simpa [s, hDF.value_at_zero, sub_zero, hinner] using hineq

/-- The a.e. HBDF inclusion gives the mechanical energy dissipation inequality. -/
theorem hbdf_energy_dissipation_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi f : H → ℝ) (grad : H → H)
    (gamma : ℝ → ℝ) (x velocity : ℝ → H) (t0 : ℝ)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hzero : phi 0 = 0)
    (hhbdf : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∃ acceleration : H,
      HasDerivAt x (velocity t) t ∧ HasDerivAt velocity acceleration t ∧
        -(acceleration + gamma t • velocity t + grad (x t)) ∈
          subdifferential (fun x => (phi x : EReal)) (velocity t)) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t +
        gamma t * ‖velocity t‖ ^ 2 + phi (velocity t) ≤ 0 := by
  filter_upwards [hhbdf] with t ht
  rcases ht with ⟨a, hx, hv, hsub⟩
  have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2)
      (@inner ℝ H _ (velocity t) a) t := by
    convert (hv.norm_sq.const_mul (1 / 2 : ℝ)) using 1; ring
  have hpot : HasDerivAt (fun s => f (x s))
      (@inner ℝ H _ (grad (x t)) (velocity t)) t := by
    simpa using ((hgrad (x t)).hasFDerivAt.comp t hx.hasFDerivAt).hasDerivAt
  have henergy := hkin.add hpot
  have hineq : (phi 0 : EReal) ≥ (phi (velocity t) : EReal) +
      (inner ℝ (-(a + gamma t • velocity t + grad (x t))) (0 - velocity t) : EReal) := by
    have hs := hsub 0
    change (inner ℝ (0 - velocity t) (-(a + gamma t • velocity t + grad (x t))) : EReal) +
      (phi (velocity t) : EReal) ≤ (phi 0 : EReal) at hs
    rw [real_inner_comm, add_comm] at hs
    change (phi 0 : EReal) ≥ (phi (velocity t) : EReal) +
      (inner ℝ (-(a + gamma t • velocity t + grad (x t))) (0 - velocity t) : EReal) at hs
    exact hs
  simp [hzero, zero_sub, inner_neg_left, inner_neg_right, inner_add_left,
    inner_smul_left] at hineq
  change deriv ((fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2) + fun s => f (x s)) t +
      gamma t * ‖velocity t‖ ^ 2 + phi (velocity t) ≤ 0
  rw [henergy.deriv]
  have hswap : @inner ℝ H _ (velocity t) a = @inner ℝ H _ a (velocity t) :=
    real_inner_comm _ _
  rw [hswap]
  norm_cast at hineq
  linarith

/-- Combining dry-friction coercivity with the energy inequality yields an
a.e. linear dissipation estimate for the speed. -/
theorem hbdf_energy_linear_dissipation_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi f : H → ℝ) (gamma : ℝ → ℝ)
    (x velocity : ℝ → H) (t0 r : ℝ) (hgamma_nonneg : ∀ t ≥ t0, 0 ≤ gamma t)
    (hcoercive : ∀ v : H, r * ‖v‖ ≤ phi v)
    (henergy : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t +
        gamma t * ‖velocity t‖ ^ 2 + phi (velocity t) ≤ 0) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t +
        r * ‖velocity t‖ ≤ 0 := by
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici, henergy] with t ht hE
  have hgamma : 0 ≤ gamma t * ‖velocity t‖ ^ 2 :=
    mul_nonneg (hgamma_nonneg t ht) (sq_nonneg _)
  have hphi : r * ‖velocity t‖ ≤ phi (velocity t) := hcoercive _
  linarith

open Filter Set MeasureTheory AbsolutelyContinuousOnInterval
open scoped InnerProductSpace NNReal Topology

private theorem hbdf_difference_energy_ac {H : Type*} [NormedAddCommGroup H]
    {u v : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t - v t‖ ^ 2) a b := by
  have hsub := hu.sub hv
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖u t - v t‖) a b := by
    rw [absolutelyContinuousOnInterval_iff] at hsub ⊢
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := hsub ε hε
    refine ⟨δ, hδ, fun E hE hdist => ?_⟩
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (hsum E hE hdist)
    simpa only [dist_eq_norm] using
      dist_norm_norm_le ((u - v) (E.2 i).1) ((u - v) (E.2 i).2)
  simpa [pow_two] using hn.fun_mul hn


/-- Stability of the velocity with respect to the frozen position forcing. -/
theorem hbdf_forcing_stability {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (gamma : ℝ → ℝ) (a b u v : ℝ → H)
    (t0 T : ℝ) (_ht : t0 ≤ T) (hgamma : ∀ t ≥ t0, 0 ≤ gamma t)
    (h0 : u t0 = v t0)
    (ha : ContinuousOn a (Icc t0 T)) (hb : ContinuousOn b (Icc t0 T))
    (hu : ∀ t ∈ Icc t0 T, AbsolutelyContinuousOnInterval u t0 t)
    (hv : ∀ t ∈ Icc t0 T, AbsolutelyContinuousOnInterval v t0 t)
    (huc : ContinuousOn u (Icc t0 T)) (hvc : ContinuousOn v (Icc t0 T))
    (hud : ∀ᵐ t ∂volume.restrict (Icc t0 T), ∃ du : H, HasDerivAt u du t ∧
      -(du + gamma t • u t + a t) ∈ subdifferential (fun x => (phi x : EReal)) (u t))
    (hvd : ∀ᵐ t ∂volume.restrict (Icc t0 T), ∃ dv : H, HasDerivAt v dv t ∧
      -(dv + gamma t • v t + b t) ∈ subdifferential (fun x => (phi x : EReal)) (v t)) :
    ∀ t ∈ Icc t0 T, ‖u t - v t‖ ≤ ∫ s in t0..t, ‖a s - b s‖ := by
  let w : ℝ → ℝ := fun s => ‖u s - v s‖
  let m : ℝ → ℝ := fun s => ‖a s - b s‖
  let E : ℝ → ℝ := fun s => w s ^ 2
  have hm : ContinuousOn m (Icc t0 T) := (ha.sub hb).norm
  have hw : ContinuousOn w (Icc t0 T) := (huc.sub hvc).norm
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc t0 T), deriv E t ≤ 2 * (m t * w t) := by
    filter_upwards [hud, hvd, ae_restrict_mem measurableSet_Icc] with t hdu hdv ht'
    obtain ⟨du, hdu, hp⟩ := hdu
    obtain ⟨dv, hdv, hq⟩ := hdv
    have hmono := isMonotone_subdifferential _ (isProper_coe_real phi)
      (x := u t) (y := v t) _ hp _ hq
    have heq : -(du + gamma t • u t + a t) - -(dv + gamma t • v t + b t) =
        -(du - dv) - gamma t • (u t - v t) - (a t - b t) := by
      rw [smul_sub]
      abel
    rw [heq, inner_sub_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hmono
    have hsign := mul_nonneg (hgamma t ht'.1) (sq_nonneg ‖u t - v t‖)
    have hbound := real_inner_le_norm (-(a t - b t)) (u t - v t)
    rw [inner_neg_left, norm_neg] at hbound
    have hE : HasDerivAt E (2 * ⟪u t - v t, du - dv⟫_ℝ) t := (hdu.sub hdv).norm_sq
    rw [hE.deriv, real_inner_comm (du - dv) (u t - v t)]
    dsimp [m, w]
    linarith only [hmono, hsign, hbound]
  have hE0 : E t0 = 0 := by simp [E, w, h0]
  have hsq (t : ℝ) (hmem : t ∈ Icc t0 T) :
      w t ^ 2 / 2 ≤ (0 : ℝ) ^ 2 / 2 + ∫ s in t0..t, m s * w s := by
    have hsub : Icc t0 t ⊆ Icc t0 T := Icc_subset_Icc_right hmem.2
    have hac : AbsolutelyContinuousOnInterval E t0 t :=
      hbdf_difference_energy_ac (hu t hmem) (hv t hmem)
    have hcont : ContinuousOn (fun s => 2 * (m s * w s)) (Icc t0 t) :=
      continuousOn_const.mul ((hm.mul hw).mono hsub)
    have hI : IntervalIntegrable (fun s => 2 * (m s * w s)) volume t0 t :=
      hcont.intervalIntegrable_of_Icc hmem.1
    have hmono := intervalIntegral.integral_mono_ae_restrict hmem.1
      hac.intervalIntegrable_deriv hI (ae_restrict_of_ae_restrict_of_subset hsub hderiv)
    rw [hac.integral_deriv_eq_sub, hE0, sub_zero, intervalIntegral.integral_const_mul] at hmono
    dsimp [E] at hmono
    linarith
  intro t hmem
  have h := integral_gronwall_sqrt_inequality t0 T (0 : ℝ) m w (by norm_num)
    hm hw (fun t _ => norm_nonneg _) hsq t hmem
  simpa [w, m, abs_of_nonneg (norm_nonneg _)] using h


private noncomputable def hbdf_trial_position {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) (x0 : H)
    (u : C(Icc (0 : ℝ) T, H)) (t : ℝ) : H :=
  x0 + ∫ s in 0..(projIcc 0 T hT t : ℝ), u.IccExtend hT s

private theorem hbdf_trial_position_lipschitz {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) (x0 : H)
    (u : C(Icc (0 : ℝ) T, H)) :
    haveI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    LipschitzWith ‖u‖₊ (hbdf_trial_position hT x0 u) := by
  letI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm]
  let ac : ℝ := projIcc 0 T hT a
  let bc : ℝ := projIcc 0 T hT b
  have hint (t : ℝ) : IntervalIntegrable (u.IccExtend hT) volume 0 t :=
    (u.IccExtend hT).continuous.intervalIntegrable _ _
  have hsub : hbdf_trial_position hT x0 u a - hbdf_trial_position hT x0 u b =
      ∫ s in bc..ac, u.IccExtend hT s := by
    change (x0 + (∫ s in 0..ac, u.IccExtend hT s)) -
      (x0 + (∫ s in 0..bc, u.IccExtend hT s)) = _
    rw [add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left (hint ac) (hint bc)
  rw [hsub, coe_nnnorm]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := bc) (b := ac) (f := u.IccExtend hT) (C := ‖u‖)
    (fun t _ => u.norm_coe_le_norm (projIcc 0 T hT t))
  have hd : |ac - bc| ≤ dist a b := by
    simpa [ac, bc, Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc hT).dist_le_mul a b
  exact hbound.trans (by simpa [abs_sub_comm, mul_comm] using mul_le_mul_of_nonneg_right hd (norm_nonneg u))

private theorem hbdf_trial_position_difference {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {T : ℝ} (hT : 0 ≤ T) (x0 : H)
    (u v : C(Icc (0 : ℝ) T, H)) (t : ℝ) (ht : t ∈ Icc 0 T) :
    haveI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    ‖hbdf_trial_position hT x0 u t - hbdf_trial_position hT x0 v t‖ ≤ t * ‖u - v‖ := by
  letI : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hu := (u.IccExtend hT).continuous.intervalIntegrable (μ := volume) 0 t
  have hv := (v.IccExtend hT).continuous.intervalIntegrable (μ := volume) 0 t
  have hproj : (projIcc 0 T hT t : ℝ) = t := by rw [Set.projIcc_of_mem _ ht]
  simp only [hbdf_trial_position, hproj, add_sub_add_left_eq_sub]
  rw [← intervalIntegral.integral_sub hu hv]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (C := ‖u - v‖)
    (f := fun s => u.IccExtend hT s - v.IccExtend hT s)
    (fun s _ => (u - v).norm_coe_le_norm (projIcc 0 T hT s))
  simpa [abs_of_nonneg ht.1, mul_comm] using hbound

/-- Local strong existence via a contraction of the frozen-velocity solution
map. The nonnegative damping needs only compact-interval integrability. -/
theorem hbdf_exists_on_short_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (x0 u0 : H) (L : ℝ≥0)
    (hgrad : LipschitzWith L grad) (hphi : ConvexOn ℝ univ phi)
    (hphi_cont : Continuous phi) (hgamma : ∀ t, 0 ≤ gamma t)
    (hgInt : ∀ T > 0, IntegrableOn gamma (Icc 0 T))
    (T : ℝ) (hT : 0 < T) (hcontract : (L : ℝ) * T ^ 2 < 1) :
    ∃ x u : ℝ → H, x 0 = x0 ∧ u 0 = u0 ∧ ContinuousOn u (Icc 0 T) ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T → AbsolutelyContinuousOnInterval u a b) ∧
      (∀ t ∈ Icc 0 T, x t = x0 + ∫ s in 0..t, u s) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ a : H,
        HasDerivAt x (u t) t ∧ HasDerivAt u a t ∧
        -(a + gamma t • u t + grad (x t)) ∈ subdifferential (fun z => (phi z : EReal)) (u t)) := by
  classical
  letI : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let W := C(Icc (0 : ℝ) T, H)
  let X : W → ℝ → H := hbdf_trial_position hT.le x0
  let G : W → ℝ → H := fun u => grad ∘ X u
  have hG (u : W) : LipschitzWith (L * ‖u‖₊) (G u) :=
    hgrad.comp (hbdf_trial_position_lipschitz hT.le x0 u)
  have hsolve (u : W) : ∃ v : ℝ → H, v 0 = u0 ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ T → AbsolutelyContinuousOnInterval v a b) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ a : H, HasDerivAt v a t ∧
        -(a + gamma t • v t + G u t) ∈ subdifferential (fun z => (phi z : EReal)) (v t)) := by
    obtain ⟨v, h, _⟩ := subdifferential_evolution_well_posed phi gamma (G u) u0 hphi
      hphi_cont hgamma hgInt ⟨↑(L * ‖u‖₊), (L * ‖u‖₊).2, hG u⟩ T hT
    rcases h with ⟨hv0, hc, hac, hae⟩
    exact ⟨v, hv0, hc, hac, hae⟩
  let V : W → ℝ → H := fun u => (hsolve u).choose
  have hv0 (u : W) : V u 0 = u0 := (hsolve u).choose_spec.1
  have hvC (u : W) : ContinuousOn (V u) (Icc 0 T) := (hsolve u).choose_spec.2.1
  let F : W → W := fun u => ⟨fun t => V u t, (hvC u).restrict⟩
  let K : ℝ≥0 := L * (Real.toNNReal T) ^ 2
  have hKcoe : (K : ℝ) = (L : ℝ) * T ^ 2 := by simp [K, Real.toNNReal_of_nonneg hT.le]
  have hK : K < 1 := by exact_mod_cast (by rw [hKcoe]; exact hcontract : (K : ℝ) < 1)
  have hfLip : LipschitzWith K F := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg K.2 (norm_nonneg _))).mpr
    intro t
    change ‖V u t - V v t‖ ≤ (K : ℝ) * ‖u - v‖
    have hu := (hsolve u).choose_spec
    have hv := (hsolve v).choose_spec
    have hst := hbdf_forcing_stability phi gamma (G u) (G v) (V u) (V v) 0 T hT.le
      (fun q _ => hgamma q) ((hv0 u).trans (hv0 v).symm)
      (hG u).continuous.continuousOn (hG v).continuous.continuousOn
      (fun q hq => hu.2.2.1 0 q le_rfl hq.1 hq.2)
      (fun q hq => hv.2.2.1 0 q le_rfl hq.1 hq.2)
      (hvC u) (hvC v) hu.2.2.2 hv.2.2.2 t t.property
    refine hst.trans ?_
    have hleft : ContinuousOn (fun s => ‖G u s - G v s‖) (Icc 0 (t : ℝ)) :=
      (((hG u).continuous.sub (hG v).continuous).norm).continuousOn
    let M : ℝ := (L : ℝ) * T * ‖u - v‖
    have hright : IntervalIntegrable (fun _ : ℝ => M) volume 0 t :=
      continuous_const.intervalIntegrable _ _
    have hbound := intervalIntegral.integral_mono_on t.property.1
      (hleft.intervalIntegrable_of_Icc t.property.1) hright (fun s hs => by
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.property.2⟩
        have hpos := hbdf_trial_position_difference hT.le x0 u v s hsT
        calc
          ‖G u s - G v s‖ ≤ (L : ℝ) * ‖X u s - X v s‖ := hgrad.norm_sub_le _ _
          _ ≤ (L : ℝ) * (s * ‖u - v‖) := mul_le_mul_of_nonneg_left hpos L.2
          _ ≤ M := by rw [← mul_assoc]; exact
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsT.2 L.2) (norm_nonneg _))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
    refine hbound.trans ?_
    rw [hKcoe]
    have hM : 0 ≤ M := by dsimp [M]; positivity
    calc
      (t : ℝ) * M ≤ T * M := mul_le_mul_of_nonneg_right t.property.2 hM
      _ = ↑L * T ^ 2 * ‖u - v‖ := by dsimp [M]; ring
  let hF : ContractingWith K F := ⟨hK, hfLip⟩
  let u : W := hF.fixedPoint
  have hfixed : F u = u := hF.fixedPoint_isFixedPt
  have heu (t : ℝ) (ht : t ∈ Icc 0 T) : V u t = u ⟨t, ht⟩ :=
    congrArg (fun w : W => w ⟨t, ht⟩) hfixed
  let vel := u.IccExtend hT.le
  have hvel (t : ℝ) (ht : t ∈ Icc 0 T) : vel t = V u t := by
    change Set.IccExtend hT.le (fun q => u q) t = _
    rw [Set.IccExtend_of_mem hT.le _ ht, heu t ht]
  let pos : ℝ → H := fun t => x0 + ∫ s in 0..t, vel s
  have hposX (t : ℝ) (ht : t ∈ Icc 0 T) : pos t = X u t := by
    have hproj : (projIcc 0 T hT.le t : ℝ) = t := by rw [Set.projIcc_of_mem _ ht]
    simp only [pos, X, hbdf_trial_position, vel, hproj]
  have hda (t : ℝ) : HasDerivAt pos (vel t) t := by
    have hd := intervalIntegral.integral_hasDerivAt_right
      (vel.continuous.intervalIntegrable (μ := volume) 0 t)
      vel.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter vel.continuous.continuousAt
    simpa [pos] using hd.const_add x0
  have hsol := (hsolve u).choose_spec
  refine ⟨pos, V u, by simp [pos], hv0 u, hvC u, hsol.2.2.1, ?_, ?_⟩
  · intro t ht
    change x0 + (∫ s in 0..t, vel s) = x0 + (∫ s in 0..t, V u s)
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact hvel s ⟨hs.1, hs.2.trans ht.2⟩
  · filter_upwards [hsol.2.2.2, ae_restrict_mem measurableSet_Icc] with t hs ht
    obtain ⟨a, ha, hsub⟩ := hs
    refine ⟨a, ?_, ha, ?_⟩
    · simpa [hvel t ht] using hda t
    · simpa [G, hposX t ht] using hsub


private theorem hbdf_absContinuous_translate {H : Type*} [PseudoMetricSpace H]
    {f : ℝ → H} {a b : ℝ} (hab : a ≤ b) (s : ℝ)
    (h : AbsolutelyContinuousOnInterval f (a - s) (b - s)) :
    AbsolutelyContinuousOnInterval (fun t => f (t - s)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro E hE hlen
  let F : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => ((E.2 i).1 - s, (E.2 i).2 - s))
  have hpre (x y : ℝ) (z : ℝ) :
      z ∈ uIoc (x - s) (y - s) ↔ z + s ∈ uIoc x y := by
    simp only [uIoc, min_sub_sub_right, max_sub_sub_right, mem_Ioc, sub_lt_iff_lt_add,
      le_sub_iff_add_le]
  have hF : F ∈ disjWithin (a - s) (b - s) := by
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨hx, hy⟩ := hE.1 i hi
      rw [uIcc_of_le hab] at hx hy
      change (E.2 i).1 - s ∈ uIcc (a - s) (b - s) ∧
         (E.2 i).2 - s ∈ uIcc (a - s) (b - s)
      rw [uIcc_of_le (sub_le_sub_right hab s)]
      exact ⟨⟨sub_le_sub_right hx.1 s, sub_le_sub_right hx.2 s⟩,
        ⟨sub_le_sub_right hy.1 s, sub_le_sub_right hy.2 s⟩⟩
    · intro i hi j hj hij
      refine Set.disjoint_left.mpr ?_
      intro z hz hz'
      exact Set.disjoint_left.mp (hE.2 hi hj hij) ((hpre _ _ _).mp hz) ((hpre _ _ _).mp hz')
  apply hsmall F hF
  simpa only [F, dist_sub_right] using hlen

/-- The local HBDF result at an arbitrary starting time on the half-line. -/
theorem hbdf_exists_on_translated_short_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (x0 u0 : H) (L : ℝ≥0)
    (hgrad : LipschitzWith L grad) (hphi : ConvexOn ℝ univ phi)
    (hphi_cont : Continuous phi) (t0 s T : ℝ) (hs : t0 ≤ s)
    (hgamma : ∀ t ≥ t0, 0 ≤ gamma t)
    (hgInt : ∀ b > t0, IntegrableOn gamma (Icc t0 b))
    (hT : 0 < T) (hcontract : (L : ℝ) * T ^ 2 < 1) :
    ∃ x u : ℝ → H, x s = x0 ∧ u s = u0 ∧ ContinuousOn u (Icc s (s + T)) ∧
      (∀ a b, s ≤ a → a ≤ b → b ≤ s + T → AbsolutelyContinuousOnInterval u a b) ∧
      (∀ t ∈ Icc s (s + T), x t = x0 + ∫ r in s..t, u r) ∧
      (∀ᵐ t ∂volume.restrict (Icc s (s + T)), ∃ a : H,
        HasDerivAt x (u t) t ∧ HasDerivAt u a t ∧
        -(a + gamma t • u t + grad (x t)) ∈ subdifferential (fun z => (phi z : EReal)) (u t)) := by
  let γ : ℝ → ℝ := fun t => gamma (max s (t + s))
  have hγ (t : ℝ) : 0 ≤ γ t := hgamma _ (hs.trans (le_max_left _ _))
  have hγI (d : ℝ) (hd : 0 < d) : IntegrableOn γ (Icc 0 d) := by
    have hsd : s ≤ s + d := le_add_of_nonneg_right hd.le
    have hrest : IntegrableOn gamma (Icc s (s + d)) :=
      (hgInt (s + d) (lt_of_le_of_lt hs (lt_add_of_pos_right s hd))).mono_set (Icc_subset_Icc_left hs)
    have hshift := ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).2 hrest).comp_add_right s
    have hshiftI : IntervalIntegrable (fun t => gamma (t + s)) volume 0 d := by simpa [add_sub_cancel_left] using hshift
    refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hd.le).1 hshiftI).congr_fun ?_ measurableSet_Icc
    intro t ht
    simp only [γ, max_eq_right (le_add_of_nonneg_left ht.1)]
  obtain ⟨x, u, hx0, hu0, huC, huAC, hxI, hae⟩ :=
    hbdf_exists_on_short_interval phi grad γ x0 u0 L hgrad hphi hphi_cont hγ hγI T hT hcontract
  have hsub (t : ℝ) (ht : t ∈ Icc s (s + T)) : t - s ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr ht.1, (sub_le_iff_le_add).2 (by simpa [add_comm] using ht.2)⟩
  let X : ℝ → H := fun t => x (t - s)
  let U : ℝ → H := fun t => u (t - s)
  refine ⟨X, U, by simp [X, hx0], by simp [U, hu0], ?_, ?_, ?_, ?_⟩
  · exact huC.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => hsub t ht)
  · intro a b ha hab hb
    apply hbdf_absContinuous_translate hab s
    exact huAC _ _ (sub_nonneg.mpr ha) (sub_le_sub_right hab _)
      ((sub_le_iff_le_add).2 (by simpa [add_comm] using hb))
  · intro t ht
    have hx := hxI (t - s) (hsub _ ht)
    have hi := intervalIntegral.integral_comp_sub_right (a := s) (b := t) u s
    simpa [X, U, hi] using hx
  · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
    have hshift := (measurePreserving_add_right (volume : Measure ℝ) (-s)).quasiMeasurePreserving.ae hae
    filter_upwards [hshift] with t ht htI
    obtain ⟨a, hdx, hdu, hq⟩ := ht (by simpa [sub_eq_add_neg] using hsub t htI)
    have hshiftD : HasDerivAt (fun t : ℝ => t - s) 1 t := (hasDerivAt_id t).sub_const s
    have hxe : HasDerivAt X (u (t - s)) t := by
      simpa [X, Function.comp_def, sub_eq_add_neg] using hdx.scomp t hshiftD
    have hue : HasDerivAt U a t := by
      simpa [U, Function.comp_def, sub_eq_add_neg] using hdu.scomp t hshiftD
    refine ⟨a, hxe, hue, ?_⟩
    simpa [U, X, γ, max_eq_right htI.1, sub_eq_add_neg, add_assoc] using hq

private theorem clamp_min_uIoc_subset (x y b : ℝ) :
    uIoc (min x b) (min y b) ⊆ uIoc x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [uIoc_comm (min x b), uIoc_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [uIoc_of_le (min_le_min_right b hxy), uIoc_of_le hxy]
  intro z hz
  refine ⟨?_, hz.2.trans (min_le_left y b)⟩
  by_cases hx : x ≤ b
  · simpa only [min_eq_left hx] using hz.1
  · have h := hz.1
    rw [min_eq_right (le_of_not_ge hx)] at h
    exact False.elim ((not_lt_of_ge (hz.2.trans (min_le_right y b))) h)

private theorem clamp_max_uIoc_subset (x y b : ℝ) :
    uIoc (max x b) (max y b) ⊆ uIoc x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [uIoc_comm (max x b), uIoc_comm x]
    exact this y x (le_of_not_ge hxy)
  rw [uIoc_of_le (max_le_max_right b hxy), uIoc_of_le hxy]
  intro z hz
  refine ⟨(le_max_left x b).trans_lt hz.1, ?_⟩
  by_cases hy : b ≤ y
  · simpa only [max_eq_left hy] using hz.2
  · have h := hz.2
    rw [max_eq_right (le_of_not_ge hy)] at h
    exact False.elim ((not_lt_of_ge (h.trans (le_max_right x b))) hz.1)

private theorem clamp_distance_bound {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) (x y b : ℝ) :
    dist (f x) (f y) ≤ dist (f (min x b)) (f (min y b)) +
      dist (f (max x b)) (f (max y b)) := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y x (le_of_not_ge hxy)
  by_cases hy : y ≤ b
  · simp [min_eq_left hy, min_eq_left (hxy.trans hy), max_eq_right hy, max_eq_right (hxy.trans hy)]
  by_cases hx : b ≤ x
  · simp [max_eq_left hx, max_eq_left (hx.trans hxy), min_eq_right hx, min_eq_right (hx.trans hxy)]
  · simp only [min_eq_left (le_of_not_ge hx), min_eq_right (le_of_not_ge hy),
      max_eq_right (le_of_not_ge hx), max_eq_left (le_of_not_ge hy)]
    exact dist_triangle _ _ _

/-- Absolute continuity on two adjacent closed intervals gives absolute
continuity on their union. -/
theorem hbdf_abs_continuous_join {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : AbsolutelyContinuousOnInterval f a b) (hr : AbsolutelyContinuousOnInterval f b c) :
    AbsolutelyContinuousOnInterval f a c := by
  rw [absolutelyContinuousOnInterval_iff] at hl hr ⊢
  intro ε hε
  obtain ⟨δl, hδl, hsl⟩ := hl (ε / 2) (half_pos hε)
  obtain ⟨δr, hδr, hsr⟩ := hr (ε / 2) (half_pos hε)
  refine ⟨min δl δr, lt_min hδl hδr, ?_⟩
  intro E hE hlen
  let El : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => (min (E.2 i).1 b, min (E.2 i).2 b))
  let Er : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => (max (E.2 i).1 b, max (E.2 i).2 b))
  have hlmem : El ∈ disjWithin a b := by
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨hx, hy⟩ := hE.1 i hi
      rw [uIcc_of_le (hab.trans hbc)] at hx hy
      change min (E.2 i).1 b ∈ uIcc a b ∧ min (E.2 i).2 b ∈ uIcc a b
      rw [uIcc_of_le hab]
      exact ⟨⟨le_min hx.1 hab, min_le_right _ _⟩, ⟨le_min hy.1 hab, min_le_right _ _⟩⟩
    · intro i hi j hj hij
      exact (hE.2 hi hj hij).mono (clamp_min_uIoc_subset _ _ _) (clamp_min_uIoc_subset _ _ _)
  have hrmem : Er ∈ disjWithin b c := by
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨hx, hy⟩ := hE.1 i hi
      rw [uIcc_of_le (hab.trans hbc)] at hx hy
      change max (E.2 i).1 b ∈ uIcc b c ∧ max (E.2 i).2 b ∈ uIcc b c
      rw [uIcc_of_le hbc]
      exact ⟨⟨le_max_right _ _, max_le hx.2 hbc⟩, ⟨le_max_right _ _, max_le hy.2 hbc⟩⟩
    · intro i hi j hj hij
      exact (hE.2 hi hj hij).mono (clamp_max_uIoc_subset _ _ _) (clamp_max_uIoc_subset _ _ _)
  have hlLen : (∑ i ∈ Finset.range El.1, dist (El.2 i).1 (El.2 i).2) < δl := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) (hlen.trans_le (min_le_left _ _))
    simpa [El] using (LipschitzWith.id.min_const b).dist_le_mul (E.2 i).1 (E.2 i).2
  have hrLen : (∑ i ∈ Finset.range Er.1, dist (Er.2 i).1 (Er.2 i).2) < δr := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) (hlen.trans_le (min_le_right _ _))
    simpa [Er] using (LipschitzWith.id.max_const b).dist_le_mul (E.2 i).1 (E.2 i).2
  have hsum := Finset.sum_le_sum (s := Finset.range E.1)
    (fun i _ => clamp_distance_bound f (E.2 i).1 (E.2 i).2 b)
  rw [Finset.sum_add_distrib] at hsum
  have hsplit := add_lt_add (hsl El hlmem hlLen) (hsr Er hrmem hrLen)
  exact hsum.trans_lt (by simpa [El, Er] using hsplit)



private theorem hbdf_ac_congr {X : Type*} [PseudoMetricSpace X] {f g : ℝ → X} {a b : ℝ}
    (h : AbsolutelyContinuousOnInterval f a b) (heq : EqOn g f (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := h ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  convert H E hE hlen using 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨h1, h2⟩ := hE.1 i hi
  rw [heq h1, heq h2]

private def HBDFOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (phi : H → ℝ) (grad : H → H) (γ : ℝ → ℝ) (a b : ℝ) (x v : ℝ → H) : Prop :=
  AbsolutelyContinuousOnInterval v a b ∧
  (∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, v s) ∧
  (∀ᵐ t ∂volume.restrict (Icc a b), ∃ d : H,
    HasDerivAt x (v t) t ∧ HasDerivAt v d t ∧
      -(d + γ t • v t + grad (x t)) ∈ subdifferential (fun z => (phi z : EReal)) (v t))

private theorem hbdf_on_glue {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {phi : H → ℝ} {grad : H → H} {γ : ℝ → ℝ}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {x₁ x₂ v₁ v₂ : ℝ → H}
    (h₁ : HBDFOn phi grad γ a b x₁ v₁)
    (h₂ : HBDFOn phi grad γ b c x₂ v₂)
    (hx : x₁ b = x₂ b) (hv : v₁ b = v₂ b) :
    HBDFOn phi grad γ a c
      (fun t => if t ≤ b then x₁ t else x₂ t)
      (fun t => if t ≤ b then v₁ t else v₂ t) := by
  let x : ℝ → H := fun t => if t ≤ b then x₁ t else x₂ t
  let v : ℝ → H := fun t => if t ≤ b then v₁ t else v₂ t
  have hxL {t} (ht : t ≤ b) : x t = x₁ t := if_pos ht
  have hvL {t} (ht : t ≤ b) : v t = v₁ t := if_pos ht
  have hxR {t} (ht : b ≤ t) : x t = x₂ t := by
    rcases ht.eq_or_lt with rfl | h
    · simpa [x] using hx
    · exact if_neg h.not_ge
  have hvR {t} (ht : b ≤ t) : v t = v₂ t := by
    rcases ht.eq_or_lt with rfl | h
    · simpa [v] using hv
    · exact if_neg h.not_ge
  have hvl : AbsolutelyContinuousOnInterval v a b :=
    hbdf_ac_congr h₁.1 (fun t ht => hvL ((uIcc_of_le hab ▸ ht).2))
  have hvr : AbsolutelyContinuousOnInterval v b c :=
    hbdf_ac_congr h₂.1 (fun t ht => hvR ((uIcc_of_le hbc ▸ ht).1))
  have hA := hbdf_abs_continuous_join hab hbc hvl hvr
  have hCv : ContinuousOn v (Icc a c) := uIcc_of_le (hab.trans hbc) ▸ hA.continuousOn
  change HBDFOn phi grad γ a c x v
  refine ⟨hA, ?_, ?_⟩
  · intro t ht
    by_cases htb : t ≤ b
    · rw [show x t = x₁ t from hxL htb, show x a = x₁ a from hxL hab]
      rw [h₁.2.1 t ⟨ht.1, htb⟩]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      exact (hvL (((uIcc_of_le ht.1) ▸ hr).2.trans htb)).symm
    · have hbt := (lt_of_not_ge htb).le
      rw [show x t = x₂ t from hxR hbt, show x a = x₁ a from hxL hab]
      rw [h₂.2.1 t ⟨hbt, ht.2⟩, ← hx, h₁.2.1 b ⟨hab, le_rfl⟩, add_assoc]
      congr 1
      have Iab : IntervalIntegrable v volume a b :=
        (hCv.mono (Icc_subset_Icc_right hbc)).intervalIntegrable_of_Icc hab
      have Ibt : IntervalIntegrable v volume b t :=
        (hCv.mono (Icc_subset_Icc hab ht.2)).intervalIntegrable_of_Icc hbt
      have e₁ : (∫ r in a..b, v₁ r) = ∫ r in a..b, v r := by
        apply intervalIntegral.integral_congr
        intro r hr
        exact (hvL ((uIcc_of_le hab ▸ hr).2)).symm
      have e₂ : (∫ r in b..t, v₂ r) = ∫ r in b..t, v r := by
        apply intervalIntegral.integral_congr
        intro r hr
        exact (hvR ((uIcc_of_le hbt ▸ hr).1)).symm
      rw [e₁, e₂, intervalIntegral.integral_add_adjacent_intervals Iab Ibt]
  · have hae₁ := (ae_restrict_iff' measurableSet_Icc).1 h₁.2.2
    have hae₂ := (ae_restrict_iff' measurableSet_Icc).1 h₂.2.2
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae₁, hae₂, (volume : Measure ℝ).ae_ne b] with t hlt hrt hne ht
    rcases lt_or_gt_of_ne hne with hl | hr
    · rcases hlt ⟨ht.1, hl.le⟩ with ⟨d, hdx, hdv, hsub⟩
      have ex : x =ᶠ[nhds t] x₁ := by
        filter_upwards [Iio_mem_nhds hl] with q hq
        exact hxL (le_of_lt hq)
      have ev : v =ᶠ[nhds t] v₁ := by
        filter_upwards [Iio_mem_nhds hl] with q hq
        exact hvL (le_of_lt hq)
      exact ⟨d, by rw [hvL hl.le]; exact hdx.congr_of_eventuallyEq ex,
        hdv.congr_of_eventuallyEq ev, by simpa [hxL hl.le, hvL hl.le] using hsub⟩
    · rcases hrt ⟨hr.le, ht.2⟩ with ⟨d, hdx, hdv, hsub⟩
      have ex : x =ᶠ[nhds t] x₂ := by
        filter_upwards [Ioi_mem_nhds hr] with q hq
        exact hxR (le_of_lt hq)
      have ev : v =ᶠ[nhds t] v₂ := by
        filter_upwards [Ioi_mem_nhds hr] with q hq
        exact hvR (le_of_lt hq)
      exact ⟨d, by rw [hvR hr.le]; exact hdx.congr_of_eventuallyEq ex,
        hdv.congr_of_eventuallyEq ev, by simpa [hxR hr.le, hvR hr.le] using hsub⟩

/-- Uniqueness on each compact time interval for two strong HBDF trajectories
with the same initial values. The damping need only be nonnegative. -/
theorem hbdf_strong_uniqueness_on_interval {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (L : ℝ≥0)
    (hLip : LipschitzWith L grad) (t0 T : ℝ) (hT : t0 ≤ T)
    (hgamma : ∀ t ≥ t0, 0 ≤ gamma t)
    (x y u v : ℝ → H) (hx0 : x t0 = y t0) (hu0 : u t0 = v t0)
    (hx : AbsolutelyContinuousOnInterval x t0 T)
    (hy : AbsolutelyContinuousOnInterval y t0 T)
    (hu : AbsolutelyContinuousOnInterval u t0 T)
    (hv : AbsolutelyContinuousOnInterval v t0 T)
    (hxdyn : ∀ᵐ t ∂volume.restrict (Icc t0 T), ∃ a : H,
      HasDerivAt x (u t) t ∧ HasDerivAt u a t ∧
        -(a + gamma t • u t + grad (x t)) ∈ subdifferential (fun z => (phi z : EReal)) (u t))
    (hydyn : ∀ᵐ t ∂volume.restrict (Icc t0 T), ∃ b : H,
      HasDerivAt y (v t) t ∧ HasDerivAt v b t ∧
        -(b + gamma t • v t + grad (y t)) ∈ subdifferential (fun z => (phi z : EReal)) (v t)) :
    x T = y T ∧ u T = v T := by
  let E (t : ℝ) := ‖x t - y t‖ ^ 2 + ‖u t - v t‖ ^ 2
  have hEac : AbsolutelyContinuousOnInterval E t0 T :=
    (hbdf_difference_energy_ac hx hy).add (hbdf_difference_energy_ac hu hv)
  have hE0 : E t0 = 0 := by simp [E, hx0, hu0]
  have hC : IntegrableOn (fun _ : ℝ => (1 + (L : ℝ))) (Icc t0 T) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hZ : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc t0 T) volume := integrable_zero _ _ _
  have hdiff : ∀ᵐ t ∂volume, t ∈ Icc t0 T → deriv E t ≤ (1 + (L : ℝ)) * E t + 0 := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hxdyn, hydyn, ae_restrict_mem measurableSet_Icc] with t hxt hyt ht
    obtain ⟨a, hxt, hut, hp⟩ := hxt
    obtain ⟨b, hyt, hvt, hq⟩ := hyt
    have hmono := isMonotone_subdifferential _ (isProper_coe_real phi)
      (x := u t) (y := v t) _ hp _ hq
    have heq : -(a + gamma t • u t + grad (x t)) -
          -(b + gamma t • v t + grad (y t)) =
        -(a - b) - gamma t • (u t - v t) - (grad (x t) - grad (y t)) := by
      rw [smul_sub]
      abel
    rw [heq, inner_sub_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hmono
    have hsign := mul_nonneg (hgamma t ht.1) (sq_nonneg ‖u t - v t‖)
    have hgrad : ⟪-(grad (x t) - grad (y t)), u t - v t⟫_ℝ ≤
        (L : ℝ) * ‖x t - y t‖ * ‖u t - v t‖ := by
      simpa only [norm_neg] using
        (real_inner_le_norm (-(grad (x t) - grad (y t))) (u t - v t)).trans
          (by rw [norm_neg]; exact mul_le_mul_of_nonneg_right (hLip.norm_sub_le _ _) (norm_nonneg _))
    rw [inner_neg_left] at hgrad
    have hcross := real_inner_le_norm (x t - y t) (u t - v t)
    have hderiv : HasDerivAt E
        (2 * ⟪x t - y t, u t - v t⟫_ℝ + 2 * ⟪u t - v t, a - b⟫_ℝ) t :=
      (hxt.sub hyt).norm_sq.add (hut.sub hvt).norm_sq
    rw [hderiv.deriv, real_inner_comm (a - b) (u t - v t)]
    have hyoung : 0 ≤ (1 + (L : ℝ)) * (‖x t - y t‖ - ‖u t - v t‖) ^ 2 := by positivity
    dsimp [E]
    nlinarith only [hmono, hsign, hgrad, hcross, hyoung]
  have hE := linear_gronwall_interval hT hEac hC hZ hdiff
  have hle : E T ≤ 0 := by simpa [hE0] using hE
  have hxSq : ‖x T - y T‖ ^ 2 = 0 := by
    have hxNonneg := sq_nonneg ‖x T - y T‖
    have huNonneg := sq_nonneg ‖u T - v T‖
    dsimp [E] at hle
    linarith
  have huSq : ‖u T - v T‖ ^ 2 = 0 := by
    have hxNonneg := sq_nonneg ‖x T - y T‖
    have huNonneg := sq_nonneg ‖u T - v T‖
    dsimp [E] at hle
    linarith
  constructor
  · by_contra hne
    exact (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2).ne' hxSq
  · by_contra hne
    exact (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2).ne' huSq


private theorem hbdf_integrated_position_lipschitz {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {x u : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b))
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, u s) :
    AbsolutelyContinuousOnInterval x a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  let K := Real.toNNReal (max 0 M)
  have hK : (K : ℝ) = max 0 M := by simp [K, Real.toNNReal_of_nonneg (le_max_left (0 : ℝ) M)]
  have hLip : LipschitzOnWith K x (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    have hi (q : ℝ) (hq : q ∈ Icc a b) : IntervalIntegrable u volume a q :=
      (hu.mono (Icc_subset_Icc_right hq.2)).intervalIntegrable_of_Icc hq.1
    simp only [dist_eq_norm, hx t ht, hx s hs, add_sub_add_left_eq_sub, hK]
    rw [intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs)]
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := s) (b := t) (C := max 0 M) (f := u) (fun z hz => by
        have hm := uIoc_subset_uIcc hz
        have hz' : z ∈ Icc a b := by
          rw [uIcc] at hm
          exact ⟨(le_min hs.1 ht.1).trans hm.1, hm.2.trans (max_le hs.2 ht.2)⟩
        exact (hM z hz').trans (le_max_right _ _))
    simpa [Real.norm_eq_abs, abs_sub_comm, mul_comm] using hbnd
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  rwa [uIcc_of_le hab]

private theorem hbdf_on_agree {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {phi : H → ℝ} {grad : H → H} {γ : ℝ → ℝ}
    (L : ℝ≥0) (hLip : LipschitzWith L grad) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c)
    (hgamma : ∀ t ≥ a, 0 ≤ γ t) {x y u v : ℝ → H}
    (hx0 : x a = y a) (hu0 : u a = v a)
    (hl : HBDFOn phi grad γ a b x u) (hr : HBDFOn phi grad γ a c y v) :
    ∀ t ∈ Icc a b, x t = y t ∧ u t = v t := by
  intro t ht
  have htc := ht.2.trans hbc
  have hul : ContinuousOn u (Icc a b) := uIcc_of_le hab ▸ hl.1.continuousOn
  have hur : ContinuousOn v (Icc a c) := uIcc_of_le (hab.trans hbc) ▸ hr.1.continuousOn
  have hsubL : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2
  have hsubR : uIcc a t ⊆ uIcc a c := by
    rw [uIcc_of_le ht.1, uIcc_of_le (hab.trans hbc)]
    exact Icc_subset_Icc_right htc
  exact hbdf_strong_uniqueness_on_interval phi grad γ L hLip a t ht.1 hgamma x y u v
    hx0 hu0 ((hbdf_integrated_position_lipschitz hab hul hl.2.1).mono hsubL)
    ((hbdf_integrated_position_lipschitz (hab.trans hbc) hur hr.2.1).mono hsubR)
    (hl.1.mono hsubL) (hr.1.mono hsubR)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hl.2.2)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right htc) hr.2.2)

/-- For each finite horizon there is a strong solution with the prescribed
initial position and velocity. Uniqueness makes the solutions compatible. -/
private theorem hbdf_exists_on_long_intervals {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (x0 u0 : H) (L : ℝ≥0)
    (hgrad : LipschitzWith L grad) (hphi : ConvexOn ℝ univ phi)
    (hphi_cont : Continuous phi) (t0 D : ℝ) (hD : 0 < D)
    (hgamma : ∀ t ≥ t0, 0 ≤ gamma t)
    (hgInt : ∀ b > t0, IntegrableOn gamma (Icc t0 b))
    (hcontract : (L : ℝ) * D ^ 2 < 1) :
    ∀ n : ℕ, ∃ x u : ℝ → H, x t0 = x0 ∧ u t0 = u0 ∧
      HBDFOn phi grad gamma t0 (t0 + (n : ℝ) * D) x u := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine ⟨fun _ => x0, fun _ => u0, rfl, rfl, ?_, ?_, ?_⟩
    · exact (LipschitzWith.const u0).lipschitzOnWith.absolutelyContinuousOnInterval
    · intro t ht
      have heq : t = t0 := le_antisymm ht.2 ht.1
      simp [heq]
    · rw [Icc_self, volume.restrict_singleton, measure_singleton, zero_smul]
      simp
  | succ n ih =>
    let b := t0 + (n : ℝ) * D
    have hb : t0 ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)
    obtain ⟨x₁, u₁, hx₁, hu₁, h₁⟩ := ih
    obtain ⟨x₂, u₂, hx₂, hu₂, _, huA, hxI, haE⟩ :=
      hbdf_exists_on_translated_short_interval phi grad gamma (x₁ b) (u₁ b) L
        hgrad hphi hphi_cont t0 b D hb hgamma hgInt hD hcontract
    have hbd : b ≤ b + D := le_add_of_nonneg_right hD.le
    have h₂ : HBDFOn phi grad gamma b (b + D) x₂ u₂ :=
      ⟨huA b (b + D) le_rfl hbd le_rfl, fun t ht => by simpa only [hx₂] using hxI t ht, haE⟩
    have hglue := hbdf_on_glue hb hbd h₁ h₂ hx₂.symm hu₂.symm
    have hcast : t0 + ((n + 1 : ℕ) : ℝ) * D = b + D := by
      push_cast
      dsimp [b]
      ring
    rw [hcast]
    exact ⟨_, _, by simpa [hb] using hx₁, by simpa [hb] using hu₁, hglue⟩


private def HBDFTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (t0 : ℝ)
    (x0 u0 : H) (solution : (ℝ → H) × (ℝ → H)) : Prop :=
  solution.1 t0 = x0 ∧ solution.2 t0 = u0 ∧
  (∀ a b, t0 ≤ a → a ≤ b →
    AbsolutelyContinuousOnInterval solution.1 a b ∧ AbsolutelyContinuousOnInterval solution.2 a b) ∧
  (∀ t ≥ t0, solution.1 t = x0 + ∫ s in t0..t, solution.2 s) ∧
  (∀ t < t0, solution.1 t = x0 ∧ solution.2 t = u0) ∧
  (∀ᵐ t ∂volume.restrict (Ici t0), ∃ a : H,
    HasDerivAt solution.1 (solution.2 t) t ∧ HasDerivAt solution.2 a t ∧
      -(a + gamma t • solution.2 t + grad (solution.1 t)) ∈
        subdifferential (fun z => (phi z : EReal)) (solution.2 t))

theorem hbdf_global_strong_existence_uniqueness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (x0 u0 : H) (L : ℝ≥0)
    (hgrad : LipschitzWith L grad) (hphi : ConvexOn ℝ univ phi)
    (hphi_cont : Continuous phi) (t0 : ℝ) (hgamma : ∀ t ≥ t0, 0 ≤ gamma t)
    (hgInt : ∀ b > t0, IntegrableOn gamma (Icc t0 b)) :
    ∃! solution, HBDFTrajectory phi grad gamma t0 x0 u0 solution := by
  classical
  let D : ℝ := 1 / ((L : ℝ) + 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDp : (0 : ℝ) < (L : ℝ) + 2 := by positivity
  have hD1 : D ≤ 1 := by
    dsimp [D]
    apply (div_le_iff₀ hDp).2
    linarith only [L.2]
  have hcontract : (L : ℝ) * D ^ 2 < 1 := by
    calc
      (L : ℝ) * D ^ 2 ≤ (L : ℝ) * D :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hD, hD1, mul_nonneg hD.le (sub_nonneg.mpr hD1)]) L.2
      _ < 1 := by
        change (L : ℝ) * (1 / ((L : ℝ) + 2)) < 1
        rw [mul_one_div]
        exact (div_lt_one hDp).2 (lt_add_of_pos_right _ (by norm_num))
  let B (n : ℕ) := t0 + (n : ℝ) * D
  have hB0 (n : ℕ) : t0 ≤ B n := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hD.le)
  have hBmono : Monotone B := by
    intro m n h
    have hcast : (m : Real) <= (n : Real) := by exact_mod_cast h
    exact add_le_add_right (mul_le_mul_of_nonneg_right hcast hD.le) t0
  choose x v hx0 hv0 hsol using hbdf_exists_on_long_intervals phi grad gamma x0 u0 L
    hgrad hphi hphi_cont t0 D hD hgamma hgInt hcontract
  have hcompat {m n : ℕ} (hmn : m ≤ n) (t : ℝ) (ht : t ∈ Icc t0 (B m)) :
      x m t = x n t ∧ v m t = v n t :=
    hbdf_on_agree L hgrad t0 (B m) (B n) (hB0 m) (hBmono hmn) hgamma
      ((hx0 m).trans (hx0 n).symm) ((hv0 m).trans (hv0 n).symm) (hsol m) (hsol n) t ht
  have hcover (t : ℝ) : ∃ n, t < B n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - t0) / D)
    have h := (div_lt_iff₀ hD).1 hn
    exact ⟨n, by dsimp [B]; linarith⟩
  let N (t : ℝ) := (hcover t).choose
  have hN (t : ℝ) : t < B (N t) := (hcover t).choose_spec
  let X (t : ℝ) := if t < t0 then x0 else x (N t) t
  let U (t : ℝ) := if t < t0 then u0 else v (N t) t
  have hlocal (n : ℕ) (t : ℝ) (ht : t ∈ Icc t0 (B n)) :
      X t = x n t ∧ U t = v n t := by
    have h := le_total (N t) n
    have hc : x (N t) t = x n t ∧ v (N t) t = v n t := by
      rcases h with h | h
      · exact hcompat h t ⟨ht.1, (hN t).le⟩
      · obtain ⟨h1, h2⟩ := hcompat h t ht
        exact ⟨h1.symm, h2.symm⟩
    simpa only [X, U, if_neg (not_lt_of_ge ht.1)] using hc
  have hX0 : X t0 = x0 := by simp [X, hx0]
  have hU0 : U t0 = u0 := by simp [U, hv0]
  have huAC (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval X a b ∧ AbsolutelyContinuousOnInterval U a b := by
    obtain ⟨n, hn⟩ := hcover b
    have hC : ContinuousOn (v n) (Icc t0 (B n)) :=
      uIcc_of_le (hB0 n) ▸ (hsol n).1.continuousOn
    have hxa := hbdf_integrated_position_lipschitz (hB0 n) hC (hsol n).2.1
    have hsub : uIcc a b ⊆ uIcc t0 (B n) := by
      rw [uIcc_of_le hab, uIcc_of_le (hB0 n)]
      exact Icc_subset_Icc ha hn.le
    have hlocal' (t : ℝ) (ht : t ∈ uIcc a b) := hlocal n t (uIcc_of_le (hB0 n) ▸ hsub ht)
    exact ⟨hbdf_ac_congr (hxa.mono hsub) (fun t ht => (hlocal' t ht).1),
      hbdf_ac_congr ((hsol n).1.mono hsub) (fun t ht => (hlocal' t ht).2)⟩
  have hxI (t : ℝ) (ht : t0 ≤ t) : X t = x0 + ∫ s in t0..t, U s := by
    let n := N t
    have htn : t ∈ Icc t0 (B n) := ⟨ht, (hN t).le⟩
    rw [(hlocal n t htn).1, (hsol n).2.1 t htn, hx0 n]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    exact (hlocal n s ⟨hs.1, hs.2.trans htn.2⟩).2.symm
  have hae (n : ℕ) := (ae_restrict_iff' measurableSet_Icc).1 (hsol n).2.2
  have haE : ∀ᵐ t ∂volume.restrict (Ici t0), ∃ a : H,
      HasDerivAt X (U t) t ∧ HasDerivAt U a t ∧
      -(a + gamma t • U t + grad (X t)) ∈ subdifferential (fun z => (phi z : EReal)) (U t) := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [ae_all_iff.2 hae, (volume : Measure ℝ).ae_ne t0] with t htn ht_ne ht0
    let n := N t
    have ht' : t ∈ Ioo t0 (B n) := ⟨lt_of_le_of_ne ht0 (Ne.symm ht_ne), hN t⟩
    obtain ⟨a, hdx, hdv, hsub⟩ := htn n (Ioo_subset_Icc_self ht')
    have ex : X =ᶠ[nhds t] x n := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact (hlocal n s (Ioo_subset_Icc_self hs)).1
    have ev : U =ᶠ[nhds t] v n := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact (hlocal n s (Ioo_subset_Icc_self hs)).2
    obtain ⟨hX, hU⟩ := hlocal n t (Ioo_subset_Icc_self ht')
    exact ⟨a, by rw [hU]; exact hdx.congr_of_eventuallyEq ex,
      hdv.congr_of_eventuallyEq ev, by simpa only [hX, hU] using hsub⟩
  have ho (t : ℝ) (ht : t < t0) : X t = x0 ∧ U t = u0 := by simp [X, U, ht]
  refine ⟨(X, U), ⟨hX0, hU0, huAC, hxI, ho, haE⟩, ?_⟩
  rintro ⟨Y, V⟩ ⟨hY0, hV0, hVAC, hYI, hVo, hVaE⟩
  have hEq (t : ℝ) : Y t = X t ∧ V t = U t := by
    by_cases ht : t < t0
    · exact ⟨((hVo t ht).1).trans (ho t ht).1.symm, ((hVo t ht).2).trans (ho t ht).2.symm⟩
    · have hle := le_of_not_gt ht
      have hre : Icc t0 t ⊆ Ici t0 := fun _ r => r.1
      exact hbdf_strong_uniqueness_on_interval phi grad gamma L hgrad t0 t hle hgamma Y X V U
        (hY0.trans hX0.symm) (hV0.trans hU0.symm)
        (hVAC t0 t le_rfl hle).1 (huAC t0 t le_rfl hle).1
        (hVAC t0 t le_rfl hle).2 (huAC t0 t le_rfl hle).2
        (ae_restrict_of_ae_restrict_of_subset hre hVaE)
        (ae_restrict_of_ae_restrict_of_subset hre haE)
  exact Prod.ext (funext fun t => (hEq t).1) (funext fun t => (hEq t).2)

private theorem subgradient_norm_bound_near_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {φ : H → ℝ}
    (hφ : ContinuousAt φ 0) (hφ0 : φ 0 = 0) (hφnonneg : ∀ v, 0 ≤ φ v) :
    ∃ r > 0, ∃ B ≥ 0, ∀ v p, ‖v‖ < r →
      p ∈ subdifferential (fun z => (φ z : EReal)) v → ‖p‖ ≤ B := by
  obtain ⟨r, hr, hrφ⟩ := Metric.continuousAt_iff.mp hφ 1 zero_lt_one
  refine ⟨r / 2, half_pos hr, (r / 2)⁻¹, inv_nonneg.mpr (half_pos hr).le, ?_⟩
  intro v p hv hp
  by_cases hzero : p = 0
  · simpa [hzero] using inv_nonneg.mpr (half_pos hr).le
  have hp0 := norm_pos_iff.mpr hzero
  let u : H := (r / 2 / ‖p‖) • p
  have hu : ‖u‖ = r / 2 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hr).le (norm_nonneg _)),
      div_mul_cancel₀ _ hp0.ne']
  have hnear : dist (v + u) (0 : H) < r := by
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans_lt (by linarith [hu])
  have hsmall := hrφ hnear
  rw [hφ0, Real.dist_eq, sub_zero] at hsmall
  have hsmall' := (abs_lt.mp hsmall).2
  have hb := hp (v + u)
  change (⟪v + u - v, p⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ (v + u) : EReal) at hb
  rw [show v + u - v = u by abel, ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
  have hin : ⟪u, p⟫_ℝ = (r / 2) * ‖p‖ := by
    dsimp [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hp0.ne']
  rw [hin] at hb
  rw [← one_div]
  apply (le_div_iff₀ (half_pos hr)).mpr
  nlinarith [hφnonneg v]


private theorem hbdf_lipschitz_of_ac {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {u : ℝ → X} {f : X → Y} {a b : ℝ} {K : ℝ≥0}
    (hu : AbsolutelyContinuousOnInterval u a b) (hf : LipschitzWith K f) :
    AbsolutelyContinuousOnInterval (fun t => f (u t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hu ⊢
  intro ε hε
  have hK : 0 < (K : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := hu (ε / ((K : ℝ) + 1)) (div_pos hε hK)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  have hb := hsmall E hE hlen
  have hsum : (∑ i ∈ Finset.range E.1, dist (f (u (E.2 i).1)) (f (u (E.2 i).2))) ≤
      ((K : ℝ) + 1) * ∑ i ∈ Finset.range E.1, dist (u (E.2 i).1) (u (E.2 i).2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hf.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg))
  exact hsum.trans_lt (by linarith only [(lt_div_iff₀ hK).1 hb])

private theorem hbdf_ac_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : ℝ → H} {a b : ℝ} (h : AbsolutelyContinuousOnInterval v a b) (y : H) :
    AbsolutelyContinuousOnInterval (fun s => ⟪v s, y⟫_ℝ) a b := by
  apply hbdf_lipschitz_of_ac h (K := ‖y‖₊) (f := fun z : H => ⟪z, y⟫_ℝ)
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [Real.dist_eq, dist_eq_norm, ← inner_sub_left, coe_nnnorm]
  simpa [Real.norm_eq_abs, mul_comm] using norm_inner_le_norm (𝕜 := ℝ) (z - w) y

/-- Bounded damping allows one to identify the limit as an equilibrium via
the scalar velocity projection. -/
private theorem hbdf_ae_equilibrium {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (grad : H → H) (γ : ℝ → ℝ) (x v : ℝ → H) (t0 : ℝ) (xInf : H)
    (hDF : HasDryFriction φ) (hgrad : Continuous grad)
    (hx : Tendsto x atTop (nhds xInf)) (hv : Tendsto v atTop (nhds 0))
    (hbound : ∃ C ≥ 0, ∀ t ≥ t0, |γ t| ≤ C)
    (hAC : ∀ s t, t0 ≤ s → s ≤ t → AbsolutelyContinuousOnInterval v s t)
    (hdyn : ∀ᵐ t ∂volume.restrict (Ici t0), ∃ a p : H,
      HasDerivAt v a t ∧ p ∈ subdifferential (fun z => (φ z : EReal)) (v t) ∧
      a + γ t • v t + p + grad (x t) = 0) :
    -grad xInf ∈ subdifferential (fun z => (φ z : EReal)) 0 := by
  obtain ⟨C, hC, hbound⟩ := hbound
  obtain ⟨r, hr, B, hB, hsub⟩ := subgradient_norm_bound_near_zero
    hDF.continuous.continuousAt hDF.value_at_zero hDF.minimum_at_zero
  have hγv : Tendsto (fun t => γ t • v t) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hv.norm.const_mul C)
    filter_upwards [eventually_ge_atTop t0] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
  have hgn : Tendsto (fun t => grad (x t)) atTop (nhds (grad xInf)) :=
    hgrad.continuousAt.tendsto.comp hx
  intro y
  change (⟪y - 0, -grad xInf⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ y : EReal)
  rw [sub_zero, hDF.value_at_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, add_zero,
    inner_neg_right, real_inner_comm (grad xInf) y]
  by_contra! hbad
  let c := (-⟪grad xInf, y⟫_ℝ - φ y) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hbad)
  let w (t : ℝ) := -⟪γ t • v t + grad (x t), y⟫_ℝ - φ y - B * ‖v t‖
  have hw : Tendsto w atTop (nhds (-⟪grad xInf, y⟫_ℝ - φ y)) := by
    simpa [w] using
      ((((hγv.add hgn).inner (tendsto_const_nhds (x := y))).neg.sub
        (tendsto_const_nhds (x := φ y))).sub (hv.norm.const_mul B))
  have hspeed : ∀ᶠ t in atTop, ‖v t‖ < r := by
    have ht : Tendsto (fun t => ‖v t‖) atTop (nhds 0) := by simpa using hv.norm
    exact ht.eventually (eventually_lt_nhds hr)
  have hw' := hw.eventually (eventually_gt_nhds (show c < -⟪grad xInf, y⟫_ℝ - φ y by
    dsimp [c]; linarith))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hspeed.and hw')
  let T := max t0 S
  have ht0T : t0 ≤ T := le_max_left _ _
  let q (t : ℝ) := ⟪v t, y⟫_ℝ - c * t
  have hlower : ∀ᵐ t ∂volume.restrict (Ici T), 0 ≤ deriv q t := by
    have hdyn' := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht0T) hdyn
    filter_upwards [ae_restrict_mem measurableSet_Ici, hdyn'] with t ht hdt
    obtain ⟨a, p, hvd, hp, heq⟩ := hdt
    obtain ⟨hs, hw_t⟩ := hS t ((le_max_right t0 S).trans ht)
    have hpB := hsub (v t) p hs hp
    have hpy := hp y
    change (⟪y - v t, p⟫_ℝ : EReal) + (φ (v t) : EReal) ≤ (φ y : EReal) at hpy
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, real_inner_comm p y] at hpy
    have hvp := (real_inner_le_norm (v t) p).trans
      (mul_le_mul_of_nonneg_left hpB (norm_nonneg _))
    have heq' := congrArg (fun z => ⟪z, y⟫_ℝ) heq
    simp only [inner_add_left, inner_zero_left] at heq'
    dsimp [w] at hw_t
    rw [inner_add_left] at hw_t
    have ha : c ≤ ⟪a, y⟫_ℝ := by
      linarith [hDF.minimum_at_zero (v t), mul_comm B ‖v t‖]
    have hderiv := (hvd.inner ℝ (hasDerivAt_const t y)).sub ((hasDerivAt_id t).const_mul c)
    rw [show deriv q t = ⟪a, y⟫_ℝ - c by simpa [q] using hderiv.deriv]
    exact sub_nonneg.mpr ha
  have hq (t : ℝ) (ht : T ≤ t) : q T ≤ q t := by
    have hlin : AbsolutelyContinuousOnInterval (fun s => c * s) T t :=
      ((contDiff_const.mul contDiff_id).contDiffOn : ContDiffOn ℝ 1 (fun s => c * s) (uIcc T t)).absolutelyContinuousOnInterval
    have hqAC : AbsolutelyContinuousOnInterval q T t :=
      (hbdf_ac_projection (hAC T t ht0T ht) y).sub hlin
    have hnonneg : ∀ᵐ s ∂volume.restrict (Icc T t), 0 ≤ deriv q s :=
      ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hlower
    have hint := intervalIntegral.integral_nonneg_of_ae_restrict ht hnonneg
    rw [hqAC.integral_deriv_eq_sub] at hint
    exact sub_nonneg.mp hint
  have hval : Tendsto (fun t => ⟪v t, y⟫_ℝ) atTop (nhds 0) := by
    simpa using hv.inner (tendsto_const_nhds (x := y))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hval.eventually (eventually_lt_nhds zero_lt_one))
  let t := max (max T R) ((1 - q T) / c + 1)
  have hTt : T ≤ t := (le_max_left T R).trans (le_max_left _ _)
  have hRt : R ≤ t := (le_max_right T R).trans (le_max_left _ _)
  have hm := hq t hTt
  have hlarge : (1 - q T) / c < t := by
    exact (lt_add_one _).trans_le (le_max_right _ _)
  have hlarge' := (div_lt_iff₀ hc).mp hlarge
  change q T ≤ ⟪v t, y⟫_ℝ - c * t at hm
  linarith [hR t hRt]

open Set

/-- A nonnegative continuous speed whose derivative is at most `-c` whenever
it is positive vanishes on a tail. -/
private theorem hbdf_ae_eventual_zero_speed
    (u : ℝ → ℝ) (T c : ℝ) (hc : 0 < c) (hu : Continuous u)
    (hn : ∀ t, 0 ≤ u t)
    (hac : ∀ a b, T ≤ a → a ≤ b → AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ t ∂volume.restrict (Ici T), 0 < u t → ∃ d ≤ -c, HasDerivAt u d t) :
    ∀ t ≥ T + u T / c + 1, u t = 0 := by
  have decay (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b)
       (hpos : ∀ t ∈ Ioo a b, 0 < u t) : u b ≤ u a - c * (b - a) := by
    let q (t : ℝ) := u t + c * t
    have hlin : AbsolutelyContinuousOnInterval (fun s => c * s) a b :=
      ((contDiff_const.mul contDiff_id).contDiffOn : ContDiffOn ℝ 1 (fun s => c * s) (uIcc a b)).absolutelyContinuousOnInterval
    have hacq : AbsolutelyContinuousOnInterval q a b := (hac a b ha hab).add hlin
    have hDin : Icc a b ⊆ Ici T := fun _ ht => ha.trans ht.1
    have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ -deriv q t := by
      have hdl := ae_restrict_of_ae_restrict_of_subset hDin hd
      have hna := ae_restrict_of_ae_restrict_of_subset (subset_univ (Icc a b))
        (by simpa using (volume : Measure ℝ).ae_ne a)
      have hnb := ae_restrict_of_ae_restrict_of_subset (subset_univ (Icc a b))
        (by simpa using (volume : Measure ℝ).ae_ne b)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hdl, hna, hnb] with t ht he hta htb
      obtain ⟨d, hdc, hd'⟩ := he (hpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩)
      rw [show deriv q t = d + c by simpa [q] using
        (hd'.add ((hasDerivAt_id t).const_mul c)).deriv]
      linarith
    have h := intervalIntegral.integral_nonneg_of_ae_restrict hab hderiv
    rw [intervalIntegral.integral_neg, hacq.integral_deriv_eq_sub] at h
    dsimp [q] at h
    linarith
  intro t ht
  have hquant : 0 ≤ u T / c := div_nonneg (hn T) hc.le
  have hTt : T ≤ t := by linarith
  by_contra! ht0
  have htpos := lt_of_le_of_ne (hn t) (Ne.symm ht0)
  by_cases he : ∃ s ∈ Ioo T t, u s = 0
  · obtain ⟨s, hs, hsz⟩ := he
    let Z := Icc T t ∩ u ⁻¹' {0}
    have hZ : IsCompact Z := isCompact_Icc.inter_right (isClosed_singleton.preimage hu)
    obtain ⟨m, hm, hmax⟩ := hZ.exists_isGreatest ⟨s, ⟨hs.1.le, hs.2.le⟩, hsz⟩
    rcases hm with ⟨hmT, hm0⟩
    have hm0' : u m = 0 := hm0
    have hmt := hmT.2
    have hmt' : m < t := lt_of_le_of_ne hmt (by rintro rfl; exact ht0 hm0')
    have hgood (z : ℝ) (hz : z ∈ Ioo m t) : 0 < u z := by
      refine lt_of_le_of_ne (hn z) ?_
      intro h
      have hmem : z ∈ Z := ⟨⟨hmT.1.trans hz.1.le, hz.2.le⟩, h.symm⟩
      exact hz.1.not_ge (hmax hmem)
    have h := decay m t hmT.1 hmt hgood
    rw [hm0'] at h
    linarith [mul_pos hc (sub_pos.mpr hmt')]
  · have hgood (z : ℝ) (hz : z ∈ Ioo T t) : 0 < u z := by
      refine lt_of_le_of_ne (hn z) ?_
      intro h
      exact he ⟨z, hz, h.symm⟩
    have h := decay T t le_rfl hTt hgood
    have hgap : u T / c < t - T := by linarith
    exact (not_lt_of_ge (hn t)) (by linarith [(div_lt_iff₀ hc).mp hgap])

open Filter MeasureTheory
open scoped Topology

/-- If a nonnegative speed has finite integral and its square has a finite limit,
its speed tends to zero. -/
private theorem speed_tendsto_zero_of_integrable_and_sq_tendsto (u : ℝ → ℝ)
    (T L : ℝ) (hu : ∀ t, 0 ≤ u t) (hi : IntegrableOn u (Set.Ici T))
    (hL : Tendsto (fun t => (u t)^2) atTop (nhds L)) :
    Tendsto u atTop (nhds 0) := by
  have hh : Tendsto u atTop (nhds (Real.sqrt L)) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hL
    simpa only [Function.comp_def, Real.sqrt_sq (hu _)] using h
  have hs : Real.sqrt L = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (Real.sqrt_nonneg L) (Ne.symm hne)
    let c := Real.sqrt L / 2
    have hc : 0 < c := half_pos hpos
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hh.eventually
      (eventually_gt_nhds (show c < Real.sqrt L by dsimp [c]; linarith)))
    let S := max R T
    have hi' : IntegrableOn u (Set.Ici S) := hi.mono_set (Set.Ici_subset_Ici.mpr (le_max_right _ _))
    have hconst : IntegrableOn (fun _ : ℝ => c) (Set.Ici S) := by
      apply hi'.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact (Real.norm_of_nonneg hc.le).le.trans (hR t ((le_max_left R T).trans ht)).le
    have hf := (integrable_const_iff_isFiniteMeasure hc.ne').mp hconst
    have hz := hf.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ici] at hz
    exact (not_lt_of_ge le_rfl) hz
  simpa [hs] using hh


/-- A ball of dry-friction subgradients at zero gives a strict speed decrease
when the negative forcing is close to the center of that ball. -/
private theorem hbdf_speed_derivative_of_interior_margin {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (v : ℝ → H) (t γ r : ℝ) (a p g center : H)
    (hγ : 0 ≤ γ) (hr : 0 < r)
    (hball : Metric.ball center r ⊆ subdifferential (fun z => (φ z : EReal)) 0)
    (hg : ‖g + center‖ ≤ r / 4)
    (hv : v t ≠ 0) (hdv : HasDerivAt v a t)
    (hp : p ∈ subdifferential (fun z => (φ z : EReal)) (v t))
    (heq : a + γ • v t + p + g = 0) :
    ∃ d ≤ -(r / 4), HasDerivAt (fun s => ‖v s‖) d t := by
  have hn : 0 < ‖v t‖ := norm_pos_iff.mpr hv
  let q := center + ((r / 2) / ‖v t‖) • v t
  have hdist : dist q center = r / 2 := by
    rw [dist_eq_norm]
    dsimp [q]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (half_pos hr) hn), div_mul_cancel₀ _ hn.ne']
  have hq := hball (Metric.mem_ball.mpr (hdist.trans_lt (half_lt_self hr)))
  have hm := isMonotone_subdifferential _ (isProper_coe_real φ) p hp q hq
  have hqInner : ⟪q, v t⟫_ℝ = ⟪center, v t⟫_ℝ + (r / 2) * ‖v t‖ := by
    dsimp [q]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    congr 1
    field_simp [hn.ne']
  rw [sub_zero, inner_sub_left, hqInner] at hm
  have hgInner : -⟪g + center, v t⟫_ℝ ≤ (r / 4) * ‖v t‖ := by
    have h := real_inner_le_norm (-(g + center)) (v t)
    rw [inner_neg_left, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right hg hn.le)
  rw [inner_add_left] at hgInner
  have hdiss := congrArg (fun z => ⟪z, v t⟫_ℝ) heq
  simp only [inner_add_left, inner_zero_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hdiss
  have hd : ⟪a, v t⟫_ℝ / ‖v t‖ ≤ -(r / 4) := by
    apply (div_le_iff₀ hn).mpr
    linarith only [hm, hgInner, hdiss, mul_nonneg hγ (sq_nonneg ‖v t‖)]
  refine ⟨_, hd, ?_⟩
  have hsq : 0 < ‖v t‖ ^ 2 := pow_pos hn 2
  have h := (Real.hasDerivAt_sqrt hsq.ne').comp t hdv.norm_sq
  rw [Real.sqrt_sq hn.le, real_inner_comm] at h
  convert h using 1
  · funext s
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · field_simp [hn.ne']


/- The interior dry-friction condition gives a uniform linear lower bound. -/
/-- Integrating the linear energy dissipation estimate on a finite interval. -/
private theorem hbdf_energy_integral_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (E : ℝ → ℝ) (v : ℝ → H) (t0 r T : ℝ)
    (hT : t0 ≤ T) (hv : Continuous v)
    (hAC : AbsolutelyContinuousOnInterval E t0 T)
    (hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0),
      deriv E t + r * ‖v t‖ ≤ 0) :
    E T + r * ∫ t in t0..T, ‖v t‖ ≤ E t0 := by
  have hderiv : IntervalIntegrable (deriv E) MeasureTheory.volume t0 T :=
    hAC.intervalIntegrable_deriv
  have hnorm : IntervalIntegrable (fun t => -r * ‖v t‖) MeasureTheory.volume t0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ici] at hae
  have hpoint : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc t0 T)),
      deriv E t ≤ -r * ‖v t‖ := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae] with t ht htIcc
    have ht0 : t0 ≤ t := htIcc.1
    linarith [ht ht0]
  have hint : (∫ t in t0..T, deriv E t) ≤ ∫ t in t0..T, -r * ‖v t‖ :=
    intervalIntegral.integral_mono_ae_restrict hT hderiv hnorm hpoint
  have hftc : (∫ t in t0..T, deriv E t) = E T - E t0 :=
    hAC.integral_deriv_eq_sub
  have hmul : (∫ t in t0..T, -r * ‖v t‖) = -r * ∫ t in t0..T, ‖v t‖ := by
    rw [intervalIntegral.integral_const_mul]
  rw [hftc, hmul] at hint
  linarith

/-- A nonnegative continuous function with uniformly bounded initial interval
integrals is integrable on the corresponding ray. -/
private theorem integrableOn_Ici_of_compact_integral_bound
    {a : ℝ} {g : ℝ → ℝ} (hcont : ∀ T, a ≤ T → ContinuousOn g (Set.Icc a T))
    (hnonneg : ∀ t, a ≤ t → 0 ≤ g t) (C : ℝ)
    (hbound : ∀ T, a ≤ T → (∫ t in a..T, g t) ≤ C) :
    MeasureTheory.IntegrableOn g (Set.Ici a) := by
  let S : ℕ → Set ℝ := fun n => Set.Icc a (a + n)
  have hcover : MeasureTheory.AECover (MeasureTheory.volume.restrict (Set.Ici a))
      Filter.atTop S := by
    refine ⟨?_, fun n => measurableSet_Icc⟩
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (t - a)
    refine Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩
    constructor
    · exact ht
    · have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have hgi : ∀ n, MeasureTheory.IntegrableOn g (S n)
      (MeasureTheory.volume.restrict (Set.Ici a)) := by
    intro n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hcompact : MeasureTheory.IntegrableOn g (Set.Icc a (a + n)) MeasureTheory.volume :=
      (hcont (a + n) hna).integrableOn_Icc
    apply hcompact.mono_measure
    exact MeasureTheory.Measure.restrict_le_self
  have hnn : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici a)), 0 ≤ g t :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici hnonneg
  have hbounded : ∀ᶠ n : ℕ in Filter.atTop,
      (∫ t in S n, g t ∂(MeasureTheory.volume.restrict (Set.Ici a))) ≤ C := by
    filter_upwards with n
    have hna : a ≤ a + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
    have hS : MeasurableSet (S n) := by
      dsimp [S]
      exact measurableSet_Icc
    rw [MeasureTheory.Measure.restrict_restrict hS,
      Set.inter_eq_left.mpr Set.Icc_subset_Ici_self,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hna]
    exact hbound (a + n) hna
  exact hcover.integrable_of_integral_bounded_of_nonneg_ae C hgi hnn hbounded

  /- The monotonicity of the real-valued convex subdifferential is supplied canonically by
  Foundation as `isMonotone_subdifferential` (with properness automatic via
  `isProper_coe_real`). -/

/-- The graph of the real-valued convex subdifferential is closed for strong
convergent sequences when the potential is continuous. -/
private theorem hbdf_ae_stabilization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (phi f : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ) (x velocity : ℝ → H)
    (t0 : ℝ) (hDF : HasDryFriction phi) (hgrad : ∀ z, HasGradientAt f (grad z) z)
    (hLip : ∃ L, ∃ hL : 0 ≤ L, LipschitzWith ⟨L, hL⟩ grad)
    (hgamma_nonneg : ∀ t ≥ t0, 0 ≤ gamma t)
    (h_lower : ∃ m : ℝ, ∀ z : H, m ≤ f z)
    (hv_cont : Continuous velocity)
    (hv_ac : ∀ a b, t0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval velocity a b)
    (hx_int : ∀ t ≥ t0, x t = x t0 + ∫ s in t0..t, velocity s)
    (hhbdf : ∀ᵐ t ∂volume.restrict (Ici t0), ∃ a : H,
      HasDerivAt x (velocity t) t ∧ HasDerivAt velocity a t ∧
      -(a + gamma t • velocity t + grad (x t)) ∈
        subdifferential (fun z => (phi z : EReal)) (velocity t))
    (henergy_ac : ∀ T ≥ t0,
      AbsolutelyContinuousOnInterval
        (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) t0 T)
    : ∃ xInf, MeasureTheory.IntegrableOn (fun t => ‖velocity t‖) (Set.Ici t0) ∧
      Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      ((∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ t0, |gamma t| ≤ M) →
        -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 ∧
        (-grad xInf ∉ frontier (subdifferential (fun x => (phi x : EReal)) 0) →
          ∃ t1 ≥ t0, ∀ t ≥ t1, x t = xInf)) := by
  obtain ⟨L, hL, hLipschitz⟩ := hLip
  rcases hbdf_dry_friction_linear_lower_bound hDF with ⟨r, hr, hcoercive⟩
  have hdynamics : ∀ᵐ t ∂volume.restrict (Ici t0), ∃ a p : H,
      HasDerivAt velocity a t ∧ p ∈ subdifferential (fun z => (phi z : EReal)) (velocity t) ∧
      a + gamma t • velocity t + p + grad (x t) = 0 := by
    filter_upwards [hhbdf] with t ht
    obtain ⟨a, _, hv, hp⟩ := ht
    exact ⟨a, _, hv, hp, by abel⟩
  have henergy := hbdf_energy_dissipation_ae phi f grad gamma x velocity t0 hgrad
    hDF.value_at_zero hhbdf
  have hlinear := hbdf_energy_linear_dissipation_ae phi f gamma x velocity t0 r
    hgamma_nonneg hcoercive henergy
  have hfinite : ∀ T ≥ t0,
      ((1 / 2 : ℝ) * ‖velocity T‖ ^ 2 + f (x T)) +
        r * ∫ t in t0..T, ‖velocity t‖ ≤
          (1 / 2 : ℝ) * ‖velocity t0‖ ^ 2 + f (x t0) := by
    intro T hT
    exact hbdf_energy_integral_bound
      (fun s => (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)) velocity t0 r T hT hv_cont
      (henergy_ac T hT) hlinear
  rcases h_lower with ⟨m, hm⟩
  have hvelocity_int : MeasureTheory.IntegrableOn (fun t => ‖velocity t‖) (Set.Ici t0) := by
    apply integrableOn_Ici_of_compact_integral_bound
      (fun T _ => hv_cont.norm.continuousOn) (fun _ _ => norm_nonneg _) ((
        (1 / 2 : ℝ) * ‖velocity t0‖ ^ 2 + f (x t0) - m) / r)
    intro T hT
    apply (le_div_iff₀ hr).mpr
    have hE : m ≤ (1 / 2 : ℝ) * ‖velocity T‖ ^ 2 + f (x T) := by
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖velocity T‖ ^ 2 := by positivity
      linarith [hm (x T)]
    nlinarith [hfinite T hT]
  have hvelocity_int_vec : MeasureTheory.IntegrableOn velocity (Set.Ici t0) := by
    change MeasureTheory.Integrable velocity (MeasureTheory.volume.restrict (Set.Ici t0))
    apply (MeasureTheory.integrable_norm_iff hv_cont.aestronglyMeasurable).mp
    exact hvelocity_int
  have hvelocity_int_Ioi : MeasureTheory.IntegrableOn velocity (Set.Ioi t0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hvelocity_int_vec
  let xInf := x t0 + ∫ s in Ioi t0, velocity s
  have hx_tendsto : Tendsto x atTop (nhds xInf) := by
    have h := (intervalIntegral_tendsto_integral_Ioi t0 hvelocity_int_Ioi tendsto_id).const_add (x t0)
    apply h.congr'
    filter_upwards [eventually_ge_atTop t0] with t ht
    exact (hx_int t ht).symm
  let E (s : ℝ) := (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 + f (x s)
  have hEbdd (s : ℝ) : m ≤ E s := by
    dsimp [E]
    have hpositive : 0 ≤ (1 / 2 : ℝ) * ‖velocity s‖ ^ 2 := by positivity
    linarith only [hm (x s), hpositive]
  have hAnti : AntitoneOn E (Set.Ici t0) := by
    intro s hs t _ hst
    have hAC : AbsolutelyContinuousOnInterval E s t := by
      refine (henergy_ac t (hs.trans hst)).mono ?_
      rw [uIcc_of_le hst, uIcc_of_le (hs.trans hst)]
      exact Icc_subset_Icc_left hs
    have hlocal := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hs) hlinear
    have hbnd := hbdf_energy_integral_bound E velocity s r t hst hv_cont hAC hlocal
    have hint : 0 ≤ ∫ a in s..t, ‖velocity a‖ :=
      intervalIntegral.integral_nonneg hst (fun a _ => norm_nonneg _)
    exact le_trans (le_add_of_nonneg_right (mul_nonneg hr.le hint)) hbnd
  let Eext (s : ℝ) := E (max t0 s)
  have hAnti' : Antitone Eext := by
    intro s t hst
    exact hAnti (show max t0 s ∈ Set.Ici t0 from Set.mem_Ici.mpr (le_max_left t0 s))
      (show max t0 t ∈ Set.Ici t0 from Set.mem_Ici.mpr (le_max_left t0 t)) (max_le_max_left _ hst)
  have hEbdd' : BddBelow (Set.range Eext) := ⟨m, by
    rintro _ ⟨s, rfl⟩
    exact hEbdd _⟩
  let Einf := ⨅ s, Eext s
  have hElim : Tendsto E atTop (nhds Einf) := by
    apply (tendsto_atTop_ciInf hAnti' hEbdd').congr'
    filter_upwards [eventually_ge_atTop t0] with s hs
    exact congrArg E (max_eq_right hs)
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    (hgrad z).continuousAt
  have hfLim := hfc.continuousAt.tendsto.comp hx_tendsto
  have hSqLim : Tendsto (fun s => ‖velocity s‖ ^ 2) atTop (nhds (2 * (Einf - f xInf))) := by
    have h := (hElim.sub hfLim).const_mul 2
    refine h.congr' ?_
    filter_upwards with s
    dsimp [E, Function.comp_def]
    ring
  have hspeed : Tendsto (fun s => ‖velocity s‖) atTop (nhds 0) :=
    speed_tendsto_zero_of_integrable_and_sq_tendsto
      (fun s => ‖velocity s‖) t0 _ (fun s => norm_nonneg _) hvelocity_int hSqLim
  have hV := tendsto_zero_iff_norm_tendsto_zero.mpr hspeed
  refine ⟨xInf, hvelocity_int, hx_tendsto, ?_⟩
  intro hgamma_bounded
  have hEq := hbdf_ae_equilibrium phi grad gamma x velocity
    t0 xInf hDF hLipschitz.continuous hx_tendsto hV hgamma_bounded hv_ac hdynamics
  refine ⟨hEq, ?_⟩
  intro hfront
  let S := subdifferential (fun z => (phi z : EReal)) (0 : H)
  have hi : -grad xInf ∈ interior S := by
    by_contra hnot
    exact hfront ⟨subset_closure hEq, hnot⟩
  rw [mem_interior_iff_mem_nhds] at hi
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hi
  have hGradSmall : ∀ᶠ s in atTop, ‖grad (x s) + -grad xInf‖ < ρ / 4 := by
    have hG : Tendsto (fun s => grad (x s)) atTop (nhds (grad xInf)) :=
      hLipschitz.continuous.continuousAt.tendsto.comp hx_tendsto
    have hG' : Tendsto (fun s => grad (x s) + -grad xInf) atTop (nhds 0) := by
      have h := hG.add_const (-grad xInf)
      rw [add_neg_cancel] at h
      exact h
    have hsmall : ‖(0 : H)‖ < ρ / 4 := by simpa using (show (0 : ℝ) < ρ / 4 by positivity)
    exact hG'.norm.eventually (eventually_lt_nhds hsmall)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hGradSmall
  let T' := max t0 T
  have hT0 : t0 ≤ T' := le_max_left _ _
  have hdae := ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hT0) hdynamics
  have hStop := hbdf_ae_eventual_zero_speed (fun s => ‖velocity s‖) T'
    (ρ / 4) (by positivity) hv_cont.norm (fun s => norm_nonneg _) (by
      intro a b ha hab
      apply hbdf_lipschitz_of_ac (hv_ac a b (hT0.trans ha) hab) (f := fun v : H => ‖v‖) (K := 1)
      refine LipschitzWith.of_dist_le_mul fun v w => ?_
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm v w] using dist_norm_norm_le v w) (by
      filter_upwards [ae_restrict_mem measurableSet_Ici, hdae] with s hs hds hv
      obtain ⟨a, p, hdv, hp, hpdyn⟩ := hds
      exact hbdf_speed_derivative_of_interior_margin phi velocity s (gamma s) ρ
        a p (grad (x s)) (-grad xInf) (hgamma_nonneg s (hT0.trans hs)) hρ hball
        (hT s ((le_max_right t0 T).trans hs)).le (norm_pos_iff.mp hv) hdv hp hpdyn)
  let t1 := T' + ‖velocity T'‖ / (ρ / 4) + 1
  have ht1 : t0 ≤ t1 := by
    have hp : 0 ≤ ‖velocity T'‖ / (ρ / 4) := by positivity
    dsimp [t1]
    linarith only [le_max_left t0 T, hp]
  have hzero : ∀ s ≥ t1, velocity s = 0 := fun s hs => norm_eq_zero.mp (hStop s hs)
  have hconstant : ∀ s ≥ t1, x s = x t1 := by
    intro s hs
    rw [hx_int s (ht1.trans hs), hx_int t1 ht1]
    congr 1
    have ha : IntervalIntegrable velocity volume t0 t1 := hv_cont.intervalIntegrable _ _
    have hb : IntervalIntegrable velocity volume t1 s := hv_cont.intervalIntegrable _ _
    have hz : (∫ t in t1..s, velocity t) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      exact hzero t ((uIcc_of_le hs ▸ ht).1)
    rw [← intervalIntegral.integral_add_adjacent_intervals ha hb, hz, add_zero]
  have hConstLim : Tendsto x atTop (nhds (x t1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t1] with s hs
    exact (hconstant s hs).symm
  exact ⟨t1, ht1, fun s hs => (hconstant s hs).trans (tendsto_nhds_unique hConstLim hx_tendsto)⟩


private theorem hbdf_energy_ac_of_integrated_position {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hgc : Continuous grad)
    (x v : ℝ → H) (a b : ℝ) (hab : a ≤ b) (hvc : Continuous v)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (hx : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, v s) :
    AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + f (x t)) a b := by
  have hnorm : LipschitzWith 1 (fun z : H => ‖z‖) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm z w] using dist_norm_norm_le z w
  have hnAC := hbdf_lipschitz_of_ac hv hnorm
  have hkin : AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2) a b := by
    simpa only [pow_two] using (hnAC.fun_mul hnAC).const_mul (1 / 2 : ℝ)
  let X (t : ℝ) := x a + ∫ s in a..t, v s
  have hX (t : ℝ) : HasDerivAt X (v t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable (μ := volume) a t)
      hvc.aestronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt
    simpa [X] using h.const_add (x a)
  have hd (t : ℝ) :
      HasDerivAt (fun s => f (X s)) (⟪grad (X t), v t⟫_ℝ) t := by
    simpa using ((hgrad (X t)).hasFDerivAt.comp t (hX t).hasFDerivAt).hasDerivAt
  have hXd : Differentiable Real X := fun t => (hX t).differentiableAt
  have hcont : Continuous (fun t => ⟪grad (X t), v t⟫_ℝ) :=
    (hgc.comp hXd.continuous).inner hvc
  have hcd : ContDiff ℝ 1 (fun t => f (X t)) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have heq : deriv (fun t => f (X t)) = fun t => ⟪grad (X t), v t⟫_ℝ :=
      funext fun t => (hd t).deriv
    exact heq.symm ▸ hcont
  have hpot : AbsolutelyContinuousOnInterval (fun t => f (X t)) a b :=
    hcd.contDiffOn.absolutelyContinuousOnInterval
  have hswap : AbsolutelyContinuousOnInterval (fun t => f (x t)) a b := by
    rw [absolutelyContinuousOnInterval_iff] at hpot ⊢
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hpot ε hε
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    convert H E hE hlen using 1
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h1, h2⟩ := hE.1 i hi
    rw [uIcc_of_le hab] at h1 h2
    rw [hx _ h1, hx _ h2]
  exact hkin.add hswap


private theorem hbdf_trajectory_velocity_continuous {H : Type*} [NormedAddCommGroup H]
    {t0 : ℝ} {v : ℝ → H}
    (hv : ∀ T ≥ t0, AbsolutelyContinuousOnInterval v t0 T)
    (hbefore : ∀ t < t0, v t = v t0) : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let T := max (q + 1) (t0 + 1)
  have hq : q < T := (lt_add_one q).trans_le (le_max_left _ _)
  have ht0 : t0 ≤ T := (lt_add_one t0).le.trans (le_max_right _ _)
  have hC : ContinuousOn v (Icc t0 T) := uIcc_of_le ht0 ▸ (hv T ht0).continuousOn
  let V : C(Icc t0 T, H) := ⟨fun t => v t, hC.restrict⟩
  have hEq : v =ᶠ[nhds q] V.IccExtend ht0 := by
    filter_upwards [Iio_mem_nhds hq] with t ht
    change v t = Set.IccExtend ht0 (fun s => v s) t
    by_cases h : t < t0
    · rw [hbefore t h, Set.IccExtend_of_le_left ht0 _ h.le]
    · rw [Set.IccExtend_of_mem ht0 _ ⟨le_of_not_gt h, ht.le⟩]
  exact (V.IccExtend ht0).continuous.continuousAt.congr hEq.symm

/-- Strong existence and uniqueness for locally integrable nonnegative damping.
A lower-bounded objective implies finite length and convergence. Uniformly bounded
damping gives equilibrium at the limit and finite-time stabilization under the
interior condition. -/
theorem hbdf_global_well_posed_and_stabilizes {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (phi f : H → ℝ) (grad : H → H) (gamma : ℝ → ℝ)
    (t0 : ℝ) (hDF : HasDryFriction phi) (hf : ∀ z, HasGradientAt f (grad z) z)
    (hgrad : ∃ L, ∃ hL : 0 ≤ L, LipschitzWith ⟨L, hL⟩ grad)
    (hgamma_nonneg : ∀ t ≥ t0, 0 ≤ gamma t)
    (hgamma : ∀ T > t0, MeasureTheory.IntegrableOn gamma (Set.Icc t0 T))
    (x0 velocity0 : H) :
    (∃! solution : (ℝ → H) × (ℝ → H),
      HBDFStrongSolution phi grad gamma t0 solution.1 solution.2 x0 velocity0) ∧
    (∀ solution : (ℝ → H) × (ℝ → H),
      HBDFStrongSolution phi grad gamma t0 solution.1 solution.2 x0 velocity0 →
      (∃ m : ℝ, ∀ z, m ≤ f z) →
        ∃ xInf, IntegrableOn (fun t => ‖solution.2 t‖) (Ici t0) ∧
          Tendsto solution.1 atTop (nhds xInf) ∧
          ((∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ t0, |gamma t| ≤ M) →
            -grad xInf ∈ subdifferential (fun z => (phi z : EReal)) 0 ∧
            (-grad xInf ∉ frontier (subdifferential (fun z => (phi z : EReal)) 0) →
              ∃ t1 ≥ 0, ∀ t ≥ t1, solution.1 t = xInf))) := by
  obtain ⟨L, hL, hLip⟩ := hgrad
  constructor
  · obtain ⟨⟨x, v⟩, hsol, huniq⟩ := hbdf_global_strong_existence_uniqueness
      phi grad gamma x0 velocity0 ⟨L, hL⟩ hLip hDF.convex hDF.continuous t0 hgamma_nonneg hgamma
    obtain ⟨hx0, hv0, hac, hint, hbefore, hdae⟩ := hsol
    have hxac (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval x a b := (hac a b ha hab).1
    have hvac (a b : ℝ) (ha : t0 ≤ a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval v a b := (hac a b ha hab).2
    have hxC := hbdf_trajectory_velocity_continuous (fun t ht => hxac t0 t le_rfl ht)
      (fun t ht => (hbefore t ht).1.trans hx0.symm)
    have hvC := hbdf_trajectory_velocity_continuous (fun t ht => hvac t0 t le_rfl ht)
      (fun t ht => (hbefore t ht).2.trans hv0.symm)
    refine ⟨(x, v), ⟨hx0, hv0, hxC.continuousOn, hvC.continuousOn, hxac, hvac,
      hint, fun t ht => (hbefore t ht).1, fun t ht => (hbefore t ht).2, hdae⟩, ?_⟩
    intro y hy
    obtain ⟨hy0, hw0, _, _, hyac, hwac, hyint, hybefore, hwbefore, hydyn⟩ := hy
    exact huniq y ⟨hy0, hw0, fun a b ha hab => ⟨hyac a b ha hab, hwac a b ha hab⟩,
      hyint, fun t ht => ⟨hybefore t ht, hwbefore t ht⟩, hydyn⟩
  · rintro ⟨x, v⟩ hsol hf_bdd
    obtain ⟨hx0, hv0, _, _, _, hvac, hint, _, hvbefore, hdae⟩ := hsol
    have hvC := hbdf_trajectory_velocity_continuous (fun t ht => hvac t0 t le_rfl ht)
      (fun t ht => (hvbefore t ht).trans hv0.symm)
    have hx (t : ℝ) (ht : t0 ≤ t) : x t = x t0 + ∫ s in t0..t, v s := by
      change x t0 = x0 at hx0
      rw [hx0]
      exact hint t ht
    have he (T : ℝ) (hT : t0 ≤ T) :=
      hbdf_energy_ac_of_integrated_position f grad hf hLip.continuous x v t0 T hT hvC
        (hvac t0 T le_rfl hT) (fun t ht => hx t ht.1)
    obtain ⟨xInf, hv_int, hx_lim, hlimit⟩ := hbdf_ae_stabilization phi f grad gamma x v t0
      hDF hf ⟨L, hL, hLip⟩
      hgamma_nonneg hf_bdd hvC hvac hx hdae he
    refine ⟨xInf, hv_int, hx_lim, ?_⟩
    intro hgamma_bdd
    obtain ⟨heq, hstop⟩ := hlimit hgamma_bdd
    refine ⟨heq, ?_⟩
    intro hinterior
    obtain ⟨t1, _, hconst⟩ := hstop hinterior
    exact ⟨max t1 0, le_max_right _ _, fun t ht => hconst t ((le_max_left _ _).trans ht)⟩

#print axioms hbdf_global_well_posed_and_stabilizes
