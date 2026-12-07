import Mathlib
import Foundation.Differentiation.MoreauGradient
import Foundation.SetValued.MaximalMonotone
import Foundation.SetValued.Yosida
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2

open ERealFunction SetValuedOperator MeasureTheory Set IsUnifLocDoublingMeasure Filter
open scoped InnerProductSpace NNReal Pointwise Topology

/-- The finite-interval solution predicate used by the cited evolution theorem. -/
private def SubdifferentialSolutionOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H → EReal) (gamma : ℝ → ℝ) (b : ℝ → H)
    (u0 : H) (T : ℝ) (u : ℝ → H) : Prop :=
  u 0 = u0 ∧ ContinuousOn u (Set.Icc 0 T) ∧
    (∀ a c, 0 ≤ a → a ≤ c → c ≤ T → AbsolutelyContinuousOnInterval u a c) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), ∃ du : H,
      HasDerivAt u du t ∧ -(du + gamma t • u t + b t) ∈ subdifferential F (u t))

/-- A Lipschitz forcing term has the finite-interval integrability required by
the implicit-Euler construction. -/
private theorem lipschitz_integrableOn_Icc {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (b : ℝ → H) {K : ℝ} (hK : 0 ≤ K)
    (hLip : LipschitzWith ⟨K, hK⟩ b) (a c : ℝ) :
    MeasureTheory.IntegrableOn b (Set.Icc a c) := by
  exact hLip.continuous.integrableOn_Icc

private theorem evolution_mem_gammaZero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H → ℝ)
    (hconvex : ConvexOn ℝ Set.univ F) (hcont : Continuous F) :
    F.toEReal ∈ Γ₀(H) := by
  have hF : (fun z => (F z : EReal)) ∈ gamma H := by
    refine (mem_gamma_iff _).mpr ⟨?_, ?_⟩
    · intro x y a ha0 ha1
      have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha1
      rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hconvex.2 (Set.mem_univ x) (Set.mem_univ y) ha0 hb (by ring)
    · exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  exact toEReal_mem_gammaZero_of_mem_gamma hF

/-- The Moreau envelope is a differentiable potential for the Yosida field. -/
private theorem evolution_moreau_prox_eq_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → Set.Ioi (⊥ : EReal))
    (hF : F ∈ Γ₀(H))
    (hA : IsMaximalMonotone (subdifferential F)) {r : ℝ}
    (hr : 0 < r) (x : H) :
    Prox[(⟨r, hr⟩ : PosReal), F, hF] x = resolventMap _ hA r hr x := by
  let ρ : PosReal := ⟨r, hr⟩
  let A := subdifferential F
  let p := Prox[ρ, F, hF] x
  have hp₀ : x - p ∈ subdifferential (ρ • F) p :=
    (eq_proximityOperator_iff_sub_mem_subdifferential (smul_mem_gammaZero F hF ρ)
      x p).mp rfl
  rw [subdifferential_posReal_smul_eq_smul F ρ] at hp₀
  have hp₁ : r⁻¹ • (x - p) ∈ A p := by
    change x - p ∈ r • A p at hp₀
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' (A p) (x - p)).mp hp₀
  have hp : p ∈ (r • A).resolvent x :=
    (mem_resolvent_smul_iff A r x p).mpr ⟨r⁻¹ • (x - p), hp₁, by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel⟩
  exact resolvent_unique_of_monotone hA.1 hr hp (resolventMap_mem A hA r hr x)

private theorem evolution_moreau_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → Set.Ioi (⊥ : EReal))
    (hF : F ∈ Γ₀(H))
    (hA : IsMaximalMonotone (subdifferential F)) {r : ℝ}
    (hr : 0 < r) (x : H) :
    HasGradientAt (fun y => (moreauEnvelope F (⟨r, hr⟩ : PosReal) y).toReal)
      (yosidaRegularization _ hA r hr x) x := by
  have h := moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero F ⟨r, hr⟩ hF x
  rwa [evolution_moreau_prox_eq_resolvent F hF hA hr x] at h

private theorem evolution_value_coe {H : Type*} [NormedAddCommGroup H]
    (F : H → Set.Ioi (⊥ : EReal)) {x : H} (hx : x ∈ effectiveDomain F) :
    (((F x : EReal).toReal : ℝ) : EReal) = (F x : EReal) :=
  EReal.coe_toReal (mem_effectiveDomain_iff.mp hx).ne (ne_of_gt (F x).2)

/-- Upper and lower bounds on the Moreau energy from the original potential. -/
private theorem evolution_moreau_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → Set.Ioi (⊥ : EReal))
    (hF : F ∈ Γ₀(H))
    (hA : IsMaximalMonotone (subdifferential F)) {r : ℝ}
    (hr : 0 < r) (x : H) :
    (F (resolventMap _ hA r hr x) : EReal).toReal ≤
      (moreauEnvelope F (⟨r, hr⟩ : PosReal) x).toReal ∧
      (x ∈ effectiveDomain F →
        (moreauEnvelope F (⟨r, hr⟩ : PosReal) x).toReal ≤ (F x : EReal).toReal) := by
  let ρ : PosReal := ⟨r, hr⟩
  let J := resolventMap _ hA r hr x
  have hJ : J ∈ effectiveDomain F :=
    subdifferential_domain_subset_effectiveDomain F hF.2.nonempty
      ⟨_, resolventMap_residual_mem _ hA r hr x⟩
  have hE : moreauEnvelope F ρ x =
      (((F J : EReal).toReal + ‖x - J‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
    rw [moreauEnvelope_eq_proxValue_add_scaled_sqDist_of_mem_gammaZero F ρ hF x,
      evolution_moreau_prox_eq_resolvent F hF hA hr x]
    change (F J : EReal) + _ = _
    rw [EReal.coe_add, evolution_value_coe F hJ]
  have hu : moreauEnvelope F ρ x ≤ (F x : EReal) := by
    rw [moreauEnvelope_apply]
    have h := iInf_le (fun y => (F y : EReal) +
      ((((1 / (2 * (ρ : ℝ))) * ‖x - y‖ ^ 2 : ℝ) : EReal))) x
    simpa using h
  change (F J : EReal).toReal ≤ (moreauEnvelope F ρ x).toReal ∧ _
  rw [hE, EReal.toReal_coe]
  refine ⟨le_add_of_nonneg_right (by positivity), fun hx => ?_⟩
  rwa [hE, ← evolution_value_coe F hx, EReal.coe_le_coe_iff] at hu

/-- The subgradient inequality at two points of the effective domain. -/
private theorem evolution_subgradient_inequality {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H → Set.Ioi (⊥ : EReal)) {x p y : H}
    (hx : x ∈ effectiveDomain F) (hy : y ∈ effectiveDomain F)
    (hp : p ∈ subdifferential F x) :
    (F x : EReal).toReal + ⟪p, y - x⟫_ℝ ≤ (F y : EReal).toReal := by
  have h : (⟪p, y - x⟫_ℝ : EReal) + (F x : EReal) ≤ (F y : EReal) := by
    rw [real_inner_comm]
    exact hp y
  rw [← evolution_value_coe F hx, ← evolution_value_coe F hy,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  simpa only [add_comm (F x : EReal).toReal] using h

/-- A graph point controls the regularized field at the same base point. -/
private theorem evolution_yosida_anchor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) {r : ℝ} (hr : 0 < r) {x v : H} (hv : v ∈ A x) :
    ‖yosidaRegularization A hA r hr x‖ ≤ ‖v‖ := by
  let p := yosidaRegularization A hA r hr x
  have hm := hA.1 p (yosida_selection_mem_original_rem6 A hA r hr x) v hv
  change 0 ≤ ⟪p - v, x - r • p - x⟫_ℝ at hm
  rw [show x - r • p - x = -(r • p) by abel, inner_neg_right, real_inner_smul_right,
    inner_sub_left, real_inner_self_eq_norm_sq] at hm
  have h : ‖p‖ ^ 2 ≤ ⟪v, p⟫_ℝ := by
    by_contra! h
    exact (not_lt_of_ge hm) (neg_neg_of_pos (mul_pos hr (sub_pos.mpr h)))
  rcases (norm_nonneg p).eq_or_lt with hz | hp
  · exact hz.symm.trans_le (norm_nonneg v)
  · exact le_of_mul_le_mul_right (by
      rw [← pow_two]
      exact h.trans (real_inner_le_norm v p)) hp

/-- The squared norm of the difference of two absolutely continuous paths is absolutely
continuous on the same interval. -/
private theorem absolutelyContinuous_norm_sq_sub {H : Type*} [NormedAddCommGroup H]
    {u v : ℝ → H} {a c : ℝ} (hu : AbsolutelyContinuousOnInterval u a c)
    (hv : AbsolutelyContinuousOnInterval v a c) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t - v t‖ ^ 2) a c := by
  have hsub := hu.sub hv
  have hn : AbsolutelyContinuousOnInterval (fun t => ‖u t - v t‖) a c := by
    rw [absolutelyContinuousOnInterval_iff] at hsub ⊢
    intro ε hε
    obtain ⟨δ, hδ, hsum⟩ := hsub ε hε
    refine ⟨δ, hδ, fun E hE hdist => ?_⟩
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) (hsum E hE hdist)
    simpa only [dist_eq_norm] using
      dist_norm_norm_le ((u - v) (E.2 i).1) ((u - v) (E.2 i).2)
  simpa [pow_two] using hn.fun_mul hn

/-- Along an absolutely continuous path, a potential with Lipschitz gradient
is absolutely continuous, with its usual chain rule wherever the path is differentiable. -/
private theorem evolution_gradient_ac {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {E : H → ℝ} {G : H → H}
    {K : ℝ≥0} (hG : LipschitzWith K G) (hE : ∀ x, HasGradientAt E (G x) x)
    {u : ℝ → H} {T : ℝ} (hT : 0 ≤ T) (hu : Continuous u)
    (hac : AbsolutelyContinuousOnInterval u 0 T) :
    AbsolutelyContinuousOnInterval (fun t => E (u t)) 0 T := by
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩
    hu.norm.continuousOn
  let R := ‖u t₀‖
  let B : ℝ≥0 := ⟨‖G 0‖ + (K : ℝ) * R, by dsimp [R]; positivity⟩
  have hLip : LipschitzOnWith B E (Metric.closedBall (0 : H) R) := by
    apply (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x _ => (hE x).hasFDerivAt.hasFDerivWithinAt)
    intro x hx
    change ‖(InnerProductSpace.toDual ℝ H) (G x)‖ ≤ (B : ℝ)
    rw [LinearIsometryEquiv.norm_map]
    have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hdist : ‖G x - G 0‖ ≤ (K : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using hG.dist_le_mul x 0
    calc
      ‖G x‖ ≤ ‖G x - G 0‖ + ‖G 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * R + ‖G 0‖ := by
        exact add_le_add_left (hdist.trans (mul_le_mul_of_nonneg_left hx' K.coe_nonneg)) _
      _ = B := add_comm _ _
  rw [absolutelyContinuousOnInterval_iff] at hac ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := hac (ε / (B + 1)) (by positivity)
  refine ⟨δ, hδ, fun I hI hdist => ?_⟩
  have hball {t : ℝ} (ht : t ∈ uIcc 0 T) : u t ∈ Metric.closedBall (0 : H) R := by
    rw [uIcc_of_le hT] at ht
    simpa [Metric.mem_closedBall, dist_zero_right] using hmax ht
  calc
    _ ≤ ∑ i ∈ Finset.range I.1, (B : ℝ) * dist (u (I.2 i).1) (u (I.2 i).2) :=
      Finset.sum_le_sum fun i hi => hLip.dist_le_mul
        (x := u (I.2 i).1) (y := u (I.2 i).2)
        (hball (hI.1 i hi).1) (hball (hI.1 i hi).2)
    _ = (B : ℝ) * ∑ i ∈ Finset.range I.1, dist (u (I.2 i).1) (u (I.2 i).2) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((B : ℝ) + 1) * ∑ i ∈ Finset.range I.1, dist (u (I.2 i).1) (u (I.2 i).2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ < ε := by
      have h := (lt_div_iff₀ (by positivity : 0 < (B : ℝ) + 1)).mp (hsum I hI hdist)
      simpa only [mul_comm] using h

/-- The derivative of a squared distance to a graph point gives a uniform
bound on regularized trajectories by a scalar integral estimate. -/
private theorem evolution_yosida_path_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) {r T : ℝ} (hr : 0 < r) (hT : 0 ≤ T)
    {x v u0 : H} (hv : v ∈ A x) (gamma : ℝ → ℝ) (b u : ℝ → H)
    (hg0 : ∀ t, 0 ≤ gamma t) (hg : IntegrableOn gamma (Icc 0 T)) (hb : Continuous b)
    (hu0 : u 0 = u0) (hu : Continuous u) (hac : AbsolutelyContinuousOnInterval u 0 T)
    (hdu : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt u (-(yosidaRegularization A hA r hr (u t) + gamma t • u t + b t)) t) :
    ∀ t ∈ Icc 0 T, ‖u t - x‖ ≤ ‖u0 - x‖ +
      2 * ∫ s in 0..T, (‖v‖ + gamma s * ‖x‖ + ‖b s‖) := by
  let g (t : ℝ) := ‖v‖ + gamma t * ‖x‖ + ‖b t‖
  have hg' : IntervalIntegrable g volume 0 T :=
    have hc : IntervalIntegrable (fun _ => ‖v‖) volume 0 T := intervalIntegrable_const
    (hc.add (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg).mul_const _)).add
      (hb.norm.intervalIntegrable _ _)
  have hpos (t : ℝ) : 0 ≤ g t := by
    exact add_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (hg0 t) (norm_nonneg _)))
      (norm_nonneg _)
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hT⟩⟩
    (hu.sub continuous_const).norm.continuousOn
  let e (t : ℝ) := ‖u t - x‖ ^ 2
  let C := ‖u m - x‖
  have he_ac : AbsolutelyContinuousOnInterval e 0 m := by
    have hsub : uIcc 0 m ⊆ uIcc 0 T := by
      rw [uIcc_of_le hm.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right hm.2
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => x) 0 m := by
      rw [absolutelyContinuousOnInterval_iff]
      exact fun ε hε => ⟨1, one_pos, fun _ _ _ => by simpa using hε⟩
    exact absolutelyContinuous_norm_sq_sub (hac.mono hsub) hconst
  have heg : ∀ᵐ t ∂volume.restrict (Icc 0 m), deriv e t ≤ 2 * C * g t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hm.2) hdu,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht htm
    let p := yosidaRegularization A hA r hr (u t)
    let q := yosidaRegularization A hA r hr x
    have hmono : 0 ≤ ⟪p - q, u t - x⟫_ℝ :=
      (mul_nonneg hr.le (sq_nonneg _)).trans
        ((yosidaRegularization_properties A hA r hr).1 x (u t))
    have hq := evolution_yosida_anchor A hA hr hv
    have hF : ‖q + gamma t • x + b t‖ ≤ g t := by
      refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
      rw [norm_smul, Real.norm_of_nonneg (hg0 t)]
      exact add_le_add_left hq _
    have he := (ht.sub (hasDerivAt_const t x)).norm_sq
    change HasDerivAt e (2 * ⟪u t - x, -(p + gamma t • u t + b t) - 0⟫_ℝ) t at he
    rw [sub_zero, show -(p + gamma t • u t + b t) =
        -(p - q) - gamma t • (u t - x) + -(q + gamma t • x + b t) by rw [smul_sub]; abel,
      inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (p - q) (u t - x)] at he
    have hlast : ⟪u t - x, -(q + gamma t • x + b t)⟫_ℝ ≤ C * g t := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul (hmax ⟨htm.1, htm.2.trans hm.2⟩) hF
        (norm_nonneg _) (norm_nonneg _)
    rw [he.deriv]
    linarith [mul_nonneg (hg0 t) (sq_nonneg ‖u t - x‖)]
  have hgi : IntervalIntegrable g volume 0 m := hg'.mono_set (by
    rw [uIcc_of_le hm.1, uIcc_of_le hT]
    exact Icc_subset_Icc_right hm.2)
  have hint := intervalIntegral.integral_mono_ae_restrict hm.1 he_ac.intervalIntegrable_deriv
    (hgi.const_mul (2 * C)) heg
  rw [he_ac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hint
  have hle := intervalIntegral.integral_mono_interval le_rfl hm.1 hm.2
    (Filter.Eventually.of_forall hpos) hg'
  have hB := intervalIntegral.integral_nonneg_of_forall (μ := volume) hT hpos
  change C ^ 2 - ‖u 0 - x‖ ^ 2 ≤ _ at hint
  rw [hu0] at hint
  have henergy : C ^ 2 ≤ ‖u0 - x‖ ^ 2 + 2 * C * ∫ s in 0..T, g s := by
    linarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (norm_nonneg (u m - x)))]
  have hC : C ≤ ‖u0 - x‖ + 2 * ∫ s in 0..T, g s := by
    by_contra! h
    have h₁ : 0 < C := lt_of_le_of_lt (by positivity) h
    have h₂ : ‖u0 - x‖ ≤ C := by linarith
    nlinarith [mul_pos h₁ (sub_pos.mpr h), mul_nonneg (norm_nonneg (u0 - x))
      (sub_nonneg.mpr h₂)]
  exact fun t ht => (hmax ht).trans hC

/-- Monotonicity at two resolvent points controls the defect at their unregularized points. -/
private theorem evolution_yosida_pair_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : H) :
    let p := yosidaRegularization A hA r hr x
    let q := yosidaRegularization A hA s hs y
    (-(r + s) / 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) ≤ ⟪p - q, x - y⟫_ℝ := by
  dsimp only
  let p := yosidaRegularization A hA r hr x
  let q := yosidaRegularization A hA s hs y
  change -(r + s) / 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) ≤ ⟪p - q, x - y⟫_ℝ
  have hm := hA.1 (x := x - r • p) (y := y - s • q) p
    (yosida_selection_mem_original_rem6 A hA r hr x) q
    (yosida_selection_mem_original_rem6 A hA s hs y)
  have hterm : ⟪p - q, r • p - s • q⟫_ℝ =
      r * ‖p‖ ^ 2 + s * ‖q‖ ^ 2 - (r + s) * ⟪p, q⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm q p]
    ring
  rw [show x - r • p - (y - s • q) = (x - y) - (r • p - s • q) by abel,
    inner_sub_right, hterm] at hm
  have hinner := real_inner_le_norm p q
  have hbound : ⟪p, q⟫_ℝ ≤ (‖p‖ ^ 2 + ‖q‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
  nlinarith [mul_nonneg hr.le (sq_nonneg ‖p‖), mul_nonneg hs.le (sq_nonneg ‖q‖),
    mul_nonneg (add_nonneg hr.le hs.le)
      (sub_nonneg.mpr hbound)]

private theorem evolution_integrand_integrable {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (G : H → H) (hG : Continuous G) (gamma : ℝ → ℝ)
    (b u : ℝ → H) {a c : ℝ} (hac : a ≤ c) (hg : IntegrableOn gamma (Icc a c))
    (hb : ContinuousOn b (Icc a c)) (hu : Continuous u) :
    IntegrableOn (fun t => G (u t) + gamma t • u t + b t) (Icc a c) := by
  obtain ⟨t₀, _, ht₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hac⟩ hu.norm.continuousOn
  have hsmul : IntegrableOn (fun t => gamma t • u t) (Icc a c) := by
    refine hg.smul_bdd ‖u t₀‖ hu.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact ht₀ ht
  exact (((hG.comp hu).integrableOn_Icc.add hsmul).add
    (hb.integrableOn_compact isCompact_Icc))

/-- The interval primitive of a Bochner-integrable function has the prescribed
derivative almost everywhere. Use the vector-valued Vitali differentiation theorem. -/
private theorem evolution_ae_deriv_integral {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f : ℝ → H} {a c : ℝ}
    (hf : IntegrableOn f (Icc a c)) :
    ∀ᵐ t ∂volume.restrict (Icc a c),
      HasDerivAt (fun x => ∫ s in a..x, f s) (f t) t := by
  let g := (Icc a c).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Icc).mpr hf
  have hi (x y : ℝ) : IntervalIntegrable g volume x y :=
    hg.intervalIntegrable
  have hderiv : ∀ᵐ t, HasDerivAt (fun x => ∫ s in a..x, g s) (g t) t := by
    filter_upwards [(vitaliFamily volume 1).ae_tendsto_average hg.locallyIntegrable] with t ht
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine (Filter.tendsto_congr' ?_).mpr (ht.comp t.tendsto_Icc_vitaliFamily_left)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y ≤ t := le_of_lt hy
      change (y - t)⁻¹ • ((∫ s in a..y, g s) - ∫ s in a..t, g s) =
        ⨍ s in Icc y t, g s
      rw [intervalIntegral.integral_interval_sub_left (hi a y) (hi a t),
        intervalIntegral.integral_of_ge hy', setAverage_eq, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hy'), integral_Icc_eq_integral_Ioc,
        show y - t = -(t - y) by ring, inv_neg, neg_smul, smul_neg, neg_neg]
    · refine (Filter.tendsto_congr' ?_).mpr (ht.comp t.tendsto_Icc_vitaliFamily_right)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : t ≤ y := le_of_lt hy
      change (y - t)⁻¹ • ((∫ s in a..y, g s) - ∫ s in a..t, g s) =
        ⨍ s in Icc t y, g s
      rw [intervalIntegral.integral_interval_sub_left (hi a y) (hi a t),
        intervalIntegral.integral_of_le hy', setAverage_eq, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hy'), integral_Icc_eq_integral_Ioc]
  have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_c : ∀ᵐ t ∂volume, t ≠ c := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hderiv, ae_restrict_of_ae hne_a,
    ae_restrict_of_ae hne_c, ae_restrict_mem (μ := volume) measurableSet_Icc]
      with t ht hta htc htac
  rw [show g t = f t from indicator_of_mem htac _] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne htac.1 hta.symm)
    (lt_of_le_of_ne htac.2 htc)] with y hy
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy.1.le]
  exact fun s hs => (indicator_of_mem (s := Icc a c) ⟨hs.1, hs.2.trans hy.2.le⟩ f).symm

/-- The integral equation for a globally Lipschitz regularization has a fixed point
on any interval on which the integral of its Lipschitz bound is less than one. -/
private theorem evolution_short_integral_solution {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (G : H → H) {K : ℝ≥0}
    (hG : LipschitzWith K G) (gamma : ℝ → ℝ) (b : ℝ → H) (z : H)
    {a c : ℝ} (hac : a ≤ c) (hg0 : ∀ t, 0 ≤ gamma t)
    (hg : IntegrableOn gamma (Icc a c)) (hb : ContinuousOn b (Icc a c))
    (hsmall : (∫ t in a..c, (K : ℝ) + gamma t) < 1) :
    ∃ u : ℝ → H, Continuous u ∧
      ∀ t ∈ Icc a c, u t = z - ∫ s in a..t, (G (u s) + gamma s • u s + b s) := by
  let X := C(Icc a c, H)
  have hext (v : X) {t : ℝ} (ht : t ∈ Icc a c) :
      v.IccExtend hac t = v ⟨t, ht⟩ := Set.IccExtend_of_mem hac _ ht
  let f (v : X) (t : ℝ) := G (v.IccExtend hac t) + gamma t • v.IccExtend hac t + b t
  have hf (v : X) : IntegrableOn (f v) (Icc a c) :=
    evolution_integrand_integrable G hG.continuous gamma b _ hac hg hb
      (v.IccExtend hac).continuous
  let P (v : X) : X :=
    ⟨fun t => z - ∫ s in a..t, f v s,
      (continuousOn_const.sub (by
        simpa only [uIcc_of_le hac] using intervalIntegral.continuousOn_primitive_interval
          (a := a) (b := c) (by simpa only [uIcc_of_le hac] using hf v))).restrict⟩
  let k : ℝ := ∫ s in a..c, (K : ℝ) + gamma s
  have hk : 0 ≤ k := intervalIntegral.integral_nonneg_of_forall hac fun t =>
    add_nonneg K.coe_nonneg (hg0 t)
  have hK : IntervalIntegrable (fun _ => (K : ℝ)) volume a c := intervalIntegrable_const
  have hL : IntervalIntegrable (fun s => (K : ℝ) + gamma s) volume a c :=
    hK.add ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr hg)
  have hP : ContractingWith (⟨k, hk⟩ : ℝ≥0) P := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    apply (ContinuousMap.dist_le (mul_nonneg hk dist_nonneg)).mpr
    intro t
    have hint (v : X) : IntervalIntegrable (f v) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
        ((hf v).mono_set (Icc_subset_Icc_right t.2.2))
    have hLt : IntervalIntegrable (fun s => (K : ℝ) + gamma s) volume a t :=
      hL.mono_set (by
        simpa only [uIcc_of_le hac, uIcc_of_le t.2.1] using Icc_subset_Icc_right t.2.2)
    have hpoint (s : ℝ) (hs : s ∈ Icc a t) :
        ‖f v s - f w s‖ ≤ ((K : ℝ) + gamma s) * dist v w := by
      have hs' : s ∈ Icc a c := ⟨hs.1, hs.2.trans t.2.2⟩
      let q : Icc a c := ⟨s, hs'⟩
      have hdist : ‖v q - w q‖ ≤ dist v w := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist (f := v) (g := w) q
      have hGdist : ‖G (v q) - G (w q)‖ ≤ (K : ℝ) * ‖v q - w q‖ := by
        simpa only [dist_eq_norm] using hG.dist_le_mul (v q) (w q)
      unfold f
      simp only [hext v hs', hext w hs']
      change ‖G (v q) + gamma s • v q + b s - (G (w q) + gamma s • w q + b s)‖ ≤ _
      rw [show G (v q) + gamma s • v q + b s - (G (w q) + gamma s • w q + b s) =
        (G (v q) - G (w q)) + gamma s • (v q - w q) by rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (hg0 s), add_mul]
      exact add_le_add (hGdist.trans (mul_le_mul_of_nonneg_left hdist K.coe_nonneg))
        (mul_le_mul_of_nonneg_left hdist (hg0 s))
    rw [dist_eq_norm]
    change ‖(z - ∫ s in a..t, f v s) - (z - ∫ s in a..t, f w s)‖ ≤ k * dist v w
    rw [show (z - ∫ s in a..t, f v s) - (z - ∫ s in a..t, f w s) =
      -((∫ s in a..t, f v s) - ∫ s in a..t, f w s) by abel,
      norm_neg, ← intervalIntegral.integral_sub (hint v) (hint w)]
    calc
      _ ≤ ∫ s in a..t, ‖f v s - f w s‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ ≤ ∫ s in a..t, ((K : ℝ) + gamma s) * dist v w :=
        intervalIntegral.integral_mono_on t.2.1 ((hint v).sub (hint w)).norm
          (hLt.mul_const _) hpoint
      _ ≤ k * dist v w := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right
          (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
            (Filter.Eventually.of_forall fun s => add_nonneg K.coe_nonneg (hg0 s)) hL)
          dist_nonneg
  let v := hP.fixedPoint
  refine ⟨v.IccExtend hac, (v.IccExtend hac).continuous, ?_⟩
  intro t ht
  rw [hext v ht]
  exact (congrArg (fun w : X => w ⟨t, ht⟩) hP.fixedPoint_isFixedPt.eq).symm

/-- A globally Lipschitz regularization admits an integral solution on each finite
interval. Split the integral of the Lipschitz bound until the contraction applies. -/
private theorem evolution_integral_solution {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (G : H → H) {K : ℝ≥0}
    (hG : LipschitzWith K G) (gamma : ℝ → ℝ) (b : ℝ → H)
    {a c : ℝ} (hac : a ≤ c) (hg0 : ∀ t, 0 ≤ gamma t)
    (hg : IntegrableOn gamma (Icc a c)) (hb : ContinuousOn b (Icc a c)) (z : H) :
    ∃ u : ℝ → H, Continuous u ∧
      ∀ t ∈ Icc a c, u t = z - ∫ s in a..t, (G (u s) + gamma s • u s + b s) := by
  let L (t : ℝ) : ℝ := K + gamma t
  obtain ⟨n, hn⟩ := exists_nat_gt (∫ t in a..c, L t)
  have hbound : (∫ t in a..c, L t) < (n : ℝ) + 1 := by linarith
  clear hn
  induction n generalizing a c z with
  | zero =>
    exact evolution_short_integral_solution G hG gamma b z hac hg0 hg hb
      (by simpa using hbound)
  | succ n ih =>
    have hK : IntervalIntegrable (fun _ => (K : ℝ)) volume a c := intervalIntegrable_const
    have hL : IntervalIntegrable L volume a c :=
      hK.add ((intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr hg)
    let p (t : ℝ) := ∫ s in a..t, L s
    have hp0 : p a = 0 := intervalIntegral.integral_same
    have hp : ContinuousOn p (Icc a c) := by
      simpa only [uIcc_of_le hac] using
        intervalIntegral.continuousOn_primitive_interval' hL left_mem_uIcc
    have hp1 : 0 ≤ p c := intervalIntegral.integral_nonneg_of_forall hac fun t =>
      add_nonneg K.coe_nonneg (hg0 t)
    obtain ⟨m, hm, hmp⟩ := (intermediate_value_Icc hac hp)
      (show p c / 2 ∈ Icc (p a) (p c) by rw [hp0]; exact ⟨by linarith, by linarith⟩)
    have hleft : Icc a m ⊆ Icc a c := Icc_subset_Icc_right hm.2
    have hright : Icc m c ⊆ Icc a c := Icc_subset_Icc_left hm.1
    have hLm₁ : IntervalIntegrable L volume a m := hL.mono_set (by
      simpa only [uIcc_of_le hac, uIcc_of_le hm.1] using hleft)
    have hLm₂ : IntervalIntegrable L volume m c := hL.mono_set (by
      simpa only [uIcc_of_le hac, uIcc_of_le hm.2] using hright)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hLm₁ hLm₂
    have hhalf : p c / 2 < (n : ℝ) + 1 := by
      change p c < ((n + 1 : ℕ) : ℝ) + 1 at hbound
      push_cast at hbound
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨u, hu, hue⟩ := ih hm.1 (hg.mono_set hleft) (hb.mono hleft) z
      (show p m < (n : ℝ) + 1 from hmp ▸ hhalf)
    obtain ⟨v, hv, hve⟩ := ih hm.2 (hg.mono_set hright) (hb.mono hright) (u m)
      (by change p m = p c / 2 at hmp; change p m + _ = p c at hsplit; linarith)
    have hvm : v m = u m := by simpa using hve m ⟨le_rfl, hm.2⟩
    let w (t : ℝ) := if t ≤ m then u t else v t
    have hw : Continuous w := continuous_if_le continuous_id continuous_const
      hu.continuousOn hv.continuousOn
      (fun t heq => by change t = m at heq; subst t; exact hvm.symm)
    have hwu : EqOn w u (Icc a m) := fun t ht => if_pos ht.2
    have hwv : EqOn w v (Icc m c) := by
      intro t ht
      rcases ht.1.eq_or_lt with heq | hlt
      · subst t
        simpa [w] using hvm.symm
      · exact if_neg (not_le.mpr hlt)
    let f (x : ℝ → H) (t : ℝ) := G (x t) + gamma t • x t + b t
    have hfi : IntegrableOn (f w) (Icc a c) :=
      evolution_integrand_integrable G hG.continuous gamma b w hac hg hb hw
    refine ⟨w, hw, fun t ht => ?_⟩
    change w t = z - ∫ s in a..t, f w s
    have hleftEq (s : ℝ) (hs : s ∈ Icc a m) :
        (∫ r in a..s, f w r) = ∫ r in a..s, f u r := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.1]
      intro r hr
      change G (w r) + gamma r • w r + b r = G (u r) + gamma r • u r + b r
      rw [hwu ⟨hr.1, hr.2.trans hs.2⟩]
    by_cases htm : t ≤ m
    · rw [hwu ⟨ht.1, htm⟩, hleftEq t ⟨ht.1, htm⟩]
      exact hue t ⟨ht.1, htm⟩
    · have hmt := (not_le.mp htm).le
      have hrightEq : (∫ r in m..t, f w r) = ∫ r in m..t, f v r := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hmt]
        intro r hr
        change G (w r) + gamma r • w r + b r = G (v r) + gamma r • v r + b r
        rw [hwv ⟨hr.1, hr.2.trans ht.2⟩]
      have hfi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hm.1).mpr
        (hfi.mono_set hleft)
      have hfi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hmt).mpr
        (hfi.mono_set (Icc_subset_Icc hm.1 ht.2))
      rw [hwv ⟨hmt, ht.2⟩, ← intervalIntegral.integral_add_adjacent_intervals hfi₁ hfi₂,
        hleftEq m ⟨hm.1, le_rfl⟩, hrightEq]
      have hv_t : v t = u m - ∫ s in m..t, f v s := hve t ⟨hmt, ht.2⟩
      rw [hv_t, show u m = z - ∫ s in a..m, f u s from hue m ⟨hm.1, le_rfl⟩]
      abel

/-- Integral solutions have absolutely continuous increments, controlled by
the scalar integral of the norm of the integrand. -/
private theorem evolution_integral_solution_ac {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {f u : ℝ → H} {a c : ℝ} {z : H}
    (hac : a ≤ c) (hf : IntegrableOn f (Icc a c))
    (hu : ∀ t ∈ Icc a c, u t = z - ∫ s in a..t, f s) :
    AbsolutelyContinuousOnInterval u a c := by
  let p (t : ℝ) := ∫ s in a..t, ‖f s‖
  have hi {t : ℝ} (ht : t ∈ Icc a c) : IntervalIntegrable f volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf.mono_set (Icc_subset_Icc_right ht.2))
  have hp : AbsolutelyContinuousOnInterval p a c :=
    (hi (right_mem_Icc.mpr hac)).norm.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc
  have hle {x y : ℝ} (hx : x ∈ Icc a c) (hy : y ∈ Icc a c) (hxy : x ≤ y) :
      dist (u x) (u y) ≤ dist (p x) (p y) := by
    rw [dist_eq_norm, hu x hx, hu y hy]
    rw [show z - (∫ s in a..x, f s) - (z - ∫ s in a..y, f s) =
        (∫ s in a..y, f s) - ∫ s in a..x, f s by abel,
      intervalIntegral.integral_interval_sub_left (hi hy) (hi hx)]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    rw [dist_comm, Real.dist_eq]
    change (∫ s in x..y, ‖f s‖) ≤ |(∫ s in a..y, ‖f s‖) - ∫ s in a..x, ‖f s‖|
    rw [intervalIntegral.integral_interval_sub_left (hi hy).norm (hi hx).norm]
    exact le_abs_self _
  rw [absolutelyContinuousOnInterval_iff] at hp ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := hp ε hε
  refine ⟨δ, hδ, fun E hE hdist => ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (hsum E hE hdist)
  obtain ⟨hx, hy⟩ := hE.1 i hi
  rw [uIcc_of_le hac] at hx hy
  rcases le_total (E.2 i).1 (E.2 i).2 with hxy | hyx
  · exact hle hx hy hxy
  · rw [dist_comm (u _), dist_comm (p _)]
    exact hle hy hx hyx

/-- The monotonicity defect yields a uniform-in-time estimate for the
difference of two regularized trajectories from the same initial point. -/
private theorem evolution_yosida_trajectory_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) {r s T : ℝ} (hr : 0 < r) (hs : 0 < s)
    (gamma : ℝ → ℝ) (b u v : ℝ → H) (hg : ∀ t, 0 ≤ gamma t) (hinit : u 0 = v 0)
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hv : AbsolutelyContinuousOnInterval v 0 T)
    (huc : Continuous u) (hvc : Continuous v)
    (hdu : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt u (-(yosidaRegularization A hA r hr (u t) + gamma t • u t + b t)) t)
    (hdv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt v (-(yosidaRegularization A hA s hs (v t) + gamma t • v t + b t)) t) :
    ∀ t ∈ Icc 0 T, ‖u t - v t‖ ^ 2 ≤ (r + s) *
      ∫ w in 0..t, (‖yosidaRegularization A hA r hr (u w)‖ ^ 2 +
        ‖yosidaRegularization A hA s hs (v w)‖ ^ 2) := by
  let energy (t : ℝ) : ℝ := ‖u t - v t‖ ^ 2
  let p (t : ℝ) := yosidaRegularization A hA r hr (u t)
  let q (t : ℝ) := yosidaRegularization A hA s hs (v t)
  let bound (t : ℝ) := (r + s) * (‖p t‖ ^ 2 + ‖q t‖ ^ 2)
  have hc {e : ℝ} (he : 0 < e) :
      Continuous (yosidaRegularization A hA e he) := by
    let K : ℝ≥0 := ⟨1 / e, one_div_nonneg.mpr he.le⟩
    apply (LipschitzWith.of_dist_le_mul (K := K) ?_).continuous
    intro x y
    simpa only [dist_eq_norm] using (yosidaRegularization_properties A hA e he).2.1 y x
  have hbc : Continuous bound := continuous_const.mul
    ((((hc hr).comp huc).norm.pow 2).add (((hc hs).comp hvc).norm.pow 2))
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv energy t ≤ bound t := by
    filter_upwards [hdu, hdv] with t hdt hvt
    have he := (hdt.sub hvt).norm_sq
    change HasDerivAt energy
      (2 * ⟪u t - v t, -(p t + gamma t • u t + b t) - -(q t + gamma t • v t + b t)⟫_ℝ)
      t at he
    rw [show -(p t + gamma t • u t + b t) - -(q t + gamma t • v t + b t) =
        -(p t - q t) - gamma t • (u t - v t) by rw [smul_sub]; abel,
      inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (p t - q t) (u t - v t)] at he
    have hpair : -(r + s) / 2 * (‖p t‖ ^ 2 + ‖q t‖ ^ 2) ≤
        ⟪p t - q t, u t - v t⟫_ℝ :=
      evolution_yosida_pair_bound A hA hr hs (u t) (v t)
    rw [he.deriv]
    dsimp only [bound]
    linarith [mul_nonneg (hg t) (sq_nonneg ‖u t - v t‖)]
  intro t ht
  have hsubset : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have hac : AbsolutelyContinuousOnInterval energy 0 t :=
    absolutelyContinuous_norm_sq_sub (hu.mono hsubset) (hv.mono hsubset)
  have hae := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hdiff
  have hint := intervalIntegral.integral_mono_ae_restrict ht.1 hac.intervalIntegrable_deriv
    (hbc.intervalIntegrable 0 t) hae
  have he0 : energy 0 = 0 := by simp [energy, hinit]
  rw [hac.integral_deriv_eq_sub, he0, sub_zero] at hint
  unfold bound at hint
  rwa [intervalIntegral.integral_const_mul] at hint

private noncomputable def evolution_damping_budget {H : Type*} [NormedAddCommGroup H]
    (F : H → Set.Ioi (⊥ : EReal)) (gamma R m : ℝ) : ℝ := by
  classical
  exact if 0 ∈ effectiveDomain F then gamma * ((F 0 : EReal).toReal - m)
    else gamma ^ 2 * R ^ 2

/-- The Moreau energy bounds the regularized subgradient in L². With integrable
damping, finiteness of the potential at the origin controls the damping term.
Square-integrable damping also suffices, by Young's inequality. -/
private theorem evolution_yosida_energy_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → Set.Ioi (⊥ : EReal))
    (hF : F ∈ Γ₀(H))
    (hA : IsMaximalMonotone (subdifferential F))
    {r T : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hT : 0 ≤ T)
    {x v u0 : H} (hv : v ∈ subdifferential F x) (hu0F : u0 ∈ effectiveDomain F)
    (gamma : ℝ → ℝ) (b u : ℝ → H)
    (hg0 : ∀ t, 0 ≤ gamma t) (hg : IntegrableOn gamma (Icc 0 T))
    (hreg : 0 ∈ effectiveDomain F ∨ IntegrableOn (fun t => gamma t ^ 2) (Icc 0 T))
    (hb : Continuous b)
    (hu0 : u 0 = u0) (hu : Continuous u) (hac : AbsolutelyContinuousOnInterval u 0 T)
    (hdu : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt u (-(yosidaRegularization _ hA r hr (u t) + gamma t • u t + b t)) t) :
    let R := ‖u0 - x‖ + 2 * ∫ s in 0..T, (‖v‖ + gamma s * ‖x‖ + ‖b s‖)
    let m := (F x : EReal).toReal - ‖v‖ * (R + ‖v‖)
    (∫ t in 0..T, ‖yosidaRegularization _ hA r hr (u t)‖ ^ 2) ≤
      4 * ((F u0 : EReal).toReal - m +
        ∫ t in 0..T, (evolution_damping_budget F (gamma t) (R + ‖x‖) m + ‖b t‖ ^ 2 / 2)) := by
  let A := subdifferential F
  let R := ‖u0 - x‖ + 2 * ∫ s in 0..T, (‖v‖ + gamma s * ‖x‖ + ‖b s‖)
  let m := (F x : EReal).toReal - ‖v‖ * (R + ‖v‖)
  let d (t : ℝ) := evolution_damping_budget F (gamma t) (R + ‖x‖) m
  let G := yosidaRegularization A hA r hr
  let J := resolventMap A hA r hr
  let E := fun y => (moreauEnvelope F (⟨r, hr⟩ : PosReal) y).toReal
  let W (t : ℝ) := E (u t)
  let K : ℝ≥0 := ⟨1 / r, one_div_nonneg.mpr hr.le⟩
  have hG : LipschitzWith K G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_eq_norm] using (yosidaRegularization_properties A hA r hr).2.1 y x
  have hE : ∀ y, HasGradientAt E (G y) y := evolution_moreau_gradient F hF hA hr
  have hW : AbsolutelyContinuousOnInterval W 0 T := evolution_gradient_ac hG hE hT hu hac
  have hR : ∀ t ∈ Icc 0 T, ‖u t - x‖ ≤ R :=
    evolution_yosida_path_bound A hA hr hT hv gamma b u hg0 hg hb hu0 hu hac hdu
  have hJ_eq (y : H) : y - J y = r • G y := by
    change y - J y = r • (r⁻¹ • (y - J y))
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hJx : ‖J x - x‖ ≤ ‖v‖ := by
    rw [norm_sub_rev, hJ_eq, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (evolution_yosida_anchor A hA hr hv) hr.le).trans
      (by simpa using mul_le_mul_of_nonneg_right hr₁ (norm_nonneg v))
  have hxF : x ∈ effectiveDomain F :=
    subdifferential_domain_subset_effectiveDomain F hF.2.nonempty ⟨v, hv⟩
  have hp (t : ℝ) : G (u t) ∈ A (J (u t)) := resolventMap_residual_mem A hA r hr (u t)
  have hJF (t : ℝ) : J (u t) ∈ effectiveDomain F :=
    subdifferential_domain_subset_effectiveDomain F hF.2.nonempty ⟨_, hp t⟩
  have hFJ (t : ℝ) (ht : t ∈ Icc 0 T) : m ≤ (F (J (u t)) : EReal).toReal := by
    have hJdist : ‖J (u t) - J x‖ ≤ ‖u t - x‖ :=
      resolvent_selection_nonexpansive_single A hA.1 hr J (resolventMap_mem A hA r hr) _ _
    have hJbound : ‖J (u t) - x‖ ≤ R + ‖v‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (J x) _).trans
        (add_le_add (hJdist.trans (hR t ht)) hJx)
    have hsupport := evolution_subgradient_inequality F hxF (hJF t) hv
    have hinner := (abs_real_inner_le_norm v (J (u t) - x)).trans
      (mul_le_mul_of_nonneg_left hJbound (norm_nonneg v))
    change (F x : EReal).toReal - ‖v‖ * (R + ‖v‖) ≤ (F (J (u t)) : EReal).toReal
    linarith [neg_le_abs ⟪v, J (u t) - x⟫_ℝ]
  have hdI : IntegrableOn d (Icc 0 T) := by
    by_cases hzero : 0 ∈ effectiveDomain F
    · simpa only [d, evolution_damping_budget, if_pos hzero] using
        hg.mul_const ((F 0 : EReal).toReal - m)
    · simpa only [d, evolution_damping_budget, if_neg hzero] using
        (hreg.resolve_left hzero).mul_const ((R + ‖x‖) ^ 2)
  have hdamp (t : ℝ) (ht : t ∈ Icc 0 T) :
      -(gamma t * ⟪G (u t), u t⟫_ℝ) ≤ ‖G (u t)‖ ^ 2 / 4 + d t := by
    by_cases hzero : 0 ∈ effectiveDomain F
    · have hin := evolution_subgradient_inequality F (hJF t) hzero (hp t)
      rw [zero_sub, inner_neg_right] at hin
      have hidentity : u t = J (u t) + r • G (u t) := by
        rw [← hJ_eq]
        abel
      have hprod : ⟪G (u t), u t⟫_ℝ =
          ⟪G (u t), J (u t)⟫_ℝ + r * ‖G (u t)‖ ^ 2 := by
        calc
          _ = ⟪G (u t), J (u t) + r • G (u t)⟫_ℝ :=
            congrArg (fun y : H => ⟪G (u t), y⟫_ℝ) hidentity
          _ = _ := by rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hlow : m - (F 0 : EReal).toReal ≤ ⟪G (u t), u t⟫_ℝ := by
        linarith [hFJ t ht, mul_nonneg hr.le (sq_nonneg ‖G (u t)‖)]
      simp only [d, evolution_damping_budget, if_pos hzero]
      linarith [mul_le_mul_of_nonneg_left hlow (hg0 t), sq_nonneg ‖G (u t)‖]
    · have hnorm : ‖u t‖ ≤ R + ‖x‖ := by
        simpa using (norm_sub_le_norm_sub_add_norm_sub (u t) x 0).trans
          (add_le_add (hR t ht) (by simp : ‖x - 0‖ ≤ ‖x‖))
      have hinner : -⟪G (u t), u t⟫_ℝ ≤ ‖G (u t)‖ * (R + ‖x‖) := by
        rw [← inner_neg_left]
        simpa only [norm_neg] using (real_inner_le_norm (-G (u t)) (u t)).trans
          (mul_le_mul_of_nonneg_left hnorm (norm_nonneg (-G (u t))))
      simp only [d, evolution_damping_budget, if_neg hzero]
      nlinarith only [mul_le_mul_of_nonneg_left hinner (hg0 t),
        sq_nonneg (‖G (u t)‖ / 2 - gamma t * (R + ‖x‖))]
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      deriv W t + ‖G (u t)‖ ^ 2 / 4 ≤ d t + ‖b t‖ ^ 2 / 2 := by
    filter_upwards [hdu, ae_restrict_mem (μ := volume) measurableSet_Icc] with t hd ht
    have hw := ((hE (u t)).hasFDerivAt.comp_hasDerivAt t hd).deriv
    change deriv W t =
      ⟪G (u t), -(G (u t) + gamma t • u t + b t)⟫_ℝ at hw
    rw [inner_neg_right, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right] at hw
    have hinn := (abs_real_inner_le_norm (G (u t)) (b t)).trans (show
      ‖G (u t)‖ * ‖b t‖ ≤ (‖G (u t)‖ ^ 2 + ‖b t‖ ^ 2) / 2 by
        nlinarith [sq_nonneg (‖G (u t)‖ - ‖b t‖)])
    linarith [hdamp t ht, neg_le_abs ⟪G (u t), b t⟫_ℝ]
  have hGi := (((hG.continuous.comp hu).norm.pow 2).intervalIntegrable (μ := volume) 0 T).div_const 4
  have hbi := ((hb.norm.pow 2).intervalIntegrable (μ := volume) 0 T).div_const 2
  have hin := intervalIntegral.integral_mono_ae_restrict hT
    (hW.intervalIntegrable_deriv.add hGi)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hdI).add hbi) hdiff
  rw [intervalIntegral.integral_add hW.intervalIntegrable_deriv hGi,
    hW.integral_deriv_eq_sub, intervalIntegral.integral_div] at hin
  have h₀ : W 0 ≤ (F u0 : EReal).toReal := by
    change E (u 0) ≤ (F u0 : EReal).toReal
    rw [hu0]
    exact (evolution_moreau_bounds F hF hA hr u0).2 hu0F
  have h₁ : m ≤ W T := (hFJ T ⟨hT, le_rfl⟩).trans (evolution_moreau_bounds F hF hA hr (u T)).1
  change (∫ t in 0..T, ‖G (u t)‖ ^ 2) ≤
    4 * ((F u0 : EReal).toReal - m + ∫ t in 0..T, (d t + ‖b t‖ ^ 2 / 2))
  simp only [Function.comp_apply] at hin
  linarith

/-- A norm-bounded sequence in a Hilbert space has a weak limit along a filter
finer than the tail filter. Use Banach–Alaoglu and the Riesz isometry. -/
private theorem evolution_weak_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (p : ℕ → H) {B : ℝ}
    (hp : ∀ n, ‖p n‖ ≤ B) :
    ∃ (l : Filter ℕ) (q : H), l.NeBot ∧ l ≤ atTop ∧
      ∀ v : H, Tendsto (fun n => ⟪p n, v⟫_ℝ) l (𝓝 ⟪q, v⟫_ℝ) := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  let d (n : ℕ) : WeakDual ℝ H :=
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (p n))
  have hd (n : ℕ) : d n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B := by
    change InnerProductSpace.toDual ℝ H (p n) ∈ Metric.closedBall 0 B
    simpa [Metric.mem_closedBall, dist_zero_right] using hp n
  have hm : (l.map d : Filter (WeakDual ℝ H)) ≤
      𝓟 (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 B) := by
    change Tendsto d (l : Filter ℕ) _
    exact tendsto_principal.mpr (Eventually.of_forall hd)
  obtain ⟨q, _, hq⟩ := IsCompact.ultrafilter_le_nhds
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B) (l.map d) hm
  have ht : Tendsto d (l : Filter ℕ) (𝓝 q) := hq
  refine ⟨l, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual q),
    inferInstance, Ultrafilter.of_le atTop, ?_⟩
  intro v
  rw [InnerProductSpace.toDual_symm_apply]
  exact (WeakDual.eval_continuous v).continuousAt.tendsto.comp ht

/-- A bounded weakly convergent sequence can be paired with a strongly
convergent sequence. -/
private theorem evolution_inner_weak_strong {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {l : Filter ℕ} {p w : ℕ → H} {P W : H} {B : ℝ}
    (hp : ∀ n, ‖p n‖ ≤ B)
    (hP : ∀ a : H, Tendsto (fun n => ⟪p n, a⟫_ℝ) l (𝓝 ⟪P, a⟫_ℝ))
    (hW : Tendsto w l (𝓝 W)) :
    Tendsto (fun n => ⟪p n, w n⟫_ℝ) l (𝓝 ⟪P, W⟫_ℝ) := by
  have herr : Tendsto (fun n => ⟪p n, w n - W⟫_ℝ) l (𝓝 0) := by
    have hlim : Tendsto (fun n => B * ‖w n - W‖) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B)).mul
        (hW.sub (tendsto_const_nhds (x := W))).norm
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _))
  simpa only [← inner_add_right, sub_add_cancel, zero_add] using herr.add (hP W)

/-- The graph of a maximal monotone operator, applied pointwise on L², is closed
under strong convergence of the input and bounded weak convergence of the output. -/
private theorem evolution_ae_graph_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l : Filter ℕ} [l.NeBot] {X P : Lp H 2 μ} {x p : ℕ → Lp H 2 μ} {B : ℝ}
    (hx : Tendsto x l (𝓝 X)) (hp : ∀ n, ‖p n‖ ≤ B)
    (hP : ∀ a : Lp H 2 μ, Tendsto (fun n => ⟪p n, a⟫_ℝ) l (𝓝 ⟪P, a⟫_ℝ))
    (hgraph : ∀ n, ∀ᵐ t ∂μ, p n t ∈ A (x n t)) :
    ∀ᵐ t ∂μ, P t ∈ A (X t) := by
  let J := resolventMap A hA 1 one_pos
  let z (t : ℝ) := X t + P t
  have hz : MemLp z 2 μ := (Lp.memLp X).add (Lp.memLp P)
  have hJ : LipschitzWith 1 J := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
      resolvent_selection_nonexpansive_single A hA.1 one_pos J
        (resolventMap_mem A hA 1 one_pos) a b
  have hJ₀ : LipschitzWith 1 (fun y => J y - J 0) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hJ.dist_le_mul a b
  have hJz : MemLp (fun t => J (z t)) 2 μ := by
    have hh := (hJ₀.comp_memLp (by simp) hz).add (memLp_const (p := 2) (μ := μ) (J 0))
    have heq : ((fun y => J y - J 0) ∘ z + fun _ => J 0) = fun t => J (z t) := by
      funext t
      simp
    rwa [heq] at hh
  let Y := hJz.toLp _
  let Q : Lp H 2 μ := X + P - Y
  have hY : ∀ᵐ t ∂μ, Y t = J (z t) := hJz.coeFn_toLp
  have hQ : ∀ᵐ t ∂μ, Q t = z t - J (z t) := by
    filter_upwards [Lp.coeFn_sub (X + P) Y, Lp.coeFn_add X P, hY] with t h₁ h₂ ht
    exact h₁.trans (by change (X + P) t - Y t = _; rw [ht]; exact congrArg (· - J (z t)) h₂)
  have hQY : ∀ᵐ t ∂μ, Q t ∈ A (Y t) := by
    filter_upwards [hY, hQ] with t ht hqt
    rw [ht, hqt]
    simpa using resolventMap_residual_mem A hA 1 one_pos (z t)
  have hmono (n : ℕ) : 0 ≤ ⟪p n - Q, x n - Y⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hgraph n, hQY, Lp.coeFn_sub (p n) Q, Lp.coeFn_sub (x n) Y]
      with t hn hq hpq hxy
    change (p n - Q) t = p n t - Q t at hpq
    change (x n - Y) t = x n t - Y t at hxy
    rw [hpq, hxy]
    exact hA.1 _ hn _ hq
  have hweak (a : Lp H 2 μ) :
      Tendsto (fun n => ⟪p n - Q, a⟫_ℝ) l (𝓝 ⟪P - Q, a⟫_ℝ) := by
    simp only [inner_sub_left]
    exact (hP a).sub tendsto_const_nhds
  have hpair := evolution_inner_weak_strong (p := fun n => p n - Q)
    (w := fun n => x n - Y) (P := P - Q) (W := X - Y) (B := B + ‖Q‖)
    (fun n => (norm_sub_le (p n) Q).trans (add_le_add_left (hp n) _))
    hweak (hx.sub tendsto_const_nhds)
  have hl : 0 ≤ ⟪P - Q, X - Y⟫_ℝ := le_of_tendsto_of_tendsto' tendsto_const_nhds hpair hmono
  have heq : P - Q = -(X - Y) := by dsimp [Q]; abel
  rw [heq, inner_neg_left, real_inner_self_eq_norm_sq] at hl
  have hXY : X = Y := by
    by_contra hn
    have hh := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    nlinarith
  have hPQ : P = Q := by dsimp [Q]; rw [← hXY]; abel
  simpa only [hXY, hPQ] using hQY

/-- Monotonicity of the subdifferential and the sign of the damping give uniqueness. -/
private theorem subdifferentialSolutionOn_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (F : H → EReal) (gamma : ℝ → ℝ) (b : ℝ → H)
    (u0 : H) (T : ℝ) (u v : ℝ → H) (hF : IsProper F) (hgamma : ∀ t, 0 ≤ gamma t)
    (hu : SubdifferentialSolutionOn F gamma b u0 T u)
    (hv : SubdifferentialSolutionOn F gamma b u0 T v) :
    ∀ t, t ∈ Set.Icc 0 T → v t = u t := by
  let energy : ℝ → ℝ := fun t => ‖u t - v t‖ ^ 2
  have hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), deriv energy t ≤ 0 := by
    filter_upwards [hu.2.2.2, hv.2.2.2] with t hdu hdv
    obtain ⟨du, hdu, hsu⟩ := hdu
    obtain ⟨dv, hdv, hsv⟩ := hdv
    have hmono := isMonotone_subdifferential F hF
      (x := u t) (y := v t) _ hsu _ hsv
    have hdiff : -(du + gamma t • u t + b t) - -(dv + gamma t • v t + b t) =
        -(du - dv) - gamma t • (u t - v t) := by
      rw [smul_sub]
      abel
    rw [hdiff, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hmono
    have hsign : 0 ≤ gamma t * ‖u t - v t‖ ^ 2 :=
      mul_nonneg (hgamma t) (sq_nonneg _)
    have henergy : HasDerivAt energy (2 * ⟪u t - v t, du - dv⟫_ℝ) t :=
      (hdu.sub hdv).norm_sq
    rw [henergy.deriv, real_inner_comm (du - dv) (u t - v t)]
    linarith
  intro t ht
  have hac : AbsolutelyContinuousOnInterval energy 0 t :=
    absolutelyContinuous_norm_sq_sub (hu.2.2.1 0 t le_rfl ht.1 ht.2)
      (hv.2.2.1 0 t le_rfl ht.1 ht.2)
  have hae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 t)] (fun s => -deriv energy s) := by
    filter_upwards [MeasureTheory.ae_restrict_of_ae_restrict_of_subset
      (Set.Icc_subset_Icc_right ht.2) hderiv] with s hs
    exact neg_nonneg.mpr hs
  have hint := intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hae
  rw [intervalIntegral.integral_neg, hac.integral_deriv_eq_sub] at hint
  have hzero : energy 0 = 0 := by simp [energy, hu.1, hv.1]
  rw [hzero, sub_zero, neg_nonneg] at hint
  have hsquare : ‖u t - v t‖ ^ 2 = 0 := le_antisymm hint (sq_nonneg _)
  apply Eq.symm
  by_contra hne
  exact (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2).ne' hsquare

private theorem evolution_well_posed_of_mem_gammaZero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → Set.Ioi (⊥ : EReal))
    (gamma : ℝ → ℝ) (b : ℝ → H) (u0 : H) (hF : F ∈ Γ₀(H))
    (hu0F : u0 ∈ effectiveDomain F) (hgamma_nonneg : ∀ t, 0 ≤ gamma t)
    (hgamma_locint : ∀ T > 0, MeasureTheory.IntegrableOn gamma (Set.Icc 0 T))
    (hreg : 0 ∈ effectiveDomain F ∨ ∀ T > 0, IntegrableOn (fun t => gamma t ^ 2) (Icc 0 T))
    (hb : ∃ K : ℝ, ∃ hK : 0 ≤ K, LipschitzWith ⟨K, hK⟩ b) :
    ∀ T > 0, ∃ u : ℝ → H, SubdifferentialSolutionOn F.asEReal gamma b u0 T u ∧
      ∀ v : ℝ → H, SubdifferentialSolutionOn F.asEReal gamma b u0 T v →
        ∀ t, t ∈ Set.Icc 0 T → v t = u t := by
  intro T hT
  have hgammaI : MeasureTheory.IntegrableOn gamma (Set.Icc 0 T) :=
    hgamma_locint T hT
  rcases hb with ⟨K, hK, hLip⟩
  have hbI : MeasureTheory.IntegrableOn b (Set.Icc 0 T) :=
    lipschitz_integrableOn_Icc b hK hLip 0 T
  have hexists : ∃ u : ℝ → H, SubdifferentialSolutionOn F.asEReal gamma b u0 T u := by
    let A := subdifferential F
    have hA : A.IsMaximalMonotone := subdifferential_isMaximalMonotone_of_mem_gammaZero hF
    have hregularized (r : ℝ) (hr : 0 < r) :
        ∃ u : ℝ → H, u 0 = u0 ∧ Continuous u ∧ AbsolutelyContinuousOnInterval u 0 T ∧
          (∀ t ∈ Icc 0 T, u t =
            u0 - ∫ s in 0..t, (yosidaRegularization A hA r hr (u s) + gamma s • u s + b s)) ∧
          (∀ᵐ t ∂volume.restrict (Icc 0 T),
            HasDerivAt u (-(yosidaRegularization A hA r hr (u t) + gamma t • u t + b t)) t) := by
      let K : ℝ≥0 := ⟨1 / r, one_div_nonneg.mpr hr.le⟩
      let G := yosidaRegularization A hA r hr
      have hLipG : LipschitzWith K G := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simpa only [dist_eq_norm] using (yosidaRegularization_properties A hA r hr).2.1 y x
      obtain ⟨u, hu, hue⟩ := evolution_integral_solution G hLipG gamma b hT.le hgamma_nonneg hgammaI
        hLip.continuous.continuousOn u0
      let f (t : ℝ) := G (u t) + gamma t • u t + b t
      have hf : IntegrableOn f (Icc 0 T) :=
        evolution_integrand_integrable G hLipG.continuous gamma b u hT.le hgammaI
          hLip.continuous.continuousOn hu
      refine ⟨u, by simpa using hue 0 ⟨le_rfl, hT.le⟩, hu,
        evolution_integral_solution_ac hT.le hf hue, hue, ?_⟩
      have hT0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hTT : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [evolution_ae_deriv_integral hf, ae_restrict_of_ae hT0,
        ae_restrict_of_ae hTT, ae_restrict_mem (μ := volume) measurableSet_Icc]
        with t hderiv ht0 htT ht
      apply (hderiv.const_sub u0).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht.1 ht0.symm) (lt_of_le_of_ne ht.2 htT)]
        with w hw
      exact hue w ⟨hw.1.le, hw.2.le⟩
    let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr₁ (n : ℕ) : r n ≤ 1 := by
      dsimp [r]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose u hu0 hu hua hue hud using fun n => hregularized (r n) (hr n)
    let p (n : ℕ) (t : ℝ) := yosidaRegularization A hA (r n) (hr n) (u n t)
    have hp (n : ℕ) : Continuous (p n) := by
      let L : ℝ≥0 := ⟨1 / r n, one_div_nonneg.mpr (hr n).le⟩
      have hLipG : LipschitzWith L (yosidaRegularization A hA (r n) (hr n)) := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        simpa only [dist_eq_norm] using (yosidaRegularization_properties A hA (r n) (hr n)).2.1 y x
      exact hLipG.continuous.comp (hu n)
    obtain ⟨⟨x, v⟩, hv⟩ := maximalMonotone_graph_nonempty hA
    let R := ‖u0 - x‖ + 2 * ∫ s in 0..T, (‖v‖ + gamma s * ‖x‖ + ‖b s‖)
    let m := (F x : EReal).toReal - ‖v‖ * (R + ‖v‖)
    let B := max 0 (4 * ((F u0 : EReal).toReal - m +
      ∫ t in 0..T, (evolution_damping_budget F (gamma t) (R + ‖x‖) m + ‖b t‖ ^ 2 / 2)))
    have hB : 0 ≤ B := le_max_left _ _
    have hpB (n : ℕ) : (∫ t in 0..T, ‖p n t‖ ^ 2) ≤ B :=
      (evolution_yosida_energy_bound F hF hA (hr n) (hr₁ n) hT.le hv hu0F gamma b (u n)
        hgamma_nonneg hgammaI (hreg.imp id fun h => h T hT) hLip.continuous (hu0 n) (hu n)
        (hua n) (hud n)).trans (le_max_right _ _)
    have hdiff (n j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ‖u n t - u j t‖ ^ 2 ≤ (r n + r j) * (2 * B) := by
      refine (evolution_yosida_trajectory_bound A hA (hr n) (hr j) gamma b (u n) (u j)
        hgamma_nonneg ((hu0 n).trans (hu0 j).symm) (hua n) (hua j) (hu n) (hu j) (hud n) (hud j)
        t ht).trans ?_
      apply mul_le_mul_of_nonneg_left _ (add_nonneg (hr n).le (hr j).le)
      have hi (k : ℕ) (t : ℝ) : IntervalIntegrable (fun s => ‖p k s‖ ^ 2) volume 0 t :=
        ((hp k).norm.pow 2).intervalIntegrable _ _
      have hle (k : ℕ) : (∫ s in 0..t, ‖p k s‖ ^ 2) ≤ B :=
        (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun s => sq_nonneg ‖p k s‖) (hi k T)).trans (hpB k)
      change (∫ s in 0..t, (‖p n s‖ ^ 2 + ‖p j s‖ ^ 2)) ≤ 2 * B
      rw [intervalIntegral.integral_add (hi n t) (hi j t)]
      linarith [hle n, hle j]
    let U (n : ℕ) : C(Icc 0 T, H) := ⟨fun t => u n t, (hu n).continuousOn.restrict⟩
    have hCauchy : CauchySeq U := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      have hsmall := hr₀.eventually (gt_mem_nhds (show
        0 < ε ^ 2 / (16 * (B + 1)) by positivity))
      obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
      refine ⟨N, fun n hn j hj => ?_⟩
      have h₁ := (lt_div_iff₀ (by positivity : 0 < 16 * (B + 1))).mp (hN n hn)
      have h₂ := (lt_div_iff₀ (by positivity : 0 < 16 * (B + 1))).mp (hN j hj)
      have hε' : 0 ≤ ε / 2 := by positivity
      refine lt_of_le_of_lt ((ContinuousMap.dist_le hε').mpr fun t => ?_) (by linarith)
      change dist (u n t) (u j t) ≤ ε / 2
      rw [dist_eq_norm]
      have hq := hdiff n j t t.2
      have hm : (r n + r j) * (2 * B) < (ε / 2) ^ 2 := by
        nlinarith only [h₁, h₂, add_nonneg (hr n).le (hr j).le]
      by_contra! ha
      nlinarith only [hq, hm,
        mul_pos (sub_pos.mpr ha) (show 0 < ‖u n t - u j t‖ + ε / 2 by positivity)]
    obtain ⟨Ulim, hUlim⟩ := cauchySeq_tendsto_of_complete hCauchy
    let w : ℝ → H := Ulim.IccExtend hT.le
    have hw : Continuous w := (Ulim.IccExtend hT.le).continuous
    have hwEq {t : ℝ} (ht : t ∈ Icc 0 T) : w t = Ulim ⟨t, ht⟩ :=
      Set.IccExtend_of_mem hT.le _ ht
    have hdist (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
        ‖u n t - w t‖ ≤ dist (U n) Ulim := by
      rw [hwEq ht, ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := U n) (g := Ulim) ⟨t, ht⟩
    have hwu (t : ℝ) (ht : t ∈ Icc 0 T) :
        Tendsto (fun n => u n t) atTop (𝓝 (w t)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_iff_dist_tendsto_zero.mp hUlim)
      rw [dist_eq_norm]
      exact hdist n t ht
    let μ := volume.restrict (Icc 0 T)
    letI : IsFiniteMeasure μ := by
      dsimp [μ]
      infer_instance
    have hLp {g : ℝ → H} (hg : Continuous g) : MemLp g 2 μ :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
        (hg.norm.pow 2).integrableOn_Icc
    let V (n : ℕ) := (hLp (hu n)).toLp (u n)
    let Vlim := (hLp hw).toLp w
    let P (n : ℕ) := (hLp (hp n)).toLp (p n)
    have hP (n : ℕ) : ∀ᵐ t ∂μ, P n t = p n t := (hLp (hp n)).coeFn_toLp
    have hV (n : ℕ) : ∀ᵐ t ∂μ, V n t = u n t := (hLp (hu n)).coeFn_toLp
    have hVl : ∀ᵐ t ∂μ, Vlim t = w t := (hLp hw).coeFn_toLp
    have hPnorm (n : ℕ) : ‖P n‖ ≤ Real.sqrt B := by
      have hsq : ‖P n‖ ^ 2 = ∫ t in 0..T, ‖p n t‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT.le,
          ← integral_Icc_eq_integral_Ioc]
        apply integral_congr_ae
        filter_upwards [hP n] with t ht
        rw [ht, real_inner_self_eq_norm_sq]
      by_contra! hbad
      have hs := Real.sq_sqrt hB
      have hpos : 0 < ‖P n‖ + Real.sqrt B := by
        exact add_pos_of_pos_of_nonneg (lt_of_le_of_lt (Real.sqrt_nonneg B) hbad)
          (Real.sqrt_nonneg B)
      nlinarith [hpB n, mul_pos (sub_pos.mpr hbad) hpos]
    have hVt : Tendsto V atTop (𝓝 Vlim) := by
      rw [tendsto_iff_dist_tendsto_zero]
      let c : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹
      have ht : Tendsto (fun n => c * dist (U n) Ulim) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := c)).mul (tendsto_iff_dist_tendsto_zero.mp hUlim)
      refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) ht
      rw [dist_eq_norm]
      have hbound : ∀ᵐ t ∂μ, ‖(V n - Vlim) t‖ ≤ dist (U n) Ulim := by
        filter_upwards [hV n, hVl, Lp.coeFn_sub (V n) Vlim,
          ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t h₁ h₂ h₃ ht
        change (V n - Vlim) t = V n t - Vlim t at h₃
        rw [h₃, h₁, h₂]
        exact hdist n t ht
      simpa [c] using Lp.norm_le_of_ae_bound dist_nonneg hbound
    let J (n : ℕ) := V n - r n • P n
    have hsmall : Tendsto (fun n => r n • P n) atTop (𝓝 0) := by
      have ht : Tendsto (fun n => r n * Real.sqrt B) atTop (𝓝 0) := by
        simpa using hr₀.mul (tendsto_const_nhds (x := Real.sqrt B))
      refine squeeze_zero_norm (fun n => ?_) ht
      rw [norm_smul, Real.norm_of_nonneg (hr n).le]
      exact mul_le_mul_of_nonneg_left (hPnorm n) (hr n).le
    have hJt : Tendsto J atTop (𝓝 Vlim) := by
      simpa only [sub_zero] using hVt.sub hsmall
    have hJgraph (n : ℕ) : ∀ᵐ t ∂μ, P n t ∈ A (J n t) := by
      filter_upwards [hV n, hP n, Lp.coeFn_sub (V n) (r n • P n), Lp.coeFn_smul (r n) (P n)]
        with t h₁ h₂ h₃ h₄
      change J n t = V n t - (r n • P n) t at h₃
      change (r n • P n) t = r n • P n t at h₄
      rw [h₃, h₄, h₁, h₂]
      exact yosida_selection_mem_original_rem6 A hA (r n) (hr n) (u n t)
    obtain ⟨l, q, hl, hlt, hweak⟩ := evolution_weak_limit P hPnorm
    letI : l.NeBot := hl
    have hgraph : ∀ᵐ t ∂μ, q t ∈ A (w t) := by
      filter_upwards [evolution_ae_graph_limit A hA (hJt.mono_left hlt) hPnorm hweak hJgraph,
        hVl] with t ht heq
      rwa [← heq]
    have hgamma_w {g : ℝ → H} (h : Continuous g) :
        IntegrableOn (fun s => gamma s • g s) (Icc 0 T) := by
      simpa only [zero_add, add_zero] using evolution_integrand_integrable
        (fun _ : H => (0 : H)) continuous_const gamma (fun _ => 0) g hT.le hgammaI
        continuousOn_const h
    have hqI : IntegrableOn (⇑q) (Icc 0 T) := (Lp.memLp q).integrable (by norm_num)
    have hw_eq (t : ℝ) (ht : t ∈ Icc 0 T) :
        w t = u0 - ∫ s in 0..t, (q s + gamma s • w s + b s) := by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
      have hi {g : ℝ → H} (hg : IntegrableOn g (Icc 0 T)) : IntervalIntegrable g volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hg.mono_set hsub)
      have hig : IntervalIntegrable gamma volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hgammaI.mono_set hsub)
      have hdamp :
          Tendsto (fun n => ∫ s in 0..t, gamma s • u n s) atTop
            (𝓝 (∫ s in 0..t, gamma s • w s)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have htend : Tendsto (fun n => (∫ s in 0..t, gamma s) * dist (U n) Ulim)
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := ∫ s in 0..t, gamma s)).mul
            (tendsto_iff_dist_tendsto_zero.mp hUlim)
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) htend
        rw [dist_eq_norm, ← intervalIntegral.integral_sub (hi (hgamma_w (hu n)))
          (hi (hgamma_w hw))]
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        rw [← intervalIntegral.integral_mul_const]
        apply intervalIntegral.integral_mono_on ht.1
          (((hi (hgamma_w (hu n))).sub (hi (hgamma_w hw))).norm) (hig.mul_const _)
        intro s hs
        dsimp
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hgamma_nonneg s)]
        exact mul_le_mul_of_nonneg_left (hdist n s (hsub hs)) (hgamma_nonneg s)
      have hweakI (a : H) : Tendsto (fun n => ⟪a, ∫ s in 0..t, p n s⟫_ℝ) l
          (𝓝 ⟪a, ∫ s in 0..t, q s⟫_ℝ) := by
        let S := Ioc 0 t
        let aS : Lp H 2 μ := indicatorConstLp 2 (s := S) measurableSet_Ioc (measure_ne_top _ _) a
        have hweakS := hweak aS
        have hmeasure : μ.restrict S = volume.restrict S :=
          Measure.restrict_restrict_of_subset (fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩)
        have hpair (Q : Lp H 2 μ) : ⟪Q, aS⟫_ℝ = ⟪a, ∫ s in 0..t, Q s⟫_ℝ := by
          rw [real_inner_comm aS Q]
          unfold aS
          rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, intervalIntegral.integral_of_le ht.1]
          change ⟪a, ∫ s, Q s ∂μ.restrict S⟫_ℝ = _
          rw [hmeasure]
        have hp_eq (n : ℕ) : (∫ s in 0..t, P n s) = ∫ s in 0..t, p n s := by
          rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
            ← hmeasure]
          exact integral_congr_ae (ae_restrict_of_ae (hP n))
        simp only [hpair, hp_eq] at hweakS
        exact hweakS
      have heach (n : ℕ) :
          (∫ s in 0..t, p n s) =
            u0 - u n t - (∫ s in 0..t, gamma s • u n s) - ∫ s in 0..t, b s := by
        have he := hue n t ht
        change u n t = u0 - ∫ s in 0..t, (p n s + gamma s • u n s + b s) at he
        rw [intervalIntegral.integral_add ((hi (hp n).integrableOn_Icc).add
          (hi (hgamma_w (hu n)))) (hi hbI),
          intervalIntegral.integral_add (hi (hp n).integrableOn_Icc) (hi (hgamma_w (hu n)))] at he
        rw [he]
        abel
      have htend : Tendsto (fun n => ∫ s in 0..t, p n s) l
          (𝓝 (u0 - w t - (∫ s in 0..t, gamma s • w s) - ∫ s in 0..t, b s)) := by
        refine Tendsto.congr (fun n => (heach n).symm) ?_
        exact (((tendsto_const_nhds (x := u0)).sub ((hwu t ht).mono_left hlt)).sub
          (hdamp.mono_left hlt)).sub tendsto_const_nhds
      let a : H := (∫ s in 0..t, q s) -
        (u0 - w t - (∫ s in 0..t, gamma s • w s) - ∫ s in 0..t, b s)
      have hid : ⟪a, ∫ s in 0..t, q s⟫_ℝ =
          ⟪a, u0 - w t - (∫ s in 0..t, gamma s • w s) - ∫ s in 0..t, b s⟫_ℝ :=
        tendsto_nhds_unique (hweakI a)
          ((((InnerProductSpace.toDual ℝ H) a).continuous.tendsto _).comp htend)
      have ha : a = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        change ⟪a, (∫ s in 0..t, q s) -
          (u0 - w t - (∫ s in 0..t, gamma s • w s) - ∫ s in 0..t, b s)⟫_ℝ = 0
        rw [inner_sub_right, hid, sub_self]
      rw [intervalIntegral.integral_add ((hi hqI).add (hi (hgamma_w hw))) (hi hbI),
        intervalIntegral.integral_add (hi hqI) (hi (hgamma_w hw))]
      have he := sub_eq_zero.mp ha
      rw [he]
      abel
    let f (t : ℝ) := q t + gamma t • w t + b t
    have hf : IntegrableOn f (Icc 0 T) := (hqI.add (hgamma_w hw)).add hbI
    have hwac := evolution_integral_solution_ac hT.le hf hw_eq
    refine ⟨w, by simpa using hw_eq 0 ⟨le_rfl, hT.le⟩, hw.continuousOn, ?_, ?_⟩
    · intro a c ha hac hc
      refine hwac.mono ?_
      rw [uIcc_of_le hac, uIcc_of_le hT.le]
      exact Icc_subset_Icc ha hc
    · have hT0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hTT : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [evolution_ae_deriv_integral hf, hgraph, ae_restrict_of_ae hT0,
        ae_restrict_of_ae hTT, ae_restrict_mem (μ := volume) measurableSet_Icc]
        with t hderiv hq ht0 htT ht
      refine ⟨-f t, (hderiv.const_sub u0).congr_of_eventuallyEq ?_, ?_⟩
      · filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne ht.1 ht0.symm) (lt_of_le_of_ne ht.2 htT)]
          with s hs
        exact hw_eq s ⟨hs.1.le, hs.2.le⟩
      · change -(-f t + gamma t • w t + b t) ∈ A (w t)
        convert hq using 1
        dsimp only [f]
        abel
  obtain ⟨u, hu⟩ := hexists
  exact ⟨u, hu, fun v hv => subdifferentialSolutionOn_unique F.asEReal gamma b u0 T u v
    (isProper_of_mem_gammaZero hF) hgamma_nonneg hu hv⟩

/-- Well-posedness for a proper lower semicontinuous convex potential, with initial
data in its effective domain. Locally integrable damping suffices when the
potential is finite at the origin. Locally square-integrable damping permits
an arbitrary effective domain. -/
theorem subdifferential_evolution_well_posed_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → EReal) (gamma : ℝ → ℝ)
    (b : ℝ → H) (u0 : H) (hproper : IsProper F) (hconvex : Convex ℝ (epigraph F))
    (hlsc : LowerSemicontinuous F) (hu0F : u0 ∈ effectiveDom F)
    (hgamma_nonneg : ∀ t, 0 ≤ gamma t)
    (hgamma_locint : ∀ T > 0, IntegrableOn gamma (Icc 0 T))
    (hreg : 0 ∈ effectiveDom F ∨ ∀ T > 0, IntegrableOn (fun t => gamma t ^ 2) (Icc 0 T))
    (hb : ∃ K : ℝ, ∃ hK : 0 ≤ K, LipschitzWith ⟨K, hK⟩ b) :
    ∀ T > 0, ∃ u : ℝ → H, SubdifferentialSolutionOn F gamma b u0 T u ∧
      ∀ v : ℝ → H, SubdifferentialSolutionOn F gamma b u0 T v →
        ∀ t, t ∈ Icc 0 T → v t = u t := by
  have hF : properIoi F hproper ∈ Γ₀(H) :=
    properIoi_mem_gammaZero_of_mem_gamma hproper
      ((mem_gamma_iff F).mpr ⟨isConvex_of_convex_epigraph hproper hconvex, hlsc⟩)
  have hdom {x : H} (hx : x ∈ effectiveDom F) : x ∈ effectiveDomain (properIoi F hproper) :=
    mem_effectiveDomain_iff.mpr hx.2
  exact evolution_well_posed_of_mem_gammaZero (properIoi F hproper) gamma b u0 hF
    (hdom hu0F) hgamma_nonneg hgamma_locint (hreg.imp hdom id) hb

/-- Real-valued specialization of `subdifferential_evolution_well_posed_ereal`. -/
theorem subdifferential_evolution_well_posed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (F : H → ℝ) (gamma : ℝ → ℝ)
    (b : ℝ → H) (u0 : H) (hconvex : ConvexOn ℝ Set.univ F)
    (hcont : Continuous F) (hgamma_nonneg : ∀ t, 0 ≤ gamma t)
    (hgamma_locint : ∀ T > 0, MeasureTheory.IntegrableOn gamma (Set.Icc 0 T))
    (hb : ∃ K : ℝ, ∃ hK : 0 ≤ K, LipschitzWith ⟨K, hK⟩ b) :
    ∀ T > 0, ∃ u : ℝ → H, SubdifferentialSolutionOn (fun z => (F z : EReal)) gamma b u0 T u ∧
      ∀ v : ℝ → H, SubdifferentialSolutionOn (fun z => (F z : EReal)) gamma b u0 T v →
        ∀ t, t ∈ Set.Icc 0 T → v t = u t := by
  have hdom (x : H) : x ∈ effectiveDomain F.toEReal := by
    rw [mem_effectiveDomain_iff]
    exact EReal.coe_lt_top (F x)
  exact evolution_well_posed_of_mem_gammaZero F.toEReal gamma b u0
    (evolution_mem_gammaZero F hconvex hcont) (hdom u0) hgamma_nonneg hgamma_locint
    (Or.inl (hdom 0)) hb
