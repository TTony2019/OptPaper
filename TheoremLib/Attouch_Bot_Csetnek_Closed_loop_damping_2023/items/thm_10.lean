import Mathlib
import Foundation.SetValued.Yosida
import Foundation.Convex.WeakClosed
import Foundation.Optimization.DescentStructures
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.prop_6
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_3
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_5
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_6

open ERealFunction MeasureTheory Filter

private theorem damping_yosida_family {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (hφ : IsDampingPotential φ) :
    ∃ Y : ℝ → H → H,
      (∀ ρ > 0, ∃ K : NNReal, LipschitzWith K (Y ρ)) ∧
      (∀ ρ > 0, ∀ u, 0 ≤ inner ℝ (Y ρ u) u) ∧
      (∀ ρ > 0, ∀ u, Y ρ u ∈ subdifferential (fun y ↦ (φ y : EReal)) (u - ρ • Y ρ u)) ∧
      ∀ R > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ > 0, ∀ u, ‖u‖ ≤ R → ‖Y ρ u‖ ≤ M := by
  let Φ : H → Set.Ioi (⊥ : EReal) :=
    fun u ↦ ⟨(φ u : EReal), bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)⟩
  have hproper : ERealFunction.IsProper (fun u ↦ (φ u : EReal)) :=
    ⟨fun u ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩⟩
  have hconv : Convex ℝ (ERealFunction.epigraph (fun u ↦ (φ u : EReal))) := by
    intro a ha b hb c d hc hd hcd
    change (φ a.1 : EReal) ≤ (a.2 : EReal) at ha
    change (φ b.1 : EReal) ≤ (b.2 : EReal) at hb
    change (φ (c • a.1 + d • b.1) : EReal) ≤ ((c * a.2 + d * b.2 : ℝ) : EReal)
    exact EReal.coe_le_coe_iff.mpr
      ((hφ.2.1.2 (Set.mem_univ _) (Set.mem_univ _) hc hd hcd).trans
        (add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp ha) hc)
          (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hb) hd)))
  have hΓ : Φ ∈ Γ₀(H) := by
    apply mem_gammaZero_iff.mpr
    refine ⟨(continuous_coe_real_ereal.comp hφ.1).lowerSemicontinuous, ?_⟩
    refine ⟨⟨0, EReal.coe_lt_top _⟩, fun _ h ↦ h, ?_⟩
    intro a _ b _ c hc₀ hc₁
    exact isConvex_of_convex_epigraph hproper hconv hc₀.le hc₁.le
  let A : SetValuedOperator H H := fun u ↦ subdifferential (fun y ↦ (φ y : EReal)) u
  have hA : A.IsMaximalMonotone := subdifferential_isMaximalMonotone_of_mem_gammaZero hΓ
  classical
  let Y (ρ : ℝ) (u : H) := if hρ : 0 < ρ then A.yosidaRegularization hA ρ hρ u else 0
  have reg (ρ : ℝ) (hρ : 0 < ρ) (u : H) : Y ρ u = A.yosidaRegularization hA ρ hρ u := by
    simp [Y, hρ]
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    refine ⟨⟨1 / ρ, by positivity⟩, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    simp only [dist_eq_norm, reg ρ hρ]
    exact (A.yosidaRegularization_properties hA ρ hρ).2.1 b a
  · intro ρ hρ u
    have h0 : (0 : H) ∈ A 0 := by
      apply (mem_subdifferential_iff _ _ _).mpr
      intro x
      change (inner ℝ (x - 0) 0 : EReal) + (φ 0 : EReal) ≤ (φ x : EReal)
      rw [inner_zero_right, EReal.coe_zero, zero_add, hφ.2.2.2.1]
      exact EReal.coe_le_coe_iff.mpr (hφ.2.2.1 x)
    have hy0 := ((A.yosidaRegularization_properties hA ρ hρ).2.2.2.1 0).mpr h0
    rw [reg ρ hρ]
    have hm := (A.yosidaRegularization_properties hA ρ hρ).1 0 u
    rw [hy0, sub_zero, sub_zero] at hm
    exact (mul_nonneg hρ.le (sq_nonneg _)).trans hm
  · intro ρ hρ u
    rw [reg ρ hρ]
    exact (A.yosidaRegularization_properties hA ρ hρ).2.2.1 u
  · intro R hR
    obtain ⟨M, hM⟩ := hφ.2.2.2.2 R hR
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro ρ hρ u hu
    obtain ⟨w, hw, _, hwm⟩ := hM u hu
    let b := A.yosidaRegularization hA ρ hρ u
    have hb : b ∈ A (u - ρ • b) := (A.yosidaRegularization_properties hA ρ hρ).2.2.1 u
    have hmon := hA.1 w hw b hb
    rw [sub_sub_cancel, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq] at hmon
    have h := nonneg_of_mul_nonneg_right hmon hρ
    have hcs := real_inner_le_norm w b
    have hnorm : ‖b‖ ≤ ‖w‖ := by
      by_contra! hn
      have hp := mul_pos (sub_pos.mpr hn) (lt_of_le_of_lt (norm_nonneg w) hn)
      nlinarith only [h, hcs, hp]
    rw [reg ρ hρ]
    exact hnorm.trans (hwm.trans (le_max_left _ _))

private theorem directional_gradient_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {g : H → H}
    (hc : ConvexOn ℝ Set.univ f) (hf : ∀ z, HasGradientAt f (g z) z) (x u : H) :
    Monotone (fun t : ℝ ↦ inner ℝ (g (x + t • u)) u) := by
  let l (t : ℝ) := x + t • u
  have hconv : ConvexOn ℝ Set.univ (f ∘ l) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ c d h₁ h₂ hsum
    change f (l (c • a + d • b)) ≤ c • f (l a) + d • f (l b)
    have he : l (c • a + d • b) = c • l a + d • l b := by
      simp only [l, smul_eq_mul, add_smul, smul_add, mul_smul]
      rw [show c • x + c • (a • u) + (d • x + d • (b • u)) =
        (c • x + d • x) + (c • (a • u) + d • (b • u)) by abel,
        ← add_smul c d x, hsum, one_smul]
    rw [he]
    exact hc.2 (Set.mem_univ _) (Set.mem_univ _) h₁ h₂ hsum
  have hd (t : ℝ) : HasDerivAt (f ∘ l) (inner ℝ (g (l t)) u) t := by
    have hl : HasDerivAt l u t := by
      simpa [l] using (((hasDerivAt_id t).smul_const u).const_add x)
    exact (hf (l t)).hasFDerivAt.comp_hasDerivAt t hl
  have hmono := hconv.monotoneOn_deriv (fun t _ ↦ (hd t).differentiableAt)
  intro s t hst
  simpa only [(hd s).deriv, (hd t).deriv] using hmono (Set.mem_univ s) (Set.mem_univ t) hst

private theorem bounded_forward_solution {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (F : X → X) (z₀ : X)
    (hF : ∀ S : Set X, Bornology.IsBounded S → ∃ K : NNReal, LipschitzOnWith K F S)
    (hbound : ∀ Z : ℝ → X, ∀ T > 0, Z 0 = z₀ →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt Z (F (Z t)) (Set.Ico 0 T) t) →
      ∃ C, ∀ t ∈ Set.Ico 0 T, ‖Z t‖ ≤ C) :
    ∃ Z : ℝ → X, Z 0 = z₀ ∧
      ∀ t ∈ Set.Ici 0, HasDerivWithinAt Z (F (Z t)) (Set.Ici 0) t := by
  obtain ⟨U, Z, hZ, _, hext⟩ :=
    Attouch_Bot_Csetnek_Closed_loop_damping_2023.cauchy_lipschitz_forward_continuation F z₀ (by
    intro z
    let S := Metric.closedBall z 1
    obtain ⟨K, hK⟩ := hF S Metric.isBounded_closedBall
    refine ⟨S, Metric.closedBall_mem_nhds z zero_lt_one, K, K.coe_nonneg, ?_⟩
    intro a ha b hb
    simpa only [dist_eq_norm] using hK.dist_le_mul a ha b hb)
  have hsolution := hZ.1
  rcases U with _ | T
  · refine ⟨Z, hsolution.2.1, ?_⟩
    have he : ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < ⊤} : Set ℝ) = Set.Ici 0 := by
      ext t
      simp
    have hd := hsolution.2.2
    change ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < ⊤},
      HasDerivWithinAt Z (F (Z t)) {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < ⊤} t at hd
    simpa only [he] using hd
  · have hT' := hsolution.1
    change ((0 : ℝ) : WithTop ℝ) < (T : WithTop ℝ) at hT'
    have hT : 0 < T := WithTop.coe_lt_coe.mp hT'
    have he : ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} : Set ℝ) =
        Set.Ico 0 T := by
      ext t
      simp
    have hd := hsolution.2.2
    change ∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)},
      HasDerivWithinAt Z (F (Z t)) {s : ℝ | 0 ≤ s ∧ (s : WithTop ℝ) < (T : WithTop ℝ)} t at hd
    rw [he] at hd
    obtain ⟨C, hC⟩ := hbound Z T hT hsolution.2.1 hd
    let B := Metric.closedBall (0 : X) (max C 0)
    have h0 : (0 : X) ∈ B := by simp [B]
    have hm (t : ℝ) (ht : t ∈ Set.Ico 0 T) : Z t ∈ B := by
      simpa [B, Metric.mem_closedBall] using (hC t ht).trans (le_max_left C 0)
    obtain ⟨K, hK⟩ := hF B Metric.isBounded_closedBall
    let L : ℝ := (K : ℝ) * max C 0 + ‖F 0‖
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hl : LipschitzOnWith ⟨L, hL⟩ Z (Set.Ico 0 T) := by
      apply (convex_Ico (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun t ↦ F (Z t)) hd
      intro t ht
      have hh := hK.dist_le_mul _ (hm t ht) _ h0
      rw [dist_eq_norm, dist_zero_right] at hh
      exact (norm_le_norm_sub_add (F (Z t)) (F 0)).trans (add_le_add_left
        (hh.trans (mul_le_mul_of_nonneg_left ((hC t ht).trans (le_max_left _ _)) K.coe_nonneg)) _)
    have hI : nhdsWithin T (Set.Ico 0 T) = nhdsWithin T (Set.Iio T) := by
      rw [show Set.Ico 0 T = Set.Iio T ∩ Set.Ici 0 by ext t; simp [and_comm]]
      exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hT))
    haveI : (nhdsWithin T (Set.Ico 0 T)).NeBot := hI ▸ inferInstance
    have hc : Cauchy (Filter.map Z (nhdsWithin T (Set.Ico 0 T))) :=
      (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le hl.uniformContinuousOn
        inf_le_right
    obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.mp hc
    rw [← he] at hl
    obtain ⟨S, hS, W, hW, hZW⟩ := hext T rfl l hl
    have hle : (T : WithTop ℝ) ≤ (S : WithTop ℝ) := by exact_mod_cast hS.le
    have hge : (S : WithTop ℝ) ≤ (T : WithTop ℝ) := hZ.2 (S : WithTop ℝ) W hle hW hZW.symm
    exact (hS.not_ge (WithTop.coe_le_coe.mp hge)).elim

private theorem interval_primitive_hasDerivAt_ae
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {g : ℝ → H} (hg : Integrable g volume) :
    ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t := by
  have hi (a b : ℝ) := hg.intervalIntegrable (a := a) (b := b)
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_average
    hg.locallyIntegrable] with t ht
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine (tendsto_congr' ?_).mpr (ht.comp t.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≤ t := (show s < t from hs).le
    rw [slope, vsub_eq_sub, intervalIntegral.integral_interval_sub_left (hi 0 s)
      (hi 0 t), intervalIntegral.integral_of_ge hst,
      show s - t = -(t - s) by ring, inv_neg, neg_smul_neg]
    simp [average, integral_Icc_eq_integral_Ioc, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hst)]
  · refine (tendsto_congr' ?_).mpr (ht.comp t.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hts : t ≤ s := (show t < s from hs).le
    rw [slope, vsub_eq_sub, intervalIntegral.integral_interval_sub_left (hi 0 s)
      (hi 0 t), intervalIntegral.integral_of_le hts]
    simp [average, integral_Icc_eq_integral_Ioc, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hts)]

private theorem limit_primitive_differentiable_ae
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u d : ℕ → ℝ → H} {v : ℝ → H} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hcont : ∀ n, Continuous (d n))
    (hderiv : ∀ n t, t ∈ Set.Ioo 0 T → HasDerivAt (u n) (d n t) t)
    (huc : ∀ n, ContinuousOn (u n) (Set.Icc 0 T))
    (hbound : ∀ n t, t ∈ Set.Icc 0 T → ‖d n t‖ ≤ M)
    (hlim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ u n t) atTop (nhds (v t))) :
    ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → DifferentiableAt ℝ v t := by
  let J := Set.Icc (0 : ℝ) T
  let ρ := volume.restrict J
  letI : IsFiniteMeasure ρ := ⟨by simp [ρ, J, Real.volume_Icc]⟩
  let E := Lp H 2 ρ
  have ha (n : ℕ) : ∀ᵐ t ∂ρ, ‖d n t‖ ≤ M :=
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := T))).mono
      (hbound n)
  have hd (n : ℕ) : MemLp (d n) 2 ρ := MemLp.of_bound (hcont n).aestronglyMeasurable M (ha n)
  let D (n : ℕ) : E := (hd n).toLp (d n)
  let C : ℝ := measureUnivNNReal ρ ^ ((2 : ENNReal).toReal)⁻¹ * M
  have hD (n : ℕ) : D n ∈ Metric.closedBall (0 : E) C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Lp.norm_le_of_ae_bound hM (by
      filter_upwards [(hd n).coeFn_toLp, ha n] with t h₁ h₂
      simpa only [D, h₁] using h₂)
  obtain ⟨w, -, σ, hσ, hw⟩ :=
    exists_subsequence_tendsto_weakly_mem_of_bounded_isClosed_convex
      Metric.isBounded_closedBall Metric.isClosed_closedBall (convex_closedBall (0 : E) C) D hD
  let W : ℝ → H := J.indicator w
  have hWi : Integrable W volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((Lp.memLp w).integrable (by norm_num))
  have hprim (t : ℝ) (ht : t ∈ J) : v t - v 0 = ∫ s in (0 : ℝ)..t, W s := by
    let I := Set.Icc (0 : ℝ) t
    have hI : I ⊆ J := Set.Icc_subset_Icc_right ht.2
    have hρt : ρ.restrict I = volume.restrict I := by
      rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.mpr hI]
    have hpair (a : E) (y : H) (hy : MemLp (I.indicator fun _ ↦ y) 2 ρ) :
        inner ℝ a (hy.toLp _) = inner ℝ (∫ s in I, a s) y := by
      rw [L2.inner_def]
      change (∫ s, inner ℝ (a s) ((hy.toLp (I.indicator fun _ ↦ y)) s) ∂ρ) =
        inner ℝ (∫ s in I, a s) y
      have he : ∫ s, inner ℝ (a s) ((hy.toLp (I.indicator fun _ ↦ y)) s) ∂ρ =
          ∫ s, I.indicator (fun r ↦ inner ℝ (a r) y) s ∂ρ := by
        apply integral_congr_ae
        filter_upwards [hy.coeFn_toLp] with s hs
        by_cases h : s ∈ I <;> simp [hs, h]
      rw [he, integral_indicator measurableSet_Icc, hρt]
      have hinta : Integrable (fun s ↦ a s) (volume.restrict I) :=
        hρt ▸ ((Lp.memLp a).integrable (by norm_num : (1 : ENNReal) ≤ 2)).mono_measure
          Measure.restrict_le_self
      simpa only [real_inner_comm y] using (innerSL ℝ y).integral_comp_comm hinta
    have htest (y : H) : inner ℝ (v t - v 0) y = inner ℝ (∫ s in (0 : ℝ)..t, W s) y := by
      let ψ : ℝ → H := I.indicator fun _ ↦ y
      have hψ : MemLp ψ 2 ρ := (memLp_const y).indicator measurableSet_Icc
      let e := hψ.toLp ψ
      have htend : Tendsto (fun n ↦ inner ℝ (D (σ n)) e) atTop (nhds (inner ℝ w e)) :=
        (weakSpace_continuous_inner_right e).continuousAt.tendsto.comp hw
      have hdn (n : ℕ) : (∫ s in I, D n s) = u n t - u n 0 := by
        have hft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
          ((huc n).mono hI) (fun s hs ↦
            (hderiv n s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivWithinAt)
          ((hcont n).intervalIntegrable 0 t)
        rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc] at hft
        rw [← hft]
        apply integral_congr_ae
        rw [← hρt]
        exact (hd n).coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)
      have hw' : (∫ s in I, w s) = ∫ s in (0 : ℝ)..t, W s := by
        rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
        apply setIntegral_congr_fun measurableSet_Icc
        intro s hs
        exact (Set.indicator_of_mem (hI hs) w).symm
      have htend' : Tendsto (fun n ↦ inner ℝ (u (σ n) t - u (σ n) 0) y) atTop
          (nhds (inner ℝ (∫ s in (0 : ℝ)..t, W s) y)) := by
        change Tendsto _ _ (nhds (inner ℝ w (hψ.toLp ψ))) at htend
        rw [hpair w y hψ, hw'] at htend
        exact htend.congr fun n ↦ by rw [hpair (D (σ n)) y hψ, hdn]
      have hcy : Continuous (fun z : H ↦ inner ℝ z y) := continuous_id.inner continuous_const
      exact tendsto_nhds_unique
        (hcy.continuousAt.tendsto.comp (((hlim t ht).sub (hlim 0 ⟨le_rfl, hT.le⟩)).comp
          hσ.tendsto_atTop)) htend'
    let a := v t - v 0 - ∫ s in (0 : ℝ)..t, W s
    have hz : inner ℝ a a = 0 := by
      dsimp only [a] at *
      rw [inner_sub_left, htest (v t - v 0 - ∫ s in (0 : ℝ)..t, W s), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  filter_upwards [interval_primitive_hasDerivAt_ae hWi] with t ht ht'
  apply ((ht.const_add (v 0)).congr_of_eventuallyEq ?_).differentiableAt
  exact Filter.mem_of_superset (Ioo_mem_nhds ht'.1 ht'.2)
    (fun s hs ↦ by
      change v s = v 0 + ∫ u in (0 : ℝ)..s, W u
      rw [← hprim s ⟨hs.1.le, hs.2.le⟩]
      abel)

private theorem tendsto_integral_along_phase_limits {H V : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Z : ℕ → ℝ → H × H} {q : ℝ → H × H}
    (hZc : ∀ n, Continuous (fun s ↦ Z n (max s 0)))
    (hq : ∀ s, 0 ≤ s → Tendsto (fun n ↦ Z n s) atTop (nhds (q s)))
    (k : H × H → V) (hk : Continuous k) {t : ℝ} (ht : 0 ≤ t)
    {C : ℝ} (hC : ∀ n s, s ∈ Set.Icc 0 t → ‖k (Z n s)‖ ≤ C) :
    Tendsto (fun n ↦ ∫ s in 0..t, k (Z n (max s 0))) atTop (nhds (∫ s in 0..t, k (q s))) := by
  simp only [intervalIntegral.integral_of_le ht]
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ C)
  · exact fun n ↦ (hk.comp (hZc n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [max_eq_left hs.1.le]
    exact hC n s ⟨hs.1.le, hs.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [max_eq_left hs.1.le]
    exact hk.continuousAt.tendsto.comp (hq s hs.1.le)

private theorem phase_eq_of_same_initial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (G : H × H → H × H)
    (hG : ∀ S : Set (H × H), Bornology.IsBounded S →
      ∃ K : NNReal, LipschitzOnWith K G S)
    {x y u v : ℝ → H} (hx₀ : x 0 = y 0) (hu₀ : u 0 = v 0)
    (hx : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (-(G (x s, u s)).1) (Set.Ici 0) s)
    (hy : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt y (-(G (y s, v s)).1) (Set.Ici 0) s)
    (hu : ∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K u (Set.Icc 0 T))
    (hv : ∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T))
    (hxu : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ p ∈ subdifferential (fun z ↦ (φ z : EReal)) (u s),
        HasDerivAt u (-p - (G (x s, u s)).2) s)
    (hyv : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ q ∈ subdifferential (fun z ↦ (φ z : EReal)) (v s),
        HasDerivAt v (-q - (G (y s, v s)).2) s) :
    Set.EqOn x y (Set.Ici 0) := by
  intro T hT
  have hT₀ : 0 ≤ T := hT
  rcases hT₀.eq_or_lt with he | hT₁
  · simpa [← he] using hx₀
  let I := Set.Icc (0 : ℝ) T
  have hI : I ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  obtain ⟨Ju, hJu⟩ := hu T hT₁
  obtain ⟨Jv, hJv⟩ := hv T hT₁
  have hxc : ContinuousOn x I := fun s hs ↦ (hx s (hI hs)).continuousWithinAt.mono hI
  have hyc : ContinuousOn y I := fun s hs ↦ (hy s (hI hs)).continuousWithinAt.mono hI
  let Z : ℝ → H × H := fun s ↦ (x s, u s)
  let W : ℝ → H × H := fun s ↦ (y s, v s)
  have hZ : ContinuousOn Z I := hxc.prodMk hJu.continuousOn
  have hW : ContinuousOn W I := hyc.prodMk hJv.continuousOn
  let C := Z '' I ∪ W '' I
  have hC : Bornology.IsBounded C := ((isCompact_Icc.image_of_continuousOn hZ).union
     (isCompact_Icc.image_of_continuousOn hW)).isBounded
  obtain ⟨K, hK⟩ := hG C hC
  have hGZ : ContinuousOn (G ∘ Z) I :=
    hK.continuousOn.comp hZ (fun s hs ↦ Or.inl ⟨s, hs, rfl⟩)
  have hGW : ContinuousOn (G ∘ W) I :=
    hK.continuousOn.comp hW (fun s hs ↦ Or.inr ⟨s, hs, rfl⟩)
  have position_lipschitz {p p' : ℝ → H} (hp' : ContinuousOn p' I)
      (hp : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (p' s) (Set.Ici 0) s) :
      ∃ J : NNReal, LipschitzOnWith J p I := by
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.image_of_continuousOn hp').isBounded.exists_norm_le
    refine ⟨⟨max M 0, le_max_right _ _⟩, ?_⟩
    apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := p')
    · exact fun s hs ↦ (hp s (hI hs)).mono hI
    · exact fun s hs ↦ (hM _ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨Jx, hJx⟩ := position_lipschitz hGZ.fst.neg hx
  obtain ⟨Jy, hJy⟩ := position_lipschitz hGW.fst.neg hy
  let D : ℝ → ℝ := fun s ↦ ‖x s - y s‖ ^ 2 + ‖u s - v s‖ ^ 2
  let c : ℝ := 4 * K
  let Q : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * D s
  have ac_sq {p q : ℝ → H} {Jp Jq : NNReal}
      (hp : LipschitzOnWith Jp p I) (hq : LipschitzOnWith Jq q I) :
      AbsolutelyContinuousOnInterval (fun s ↦ ‖p s - q s‖ ^ 2) 0 T := by
    have hnorm : LipschitzOnWith (Jp + Jq) (fun s ↦ ‖p s - q s‖) I := by
      apply LipschitzOnWith.of_dist_le_mul
      intro r hr s hs
      apply (dist_norm_norm_le _ _).trans
      simpa only [dist_eq_norm] using (hp.sub hq).dist_le_mul r hr s hs
    rw [show I = Set.uIcc 0 T by exact (Set.uIcc_of_le hT₀).symm] at hnorm
    have hAC := hnorm.absolutelyContinuousOnInterval
    simpa only [pow_two] using hAC.mul hAC
  have hDac : AbsolutelyContinuousOnInterval D 0 T :=
    (ac_sq hJx hJy).add (ac_sq hJu hJv)
  have hEac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-c * s)) 0 T := by
    exact (show ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-c * s)) by
      fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hQac : AbsolutelyContinuousOnInterval Q 0 T := hEac.mul hDac
  have hineq : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T), deriv Q s ≤ 0 := by
    have hμ : volume.restrict (Set.Ioc (0 : ℝ) T) ≤ volume.restrict (Set.Ioi 0) :=
      Measure.restrict_mono (fun _ hs ↦ hs.1) le_rfl
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hxu.filter_mono (ae_mono hμ),
      hyv.filter_mono (ae_mono hμ)] with s hs hxs hys
    obtain ⟨p, hp, hps⟩ := hxs
    obtain ⟨q, hq, hqs⟩ := hys
    have hproper : ERealFunction.IsProper (fun z ↦ (φ z : EReal)) :=
      ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩⟩
    have hmon := isMonotone_subdifferential _ hproper p hp q hq
    let g := G (Z s) - G (W s)
    have h₁ : -(G (Z s)).1 - -(G (W s)).1 = -g.1 := by dsimp [g]; abel
    have h₂ : (-p - (G (Z s)).2) - (-q - (G (W s)).2) = -(p - q) - g.2 := by
      dsimp [g]
      abel
    have hsI : s ∈ I := ⟨hs.1.le, hs.2⟩
    have hbound : ‖g‖ ≤ (K : ℝ) * ‖Z s - W s‖ := by
      simpa only [dist_eq_norm] using hK.dist_le_mul (Z s) (Or.inl ⟨s, hsI, rfl⟩)
        (W s) (Or.inr ⟨s, hsI, rfl⟩)
    have hnorm : ‖Z s - W s‖ ≤ ‖x s - y s‖ + ‖u s - v s‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hmul := hbound.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)
    have hfirst := (real_inner_le_norm (-g.1) (x s - y s)).trans
      (mul_le_mul_of_nonneg_right (by simpa only [norm_neg] using (norm_fst_le g).trans hmul)
        (norm_nonneg (x s - y s)))
    have hsecond := (real_inner_le_norm (-g.2) (u s - v s)).trans
      (mul_le_mul_of_nonneg_right (by simpa only [norm_neg] using (norm_snd_le g).trans hmul)
        (norm_nonneg (u s - v s)))
    have hestimate : 2 * inner ℝ (x s - y s) (-g.1) +
        2 * inner ℝ (u s - v s) (-(p - q) - g.2) ≤ c * D s := by
      rw [real_inner_comm (-g.1) (x s - y s),
        real_inner_comm (-(p - q) - g.2) (u s - v s)]
      simp only [inner_sub_left, inner_neg_left] at hfirst hsecond hmon ⊢
      dsimp [c, D]
      nlinarith only [hfirst, hsecond, hmon,
        mul_nonneg K.coe_nonneg (sq_nonneg (‖x s - y s‖ - ‖u s - v s‖))]
    have hxd := (hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hyd := (hy s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have hxdiff : HasDerivAt (fun r ↦ x r - y r) (-g.1) s := by
      rw [← h₁]
      exact hxd.sub hyd
    have hudiff : HasDerivAt (fun r ↦ u r - v r) (-(p - q) - g.2) s := by
      rw [← h₂]
      exact hps.sub hqs
    have hDd := hxdiff.norm_sq.add hudiff.norm_sq
    have hEd : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r))
        (Real.exp (-c * s) * -c) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    have hQd : HasDerivAt Q _ s := hEd.mul hDd
    rw [hQd.deriv]
    nlinarith only [mul_le_mul_of_nonneg_left hestimate (Real.exp_pos (-c * s)).le]
  have hInt := setIntegral_mono_ae_restrict hQac.intervalIntegrable_deriv.1
    (intervalIntegrable_const (c := (0 : ℝ))).1 hineq
  rw [← intervalIntegral.integral_of_le hT₀, ← intervalIntegral.integral_of_le hT₀,
    hQac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hInt
  have hQ₀ : Q 0 = 0 := by simp [Q, D, hx₀, hu₀]
  have hD₀ : D T ≤ 0 := by
    rw [hQ₀, sub_zero] at hInt
    exact nonpos_of_mul_nonpos_right hInt (Real.exp_pos _)
  have hz : ‖x T - y T‖ = 0 := by
    dsimp [D] at hD₀
    nlinarith [sq_nonneg ‖u T - v T‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Global strong well-posedness of ADIGE-VGH with convex smooth objective. -/
theorem adige_vgh_global_solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (x0 x1 : H) (gradf : H → H) (hessf : H → H →L[ℝ] H)
    (β : ℝ) (hβ : 0 < β) (hconvex : ConvexOn ℝ Set.univ f) (hφ : IsDampingPotential φ)
    (hf : ContDiff ℝ 2 f) (hinf : ∃ m, ∀ z, m ≤ f z)
    (hgrad_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ K, LipschitzOnWith K gradf C)
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hhessf : ∀ z, HasFDerivAt gradf (hessf z) z) :
    ∃! x : Set.Ici (0 : ℝ) → H,
      x ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ = x0 ∧
      ∃ v a : ℝ → H, v 0 = x1 ∧
        ContinuousOn v (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s : ℝ ↦ x ⟨max s 0, le_max_right s 0⟩) (v t) (Set.Ici 0) t) ∧
        (∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T)) ∧
        (∀ T : ℝ, 0 < T → MeasureTheory.MemLp a ⊤
          (MeasureTheory.volume.restrict (Set.Ioo 0 T))) ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
          let z := x ⟨max t 0, le_max_right t 0⟩
          HasDerivAt v (a t) t ∧
          ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf z),
            a t + w + β • hessf z (v t) + gradf z = 0 := by
  -- The forward equation uses the right derivative only at the initial time.
  -- At positive times the chain rule applies to the ordinary time derivative.
  have phase_derivative {x v : ℝ → H} {a : H} {t : ℝ}
      (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t) :
      HasDerivAt (fun s ↦ v s + β • gradf (x s))
        (a + β • hessf (x t) (v t)) t := by
    have hg := (hhessf (x t)).comp_hasDerivAt t hx
    simpa only [Function.comp_apply] using hv.add (hg.const_smul β)
  have phase_initial {x v : ℝ → H} (hx : x 0 = x0) (hv : v 0 = x1) :
      v 0 + β • gradf (x 0) = x1 + β • gradf x0 := by rw [hx, hv]
  have phase_equiv {x v : ℝ → H}
      (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
      {a : ℝ → H}
      (ha : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt v (a t) t) :
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
        (∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf (x t)),
          a t + w + β • hessf (x t) (v t) + gradf (x t) = 0) ↔
        ∃ d, HasDerivAt (fun s ↦ v s + β • gradf (x s)) d t ∧
          ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf (x t)),
            d + w + gradf (x t) = 0 := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi, ha] with t ht hvt
    have ht₀ : 0 < t := ht
    have hxt := (hx t ht₀.le).hasDerivAt (Ici_mem_nhds ht₀)
    have hd := phase_derivative hxt hvt
    constructor
    · rintro ⟨w, hw, heq⟩
      refine ⟨_, hd, w, hw, ?_⟩
      rw [← heq]
      abel
    · rintro ⟨d, hdt, w, hw, heq⟩
      refine ⟨w, hw, ?_⟩
      rw [hdt.unique hd] at heq
      rw [← heq]
      abel
  let G : H × H → H × H := fun z ↦ (β • gradf z.1 - z.2, gradf z.1)
  have hG : ∀ S : Set (H × H), Bornology.IsBounded S →
      ∃ K : NNReal, LipschitzOnWith K G S := by
    intro S hS
    obtain ⟨R, hR⟩ := hS.exists_norm_le
    let B := Metric.closedBall (0 : H) R
    have hmem (z : H × H) (hz : z ∈ S) : z.1 ∈ B := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using
        (norm_fst_le z).trans (hR z hz)
    obtain ⟨K, hK⟩ := hgrad_lipschitz B Metric.isBounded_closedBall
    let L : NNReal := 1 + (1 + ⟨β, hβ.le⟩) * K
    refine ⟨L, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro z hz w hw
    simp only [dist_eq_norm]
    have hd₁ : ‖gradf z.1 - gradf w.1‖ ≤ (K : ℝ) * ‖z.1 - w.1‖ := by
      simpa only [dist_eq_norm] using hK.dist_le_mul z.1 (hmem z hz) w.1 (hmem w hw)
    have hd : ‖gradf z.1 - gradf w.1‖ ≤ (K : ℝ) * ‖z - w‖ :=
      hd₁.trans (mul_le_mul_of_nonneg_left (norm_fst_le (z - w)) K.coe_nonneg)
    change max ‖β • gradf z.1 - z.2 - (β • gradf w.1 - w.2)‖ ‖gradf z.1 - gradf w.1‖ ≤
      (L : ℝ) * ‖z - w‖
    have hL : (L : ℝ) = 1 + (1 + β) * (K : ℝ) := rfl
    rw [hL]
    apply max_le
    · rw [show β • gradf z.1 - z.2 - (β • gradf w.1 - w.2) =
          β • (gradf z.1 - gradf w.1) - (z.2 - w.2) by rw [smul_sub]; abel]
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
      have hsnd : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
      nlinarith only [mul_le_mul_of_nonneg_left hd hβ.le, hsnd,
        mul_nonneg K.coe_nonneg (norm_nonneg (z - w))]
    · nlinarith only [hd, norm_nonneg (z - w),
        mul_nonneg (mul_nonneg hβ.le K.coe_nonneg) (norm_nonneg (z - w))]
  have phase_lipschitz {x v : ℝ → H}
      (hxc : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
      (hvc : ContinuousOn v (Set.Ici 0))
      (hvl : ∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T)) :
      ∀ T : ℝ, 0 < T → ∃ K : NNReal,
        LipschitzOnWith K (fun t ↦ v t + β • gradf (x t)) (Set.Icc 0 T) := by
    intro T hT
    let I := Set.Icc (0 : ℝ) T
    have hI : I ⊆ Set.Ici 0 := fun _ ht ↦ ht.1
    have hx : ContinuousOn x I := fun t ht ↦ (hxc t (hI ht)).continuousWithinAt.mono hI
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc.image_of_continuousOn (hvc.mono hI)).isBounded.exists_norm_le
    let M : NNReal := ⟨max B 0, le_max_right _ _⟩
    have hxl : LipschitzOnWith M x I := by
      apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := v)
      · exact fun t ht ↦ (hxc t (hI ht)).mono hI
      · exact fun t ht ↦ (hB _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    obtain ⟨J, hJ⟩ := hgrad_lipschitz (x '' I) (isCompact_Icc.image_of_continuousOn hx).isBounded
    obtain ⟨K, hK⟩ := hvl T hT
    let Bβ : NNReal := ⟨β, hβ.le⟩
    refine ⟨K + Bβ * (J * M), hK.add ?_⟩
    have hcomp := hJ.comp hxl (Set.mapsTo_image x I)
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
    have h := hcomp.dist_le_mul s hs t ht
    simp only [dist_eq_norm] at h
    exact (mul_le_mul_of_nonneg_left h hβ.le).trans_eq (by
      change β * ((↑J * ↑M) * ‖s - t‖) = (β * (↑J * ↑M)) * ‖s - t‖
      ring)
  have phase_equation {x v a : ℝ → H}
      (hx : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (v t) (Set.Ici 0) t)
      (ha : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        HasDerivAt v (a t) t ∧
          ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf (x t)),
            a t + w + β • hessf (x t) (v t) + gradf (x t) = 0) :
      ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf (x t)),
          HasDerivAt (fun s ↦ v s + β • gradf (x s))
            (-w - (G (x t, v t + β • gradf (x t))).2) t := by
    have he := phase_equiv hx (ha.mono fun _ h ↦ h.1)
    filter_upwards [he, ha] with t ht hat
    obtain ⟨d, hd, w, hw, hdw⟩ := ht.mp hat.2
    refine ⟨w, hw, ?_⟩
    have hd' : d = -(w + gradf (x t)) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hdw)
    rw [hd'] at hd
    simpa [G, neg_add_rev, sub_eq_add_neg, add_comm] using hd
  have hmonotone (x y : H) : 0 ≤ inner ℝ (gradf x - gradf y) (x - y) := by
    have hm := directional_gradient_monotone hconvex hgradf y (x - y) zero_le_one
    rw [inner_sub_left]
    simpa only [zero_smul, one_smul, add_zero, add_sub_cancel] using sub_nonneg.mpr hm
  obtain ⟨Y, hYlip, hYpos, hYgraph, hYbounded⟩ := damping_yosida_family φ hφ
  let F (ρ : ℝ) (q : H × H) : H × H := (-(G q).1, -Y ρ q.2 - (G q).2)
  have henergy {ρ : ℝ} (hρ : 0 < ρ) {Z : ℝ → H × H} {t : ℝ} (ht : 0 ≤ t)
      (hZ : ∀ s ∈ Set.Icc 0 t, HasDerivWithinAt Z (F ρ (Z s)) (Set.Icc 0 t) s) :
      f (Z t).1 + ‖(Z t).2‖ ^ 2 / 2 ≤ f (Z 0).1 + ‖(Z 0).2‖ ^ 2 / 2 := by
    let E (s : ℝ) := f (Z s).1 + ‖(Z s).2‖ ^ 2 / 2
    let P : H × H →L[ℝ] H := ContinuousLinearMap.fst ℝ H H
    let U : H × H →L[ℝ] H := ContinuousLinearMap.snd ℝ H H
    have hE (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        HasDerivWithinAt E
          (inner ℝ (gradf (Z s).1) (F ρ (Z s)).1 +
            (2 * inner ℝ (Z s).2 (F ρ (Z s)).2) / 2) (Set.Icc 0 t) s := by
      have hp := P.hasFDerivAt.comp_hasDerivWithinAt s (hZ s hs)
      have hu := U.hasFDerivAt.comp_hasDerivWithinAt s (hZ s hs)
      exact ((hgradf (Z s).1).hasFDerivAt.comp_hasDerivWithinAt s hp).add
        (hu.norm_sq.div_const 2)
    have hanti : AntitoneOn E (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs ↦ (hE s hs).continuousWithinAt)
        (fun s hs ↦ (hE s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      intro s hs
      have hn : Set.Icc 0 t ∈ nhds s :=
        Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior hs) interior_subset
      rw [((hE s (interior_subset hs)).hasDerivAt hn).deriv]
      have hd := hYpos ρ hρ (Z s).2
      have hh := mul_nonneg hβ.le (sq_nonneg ‖gradf (Z s).1‖)
      simp only [F, G, neg_sub, inner_sub_right, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      rw [real_inner_comm (Y ρ (Z s).2) (Z s).2,
        real_inner_comm (gradf (Z s).1) (Z s).2]
      linarith only [hd, hh]
    exact hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hFLip (ρ : ℝ) (hρ : 0 < ρ) (S : Set (H × H)) (hS : Bornology.IsBounded S) :
      ∃ L : NNReal, LipschitzOnWith L (F ρ) S := by
    obtain ⟨K, hK⟩ := hG S hS
    obtain ⟨J, hJ⟩ := hYlip ρ hρ
    refine ⟨J + K, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro p hp q hq
    have h₁ := (norm_fst_le (G p - G q)).trans (hK.norm_sub_le hp hq)
    have h₂ := (norm_snd_le (G p - G q)).trans (hK.norm_sub_le hp hq)
    have hy := (hJ.norm_sub_le p.2 q.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) J.coe_nonneg)
    simp only [dist_eq_norm, NNReal.coe_add, add_mul]
    apply max_le
    · change ‖-(G p).1 - -(G q).1‖ ≤ _
      rw [show -(G p).1 - -(G q).1 = -((G p).1 - (G q).1) by abel, norm_neg]
      exact h₁.trans (le_add_of_nonneg_left (mul_nonneg J.coe_nonneg (norm_nonneg _)))
    · change ‖-Y ρ p.2 - (G p).2 - (-Y ρ q.2 - (G q).2)‖ ≤ _
      rw [show -Y ρ p.2 - (G p).2 - (-Y ρ q.2 - (G q).2) =
        -(Y ρ p.2 - Y ρ q.2) - ((G p).2 - (G q).2) by abel]
      exact (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hy h₂)
  obtain ⟨m, hm⟩ := hinf
  let z₀ : H × H := (x0, x1 + β • gradf x0)
  let B : ℝ := Real.sqrt (2 * (f x0 - m) + ‖z₀.2‖ ^ 2)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = 2 * (f x0 - m) + ‖z₀.2‖ ^ 2 :=
    Real.sq_sqrt (by linarith [hm x0, sq_nonneg ‖z₀.2‖])
  have hvel {ρ : ℝ} (hρ : 0 < ρ) {Z : ℝ → H × H} {T : ℝ}
      (hz₀ : Z 0 = z₀)
      (hZ : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt Z (F ρ (Z s)) (Set.Icc 0 T) s) :
      ∀ s ∈ Set.Icc 0 T, ‖(Z s).2‖ ≤ B := by
    intro s hs
    have he := henergy hρ hs.1 (fun t ht ↦
      (hZ t ⟨ht.1, ht.2.trans hs.2⟩).mono (Set.Icc_subset_Icc_right hs.2))
    rw [hz₀] at he
    have hle := hm (Z s).1
    exact le_of_sq_le_sq (by simpa [z₀] using (show ‖(Z s).2‖ ^ 2 ≤ B ^ 2 by
      change f (Z s).1 + _ ≤ f x0 + _ at he
      linarith only [hBsq, he, hle])) hB
  let A := B + β * ‖gradf x0‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hstate (T : ℝ) : ∃ C : ℝ,
      ∀ {ρ : ℝ} {Z : ℝ → H × H} {t : ℝ}, 0 < ρ → Z 0 = z₀ →
        (∀ s ∈ Set.Icc 0 t, HasDerivWithinAt Z (F ρ (Z s)) (Set.Icc 0 t) s) →
        0 ≤ t → t ≤ T → ‖Z t‖ ≤ C := by
    refine ⟨max (‖x0‖ + Real.sqrt (Real.exp T * A ^ 2)) B, ?_⟩
    intro ρ Z t hρ hz₀ hZ ht htT
    have hv := hvel hρ hz₀ hZ
    let P : H × H →L[ℝ] H := ContinuousLinearMap.fst ℝ H H
    let D (s : ℝ) := ‖(Z s).1 - x0‖ ^ 2
    let W (s : ℝ) := Real.exp (-s) * (D s + A ^ 2)
    have hd (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        HasDerivWithinAt D (2 * inner ℝ ((Z s).1 - x0)
          ((Z s).2 - β • gradf (Z s).1)) (Set.Icc 0 t) s := by
      have hp := P.hasFDerivAt.comp_hasDerivWithinAt s (hZ s hs)
      simpa only [D, P, F, G, neg_sub] using (hp.sub_const x0).norm_sq
    have hw (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        HasDerivWithinAt W (-Real.exp (-s) * (D s + A ^ 2) + Real.exp (-s) *
          (2 * inner ℝ ((Z s).1 - x0) ((Z s).2 - β • gradf (Z s).1))) (Set.Icc 0 t) s := by
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      exact he.hasDerivWithinAt.mul ((hd s hs).add_const (A ^ 2))
    have hanti : AntitoneOn W (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun s hs ↦ (hw s hs).continuousWithinAt)
        (fun s hs ↦ (hw s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      intro s hs
      have hsi : s ∈ Set.Icc 0 t := interior_subset hs
      have hn : Set.Icc 0 t ∈ nhds s :=
        Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior hs) interior_subset
      let x := (Z s).1
      let u := (Z s).2
      let y := x - x0
      have hmono := hmonotone x x0
      have hforce : ‖u - β • gradf x0‖ ≤ A := by
        have h := norm_sub_le u (β • gradf x0)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ] at h
        exact h.trans (add_le_add_left (hv s hsi) _)
      have hinner := real_inner_le_norm y (u - β • gradf x0)
      have hupper := mul_le_mul_of_nonneg_left hforce (norm_nonneg y)
      have hkey : 2 * inner ℝ y (u - β • gradf x) ≤ D s + A ^ 2 := by
        rw [show u - β • gradf x = (u - β • gradf x0) - β • (gradf x - gradf x0) by
          rw [smul_sub]; abel, inner_sub_right, real_inner_smul_right,
          real_inner_comm (gradf x - gradf x0) y]
        change 0 ≤ inner ℝ (gradf x - gradf x0) y at hmono
        change _ ≤ ‖y‖ ^ 2 + A ^ 2
        nlinarith only [hinner, hupper, mul_nonneg hβ.le hmono, sq_nonneg (‖y‖ - A)]
      rw [((hw s hsi).hasDerivAt hn).deriv]
      linarith only [mul_le_mul_of_nonneg_left hkey (Real.exp_pos (-s)).le]
    have hW := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hW₀ : W 0 = A ^ 2 := by simp [W, D, hz₀, z₀]
    rw [hW₀] at hW
    have hh := mul_le_mul_of_nonneg_left hW (Real.exp_pos t).le
    have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    change Real.exp t * (Real.exp (-t) * (D t + A ^ 2)) ≤ _ at hh
    rw [← mul_assoc, he, one_mul] at hh
    have hdist : ‖(Z t).1 - x0‖ ^ 2 ≤ Real.exp T * A ^ 2 := by
      have hj := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htT) (sq_nonneg A)
      dsimp [D] at hh
      linarith only [hh, hj, sq_nonneg A]
    have hsqrt := Real.sq_sqrt (mul_nonneg (Real.exp_pos T).le (sq_nonneg A))
    apply max_le_max
    · exact (norm_le_norm_sub_add (Z t).1 x0).trans
        (by
          have hb := le_of_sq_le_sq (hdist.trans_eq hsqrt.symm) (Real.sqrt_nonneg _)
          linarith only [hb])
    · exact hv t ⟨ht, le_rfl⟩
  have happrox (ρ : ℝ) (hρ : 0 < ρ) : ∃ Z : ℝ → H × H, Z 0 = z₀ ∧
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt Z (F ρ (Z t)) (Set.Ici 0) t := by
    apply bounded_forward_solution (F ρ) z₀ (hFLip ρ hρ)
    intro Z T hT hz₀ hZ
    obtain ⟨C, hC⟩ := hstate T
    refine ⟨C, fun t ht ↦ ?_⟩
    have hsmall : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact hC hρ hz₀ (fun s hs ↦ (hZ s (hsmall hs)).mono hsmall) ht.1 ht.2.le
  let μ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hμ (n : ℕ) : 0 < μ n := by dsimp [μ]; positivity
  have hμlim : Tendsto μ atTop (nhds 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  choose Z hZ₀ hZ using fun n ↦ happrox (μ n) (hμ n)
  let L (n : ℕ) (s : ℝ) : H := Y (μ n) (Z n s).2
  have hFcontinuous : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro q
    let S := Metric.closedBall q 1
    obtain ⟨K, hK⟩ := hG S Metric.isBounded_closedBall
    have hs := Metric.closedBall_mem_nhds q zero_lt_one
    exact (hK.continuousOn q (mem_of_mem_nhds hs)).continuousAt hs
  have hbounds (T : ℝ) : ∃ R M : ℝ, ∃ K : NNReal,
      0 < R ∧ 0 ≤ M ∧ LipschitzOnWith K G (Metric.closedBall 0 R) ∧
      ∀ n s, s ∈ Set.Icc 0 T → ‖Z n s‖ ≤ R ∧ ‖L n s‖ ≤ M := by
    obtain ⟨C, hC⟩ := hstate T
    let R := max C 0 + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨K, hK⟩ := hG (Metric.closedBall 0 R) Metric.isBounded_closedBall
    obtain ⟨M, hM, hbound⟩ := hYbounded R hR
    refine ⟨R, M, K, hR, hM, hK, fun n s hs ↦ ?_⟩
    have hz := hC (hμ n) (hZ₀ n) (fun q hq ↦
      (hZ n q hq.1).mono (fun _ hr ↦ hr.1)) hs.1 hs.2
    have hz' : ‖Z n s‖ ≤ R := hz.trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    exact ⟨hz', hbound (μ n) (hμ n) _ ((norm_snd_le _).trans hz')⟩
  have hproper : ERealFunction.IsProper (fun u ↦ (φ u : EReal)) :=
    ⟨fun u ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩⟩
  have hcompare (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n m s, s ∈ Set.Icc 0 T →
      ‖Z n s - Z m s‖ ^ 2 ≤ C * (μ n + μ m) := by
    obtain ⟨R, M, K, hR, hM, hK, hbounded⟩ := hbounds T
    let k : ℝ := 4 * (K : ℝ)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    refine ⟨Real.exp (k * T) * (4 * M ^ 2) * max T 0, by positivity, ?_⟩
    intro n m s hs
    let p (r : ℝ) := (Z n r).1 - (Z m r).1
    let v (r : ℝ) := (Z n r).2 - (Z m r).2
    let D (r : ℝ) := ‖p r‖ ^ 2 + ‖v r‖ ^ 2
    let b := 4 * M ^ 2 * (μ n + μ m)
    have hb : 0 ≤ b := by dsimp [b]; positivity
    let Q (r : ℝ) := Real.exp (-k * r) * D r - b * r
    let I := Set.Icc (0 : ℝ) s
    let P : H × H →L[ℝ] H := ContinuousLinearMap.fst ℝ H H
    let U : H × H →L[ℝ] H := ContinuousLinearMap.snd ℝ H H
    have hD (r : ℝ) (hr : r ∈ I) :
        HasDerivWithinAt D (2 * inner ℝ (p r) ((F (μ n) (Z n r)).1 - (F (μ m) (Z m r)).1) +
          2 * inner ℝ (v r) ((F (μ n) (Z n r)).2 - (F (μ m) (Z m r)).2)) I r := by
      have hn := (hZ n r hr.1).mono (show I ⊆ Set.Ici 0 from fun _ ht ↦ ht.1)
      have hm := (hZ m r hr.1).mono (show I ⊆ Set.Ici 0 from fun _ ht ↦ ht.1)
      exact (((P.hasFDerivAt.comp_hasDerivWithinAt r hn).sub
        (P.hasFDerivAt.comp_hasDerivWithinAt r hm)).norm_sq).add
        (((U.hasFDerivAt.comp_hasDerivWithinAt r hn).sub
          (U.hasFDerivAt.comp_hasDerivWithinAt r hm)).norm_sq)
    have hQ (r : ℝ) (hr : r ∈ I) : DifferentiableWithinAt ℝ Q I r := by
      unfold Q
      exact ((((hasDerivAt_id r).const_mul (-k)).exp.hasDerivWithinAt.mul (hD r hr)).sub
        ((hasDerivAt_id r).const_mul b).hasDerivWithinAt).differentiableWithinAt
    have hanti : AntitoneOn Q I := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun r hr ↦ (hQ r hr).continuousWithinAt)
        (fun r hr ↦ (hQ r (interior_subset hr)).mono interior_subset)
      intro r hr
      have hri : r ∈ I := interior_subset hr
      have hn : I ∈ nhds r :=
        Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior hr) interior_subset
      have hbT : r ∈ Set.Icc 0 T := ⟨hri.1, hri.2.trans hs.2⟩
      have hz₁ := (hbounded n r hbT).1
      have hz₂ := (hbounded m r hbT).1
      have hforce := hK.norm_sub_le
        (by simpa [Metric.mem_closedBall] using hz₁ : Z n r ∈ Metric.closedBall 0 R)
        (by simpa [Metric.mem_closedBall] using hz₂ : Z m r ∈ Metric.closedBall 0 R)
      have hfirst := (norm_fst_le (G (Z n r) - G (Z m r))).trans hforce
      have hsecond := (norm_snd_le (G (Z n r) - G (Z m r))).trans hforce
      have hnorm : ‖Z n r - Z m r‖ ≤ ‖p r‖ + ‖v r‖ :=
        max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      have hg₁ := real_inner_le_norm (-((G (Z n r)).1 - (G (Z m r)).1)) (p r)
      have hg₂ := real_inner_le_norm (-((G (Z n r)).2 - (G (Z m r)).2)) (v r)
      rw [norm_neg, inner_neg_left] at hg₁ hg₂
      have hc₁ := mul_le_mul_of_nonneg_right
        (hfirst.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)) (norm_nonneg (p r))
      have hc₂ := mul_le_mul_of_nonneg_right
        (hsecond.trans (mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)) (norm_nonneg (v r))
      change ‖(G (Z n r)).1 - (G (Z m r)).1‖ * ‖p r‖ ≤
        (K : ℝ) * (‖p r‖ + ‖v r‖) * ‖p r‖ at hc₁
      change ‖(G (Z n r)).2 - (G (Z m r)).2‖ * ‖v r‖ ≤
        (K : ℝ) * (‖p r‖ + ‖v r‖) * ‖v r‖ at hc₂
      let U₁ := L n r
      let U₂ := L m r
      have hgraph₁ := hYgraph (μ n) (hμ n) (Z n r).2
      have hgraph₂ := hYgraph (μ m) (hμ m) (Z m r).2
      have hm := isMonotone_subdifferential _ hproper _ hgraph₁ _ hgraph₂
      change 0 ≤ inner ℝ (U₁ - U₂)
        (((Z n r).2 - μ n • U₁) - ((Z m r).2 - μ m • U₂)) at hm
      rw [show (Z n r).2 - μ n • U₁ - ((Z m r).2 - μ m • U₂) =
        v r - (μ n • U₁ - μ m • U₂) by dsimp [v]; abel,
        inner_sub_right _ (v r), inner_sub_right _ (μ n • U₁),
        real_inner_smul_right, real_inner_smul_right] at hm
      have hU₁ : ‖U₁‖ ≤ M := (hbounded n r hbT).2
      have hU₂ : ‖U₂‖ ≤ M := (hbounded m r hbT).2
      have hdiff : ‖U₁ - U₂‖ ≤ 2 * M := by
        exact (norm_sub_le _ _).trans (by linarith only [hU₁, hU₂])
      have hmin := real_inner_le_norm (-(U₁ - U₂)) U₁
      have hmax := real_inner_le_norm (U₁ - U₂) U₂
      rw [norm_neg, inner_neg_left] at hmin
      have hlow := mul_le_mul_of_nonneg_left (hmin.trans
        (mul_le_mul hdiff hU₁ (norm_nonneg _) (by positivity))) (hμ n).le
      have hupp := mul_le_mul_of_nonneg_left (hmax.trans
        (mul_le_mul hdiff hU₂ (norm_nonneg _) (by positivity))) (hμ m).le
      have hYineq : -(2 * M ^ 2 * (μ n + μ m)) ≤ inner ℝ (U₁ - U₂) (v r) := by
        linarith only [hm, hlow, hupp]
      have hineq : 2 * inner ℝ (p r) ((F (μ n) (Z n r)).1 - (F (μ m) (Z m r)).1) +
          2 * inner ℝ (v r) ((F (μ n) (Z n r)).2 - (F (μ m) (Z m r)).2) ≤
          k * D r + b := by
        have he₁ : (F (μ n) (Z n r)).1 - (F (μ m) (Z m r)).1 =
            -((G (Z n r)).1 - (G (Z m r)).1) := by dsimp [F]; abel
        have he₂ : (F (μ n) (Z n r)).2 - (F (μ m) (Z m r)).2 =
            -(U₁ - U₂) - ((G (Z n r)).2 - (G (Z m r)).2) := by
          change -U₁ - _ - (-U₂ - _) = _
          abel
        rw [he₁, he₂, real_inner_comm (-(U₁ - U₂) - _) (v r),
          real_inner_comm (-_) (p r), inner_sub_left (-(U₁ - U₂)), inner_neg_left, inner_neg_left]
        dsimp [k, D, b]
        nlinarith only [hg₁, hg₂, hc₁, hc₂, hYineq,
          mul_nonneg K.coe_nonneg (sq_nonneg (‖p r‖ - ‖v r‖))]
      have hE : HasDerivAt (fun t : ℝ ↦ Real.exp (-k * t)) (Real.exp (-k * r) * (-k)) r := by
        simpa using ((hasDerivAt_id r).const_mul (-k)).exp
      have hqd := (hE.mul ((hD r hri).hasDerivAt hn)).sub ((hasDerivAt_id r).const_mul b)
      have hEbound : Real.exp (-k * r) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hri.1
      rw [show deriv Q r = _ from hqd.deriv]
      linarith only [mul_le_mul_of_nonneg_left hineq (Real.exp_pos (-k * r)).le,
        mul_le_mul_of_nonneg_right hEbound hb]
    have hi := hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hQ₀ : Q 0 = 0 := by simp [Q, D, p, v, hZ₀]
    rw [hQ₀, sub_nonpos] at hi
    have hexp : Real.exp (k * s) * Real.exp (-k * s) = 1 := by
      rw [neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hds := mul_le_mul_of_nonneg_left hi (Real.exp_pos (k * s)).le
    change Real.exp (k * s) * (Real.exp (-k * s) * D s) ≤ _ at hds
    rw [← mul_assoc, hexp, one_mul] at hds
    have hsq : ‖Z n s - Z m s‖ ^ 2 ≤ D s := by
      change (max ‖p s‖ ‖v s‖) ^ 2 ≤ _
      rcases le_total ‖p s‖ ‖v s‖ with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
    refine hsq.trans (hds.trans ?_)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hk)
    calc
      Real.exp (k * s) * (b * s) ≤ Real.exp (k * T) * (b * max T 0) :=
        mul_le_mul he (mul_le_mul_of_nonneg_left (hs.2.trans (le_max_left _ _)) hb)
          (mul_nonneg hb hs.1) (Real.exp_pos _).le
      _ = _ := by dsimp [b, k]; ring
  have hμanti : Antitone μ := by
    intro n m hnm
    change ((m : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹
    exact inv_anti₀ (by positivity : 0 < (n : ℝ) + 1)
      (add_le_add_left (Nat.cast_le.mpr hnm) 1)
  have hlimit (t : Set.Ici (0 : ℝ)) :
      ∃ x : H × H, Tendsto (fun n ↦ Z n t) atTop (nhds x) := by
    obtain ⟨C, hC, hcompare⟩ := hcompare t
    let e (n : ℕ) := Real.sqrt ((2 * C) * μ n)
    have he : Tendsto e atTop (nhds 0) := by
      simpa [e] using Real.continuous_sqrt.continuousAt.tendsto.comp (hμlim.const_mul (2 * C))
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0 e _ he
    intro n m N hn hm
    have h := hcompare n m t ⟨t.property, le_rfl⟩
    have hb : C * (μ n + μ m) ≤ (2 * C) * μ N := by
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (hμanti hn) (hμanti hm)) hC]
    rw [dist_eq_norm]
    exact le_of_sq_le_sq ((h.trans hb).trans_eq
      (Real.sq_sqrt (by have := hμ N; positivity)).symm) (Real.sqrt_nonneg _)
  choose z hz using hlimit
  let q (t : ℝ) : H × H := z ⟨max t 0, le_max_right t 0⟩
  have hq (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n ↦ Z n t) atTop (nhds (q t)) := by
    simpa [q, max_eq_left ht] using hz ⟨t, ht⟩
  have hq₀ : q 0 = z₀ := tendsto_nhds_unique (hq 0 le_rfl)
    (tendsto_const_nhds.congr fun n ↦ (hZ₀ n).symm)
  have hspeed (T : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ n s, s ∈ Set.Icc 0 T → ‖F (μ n) (Z n s)‖ ≤ C := by
    obtain ⟨R, M, K, hR, hM, hK, hbounded⟩ := hbounds T
    let C := (K : ℝ) * R + ‖G 0‖
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨M + C, by positivity, ?_⟩
    intro n s hs
    let u := Z n s
    have hu : u ∈ Metric.closedBall 0 R := by
      simpa [u, Metric.mem_closedBall] using (hbounded n s hs).1
    have h₀ : (0 : H × H) ∈ Metric.closedBall 0 R := by simp [hR.le]
    have h := hK.norm_sub_le hu h₀
    rw [sub_zero] at h
    have hg : ‖G u‖ ≤ C := (norm_le_norm_sub_add (G u) (G 0)).trans
      (add_le_add_left (h.trans (mul_le_mul_of_nonneg_left (hbounded n s hs).1 K.coe_nonneg)) _)
    have hL := (hbounded n s hs).2
    change max ‖-(G u).1‖ ‖-L n s - (G u).2‖ ≤ M + C
    apply max_le
    · rw [norm_neg]
      exact ((norm_fst_le _).trans hg).trans (le_add_of_nonneg_left hM)
    · apply (norm_sub_le _ _).trans
      rw [norm_neg]
      exact add_le_add hL ((norm_snd_le _).trans hg)
  have hqLip (T : ℝ) : ∃ C : NNReal, LipschitzOnWith C q (Set.Icc 0 T) := by
    obtain ⟨C, hC, hspeed⟩ := hspeed T
    have hl (n : ℕ) : LipschitzOnWith ⟨C, hC⟩ (Z n) (Set.Icc 0 T) :=
      (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun t ht ↦ (hZ n t ht.1).mono (fun _ hr ↦ hr.1)) (hspeed n)
    refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro s hs t ht
    exact le_of_tendsto ((hq s hs.1).dist (hq t ht.1))
      (Eventually.of_forall fun n ↦ (hl n).dist_le_mul s hs t ht)
  have continuous_clamp {p : ℝ → H × H}
      (hp : ContinuousOn p (Set.Ici 0)) : Continuous (fun t ↦ p (max t 0)) :=
    hp.comp_continuous (continuous_id.max continuous_const) (fun t ↦ le_max_right t 0)
  have hZc (n : ℕ) : ContinuousOn (Z n) (Set.Ici 0) :=
    fun t ht ↦ (hZ n t ht).continuousWithinAt
  have hqc : Continuous q := by
    have hc : ContinuousOn q (Set.Ici 0) := by
      intro s hs
      obtain ⟨C, hL⟩ := hqLip (s + 1)
      apply (hL.continuousOn s ⟨hs, (lt_add_one s).le⟩).mono_of_mem_nhdsWithin
      have hh : Set.Iio (s + 1) ∈ nhdsWithin s (Set.Ici 0) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one s))
      filter_upwards [hh, self_mem_nhdsWithin] with t h₁ h₂
      exact ⟨h₂, h₁.le⟩
    simpa [q, max_assoc] using continuous_clamp hc
  have hcont (n : ℕ) : Continuous (fun t ↦ F (μ n) (Z n (max t 0))) := by
    obtain ⟨K, hY⟩ := hYlip (μ n) (hμ n)
    have hZ' := continuous_clamp (hZc n)
    have hGc := hFcontinuous.comp hZ'
    exact hGc.fst.neg.prodMk ((hY.continuous.comp hZ'.snd).neg.sub hGc.snd)
  have hdu (T : ℝ) (hT : 0 < T) : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T →
      DifferentiableAt ℝ (fun s ↦ (q s).2) t := by
    obtain ⟨C, hC, hspeed⟩ := hspeed T
    apply limit_primitive_differentiable_ae (M := C) hT hC (fun n ↦ (hcont n).snd)
      (u := fun n t ↦ (Z n t).2)
    · intro n t ht
      have hd := ((hZ n t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).snd
      simpa only [max_eq_left ht.1.le] using hd
    · exact fun n ↦ (hZc n).snd.mono (fun _ ht ↦ ht.1)
    · intro n t ht
      rw [max_eq_left ht.1]
      exact (norm_snd_le _).trans (hspeed n t ht)
    · exact fun t ht ↦ continuous_snd.continuousAt.tendsto.comp (hq t ht.1)
  have hpd (t : ℝ) (ht : t ∈ Set.Ici 0) :
      HasDerivWithinAt (fun s ↦ (q s).1) (-(G (q t)).1) (Set.Ici 0) t := by
    let k (p : H × H) : H := -(G p).1
    have hk : Continuous k := hFcontinuous.fst.neg
    have he : Set.EqOn (fun s ↦ (q s).1)
        (fun s ↦ z₀.1 + ∫ r in 0..s, k (q r)) (Set.Ici 0) := by
      intro s hs
      obtain ⟨C, _, hbound⟩ := hspeed s
      have hl := tendsto_integral_along_phase_limits (fun n ↦ continuous_clamp (hZc n)) hq k hk hs
        (C := C) (fun n u hu ↦
        (norm_fst_le (F (μ n) (Z n u))).trans (hbound n u hu))
      have hA (n : ℕ) : (∫ r in 0..s, k (Z n (max r 0))) =
          (Z n s).1 - (Z n 0).1 := by
        apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
          ((hZc n).fst.mono (fun _ ht ↦ ht.1)) _ ((hk.comp (continuous_clamp (hZc n))).intervalIntegrable 0 s)
        intro r hr
        let P : H × H →L[ℝ] H := ContinuousLinearMap.fst ℝ H H
        have h := P.hasFDerivAt.comp_hasDerivWithinAt r (hZ n r hr.1.le)
        change HasDerivWithinAt (fun u ↦ (Z n u).1) (k (Z n (max r 0))) (Set.Ioi r) r
        rw [max_eq_left hr.1.le]
        exact h.mono (fun _ hu ↦ hr.1.le.trans hu.le)
      have hl' : Tendsto (fun n ↦ (Z n s).1 - (Z n 0).1) atTop (nhds (∫ r in 0..s, k (q r))) :=
        hl.congr hA
      have hh := tendsto_nhds_unique
        ((continuous_fst.continuousAt.tendsto.comp (hq s hs)).sub
          (continuous_fst.continuousAt.tendsto.comp (hq 0 le_rfl))) hl'
      change (q s).1 = z₀.1 + ∫ r in 0..s, k (q r)
      rw [hq₀] at hh
      rw [← hh]
      abel
    have hkc := hk.comp hqc
    have hh := intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable 0 t)
      hkc.stronglyMeasurable.stronglyMeasurableAtFilter hkc.continuousAt
    exact (hh.const_add z₀.1).hasDerivWithinAt.congr he (he ht)
  have hinclusion : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (q t).2,
        HasDerivAt (fun s ↦ (q s).2) (-w - (G (q t)).2) t := by
    have hall : ∀ᵐ t ∂volume, ∀ n : ℕ, t ∈ Set.Ioo 0 ((n : ℝ) + 1) →
        DifferentiableAt ℝ (fun s ↦ (q s).2) t := ae_all_iff.mpr fun n ↦ hdu _ (by positivity)
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hall] with t ht ht₀
    have htpos : 0 < t := ht₀
    obtain ⟨n, hn⟩ := exists_nat_gt t
    let T : ℝ := (n : ℝ) + 1
    have htT : t < T := hn.trans (lt_add_one _)
    have hd := (ht n ⟨htpos, htT⟩).hasDerivAt
    let a := deriv (fun s ↦ (q s).2) t
    let w := -a - (G (q t)).2
    refine ⟨w, (mem_subdifferential_iff _ _ _).mpr ?_, ?_⟩
    · intro y
      obtain ⟨R, M, K, hR, hM, hK, hbound⟩ := hbounds T
      obtain ⟨B, hB⟩ := hφ.2.2.2.2 R hR
      let B' := max B 0
      have hB' : 0 ≤ B' := le_max_right _ _
      let C := (K : ℝ) * R + ‖G 0‖
      have hC : 0 ≤ C := by dsimp [C]; positivity
      let k (p : H × H) := inner ℝ (G p).2 (p.2 - y) + φ p.2 - φ y
      have hk : Continuous k := by
        exact ((hFcontinuous.snd.inner (continuous_snd.sub continuous_const)).add
          (hφ.1.comp continuous_snd)).sub continuous_const
      have hc (p : H × H) (hp : ‖p‖ ≤ R) : ‖(G p).2‖ ≤ C := by
        have h₀ : (0 : H × H) ∈ Metric.closedBall 0 R := by simp [hR.le]
        have hp' : p ∈ Metric.closedBall 0 R := by simpa [Metric.mem_closedBall] using hp
        have hh := hK.norm_sub_le hp' h₀
        rw [sub_zero] at hh
        exact (norm_snd_le _).trans ((norm_le_norm_sub_add (G p) (G 0)).trans
          (add_le_add_left (hh.trans (mul_le_mul_of_nonneg_left hp K.coe_nonneg)) _))
      have hreal {v g z : H}
          (h : g ∈ subdifferential (fun y ↦ (φ y : EReal)) v) :
          inner ℝ (z - v) g + φ v ≤ φ z := by
        have hh := (mem_subdifferential_iff _ _ _).mp h z
        change (inner ℝ (z - v) g : EReal) + (φ v : EReal) ≤ (φ z : EReal) at hh
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hh
        exact hh
      have hkbound (j : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
          ‖k (Z j s)‖ ≤ C * (R + ‖y‖) + B' * R + ‖φ y‖ := by
        let p := Z j s
        have hp : ‖p‖ ≤ R := (hbound j s hs).1
        have hv : ‖p.2‖ ≤ R := (norm_snd_le p).trans hp
        obtain ⟨b, hb, _, hbB⟩ := hB p.2 hv
        have hnorm := hreal (z := 0) hb
        rw [zero_sub, inner_neg_left, hφ.2.2.2.1] at hnorm
        have hφb : ‖φ p.2‖ ≤ B' * R := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφ.2.2.1 _)]
          exact (le_of_sub_nonpos (by linarith only [hnorm])).trans
            ((real_inner_le_norm _ _).trans
              (by
                rw [mul_comm]
                exact mul_le_mul (hbB.trans (le_max_left _ _)) hv (norm_nonneg _) hB'))
        have hdist := (norm_sub_le p.2 y).trans (add_le_add_left hv ‖y‖)
        apply (norm_sub_le _ _).trans
        apply add_le_add_left
        apply (norm_add_le _ _).trans
        exact add_le_add ((norm_inner_le_norm _ _).trans
          (mul_le_mul (hc p hp) hdist (norm_nonneg _) hC)) hφb
      let j (s : ℝ) := k (q s)
      let jn (m : ℕ) (s : ℝ) := k (Z m (max s 0))
      let Q (s : ℝ) := ‖(q s).2 - y‖ ^ 2 / 2 + ∫ r in 0..s, j r
      let Qn (m : ℕ) (s : ℝ) := ‖(Z m s).2 - y‖ ^ 2 / 2 +
        (∫ r in 0..s, jn m r) - μ m * (M * B') * s
      have hjc : Continuous j := hk.comp hqc
      have hjnc (m : ℕ) : Continuous (jn m) := hk.comp (continuous_clamp (hZc m))
      have hQn (m : ℕ) : AntitoneOn (Qn m) (Set.Icc 0 T) := by
        have hqc' : ContinuousOn (Qn m) (Set.Icc 0 T) := by
          apply ContinuousOn.sub _ (continuous_const.mul continuous_id).continuousOn
          have hprimc : Continuous (fun s ↦ ∫ r in 0..s, jn m r) := by
            refine continuous_iff_continuousAt.mpr fun s ↦ ?_
            exact (intervalIntegral.integral_hasDerivAt_right ((hjnc m).intervalIntegrable 0 s)
              (hjnc m).stronglyMeasurable.stronglyMeasurableAtFilter
              (hjnc m).continuousAt).continuousAt
          apply ContinuousOn.add _ hprimc.continuousOn
          exact (((hZc m).snd.sub continuousOn_const).norm.pow 2).div_const 2 |>.mono
            (fun _ hs ↦ hs.1)
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hqc'
        · intro s hs
          have hsI : s ∈ Set.Ioo (0 : ℝ) T := by simpa only [interior_Icc] using hs
          have hs' : 0 < s := hsI.1
          have hu : HasDerivAt (fun r ↦ (Z m r).2) (F (μ m) (Z m s)).2 s :=
            (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt s
              ((hZ m s hs'.le).hasDerivAt (Ici_mem_nhds hs'))
          have hj' := intervalIntegral.integral_hasDerivAt_right ((hjnc m).intervalIntegrable 0 s)
            (hjnc m).stronglyMeasurable.stronglyMeasurableAtFilter (hjnc m).continuousAt
          exact ((((hu.sub_const y).norm_sq.div_const 2).add hj').sub
            ((hasDerivAt_id s).const_mul (μ m * (M * B')))).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsI : s ∈ Set.Ioo (0 : ℝ) T := by simpa only [interior_Icc] using hs
          have hs' : 0 < s := hsI.1
          have hsi : s ∈ Set.Icc 0 T := ⟨hs'.le, hsI.2.le⟩
          have hu : HasDerivAt (fun r ↦ (Z m r).2) (F (μ m) (Z m s)).2 s :=
            (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt s
              ((hZ m s hs'.le).hasDerivAt (Ici_mem_nhds hs'))
          have hj' := intervalIntegral.integral_hasDerivAt_right ((hjnc m).intervalIntegrable 0 s)
            (hjnc m).stronglyMeasurable.stronglyMeasurableAtFilter (hjnc m).continuousAt
          have hd' := (((hu.sub_const y).norm_sq.div_const 2).add hj').sub
            ((hasDerivAt_id s).const_mul (μ m * (M * B')))
          let v := (Z m s).2
          let b := L m s
          let v' := v - μ m • b
          have hb : b ∈ subdifferential (fun y ↦ (φ y : EReal)) v' :=
            hYgraph (μ m) (hμ m) v
          have hv : ‖v‖ ≤ R := (norm_snd_le _).trans (hbound m s hsi).1
          obtain ⟨c, hc', _, hcB⟩ := hB v hv
          have h₁ := hreal (z := y) hb
          have h₂ := hreal (z := v') hc'
          have hh : inner ℝ (y - v') b = inner ℝ (y - v) b + μ m * ‖b‖ ^ 2 := by
            rw [show y - v' = (y - v) + μ m • b by dsimp [v']; abel,
              inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
          rw [hh] at h₁
          have hsign := mul_nonneg (hμ m).le (sq_nonneg ‖b‖)
          rw [show v' - v = -(μ m • b) by dsimp [v']; abel, inner_neg_left,
            real_inner_smul_left] at h₂
          have hbc : inner ℝ b c ≤ M * B' := (real_inner_le_norm b c).trans
            (mul_le_mul (hbound m s hsi).2 (hcB.trans (le_max_left B 0)) (norm_nonneg c) hM)
          have hbound' := mul_le_mul_of_nonneg_left hbc (hμ m).le
          rw [show deriv (Qn m) s = _ from hd'.deriv]
          change 2 * inner ℝ (v - y) (-b - (G (Z m s)).2) / 2 + jn m s -
            μ m * (M * B') * 1 ≤ 0
          have hje : jn m s = inner ℝ (G (Z m s)).2 (v - y) + φ v - φ y := by
            simp [jn, k, v, max_eq_left hs'.le]
          rw [hje, real_inner_comm (-b - (G (Z m s)).2) (v - y), inner_sub_left,
            inner_neg_left, ← inner_neg_right, neg_sub, real_inner_comm (y - v) b]
          linarith only [h₁, h₂, hsign, hbound']
      have hQlim (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
          Tendsto (fun m ↦ Qn m s) atTop (nhds (Q s)) := by
        have hv := continuous_snd.continuousAt.tendsto.comp (hq s hs.1)
        have hn := (hv.sub_const y).norm.pow 2
        have hi := tendsto_integral_along_phase_limits (fun n ↦ continuous_clamp (hZc n)) hq k hk
          hs.1 (fun m r hr ↦ hkbound m r ⟨hr.1, hr.2.trans hs.2⟩)
        have he := (hμlim.mul_const (M * B')).mul_const s
        simpa only [Qn, Q, j, jn, zero_mul, sub_zero] using ((hn.div_const 2).add hi).sub he
      have hQ : AntitoneOn Q (Set.Icc 0 T) := fun s hs r hr hsr ↦
        le_of_tendsto_of_tendsto (hQlim r hr) (hQlim s hs)
          (Eventually.of_forall fun m ↦ hQn m hs hr hsr)
      have hi := intervalIntegral.integral_hasDerivAt_right (hjc.intervalIntegrable 0 t)
        hjc.stronglyMeasurable.stronglyMeasurableAtFilter hjc.continuousAt
      have hQd : HasDerivAt Q (2 * inner ℝ ((q t).2 - y) a / 2 + j t) t :=
        ((hd.sub_const y).norm_sq.div_const 2).add hi
      have hnon := hQ.derivWithin_nonpos (x := t)
      rw [hQd.hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds htpos htT))] at hnon
      change (inner ℝ (y - (q t).2) w : EReal) + (φ (q t).2 : EReal) ≤ (φ y : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp [j, k] at hnon
      rw [show y - (q t).2 = -((q t).2 - y) by abel, inner_neg_left]
      dsimp [w]
      rw [inner_sub_right, inner_neg_right, real_inner_comm (G (q t)).2 ((q t).2 - y)]
      linarith only [hnon]
    · have hw : -w - (G (q t)).2 = a := by dsimp [w]; abel
      rw [hw]
      exact hd
  have hexists : ∃ x : Set.Ici (0 : ℝ) → H,
      x ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ = x0 ∧
      ∃ v a : ℝ → H, v 0 = x1 ∧
        ContinuousOn v (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun s : ℝ ↦ x ⟨max s 0, le_max_right s 0⟩) (v t) (Set.Ici 0) t) ∧
        (∀ T : ℝ, 0 < T → ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T)) ∧
        (∀ T : ℝ, 0 < T → MemLp a ⊤ (volume.restrict (Set.Ioo 0 T))) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
          let z := x ⟨max t 0, le_max_right t 0⟩
          HasDerivAt v (a t) t ∧
          ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf z),
            a t + w + β • hessf z (v t) + gradf z = 0 := by
    let v (s : ℝ) : H := -(G (q s)).1
    let a := deriv v
    have hvc : Continuous v := (hFcontinuous.comp hqc).fst.neg
    have hvl (T : ℝ) (_ : 0 < T) : ∃ K : NNReal, LipschitzOnWith K v (Set.Icc 0 T) := by
      let S := q '' Set.Icc (0 : ℝ) T
      obtain ⟨K, hK⟩ := hG S (isCompact_Icc.image hqc).isBounded
      obtain ⟨J, hJ⟩ := hqLip T
      have hl := hK.comp hJ (Set.mapsTo_image q _)
      refine ⟨K * J, LipschitzOnWith.of_dist_le_mul ?_⟩
      intro s hs t ht
      have hn := (norm_fst_le (G (q s) - G (q t))).trans (hl.norm_sub_le hs ht)
      simp only [dist_eq_norm, v]
      rwa [show -(G (q s)).1 - -(G (q t)).1 =
        -((G (q s) - G (q t)).1) by change _ = -((G (q s)).1 - (G (q t)).1); abel, norm_neg]
    have hxi : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        HasDerivAt v (a t) t ∧
          ∃ w ∈ subdifferential (fun y ↦ (φ y : EReal)) (v t + β • gradf (q t).1),
            a t + w + β • hessf (q t).1 (v t) + gradf (q t).1 = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hinclusion] with t ht hinc
      obtain ⟨w, hw, hd⟩ := hinc
      have hvel : v t = (q t).2 - β • gradf (q t).1 := by simp [v, G, neg_sub]
      have ht₀ : 0 < t := ht
      have hxt : HasDerivAt (fun s ↦ (q s).1) (v t) t :=
        (hpd t (Set.mem_Ici.mpr ht₀.le)).hasDerivAt (Ici_mem_nhds ht₀)
      have hg := (hhessf (q t).1).comp_hasDerivAt t hxt
      have heq : v = (fun s ↦ (q s).2 - β • gradf (q s).1) := by
        funext s
        simp [v, G, neg_sub]
      have hd' : HasDerivAt v
          (-w - (G (q t)).2 - β • hessf (q t).1 (v t)) t := by
        exact (hd.sub (hg.const_smul β)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (congrFun heq))
      have ha : a t = -w - (G (q t)).2 - β • hessf (q t).1 (v t) := hd'.deriv
      have hh : v t + β • gradf (q t).1 = (q t).2 := by rw [hvel]; abel
      refine ⟨ha.symm ▸ hd', w, hh.symm ▸ hw, ?_⟩
      rw [ha]
      dsimp [G]
      abel
    refine ⟨(fun t ↦ (z t).1), ?_, v, a, ?_, hvc.continuousOn, hpd, hvl, ?_, hxi⟩
    · simpa only [q, max_self] using congrArg Prod.fst hq₀
    · have h := congrArg (fun p ↦ -(G p).1) hq₀
      simpa [v, G, z₀] using h
    · intro T hT
      obtain ⟨K, hK⟩ := hvl T hT
      have hμ : volume.restrict (Set.Ioo (0 : ℝ) T) ≤ volume.restrict (Set.Ioi 0) :=
        Measure.restrict_mono (fun _ ht ↦ ht.1) le_rfl
      apply MemLp.of_bound (stronglyMeasurable_deriv v).aestronglyMeasurable (K : ℝ)
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hxi.filter_mono (ae_mono hμ)]
        with t ht h
      exact h.1.le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hK
  obtain ⟨x, hx, v, a, hv, hvc, hxd, hvl, ha, hxi⟩ := hexists
  refine ⟨x, ⟨hx, v, a, hv, hvc, hxd, hvl, ha, hxi⟩, ?_⟩
  rintro y ⟨hy, w, b, hw, hwc, hyd, hwl, hb, hyi⟩
  let ext (p : Set.Ici (0 : ℝ) → H) (t : ℝ) := p ⟨max t 0, le_max_right t 0⟩
  have hx₀ : ext x 0 = x0 := by simpa [ext] using hx
  have hy₀ : ext y 0 = x0 := by simpa [ext] using hy
  have hu₀ := (phase_initial hy₀ hw).trans (phase_initial hx₀ hv).symm
  have position_equation {p q : ℝ → H}
      (hp : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (q t) (Set.Ici 0) t) :
      ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt p (-(G (p t, q t + β • gradf (p t))).1) (Set.Ici 0) t := by
    intro t ht
    simpa [G, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hp t ht
  have heq := phase_eq_of_same_initial φ G hG (hy₀.trans hx₀.symm) hu₀
    (position_equation hyd) (position_equation hxd) (phase_lipschitz hyd hwc hwl)
    (phase_lipschitz hxd hvc hvl) (phase_equation hyd hyi) (phase_equation hxd hxi)
  funext s
  have hs₀ : 0 ≤ (s : ℝ) := s.property
  have hs := heq (x := (s : ℝ)) s.property
  simpa only [ext, max_eq_left hs₀, Subtype.coe_eta] using hs
