import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_1
import Mathlib

open MeasureTheory
open scoped Pointwise

/-! Lemma A.1, global well-posedness of the regularized Cauchy problem. -/

private theorem regularized_phase_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (alpha t0 lowerLambda : ℝ)
    (ht0 : 0 < t0) (hlower : 0 < lowerLambda)
    (t rho : ℝ) (ht : t0 ≤ t) (hrho : lowerLambda ≤ rho) (f : H) :
    let Y := A.yosidaRegularization hA rho (hlower.trans_le hrho)
    let F (w : H × H) := (w.2, -(alpha / t) • w.2 - Y w.1 + f)
    ∀ u v, ‖F u - F v‖ ≤ (1 + |alpha| / t0 + 1 / lowerLambda) * ‖u - v‖ := by
  dsimp only
  intro u v
  let Y := A.yosidaRegularization hA rho (hlower.trans_le hrho)
  let L := 1 + |alpha| / t0 + 1 / lowerLambda
  have htpos : 0 < t := ht0.trans_le ht
  have hρpos : 0 < rho := hlower.trans_le hrho
  have hα : |-(alpha / t)| ≤ |alpha| / t0 := by
    rw [abs_neg, abs_div, abs_of_pos htpos]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht0 ht
  have hdiv : 1 / rho ≤ 1 / lowerLambda := one_div_le_one_div_of_le hlower hrho
  have hy : ‖Y u.1 - Y v.1‖ ≤ (1 / lowerLambda) * ‖u - v‖ := calc
    _ ≤ (1 / rho) * ‖u.1 - v.1‖ :=
      (SetValuedOperator.yosidaRegularization_properties A hA rho hρpos).2.1 _ _
    _ ≤ (1 / lowerLambda) * ‖u - v‖ :=
      mul_le_mul hdiv (norm_fst_le (u - v)) (norm_nonneg _) (by positivity)
  have hv : ‖-(alpha / t) • (u.2 - v.2)‖ ≤ (|alpha| / t0) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hα (norm_snd_le (u - v)) (norm_nonneg _) (by positivity)
  change ‖(u.2 - v.2,
    (-(alpha / t) • u.2 - Y u.1 + f) - (-(alpha / t) • v.2 - Y v.1 + f))‖ ≤
    L * ‖u - v‖
  have hsub : (-(alpha / t) • u.2 - Y u.1 + f) - (-(alpha / t) • v.2 - Y v.1 + f) =
      -(alpha / t) • (u.2 - v.2) - (Y u.1 - Y v.1) := by
    rw [smul_sub]
    abel
  rw [hsub, Prod.norm_def]
  apply max_le
  · have hL : 1 ≤ L := by
      have hα0 : 0 ≤ |alpha| / t0 := by positivity
      have hlowerInv : 0 ≤ 1 / lowerLambda := by positivity
      dsimp [L]
      linarith
    exact (norm_snd_le (u - v)).trans
      (by simpa using mul_le_mul_of_nonneg_right hL (norm_nonneg (u - v)))
  · calc
      _ ≤ ‖-(alpha / t) • (u.2 - v.2)‖ + ‖Y u.1 - Y v.1‖ := norm_sub_le _ _
      _ ≤ (|alpha| / t0) * ‖u - v‖ + (1 / lowerLambda) * ‖u - v‖ := add_le_add hv hy
      _ ≤ L * ‖u - v‖ := by dsimp [L]; nlinarith [norm_nonneg (u - v)]

private theorem regularized_norm_ac {H : Type*} [NormedAddCommGroup H]
    {g : ℝ → H} {a b : ℝ} (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖g t‖) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := hg ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (hsum E hE hlen)⟩
  apply Finset.sum_le_sum
  intro i _
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

private theorem regularized_strong_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {t0 : ℝ} {rhs : ℝ → H → H → H} {x0 v0 : H}
    {L : ℝ} (hL : 0 ≤ L)
    (hphase : ∀ t ≥ t0, ∀ u v : H × H,
      ‖(u.2, rhs t u.1 u.2) - (v.2, rhs t v.1 v.2)‖ ≤ L * ‖u - v‖)
    {x y : ℝ → H} (hx : StrongSecondOrderSolution H x t0 rhs x0 v0)
    (hy : StrongSecondOrderSolution H y t0 rhs x0 v0) :
    Set.EqOn y x (Set.Ici t0) := by
  intro T hT
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hT) with rfl | hT
  · exact hy.initial_position.trans hx.initial_position.symm
  let D := Set.Ici t0
  let vx := derivWithin x D
  let vy := derivWithin y D
  let u (t : ℝ) := y t - x t
  let v (t : ℝ) := vy t - vx t
  let q (t : ℝ) := ‖u t‖ ^ 2 + ‖v t‖ ^ 2
  let C := 2 * (1 + L)
  let e (t : ℝ) := Real.exp (-C * t)
  let w (t : ℝ) := e t * q t
  have hu : AbsolutelyContinuousOnInterval (fun t => ‖u t‖) t0 T :=
    regularized_norm_ac ((hy.x_locally_absolutely_continuous T hT).sub
      (hx.x_locally_absolutely_continuous T hT))
  have hv : AbsolutelyContinuousOnInterval (fun t => ‖v t‖) t0 T :=
    regularized_norm_ac ((hy.velocity_locally_absolutely_continuous T hT).sub
      (hx.velocity_locally_absolutely_continuous T hT))
  have hq : AbsolutelyContinuousOnInterval q t0 T := by
    simpa only [q, pow_two] using (hu.mul hu).add (hv.mul hv)
  have he : ContDiff ℝ 1 e := by
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hw : AbsolutelyContinuousOnInterval w t0 T :=
    he.contDiffOn.absolutelyContinuousOnInterval.mul hq
  have hw0 : w t0 = 0 := by
    have hxv := hx.initial_velocity.derivWithin (uniqueDiffWithinAt_Ici t0)
    have hyv := hy.initial_velocity.derivWithin (uniqueDiffWithinAt_Ici t0)
    simp [w, q, u, v, vx, vy, D, hx.initial_position, hy.initial_position, hxv, hyv]
  have hnonpos : deriv w ≤ᵐ[volume.restrict (Set.Ioc t0 T)] 0 := by
    have hxe := hx.equation_ae
    have hye := hy.equation_ae
    rw [ae_restrict_iff' measurableSet_Ioi] at hxe hye
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hxe, hye] with t hxt hyt ht
    have htn := Ici_mem_nhds ht.1
    obtain ⟨hxd, hxdd⟩ := hxt ht.1
    obtain ⟨hyd, hydd⟩ := hyt ht.1
    let b := rhs t (y t) (vy t) - rhs t (x t) (vx t)
    have hud : HasDerivAt u (v t) t :=
      (hyd.hasDerivWithinAt.hasDerivAt htn).sub (hxd.hasDerivWithinAt.hasDerivAt htn)
    have hvd : HasDerivAt v b t := (hydd.hasDerivAt htn).sub (hxdd.hasDerivAt htn)
    let M := max ‖u t‖ ‖v t‖
    have hb : ‖b‖ ≤ L * M := by
      have hn : ‖b‖ ≤ ‖(v t, b)‖ := norm_snd_le (v t, b)
      exact hn.trans (hphase t ht.1.le (y t, vy t) (x t, vx t))
    have huM : ‖u t‖ ≤ M := le_max_left _ _
    have hvM : ‖v t‖ ≤ M := le_max_right _ _
    have hM : 0 ≤ M := (norm_nonneg _).trans huM
    have hM2 : M ^ 2 ≤ q t := by
      dsimp [M, q]
      rcases le_total ‖u t‖ ‖v t‖ with h | h
      · rw [max_eq_right h]
        linarith [sq_nonneg ‖u t‖]
      · rw [max_eq_left h]
        nlinarith [sq_nonneg ‖v t‖]
    have hinner1 : inner ℝ (u t) (v t) ≤ M * M :=
      (real_inner_le_norm _ _).trans (mul_le_mul huM hvM (norm_nonneg _) hM)
    have hinner2 : inner ℝ (v t) b ≤ M * (L * M) :=
      (real_inner_le_norm _ _).trans (mul_le_mul hvM hb (norm_nonneg _) hM)
    have hsum : 2 * inner ℝ (u t) (v t) + 2 * inner ℝ (v t) b ≤ C * q t := by
      have hCM := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ C by dsimp [C]; positivity)
      dsimp [C] at *
      nlinarith
    have hqd : HasDerivAt q (2 * inner ℝ (u t) (v t) + 2 * inner ℝ (v t) b) t :=
      hud.norm_sq.add hvd.norm_sq
    have hed : HasDerivAt e (e t * -C) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-C)).exp
    have hwd := (hed.mul hqd).deriv
    change deriv (e * q) t ≤ 0
    rw [hwd]
    have hh := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (-C * t)).le
    change e t * _ ≤ e t * _ at hh
    linarith
  have hdiff : w T - w t0 ≤ 0 := by
    rw [← hw.integral_deriv_eq_sub, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_nonpos_of_ae_restrict hnonpos
  rw [hw0, sub_zero] at hdiff
  change e T * q T ≤ 0 at hdiff
  have hqT : q T ≤ 0 := nonpos_of_mul_nonpos_right hdiff (Real.exp_pos _)
  have huT : ‖u T‖ = 0 := by
    dsimp [q] at hqT
    nlinarith [sq_nonneg ‖v T‖, norm_nonneg (u T)]
  exact sub_eq_zero.mp (norm_eq_zero.mp huT)

open scoped NNReal Topology
open Filter Set

private theorem regularized_integral_fixed_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (x0 : E) {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Set.Icc a b, ∀ x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hInt : ∀ x : ℝ → E, ContinuousOn x (Set.Icc a b) →
      IntervalIntegrable (fun t => F t (x t)) volume a b) :
    let Sol (x : ℝ → E) := ContinuousOn x (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b, x t = x0 + ∫ s in a..t, F s (x s)
    ∃ x, Sol x ∧ ∀ y, Sol y → Set.EqOn y x (Set.Icc a b) := by
  let D := Set.Icc a b
  letI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc (a := a) (b := b))
  let κ := 2 * (L + 1)
  have hκ : 0 < κ := by dsimp [κ]; linarith
  let W (t : ℝ) := Real.exp (κ * (t - a))
  let V (t : ℝ) := Real.exp (-(κ * (t - a)))
  have hW : Continuous W := by dsimp [W]; fun_prop
  have hV : Continuous V := by dsimp [V]; fun_prop
  have hVW (t : ℝ) : V t * W t = 1 := by simp [V, W, ← Real.exp_add]
  let clip (t : ℝ) : D := ⟨max a (min b t), le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclip : Continuous clip := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  have hclip_eq {t : ℝ} (ht : t ∈ D) : clip t = ⟨t, ht⟩ :=
    Subtype.ext (by dsimp [clip]; rw [min_eq_right ht.2, max_eq_right ht.1])
  let X (g : C(D, E)) (t : ℝ) := W t • g (clip t)
  have hX (g : C(D, E)) : Continuous (X g) := hW.smul (g.continuous.comp hclip)
  have hi (g : C(D, E)) : IntervalIntegrable (fun t => F t (X g t)) volume a b :=
    hInt _ (hX g).continuousOn
  let P (g : C(D, E)) (t : ℝ) := x0 + ∫ s in a..t, F s (X g s)
  have hP (g : C(D, E)) : ContinuousOn (P g) D := by
    have hp := intervalIntegral.continuousOn_primitive_interval' (hi g) Set.left_mem_uIcc
    rw [Set.uIcc_of_le hab] at hp
    exact continuousOn_const.add hp
  let T (g : C(D, E)) : C(D, E) :=
    ⟨fun t => V t • P g t, (hV.continuousOn.smul (hP g)).restrict⟩
  let K : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hcon : ContractingWith K T := by
    refine ⟨by exact_mod_cast (show (1 / 2 : ℝ) < 1 by norm_num),
      LipschitzWith.of_dist_le_mul fun g h => ?_⟩
    simp only [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    have ht := t.property
    have ht' : (t : ℝ) ∈ Set.uIcc a b := by rwa [Set.uIcc_of_le hab]
    have hi₁ := (hi g).mono_set (Set.uIcc_subset_uIcc_left ht')
    have hi₂ := (hi h).mono_set (Set.uIcc_subset_uIcc_left ht')
    let R := ‖g - h‖
    have hdiff : ‖∫ s in a..(t : ℝ), F s (X g s) - F s (X h s)‖ ≤
        ∫ s in a..(t : ℝ), (L * R) * W s := by
      apply intervalIntegral.norm_integral_le_of_norm_le ht.1
      · filter_upwards with s hs
        have hsD : s ∈ D := ⟨hs.1.le, hs.2.trans ht.2⟩
        calc
          _ ≤ L * ‖X g s - X h s‖ := hLip s hsD _ _
          _ = L * (W s * ‖(g - h) (clip s)‖) := by
            rw [show X g s - X h s = W s • ((g - h) (clip s)) from smul_sub .. |>.symm,
              norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          _ ≤ L * (W s * R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((g - h).norm_coe_le_norm (clip s)) (Real.exp_pos _).le) hL
          _ = (L * R) * W s := by ring
      · exact (continuous_const.mul hW).intervalIntegrable _ _
    have hWint : (∫ s in a..(t : ℝ), W s) = (W t - 1) / κ := by
      have hder (s : ℝ) : HasDerivAt (fun u => W u / κ) (W s) s := by
        have hlin : HasDerivAt (fun u => κ * (u - a)) κ s := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const a).const_mul κ
        simpa only [W, mul_div_cancel_right₀ _ hκ.ne'] using hlin.exp.div_const κ
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s)
        (hW.intervalIntegrable _ _), ← sub_div]
      simp [W]
    have hgrad : ‖(T g - T h) t‖ = V t *
        ‖∫ s in a..(t : ℝ), F s (X g s) - F s (X h s)‖ := by
      change ‖V t • P g t - V t • P h t‖ = _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        intervalIntegral.integral_sub hi₁ hi₂]
      congr 2
      dsimp [P]
      abel
    rw [hgrad]
    calc
      _ ≤ V t * (∫ s in a..(t : ℝ), (L * R) * W s) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
      _ = (L * R) * ((1 - V t) / κ) := by
        rw [intervalIntegral.integral_const_mul, hWint]
        have he : V t * (W t - 1) = 1 - V t := by rw [mul_sub, hVW, mul_one]
        rw [← he]
        ring
      _ ≤ (K : ℝ) * R := by
        have hVnn : 0 ≤ V t := (Real.exp_pos _).le
        have hhalf : L * (1 - V t) ≤ (1 / 2 : ℝ) * κ := by
          dsimp [κ]
          nlinarith [mul_nonneg hL hVnn]
        change (L * R) * ((1 - V t) / κ) ≤ (1 / 2 : ℝ) * R
        rw [← mul_div_assoc, div_le_iff₀ hκ]
        nlinarith [mul_le_mul_of_nonneg_right hhalf (norm_nonneg (g - h))]
  let g := ContractingWith.fixedPoint T hcon
  have hg : T g = g := hcon.fixedPoint_isFixedPt
  have hx (t : ℝ) (ht : t ∈ D) : X g t = P g t := by
    have h := congrArg (fun z : C(D, E) => z ⟨t, ht⟩) hg
    change V t • P g t = g ⟨t, ht⟩ at h
    change W t • g (clip t) = P g t
    rw [hclip_eq ht, ← h, smul_smul, mul_comm, hVW, one_smul]
  refine ⟨X g, ⟨(hX g).continuousOn, hx⟩, ?_⟩
  rintro y ⟨hy, hye⟩
  let f : C(D, E) :=
    ⟨fun t => V t • y t, (hV.continuousOn.smul hy).restrict⟩
  have hfy (t : ℝ) (ht : t ∈ D) : X f t = y t := by
    change W t • f (clip t) = y t
    rw [hclip_eq ht]
    change W t • (V t • y t) = y t
    rw [smul_smul, mul_comm, hVW, one_smul]
  have hf : T f = f := by
    ext t
    change V t • P f t = V t • y t
    congr 1
    rw [hye t t.property]
    dsimp only [P]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.property.1] at hs
    change F s (X f s) = F s (y s)
    rw [hfy s ⟨hs.1, hs.2.trans t.property.2⟩]
  have hfg : f = g := hcon.fixedPoint_unique hf
  exact fun t ht => (hfy t ht).symm.trans (congrArg (fun z => X z t) hfg)

private theorem regularized_global_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E → E) (x0 : E) {a L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ t ≥ a, ∀ x y, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hInt : ∀ b > a, ∀ x : ℝ → E, ContinuousOn x (Set.Icc a b) →
      IntervalIntegrable (fun t => F t (x t)) volume a b) :
    ∃ x : ℝ → E, ContinuousOn x (Set.Ici a) ∧
      ∀ t ≥ a, x t = x0 + ∫ s in a..t, F s (x s) := by
  classical
  have hfinite (b : ℝ) (hb : a < b) :=
    regularized_integral_fixed_point F x0 hb.le hL (fun t ht => hLip t ht.1) (hInt b hb)
  choose u hu huniq using hfinite
  have hcompat {b c : ℝ} (hb : a < b) (hbc : b ≤ c) :
      Set.EqOn (u c (hb.trans_le hbc)) (u b hb) (Set.Icc a b) := by
    have hsubset : Set.Icc a b ⊆ Set.Icc a c := fun _ ht => ⟨ht.1, ht.2.trans hbc⟩
    exact huniq b hb _ ⟨(hu c _).1.mono hsubset, fun t ht => (hu c _).2 t (hsubset ht)⟩
  let x (t : ℝ) := u (max (a + 1) t) (by linarith [le_max_left (a + 1) t]) t
  have heq {b : ℝ} (hb : a < b) : Set.EqOn x (u b hb) (Set.Icc a b) := by
    intro t ht
    change u (max (a + 1) t) _ t = u b hb t
    rcases le_total b (max (a + 1) t) with h | h
    · exact hcompat hb h ht
    · exact (hcompat (by linarith [le_max_left (a + 1) t]) h
        ⟨ht.1, le_max_right _ _⟩).symm
  refine ⟨x, ?_, ?_⟩
  · intro t ht
    have hb : a < t + 1 := by linarith [Set.mem_Ici.mp ht]
    have hct := ((hu (t + 1) hb).1.congr (heq hb)) t ⟨ht, by linarith⟩
    have hset : Set.Icc a (t + 1) =ᶠ[𝓝 t] Set.Ici a := by
      filter_upwards [Iio_mem_nhds (show t < t + 1 by linarith)] with s hs
      exact propext ⟨fun h => h.1, fun h => ⟨h, hs.le⟩⟩
    exact hct.congr_set hset
  · intro t ht
    have hb : a < t + 1 := by linarith
    have ht' : t ∈ Set.Icc a (t + 1) := ⟨ht, by linarith⟩
    rw [heq hb ht', (hu _ hb).2 t ht']
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    change F s (u _ hb s) = F s (x s)
    rw [heq hb ⟨hs.1, hs.2.trans ht'.2⟩]

private theorem regularized_primitive_ac
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (f : ℝ → E) (hf : IntervalIntegrable f volume a b) (z : E) :
    AbsolutelyContinuousOnInterval (fun t => z + ∫ s in a..t, f s) a b := by
  have hn := hf.norm.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hn ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hn ε hε
  refine ⟨δ, hδ, fun I hI hlen => lt_of_le_of_lt ?_ (hbound I hI hlen)⟩
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hleft, hright⟩ := hI.1 i hi
  have hi₁ := hf.mono_set (Set.uIcc_subset_uIcc_left hleft)
  have hi₂ := hf.mono_set (Set.uIcc_subset_uIcc_left hright)
  rw [dist_add_left, dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hi₁ hi₂,
    intervalIntegral.integral_interval_sub_left hi₁.norm hi₂.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private theorem regularized_primitive_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (f : ℝ → E) (hf : IntervalIntegrable f volume a b) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Ioo a b →
      HasDerivAt (fun u => ∫ s in a..u, f s) (f t) t := by
  let g := (Set.Ioc a b).indicator f
  have hg : Integrable g volume := integrable_indicator_iff measurableSet_Ioc |>.mpr hf.1
  have hint (u v : ℝ) : IntervalIntegrable g volume u v := hg.intervalIntegrable
  have hLDT := (IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_average hg.locallyIntegrable
  filter_upwards [hLDT] with t ht htab
  have hd : HasDerivAt (fun u => ∫ s in a..u, g s) (g t) t := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine Filter.tendsto_congr' ?_ |>.mpr (ht.comp t.tendsto_Icc_vitaliFamily_left)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : u < t := hu
      simp [slope, average, intervalIntegral.integral_interval_sub_left, hint,
        intervalIntegral.integral_of_ge, hu'.le, integral_Icc_eq_integral_Ioc,
        smul_neg, ← neg_smul, ← inv_neg, neg_sub]
    · refine Filter.tendsto_congr' ?_ |>.mpr (ht.comp t.tendsto_Icc_vitaliFamily_right)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : t < u := hu
      simp [slope, average, intervalIntegral.integral_interval_sub_left, hint,
        intervalIntegral.integral_of_le, hu'.le, integral_Icc_eq_integral_Ioc]
  have he (u : ℝ) (hu : u ∈ Set.Ioo a b) :
      (∫ s in a..u, f s) = ∫ s in a..u, g s := by
    rw [intervalIntegral.integral_of_le hu.1.le, intervalIntegral.integral_of_le hu.1.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs' : s ∈ Set.Ioc a b := ⟨hs.1, hs.2.trans hu.2.le⟩
    exact (Set.indicator_of_mem hs' f).symm
  have ht' : t ∈ Set.Ioc a b := ⟨htab.1, htab.2.le⟩
  have hgt : g t = f t := Set.indicator_of_mem ht' f
  rw [← hgt]
  exact (hd.hasDerivWithinAt.congr (fun u hu => he u hu) (he t htab)).hasDerivAt
    (Ioo_mem_nhds htab.1 htab.2)

private theorem regularized_solution_of_integral
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {a : ℝ} {x0 v0 : H} {rhs : ℝ → H → H → H} (X : ℝ → H × H)
    (hX : ContinuousOn X (Set.Ici a))
    (hInt : ∀ b > a, IntervalIntegrable
      (fun s => ((X s).2, rhs s (X s).1 (X s).2)) volume a b)
    (hEq : ∀ t ≥ a, X t = (x0, v0) + ∫ s in a..t, ((X s).2, rhs s (X s).1 (X s).2)) :
    StrongSecondOrderSolution H (fun t => (X t).1) a rhs x0 v0 := by
  let x (t : ℝ) := (X t).1
  let v (t : ℝ) := (X t).2
  let g (t : ℝ) := rhs t (x t) (v t)
  have hIt (t : ℝ) (ht : a ≤ t) : IntervalIntegrable (fun s => (v s, g s)) volume a t := by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact IntervalIntegrable.refl
    · exact hInt t hlt
  let P (t : ℝ) := x0 + ∫ s in a..t, v s
  let Q (t : ℝ) := v0 + ∫ s in a..t, g s
  have hx (t : ℝ) (ht : a ≤ t) : x t = P t := by
    have he := congrArg Prod.fst (hEq t ht)
    change x t = x0 + (ContinuousLinearMap.fst ℝ H H) (∫ s in a..t, (v s, g s)) at he
    rw [← (ContinuousLinearMap.fst ℝ H H).intervalIntegral_comp_comm (hIt t ht)] at he
    exact he
  have hv (t : ℝ) (ht : a ≤ t) : v t = Q t := by
    have he := congrArg Prod.snd (hEq t ht)
    change v t = v0 + (ContinuousLinearMap.snd ℝ H H) (∫ s in a..t, (v s, g s)) at he
    rw [← (ContinuousLinearMap.snd ℝ H H).intervalIntegral_comp_comm (hIt t ht)] at he
    exact he
  let V (t : ℝ) := v (max a t)
  have hV : Continuous V :=
    hX.snd.comp_continuous (continuous_const.max continuous_id) (fun _ => Set.mem_Ici.mpr (le_max_left _ _))
  have hVe (t : ℝ) (ht : a ≤ t) : V t = v t := congrArg v (max_eq_right ht)
  have hxD (t : ℝ) (ht : a ≤ t) : HasDerivWithinAt x (v t) (Set.Ici a) t := by
    have hD := intervalIntegral.integral_hasDerivAt_right (a := a) (b := t)
      (hV.intervalIntegrable a t) hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
    have he (u : ℝ) (hu : u ∈ Set.Ici a) : x u = x0 + ∫ s in a..u, V s := by
      rw [hx u hu]
      dsimp only [P]
      congr 1
      exact intervalIntegral.integral_congr fun s hs => (hVe s
        (by rw [Set.uIcc_of_le (Set.mem_Ici.mp hu)] at hs; exact hs.1)).symm
    rw [← hVe t ht]
    exact (hD.const_add x0).hasDerivWithinAt.congr (fun u hu => he u hu) (he t ht)
  have hvD (t : ℝ) (ht : a ≤ t) : derivWithin x (Set.Ici a) t = v t :=
    (hxD t ht).derivWithin (uniqueDiffOn_Ici a t ht)
  have acTransfer {z w : ℝ → H} {b : ℝ} (hb : a ≤ b) (hw : AbsolutelyContinuousOnInterval w a b)
      (he : Set.EqOn z w (Set.Ici a)) : AbsolutelyContinuousOnInterval z a b := by
    rw [absolutelyContinuousOnInterval_iff] at hw ⊢
    intro ε hε
    obtain ⟨δ, hδ, hz⟩ := hw ε hε
    refine ⟨δ, hδ, fun I hI hlen => ?_⟩
    have hsum : (∑ i ∈ Finset.range I.1, dist (z (I.2 i).1) (z (I.2 i).2)) =
        ∑ i ∈ Finset.range I.1, dist (w (I.2 i).1) (w (I.2 i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hleft, hright⟩ := hI.1 i hi
      rw [Set.uIcc_of_le hb] at hleft hright
      rw [he hleft.1, he hright.1]
    rw [hsum]
    exact hz I hI hlen
  have hgi (b : ℝ) (hb : a < b) : IntervalIntegrable g volume a b :=
    ⟨(ContinuousLinearMap.snd ℝ H H).integrable_comp (hInt b hb).1,
      (ContinuousLinearMap.snd ℝ H H).integrable_comp (hInt b hb).2⟩
  constructor
  · intro b hb
    apply acTransfer hb.le (regularized_primitive_ac v ?_ x0) (fun t ht => hx t ht)
    exact ⟨(ContinuousLinearMap.fst ℝ H H).integrable_comp (hInt b hb).1,
      (ContinuousLinearMap.fst ℝ H H).integrable_comp (hInt b hb).2⟩
  · intro b hb
    exact acTransfer hb.le (regularized_primitive_ac g (hgi b hb) v0)
      (fun t ht => (hvD t ht).trans (hv t ht))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    have hnat : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n : ℕ, t ∈ Set.Ioo a (a + n + 1) →
        HasDerivAt (fun u => ∫ s in a..u, g s) (g t) t := by
      rw [ae_all_iff]
      intro n
      have hn : a < a + (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact regularized_primitive_ae g (hgi _ hn)
    filter_upwards [hnat] with t ht hta
    have ha : a < t := hta
    obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
    have ht' : t ∈ Set.Ioo a (a + (n : ℝ) + 1) := ⟨ha, by linarith⟩
    have hd := (ht n ht').const_add v0
    refine ⟨(hxD t ha.le).differentiableWithinAt, ?_⟩
    change HasDerivWithinAt (derivWithin x (Set.Ici a))
      (rhs t (x t) (derivWithin x (Set.Ici a) t)) (Set.Ici a) t
    rw [hvD t ha.le]
    exact hd.hasDerivWithinAt.congr (fun u hu => (hvD u hu).trans (hv u hu))
      ((hvD t ha.le).trans (hv t ha.le))
  · simpa [P] using hx a le_rfl
  · have h0 : v a = v0 := by simpa [Q] using hv a le_rfl
    rw [← h0]
    exact hxD a le_rfl

private noncomputable def regularizedCauchyRhs {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (alpha t0 lowerLambda : ℝ) (lambda : ℝ → ℝ)
    (f : ℝ → H) (hlower : 0 < lowerLambda) (hlambda_lower : ∀ t ≥ t0, lowerLambda ≤ lambda t)
    (t : ℝ) (u v : H) : H :=
  let q := max t0 t
  show H from -(alpha / q) • v -
    A.yosidaRegularization hA (lambda q) (hlower.trans_le (hlambda_lower q (le_max_left _ _))) u +
    f q

private theorem regularized_yosida_joint_continuous
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (m : ℝ) (hm : 0 < m) :
    Continuous (fun u : ℝ × H =>
      A.yosidaRegularization hA (max m u.1) (hm.trans_le (le_max_left _ _)) u.2) := by
  rw [continuous_iff_continuousAt]
  intro t
  let r (u : ℝ × H) := max m u.1
  have hr (u : ℝ × H) : 0 < r u := hm.trans_le (le_max_left _ _)
  have hrc : Continuous r := continuous_const.max continuous_fst
  let Y (u : ℝ × H) := A.yosidaRegularization hA (r u) (hr u)
  let b := Y t t.2
  let p := t.2 - r t • b
  have hb : b ∈ A p := SetValuedOperator.yosida_selection_mem_original_rem6 A hA _ _ _
  have hshift (u : ℝ × H) : Y u (p + r u • b) = b := by
    have hp : p ∈ (r u • A).resolvent (p + r u • b) := by
      rw [SetValuedOperator.mem_resolvent_smul_iff, SetValuedOperator.identityAddScaled]
      exact ⟨b, hb, rfl⟩
    have hmem : b ∈ paperYosidaApproximation A (r u) (hr u) (p + r u • b) :=
      ⟨p, hp, by abel⟩
    rw [paperYosidaApproximation_eq_foundation A hA] at hmem
    simp only [Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  have hbound (u : ℝ × H) : ‖Y u u.2 - b‖ ≤ (1 / r u) * ‖u.2 - (p + r u • b)‖ := by
    calc
      ‖Y u u.2 - b‖ = ‖Y u u.2 - Y u (p + r u • b)‖ := by rw [hshift]
      _ ≤ (1 / r u) * ‖u.2 - (p + r u • b)‖ :=
        (SetValuedOperator.yosidaRegularization_properties A hA (r u) (hr u)).2.1 _ _
  have hc : ContinuousAt (fun u => (1 / r u) * ‖u.2 - (p + r u • b)‖) t :=
    (continuousAt_const.div hrc.continuousAt (hr t).ne').mul
      (continuous_snd.continuousAt.sub (continuousAt_const.add
        (hrc.continuousAt.smul continuousAt_const))).norm
  have hzero : t.2 - (p + r t • b) = 0 := by dsimp [p]; abel
  change Filter.Tendsto (fun u => Y u u.2) (𝓝 t) (𝓝 b)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun u => norm_nonneg _) hbound
  simpa only [hzero, norm_zero, mul_zero] using hc.tendsto

private theorem regularized_phase_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (alpha t0 lowerLambda : ℝ) (lambda : ℝ → ℝ) (f : ℝ → H) (ht0 : 0 < t0)
    (hlambda : Measurable (fun t : Set.Ici t0 => lambda t))
    (hlower : 0 < lowerLambda) (hlambda_lower : ∀ t ≥ t0, lowerLambda ≤ lambda t)
    (T : ℝ) (hT : t0 < T) (hf : IntegrableOn f (Set.Icc t0 T))
    (X : ℝ → H × H) (hX : ContinuousOn X (Set.Icc t0 T)) :
    IntervalIntegrable (fun t =>
      ((X t).2, regularizedCauchyRhs A hA alpha t0 lowerLambda lambda f hlower hlambda_lower
        t (X t).1 (X t).2)) volume t0 T := by
  let D := Set.Icc t0 T
  let q (t : ℝ) := max t0 t
  let clip (t : ℝ) := max t0 (min T t)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclMem (t : ℝ) : clip t ∈ D :=
    ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
  have hclEq (t : ℝ) (ht : t ∈ D) : clip t = t := by
    dsimp [clip]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let r (t : ℝ) := lambda (q t)
  have hr : Measurable r := hlambda.comp
    ((continuous_const.max continuous_id).measurable.subtype_mk :
      Measurable (fun t => (⟨q t, le_max_left t0 t⟩ : Set.Ici t0)))
  let Y (u : ℝ × H) :=
    A.yosidaRegularization hA (max lowerLambda u.1) (hlower.trans_le (le_max_left _ _)) u.2
  have hY : Continuous Y := regularized_yosida_joint_continuous A hA lowerLambda hlower
  let y (t : ℝ) := Y (r t, (X t).1)
  have hyM : AEStronglyMeasurable y (volume.restrict D) := by
    have hu : Continuous (fun t => (X (clip t)).1) :=
      hX.fst.comp_continuous hclip hclMem
    apply (hY.comp_stronglyMeasurable (hr.stronglyMeasurable.prodMk hu.stronglyMeasurable)).aestronglyMeasurable.congr
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht =>
      congrArg (fun u => Y (r t, (X u).1)) (hclEq t ht)
  let B (t : ℝ) := ‖A.yosidaRegularization hA lowerLambda hlower (X t).1‖
  have hB : ContinuousOn B D := by
    have hYL : Continuous (fun u : H => A.yosidaRegularization hA lowerLambda hlower u) := by
      have he : Continuous (fun u : H => Y (lowerLambda, u)) :=
        hY.comp (continuous_const.prodMk continuous_id)
      simpa only [Y, max_self] using he
    exact (hYL.comp_continuousOn hX.fst).norm
  have hy : IntegrableOn y D := by
    refine (hB.integrableOn_compact isCompact_Icc).mono' hyM ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t _ => SetValuedOperator.yosidaRegularization_norm_antitone
      A hA (X t).1 hlower (le_max_left lowerLambda (r t))
  have hcoef : Continuous (fun t : ℝ => -(alpha / q t)) :=
    (continuous_const.div (continuous_const.max continuous_id)
      (fun t => (ht0.trans_le (le_max_left _ _)).ne')).neg
  have hlin : IntegrableOn (fun t => -(alpha / q t) • (X t).2) D volume :=
    (hcoef.continuousOn.smul hX.snd).integrableOn_compact isCompact_Icc
  have hv : IntegrableOn (fun t => (X t).2) D volume :=
    hX.snd.integrableOn_compact isCompact_Icc
  have hpair : IntegrableOn (fun t => ((X t).2, -(alpha / q t) • (X t).2 - y t + f t)) D :=
    hv.prodMk ((hlin.sub hy).add hf)
  rw [intervalIntegrable_iff, Set.uIoc_of_le hT.le]
  refine (hpair.congr_fun ?_ measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self
  intro t ht
  have hq : q t = t := max_eq_right ht.1
  have he : y t = A.yosidaRegularization hA (r t)
      (hlower.trans_le (hlambda_lower (q t) (le_max_left _ _))) (X t).1 := by
    let Yp (s : {r : ℝ // lowerLambda ≤ r}) :=
      A.yosidaRegularization hA s (hlower.trans_le s.property) (X t).1
    have hmin : lowerLambda ≤ r t := hlambda_lower (q t) (le_max_left _ _)
    exact congrArg Yp (Subtype.ext (max_eq_right hmin) :
      (⟨max lowerLambda (r t), le_max_left _ _⟩ : {r : ℝ // lowerLambda ≤ r}) = ⟨r t, hmin⟩)
  change ((X t).2, -(alpha / q t) • (X t).2 - y t + f t) =
    ((X t).2, -(alpha / q t) • (X t).2 -
      A.yosidaRegularization hA (r t) (hlower.trans_le (hlambda_lower (q t) (le_max_left _ _)))
        (X t).1 + f (q t))
  rw [he, show f (q t) = f t from congrArg f hq]

/-- Existence and uniqueness on the forward ray for equation (85). -/
theorem regularized_cauchy_problem_well_posed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (alpha t0 lowerLambda : ℝ) (lambda : ℝ → ℝ)
    (f : ℝ → H) (x0 v0 : H) (ht0 : 0 < t0)
    (hlambda : Measurable (fun t : Set.Ici t0 => lambda t))
    (hlower : 0 < lowerLambda) (hlambda_lower : ∀ t ≥ t0, lowerLambda ≤ lambda t)
    (hf : ∀ T > t0, IntegrableOn f (Set.Icc t0 T)) :
    let rhs := regularizedCauchyRhs A hA alpha t0 lowerLambda lambda f hlower hlambda_lower
    ∃ x, StrongSecondOrderSolution H x t0 rhs x0 v0 ∧
      ∀ y, StrongSecondOrderSolution H y t0 rhs x0 v0 → Set.EqOn y x (Set.Ici t0) := by
  let rhs := regularizedCauchyRhs A hA alpha t0 lowerLambda lambda f hlower hlambda_lower
  have hphase_lipschitz (t : ℝ) (u v : H × H) :
      ‖(u.2, rhs t u.1 u.2) - (v.2, rhs t v.1 v.2)‖ ≤
        (1 + |alpha| / t0 + 1 / lowerLambda) * ‖u - v‖ :=
    regularized_phase_lipschitz A hA alpha t0 lowerLambda ht0 hlower
      (max t0 t) (lambda (max t0 t)) (le_max_left _ _) (hlambda_lower _ (le_max_left _ _))
      (f (max t0 t)) u v
  have hL : 0 ≤ 1 + |alpha| / t0 + 1 / lowerLambda := by positivity
  suffices hex : ∃ x, StrongSecondOrderSolution H x t0 rhs x0 v0 by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun y hy => regularized_strong_unique hL (fun t _ => hphase_lipschitz t) hx hy⟩
  let F (t : ℝ) (u : H × H) := (u.2, rhs t u.1 u.2)
  have hint (T : ℝ) (hT : t0 < T) (X : ℝ → H × H) (hX : ContinuousOn X (Set.Icc t0 T)) :
      IntervalIntegrable (fun t => F t (X t)) volume t0 T :=
    regularized_phase_integrable A hA alpha t0 lowerLambda lambda f ht0 hlambda hlower
      hlambda_lower T hT (hf T hT) X hX
  obtain ⟨X, hX, hEq⟩ := regularized_global_integral F (x0, v0) hL
    (fun t _ => hphase_lipschitz t) hint
  exact ⟨fun t => (X t).1, regularized_solution_of_integral X hX
    (fun T hT => hint T hT X (hX.mono (fun _ h => h.1))) hEq⟩
