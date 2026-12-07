import Mathlib
import Foundation.Differentiation.ODE
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.prop_1
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_2
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_1

private def prop_6_timeDomain (t₀ : ℝ) (T : WithTop ℝ) : Set ℝ :=
  {t | t₀ ≤ t ∧ (t : WithTop ℝ) < T}

private def prop_6_solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (I : Set ℝ) (γ : ℝ → ℝ) (Phi : H → ℝ) (x : ℝ → H) : Prop :=
  let v := derivWithin x I
  ContDiffOn ℝ 2 x I ∧ ∀ t ∈ I,
    DifferentiableAt ℝ Phi (x t) ∧
      derivWithin v I t + γ t • v t + gradient Phi (x t) = 0

private theorem prop_6_energy_deriv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (I : Set ℝ) (hI : UniqueDiffOn ℝ I)
    (γ : ℝ → ℝ) (Phi : H → ℝ) (x : ℝ → H) (hx : prop_6_solution I γ Phi x)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun s => (1 / 2 : ℝ) * ‖derivWithin x I s‖ ^ 2 + Phi (x s))
      (-γ t * ‖derivWithin x I t‖ ^ 2) I t := by
  let v := derivWithin x I
  have hv : ContDiffOn ℝ 1 v I := hx.1.derivWithin hI (by norm_num)
  have hxD : HasDerivWithinAt x (v t) I t :=
    (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hvD : HasDerivWithinAt v (derivWithin v I t) I t :=
    (hv.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  obtain ⟨hPhi, hODE⟩ := hx.2 t ht
  have ha : derivWithin v I t = -(γ t • v t + gradient Phi (x t)) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hODE)
  have hD := (hvD.norm_sq.const_mul (1 / 2 : ℝ)).add
    (hPhi.hasFDerivAt.comp_hasDerivWithinAt t hxD)
  convert hD using 1
  change _ = _ * (2 * inner ℝ (v t) (derivWithin v I t)) + _
  rw [real_inner_comm (derivWithin v I t) (v t), ← inner_gradient_left hPhi,
    ha, inner_neg_left, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

private theorem prop_6_extend_phase {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    (F : ℝ → E → E) (hF : Continuous fun p : ℝ × E => F p.1 p.2)
    (hLip : IsUniformLocallyLipschitzInState_nonautonomous F) (z : ℝ → E) (l : E)
    (hlim : Filter.Tendsto z (nhdsWithin b (Set.Ico a b)) (nhds l))
    (hz : ∀ t ∈ Set.Ico a b, HasDerivWithinAt z (F t (z t)) (Set.Ico a b) t) :
    ∃ c > b, ∃ Z : ℝ → E, Set.EqOn Z z (Set.Ico a b) ∧
      ∀ t ∈ Set.Ico a c, HasDerivWithinAt Z (F t (Z t)) (Set.Ico a c) t := by
  obtain ⟨T, y, hy, _, _⟩ := locallyLipschitz_ode_continuation_nonautonomous F b l hF hLip
  have hc : ∃ c : ℝ, b < c ∧ (c : WithTop ℝ) ≤ T := by
    cases T with
    | top => exact ⟨b + 1, by linarith, le_top⟩
    | coe c => exact ⟨c, by simpa using hy.1, le_rfl⟩
  obtain ⟨c, hbc, hcT⟩ := hc
  let J := Set.Ico a c
  let Z : ℝ → E := fun t => if t < b then z t else y t
  have hZl : Set.EqOn Z z (Set.Ico a b) := fun t ht => if_pos ht.2
  have hZr : Set.EqOn Z y (Set.Ico b c) := fun t ht => if_neg (not_lt_of_ge ht.1)
  have hZb : Z b = l := by simpa [Z] using hy.2.1
  have hleft (t : ℝ) (ht : t ∈ Set.Ico a b) :
      HasDerivWithinAt Z (F t (Z t)) J t := by
    rw [hZl ht]
    apply ((hz t ht).congr_of_mem hZl ht).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with u (hu : u ∈ J) hub
    exact ⟨hu.1, hub⟩
  have hright (t : ℝ) (ht : t ∈ Set.Ico b c) :
      HasDerivWithinAt Z (F t (Z t)) (Set.Ico b c) t := by
    rw [hZr ht]
    have hd := hy.2.2.1 t ht.1 (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht.2) hcT)
    exact hd.hasDerivWithinAt.congr_of_mem hZr ht
  have hcont : ContinuousOn Z (Set.Icc a b) := by
    intro t ht
    rcases ht.2.eq_or_lt with he | hlt
    · subst t
      have heq : Set.Icc a b = insert b (Set.Ico a b) := by
        ext s
        simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ico]
        constructor
        · exact fun hs => hs.2.eq_or_lt.imp id (fun h => ⟨hs.1, h⟩)
        · rintro (rfl | hs)
          · exact ⟨hab.le, le_rfl⟩
          · exact ⟨hs.1, hs.2.le⟩
      rw [heq, continuousWithinAt_insert_self]
      change Filter.Tendsto Z (nhdsWithin b (Set.Ico a b)) (nhds (Z b))
      rw [hZb]
      exact hlim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hZl hs).symm)
    · exact ((hleft t ⟨ht.1, hlt⟩).mono
        (fun _ (hu : _ ∈ Set.Icc a b) => ⟨hu.1, hu.2.trans_lt hbc⟩)).continuousWithinAt
  let clamp : ℝ → ℝ := fun t => max a (min t b)
  have hm (t : ℝ) : clamp t ∈ Set.Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have heq (t : ℝ) (ht : t ∈ Set.Icc a b) : clamp t = t := by
    simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let G : ℝ → E := fun t => F (clamp t) (Z (clamp t))
  have hclamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hGc : Continuous G := hF.comp (hclamp.prodMk (hcont.comp_continuous hclamp hm))
  let A : ℝ → E := fun t => Z a + ∫ u in a..t, G u
  have hAD (t : ℝ) : HasDerivAt A (G t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      hGc.stronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt).const_add _
  have hEq : Set.EqOn Z A (Set.Icc a b) := by
    apply eq_of_has_deriv_right_eq (f' := G)
    · intro t ht
      rw [show G t = F t (Z t) by simp [G, heq t ⟨ht.1, ht.2.le⟩]]
      apply (hleft t ht).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (ht.2.trans hbc))]
        with u (hu : t ≤ u) huc
      exact ⟨ht.1.trans hu, huc⟩
    · exact fun t _ => (hAD t).hasDerivWithinAt
    · exact hcont
    · exact fun t _ => (hAD t).continuousAt.continuousWithinAt
    · simp [A]
  refine ⟨c, hbc, Z, hZl, ?_⟩
  intro t ht
  rcases lt_trichotomy t b with hlt | he | hgt
  · exact hleft t ⟨ht.1, hlt⟩
  · subst t
    have hbmem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
    have hd := (hAD b).hasDerivWithinAt.congr_of_mem hEq hbmem
    have hG : G b = F b (Z b) := by simp [G, heq b hbmem]
    rw [hG] at hd
    apply (hd.union (hright b ⟨le_rfl, hbc⟩)).mono
    intro u hu
    rcases le_or_gt u b with h | h
    · exact Or.inl ⟨hu.1, h⟩
    · exact Or.inr ⟨h.le, hu.2⟩
  · apply (hright t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)]
      with u (hu : u ∈ J) hbu
    exact ⟨hbu.le, hu.2⟩

/-- Proposition 3.2 on the maximal forward interval. -/
theorem prop_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (T : WithTop ℝ) (γ : ℝ → ℝ) (Phi : H → ℝ) (x : ℝ → H)
    (hT : (t₀ : WithTop ℝ) < T) (hPhi : ContDiff ℝ 1 Phi)
    (hLip : ∀ R > (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L (gradient Phi) (Metric.closedBall 0 R))
    (hγcont : ContinuousOn γ (Set.Ici t₀)) (hγnonneg : ∀ t ≥ t₀, 0 ≤ γ t)
    (hx : prop_6_solution (prop_6_timeDomain t₀ T) γ Phi x)
    (hmax : ∀ T' > T, ¬ ∃ y : ℝ → H, Set.EqOn y x (prop_6_timeDomain t₀ T) ∧
      prop_6_solution (prop_6_timeDomain t₀ T') γ Phi y) :
    let I := prop_6_timeDomain t₀ T
    let v := derivWithin x I
    let W := fun t => (1 / 2 : ℝ) * ‖v t‖ ^ 2 + Phi (x t)
    (∀ t ∈ I, HasDerivWithinAt W (-γ t * ‖v t‖ ^ 2) I t ∧ -γ t * ‖v t‖ ^ 2 ≤ 0) ∧
    AntitoneOn W I ∧
    (BddBelow (Set.range Phi) → T = ⊤ ∧
      MeasureTheory.IntegrableOn (fun t => γ t * ‖v t‖ ^ 2) (Set.Ici t₀)) := by
  intro I v W
  have hconvex : Convex ℝ I := by
    change Convex ℝ (prop_6_timeDomain t₀ T)
    cases T with
    | top => simpa [prop_6_timeDomain] using convex_Ici (𝕜 := ℝ) t₀
    | coe b => simpa [prop_6_timeDomain] using convex_Ico (𝕜 := ℝ) t₀ b
  have hU : UniqueDiffOn ℝ I := by
    change UniqueDiffOn ℝ (prop_6_timeDomain t₀ T)
    cases T with
    | top => simpa [prop_6_timeDomain] using uniqueDiffOn_Ici t₀
    | coe b => simpa [prop_6_timeDomain] using uniqueDiffOn_Ico t₀ b
  have hpoint (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt W (-γ t * ‖v t‖ ^ 2) I t ∧ -γ t * ‖v t‖ ^ 2 ≤ 0 := by
    exact ⟨prop_6_energy_deriv I hU γ Phi x hx t ht,
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hγnonneg t ht.1)) (sq_nonneg _)⟩
  have hcont : ContinuousOn W I := fun t ht => (hpoint t ht).1.continuousWithinAt
  have hanti : AntitoneOn W I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos hconvex hcont
    · exact fun t ht => (hpoint t (interior_subset ht)).1.mono interior_subset
    · exact fun t ht => (hpoint t (interior_subset ht)).2
  refine ⟨hpoint, hanti, ?_⟩
  intro hPhiLower
  have hglobal : T = ⊤ := by
    cases T with
    | top => rfl
    | coe b =>
      exfalso
      have htb : t₀ < b := by simpa using hT
      have hIb : I = Set.Ico t₀ b := by
        ext t
        simp [I, prop_6_timeDomain]
      have hstart : t₀ ∈ I := ⟨le_rfl, hT⟩
      obtain ⟨m, hm⟩ := hPhiLower
      let V : NNReal := ⟨Real.sqrt (2 * (W t₀ - m)), Real.sqrt_nonneg _⟩
      have hvbound (t : ℝ) (ht : t ∈ I) : ‖v t‖ ≤ (V : ℝ) := by
        have hle := hanti hstart ht ht.1
        have hsq : ‖v t‖ ^ 2 ≤ 2 * (W t₀ - m) := by
          change (1 / 2 : ℝ) * ‖v t‖ ^ 2 + Phi (x t) ≤ W t₀ at hle
          linarith only [hle, hm ⟨x t, rfl⟩]
        simpa only [V, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
          Real.sqrt_le_sqrt hsq
      have hxD : DifferentiableOn ℝ x I := hx.1.differentiableOn (by norm_num)
      have hxLip : LipschitzOnWith V x I :=
        hconvex.lipschitzOnWith_of_nnnorm_derivWithin_le hxD
          (fun t ht => hvbound t ht)
      let R : ℝ := ‖x t₀‖ + (V : ℝ) * (b - t₀) + 1
      have hR : 0 < R := by
        dsimp [R]
        linarith [norm_nonneg (x t₀), mul_nonneg V.coe_nonneg (sub_nonneg.mpr htb.le)]
      have hxR (t : ℝ) (ht : t ∈ I) : x t ∈ Metric.closedBall 0 R := by
        have htime : t ∈ Set.Ico t₀ b := hIb ▸ ht
        have hdist := hxLip.dist_le_mul t ht t₀ hstart
        rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htime.1)] at hdist
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖x t‖ = ‖x t - x t₀ + x t₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖x t - x t₀‖ + ‖x t₀‖ := norm_add_le _ _
          _ ≤ (V : ℝ) * (t - t₀) + ‖x t₀‖ := add_le_add hdist le_rfl
          _ ≤ R := by
            have hb := mul_le_mul_of_nonneg_left
              (sub_le_sub_right htime.2.le t₀) V.coe_nonneg
            dsimp [R]
            linarith
      obtain ⟨L, hL⟩ := hLip R hR
      have hgradBound (t : ℝ) (ht : t ∈ I) :
          ‖gradient Phi (x t)‖ ≤ (L : ℝ) * R + ‖gradient Phi 0‖ := by
        have hz : (0 : H) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR.le
        have hd := hL.dist_le_mul (x t) (hxR t ht) 0 hz
        rw [dist_eq_norm, dist_zero_right] at hd
        have hr : ‖x t‖ ≤ R := by simpa [Metric.mem_closedBall] using hxR t ht
        calc
          ‖gradient Phi (x t)‖ =
              ‖gradient Phi (x t) - gradient Phi 0 + gradient Phi 0‖ := by rw [sub_add_cancel]
          _ ≤ ‖gradient Phi (x t) - gradient Phi 0‖ + ‖gradient Phi 0‖ := norm_add_le _ _
          _ ≤ (L : ℝ) * R + ‖gradient Phi 0‖ :=
            add_le_add (hd.trans (mul_le_mul_of_nonneg_left hr L.coe_nonneg)) le_rfl
      obtain ⟨u, hu, hγu⟩ := isCompact_Icc.exists_isMaxOn
        (show (Set.Icc t₀ b).Nonempty from ⟨t₀, le_rfl, htb.le⟩)
        (hγcont.mono Set.Icc_subset_Ici_self)
      have hγu₀ : 0 ≤ γ u := hγnonneg u hu.1
      let K : NNReal := ⟨γ u * (V : ℝ) + ((L : ℝ) * R + ‖gradient Phi 0‖),
        by positivity⟩
      have hacc (t : ℝ) (ht : t ∈ I) : ‖derivWithin v I t‖ ≤ (K : ℝ) := by
        have hODE := (hx.2 t ht).2
        change derivWithin v I t + γ t • v t + gradient Phi (x t) = 0 at hODE
        have ha : derivWithin v I t = -(γ t • v t + gradient Phi (x t)) :=
          eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hODE)
        have ht' : t ∈ Set.Ico t₀ b := hIb ▸ ht
        have hγt := hγnonneg t ht'.1
        have hγbound : γ t ≤ γ u := hγu ⟨ht'.1, ht'.2.le⟩
        rw [ha, norm_neg]
        calc
          _ ≤ ‖γ t • v t‖ + ‖gradient Phi (x t)‖ := norm_add_le _ _
          _ ≤ (K : ℝ) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγt]
            exact add_le_add
              (mul_le_mul hγbound (hvbound t ht) (norm_nonneg _) hγu₀)
              (hgradBound t ht)
      have hvC : ContDiffOn ℝ 1 v I := hx.1.derivWithin hU (by norm_num)
      have hvLip : LipschitzOnWith K v I :=
        hconvex.lipschitzOnWith_of_nnnorm_derivWithin_le
          (hvC.differentiableOn one_ne_zero) (fun t ht => hacc t ht)
      haveI : Filter.NeBot (nhdsWithin b I) := by
        apply mem_closure_iff_nhdsWithin_neBot.mp
        rw [hIb, closure_Ico htb.ne]
        exact ⟨htb.le, le_rfl⟩
      have hc : Cauchy (nhdsWithin b I) := by
        simpa only [Filter.map_id] using
          (show Filter.Tendsto id (nhdsWithin b I) (nhds b) from
            nhdsWithin_le_nhds).cauchy_map
      obtain ⟨xb, hxb⟩ := cauchy_map_iff_exists_tendsto.mp
        (hc.map_of_le hxLip.uniformContinuousOn inf_le_right)
      obtain ⟨vb, hvb⟩ := cauchy_map_iff_exists_tendsto.mp
        (hc.map_of_le hvLip.uniformContinuousOn inf_le_right)
      let γe : ℝ → ℝ := fun s => γ (max s t₀)
      have hγe : Continuous γe :=
        hγcont.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s t₀)
      let F : ℝ → H × H → H × H :=
        fun s p => (p.2, -(γe s • p.2 + gradient Phi p.1))
      have hgrad : Continuous (gradient Phi) := by
        unfold gradient
        exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
          (hPhi.continuous_fderiv (by norm_num))
      have hF : Continuous fun p : ℝ × (H × H) => F p.1 p.2 :=
        continuous_snd.snd.prodMk
          (((hγe.comp continuous_fst).smul continuous_snd.snd).add
            (hgrad.comp continuous_snd.fst)).neg
      have hFLip : IsUniformLocallyLipschitzInState_nonautonomous F := by
        intro s p
        let A : ℝ := |γe s| + 1
        have hA : 0 < A := by dsimp [A]; positivity
        let R' : ℝ := ‖p‖ + 1
        have hR' : 0 < R' := by dsimp [R']; positivity
        obtain ⟨D, hD⟩ := hLip R' hR'
        refine ⟨{u | |γe u| < A}, ?_, Metric.ball p 1, Metric.ball_mem_nhds _ zero_lt_one,
          1 + A + D, by positivity, ?_⟩
        · exact (hγe.abs.continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show |γe s| < A by dsimp [A]; linarith)))
        · intro u hu y hy z hz
          have hball (w : H × H) (hw : w ∈ Metric.ball p 1) :
              w.1 ∈ Metric.closedBall 0 R' := by
            have hpw := Metric.mem_ball.mp hw
            rw [dist_eq_norm] at hpw
            rw [Metric.mem_closedBall, dist_zero_right]
            calc
              ‖w.1‖ ≤ ‖w‖ := norm_fst_le _
              _ ≤ ‖w - p‖ + ‖p‖ := by
                simpa only [sub_add_cancel] using norm_add_le (w - p) p
              _ ≤ R' := by dsimp [R']; linarith
          have hf : ‖y.1 - z.1‖ ≤ ‖y - z‖ := norm_fst_le (y - z)
          have hs : ‖y.2 - z.2‖ ≤ ‖y - z‖ := norm_snd_le (y - z)
          have hg := hD.dist_le_mul y.1 (hball y hy) z.1 (hball z hz)
          simp only [dist_eq_norm] at hg
          have hsc : ‖γe u • (y.2 - z.2)‖ ≤ A * ‖y - z‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (le_of_lt (show |γe u| < A from hu)) hs (norm_nonneg _) hA.le
          change ‖(y.2 - z.2, -(γe u • y.2 + gradient Phi y.1) -
            -(γe u • z.2 + gradient Phi z.1))‖ ≤ (1 + A + D) * ‖y - z‖
          rw [Prod.norm_def, max_le_iff]
          constructor
          · exact hs.trans (by
              have hn := mul_nonneg (show 0 ≤ A + (D : ℝ) by positivity) (norm_nonneg (y - z))
              nlinarith only [hn])
          · rw [show -(γe u • y.2 + gradient Phi y.1) -
                -(γe u • z.2 + gradient Phi z.1) =
                -(γe u • (y.2 - z.2) + (gradient Phi y.1 - gradient Phi z.1)) by
                rw [smul_sub]; abel, norm_neg]
            have hsum := (norm_add_le _ _).trans (add_le_add hsc
              (hg.trans (mul_le_mul_of_nonneg_left hf D.coe_nonneg)))
            exact hsum.trans (by nlinarith only [norm_nonneg (y - z)])
      let z : ℝ → H × H := fun t => (x t, v t)
      have hz (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt z (F t (z t)) I t := by
        have hvD := ((hvC.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
        have hODE := (hx.2 t ht).2
        change derivWithin v I t + γ t • v t + gradient Phi (x t) = 0 at hODE
        have ha : derivWithin v I t = -(γ t • v t + gradient Phi (x t)) :=
          eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hODE)
        have hd := (hxD t ht).hasDerivWithinAt.prodMk hvD
        rw [ha] at hd
        simpa [F, z, γe, max_eq_left ht.1] using hd
      obtain ⟨c, hbc, Z, hEq, hZD⟩ := prop_6_extend_phase htb F hF hFLip z (xb, vb)
        (by rw [← hIb]; exact hxb.prodMk_nhds hvb)
        (by rw [← hIb]; exact hz)
      let J := Set.Ico t₀ c
      let y : ℝ → H := fun t => (Z t).1
      let w : ℝ → H := fun t => (Z t).2
      have hJ : prop_6_timeDomain t₀ (c : WithTop ℝ) = J := by
        ext t
        simp [prop_6_timeDomain, J]
      have hUJ : UniqueDiffOn ℝ J := uniqueDiffOn_Ico t₀ c
      have hY (t : ℝ) (ht : t ∈ J) : HasDerivWithinAt y (w t) J t :=
        (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hZD t ht)
      have hW (t : ℝ) (ht : t ∈ J) :
          HasDerivWithinAt w (-(γ t • w t + gradient Phi (y t))) J t := by
        have hd := (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hZD t ht)
        simpa [F, y, w, γe, max_eq_left ht.1] using hd
      have hWeq : Set.EqOn (derivWithin y J) w J :=
        fun t ht => (hY t ht).derivWithin (hUJ t ht)
      have hycont : ContinuousOn y J := fun t ht => (hY t ht).continuousWithinAt
      have hwcont : ContinuousOn w J := fun t ht => (hW t ht).continuousWithinAt
      have hWcont : ContinuousOn (derivWithin w J) J := by
        apply (((hγcont.mono Set.Ico_subset_Ici_self).smul hwcont).add
          (hgrad.comp_continuousOn hycont)).neg.congr
        exact fun t ht => (hW t ht).derivWithin (hUJ t ht)
      have hwC : ContDiffOn ℝ 1 w J :=
        (contDiffOn_one_iff_derivWithin hUJ).mpr
          ⟨fun t ht => (hW t ht).differentiableWithinAt, hWcont⟩
      have hyC : ContDiffOn ℝ 2 y J := by
        apply (contDiffOn_succ_iff_derivWithin (n := 1) hUJ).mpr
        exact ⟨fun t ht => (hY t ht).differentiableWithinAt, by simp,
          hwC.congr hWeq⟩
      apply hmax (c : WithTop ℝ) (WithTop.coe_lt_coe.mpr hbc)
      refine ⟨y, ?_, ?_⟩
      · change Set.EqOn y x I
        rw [hIb]
        exact fun t ht => congrArg Prod.fst (hEq ht)
      · rw [hJ]
        refine ⟨hyC, fun t ht => ⟨(hPhi.differentiable one_ne_zero) _, ?_⟩⟩
        change derivWithin (derivWithin y J) J t + γ t • derivWithin y J t +
          gradient Phi (y t) = 0
        rw [derivWithin_congr hWeq (hWeq ht), hWeq ht, (hW t ht).derivWithin (hUJ t ht)]
        abel
  refine ⟨hglobal, ?_⟩
  have hI : I = Set.Ici t₀ := by simp [I, prop_6_timeDomain, hglobal, Set.Ici]
  obtain ⟨m, hm⟩ := hPhiLower
  have hWlower (t : ℝ) : m ≤ W t := by
    have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v t‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    dsimp [W]
    exact le_add_of_nonneg_of_le hkin (hm ⟨x t, rfl⟩)
  let F : ℝ → ℝ := fun t => W (max t t₀)
  have hFanti : Antitone F := by
    intro a b hab
    apply hanti
    · rw [hI]; exact le_max_right a t₀
    · rw [hI]; exact le_max_right b t₀
    · exact max_le_max_right _ hab
  have hFbdd : BddBelow (Set.range F) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hWlower _
  have hFlim := tendsto_atTop_ciInf hFanti hFbdd
  have hWlim : Filter.Tendsto W Filter.atTop (nhds (⨅ t, F t)) := by
    apply Filter.Tendsto.congr' _ hFlim
    filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
    simp [F, max_eq_left ht]
  have hderiv_integrable :
      MeasureTheory.IntegrableOn (fun t => -γ t * ‖v t‖ ^ 2) (Set.Ioi t₀) := by
    have hd (t : ℝ) (ht : t₀ < t) := hpoint t (by rw [hI]; exact ht.le)
    apply MeasureTheory.integrableOn_Ioi_deriv_of_nonpos (a := t₀)
      (by rw [← hI]; exact hcont t₀ (by rw [hI]; exact Set.self_mem_Ici))
      (fun t ht => (hd t ht).1.hasDerivAt (by rw [hI]; exact Ici_mem_nhds ht))
    · exact fun t ht => (hd t ht).2
    · exact hWlim
  apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
  simpa [neg_mul] using hderiv_integrable.neg
