import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.def_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_2
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_3
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_4
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_5

open ERealFunction MeasureTheory

private theorem ac_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {s t : ℝ}
    (hf : AbsolutelyContinuousOnInterval f s t) (L : E →L[ℝ] F) :
    AbsolutelyContinuousOnInterval (fun r ↦ L (f r)) s t := by
  apply squeeze_zero _ _ (by simpa using Filter.Tendsto.const_mul ‖L‖ hf)
  · intro a
    exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  · intro a
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact L.le_opNorm _

private theorem ac_integral_eq_sub_of_hasDerivAt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f d : ℝ → H} {s t : ℝ}
    (hst : s ≤ t) (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : IntervalIntegrable d volume s t)
    (hderiv : ∀ᵐ r ∂volume.restrict (Set.Ioc s t), HasDerivAt f (d r) r) :
    (∫ r in s..t, d r) = f t - f s := by
  let z := (∫ r in s..t, d r) - (f t - f s)
  let L : H →L[ℝ] ℝ := innerSL ℝ z
  have hAC := ac_comp_clm hf L
  have hderiv' : ∀ᵐ r ∂volume.restrict (Set.uIoc s t),
      deriv (fun r ↦ L (f r)) r = L (d r) := by
    rw [Set.uIoc_of_le hst]
    filter_upwards [hderiv] with r hr
    exact (L.hasFDerivAt.comp_hasDerivAt r hr).deriv
  have h := hAC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict hderiv',
    L.intervalIntegral_comp_comm hd, ← L.map_sub] at h
  have hz : L z = 0 := by
    change L ((∫ r in s..t, d r) - (f t - f s)) = 0
    rw [L.map_sub, h, sub_self]
  have hz' : inner ℝ z z = 0 := hz
  rw [real_inner_self_eq_norm_sq] at hz'
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hz']) : z = 0)

private theorem damping_subgradients_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ : H → ℝ} (hφ : IsDampingPotential φ)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u, ‖u‖ ≤ R →
      ∀ w ∈ subdifferential (fun z ↦ (φ z : EReal)) u, ‖w‖ ≤ M := by
  obtain ⟨M, hM⟩ := hφ.2.2.2.2 (R + 1) (by linarith)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro u hu w hw
  by_cases hw₀ : w = 0
  · simpa [hw₀] using (le_max_right M 0)
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw₀
  let e : H := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, abs_of_pos (inv_pos.mpr hn), hn.ne']
  have hq : ‖u + e‖ ≤ R + 1 := (norm_add_le _ _).trans (by rw [he]; gcongr)
  obtain ⟨p, hp, _, hpM⟩ := hM (u + e) hq
  have hproper : ERealFunction.IsProper (fun z ↦ (φ z : EReal)) :=
    ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩⟩
  have hmono := isMonotone_subdifferential _ hproper p hp w hw
  rw [add_sub_cancel_left, inner_sub_left] at hmono
  have hinner : inner ℝ w e = ‖w‖ := by
    rw [show e = ‖w‖⁻¹ • w by rfl, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hcs := real_inner_le_norm p e
  rw [he, mul_one] at hcs
  exact (hinner ▸ sub_nonneg.mp hmono).trans (hcs.trans (hpM.trans (le_max_left _ _)))

private theorem adige_v_phase_eq_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (g : H → H)
    (hg : ∀ C : Set H, Bornology.IsBounded C → ∃ K, LipschitzOnWith K g C)
    {x y v w : ℝ → H} {T : ℝ} (hT₁ : 0 < T)
    (hx : AbsolutelyContinuousOnInterval x 0 T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hw : AbsolutelyContinuousOnInterval w 0 T)
    (hxi : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), HasDerivAt x (v t) t ∧
      ∃ d, HasDerivAt v d t ∧
        ∃ p ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t), d + p + g (x t) = 0)
    (hyi : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), HasDerivAt y (w t) t ∧
      ∃ d, HasDerivAt w d t ∧
        ∃ p ∈ subdifferential (fun z ↦ (φ z : EReal)) (w t), d + p + g (y t) = 0)
    (hpos : x 0 = y 0) (hvel : v 0 = w 0) : x T = y T ∧ v T = w T := by
  have hT₀ := hT₁.le
  let I := Set.Icc (0 : ℝ) T
  have hxc : ContinuousOn x I := by simpa [I, Set.uIcc_of_le hT₀] using hx.continuousOn
  have hyc : ContinuousOn y I := by simpa [I, Set.uIcc_of_le hT₀] using hy.continuousOn
  let C := x '' I ∪ y '' I
  have hC : Bornology.IsBounded C :=
    ((isCompact_Icc.image_of_continuousOn hxc).union
      (isCompact_Icc.image_of_continuousOn hyc)).isBounded
  obtain ⟨K, hK⟩ := hg C hC
  let D : ℝ → ℝ := fun s ↦ ‖x s - y s‖ ^ 2 + ‖v s - w s‖ ^ 2
  let c : ℝ := 1 + K
  let Q : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * D s
  have ac_sq {p q : ℝ → H}
      (hp : AbsolutelyContinuousOnInterval p 0 T) (hq : AbsolutelyContinuousOnInterval q 0 T) :
      AbsolutelyContinuousOnInterval (fun s ↦ ‖p s - q s‖ ^ 2) 0 T := by
    have hn : AbsolutelyContinuousOnInterval (fun s ↦ ‖p s - q s‖) 0 T := by
      apply squeeze_zero _ _ (hp.sub hq)
      · intro a
        exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      · intro a
        exact Finset.sum_le_sum fun i _ ↦ by
          simpa only [dist_eq_norm, Pi.sub_apply] using
            (dist_norm_norm_le (p (a.2 i).1 - q (a.2 i).1) (p (a.2 i).2 - q (a.2 i).2))
    simpa only [pow_two, Pi.mul_apply] using hn.mul hn
  have hDac : AbsolutelyContinuousOnInterval D 0 T := (ac_sq hx hy).add (ac_sq hv hw)
  have hEac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-c * s)) 0 T := by
    exact (show ContDiff ℝ 1 (fun s : ℝ ↦ Real.exp (-c * s)) by
      fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have hQac : AbsolutelyContinuousOnInterval Q 0 T := hEac.mul hDac
  have hineq : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) T), deriv Q s ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hxi, hyi] with s hs hxs hys
    obtain ⟨hxd, a, hvs, p, hp, hep⟩ := hxs
    obtain ⟨hyd, b, hws, q, hq, heq⟩ := hys
    have hproper : ERealFunction.IsProper (fun z ↦ (φ z : EReal)) :=
      ⟨fun z ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_lt_top _⟩⟩
    have hmon := isMonotone_subdifferential _ hproper p hp q hq
    have hab : a - b = -(p - q) - (g (x s) - g (y s)) := by
      have h₁ : a = -(p + g (x s)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using hep)
      have h₂ : b = -(q + g (y s)) :=
        eq_neg_of_add_eq_zero_left (by simpa [add_assoc] using heq)
      rw [h₁, h₂]
      abel
    have hsI : s ∈ I := ⟨hs.1.le, hs.2⟩
    have hgrad := hK.dist_le_mul (x s) (Or.inl ⟨s, hsI, rfl⟩)
      (y s) (Or.inr ⟨s, hsI, rfl⟩)
    simp only [dist_eq_norm] at hgrad
    have hfirst := real_inner_le_norm (x s - y s) (v s - w s)
    have hsecond := real_inner_le_norm (-(g (x s) - g (y s))) (v s - w s)
    rw [norm_neg, inner_neg_left] at hsecond
    have hmul := mul_le_mul_of_nonneg_right hgrad (norm_nonneg (v s - w s))
    have hKpos : 0 ≤ (K : ℝ) := K.coe_nonneg
    have hestimate : 2 * inner ℝ (x s - y s) (v s - w s) +
        2 * inner ℝ (v s - w s) (a - b) ≤ c * D s := by
      have hacc : inner ℝ (v s - w s) (a - b) =
          -inner ℝ (p - q) (v s - w s) - inner ℝ (g (x s) - g (y s)) (v s - w s) := by
        rw [real_inner_comm (a - b) (v s - w s), hab, inner_sub_left, inner_neg_left]
      rw [hacc]
      dsimp [c, D]
      nlinarith only [hfirst, hsecond, hmul, hmon,
        sq_nonneg (‖x s - y s‖ - ‖v s - w s‖),
        mul_nonneg hKpos (sq_nonneg (‖x s - y s‖ - ‖v s - w s‖))]
    have hDd := ((hxd.sub hyd).norm_sq).add ((hvs.sub hws).norm_sq)
    have hEd : HasDerivAt (fun r : ℝ ↦ Real.exp (-c * r))
        (Real.exp (-c * s) * -c) s := by
      simpa using ((hasDerivAt_id s).const_mul (-c)).exp
    have hQd : HasDerivAt Q
        (Real.exp (-c * s) * -c * D s +
          Real.exp (-c * s) * (2 * inner ℝ (x s - y s) (v s - w s) +
            2 * inner ℝ (v s - w s) (a - b))) s := hEd.mul hDd
    rw [hQd.deriv]
    nlinarith only [mul_le_mul_of_nonneg_left hestimate (Real.exp_pos (-c * s)).le]
  have hInt := setIntegral_mono_ae_restrict hQac.intervalIntegrable_deriv.1
    (intervalIntegrable_const (c := (0 : ℝ))).1 hineq
  rw [← intervalIntegral.integral_of_le hT₀, ← intervalIntegral.integral_of_le hT₀,
    hQac.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hInt
  have hQ₀ : Q 0 = 0 := by simp [Q, D, hpos, hvel]
  have hD₀ : D T ≤ 0 := by
    rw [hQ₀, sub_zero] at hInt
    exact nonpos_of_mul_nonpos_right hInt (Real.exp_pos _)
  have hz : ‖x T - y T‖ = 0 := by
    dsimp [D] at hD₀
    nlinarith [sq_nonneg ‖v T - w T‖]
  have hwz : ‖v T - w T‖ = 0 := by
    dsimp [D] at hD₀
    nlinarith [sq_nonneg ‖x T - y T‖]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hz), sub_eq_zero.mp (norm_eq_zero.mp hwz)⟩

private theorem adige_v_unique_position {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ f : H → ℝ) (g : H → H)
    (hg : ∀ C : Set H, Bornology.IsBounded C → ∃ K, LipschitzOnWith K g C)
    {x y v w a b : ℝ → H}
    (hx : IsStrongGlobalADIGEVSolution φ f g x v a)
    (hy : IsStrongGlobalADIGEVSolution φ f g y w b)
    (hpos : x 0 = y 0) (hvel : v 0 = w 0) :
    Set.EqOn x y (Set.Ici 0) := by
  rcases hx with ⟨hvc, hx', _, hv', hvl, _, hxi⟩
  rcases hy with ⟨hwc, hy', _, hw', hwl, _, hyi⟩
  intro T hT
  rcases (show 0 ≤ T from hT).eq_or_lt with hzero | hT'
  · simpa [← hzero] using hpos
  let I := Set.Icc (0 : ℝ) T
  have hI : I ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
  have position_ac {p u : ℝ → H} (hu : ContinuousOn u (Set.Ici 0))
      (hp : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (u s) (Set.Ici 0) s) :
      AbsolutelyContinuousOnInterval p 0 T := by
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.image_of_continuousOn (hu.mono hI)).isBounded.exists_norm_le
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨max M 0, le_max_right _ _⟩)
    rw [Set.uIcc_of_le hT'.le]
    apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := u)
    · exact fun s hs ↦ (hp s (hI hs)).mono hI
    · intro s hs
      exact (hM _ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hμ : volume.restrict (Set.Ioc (0 : ℝ) T) ≤ volume.restrict (Set.Ioi 0) :=
    Measure.restrict_mono (fun _ hs ↦ hs.1) le_rfl
  have hinclusion {p u d : ℝ → H}
      (hp : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt p (u s) (Set.Ici 0) s)
      (hd : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), HasDerivAt u (d s) s)
      (hi : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (u s),
          d s + w + g (p s) = 0) :
      ∀ᵐ s ∂volume.restrict (Set.Ioc 0 T), HasDerivAt p (u s) s ∧
        ∃ a, HasDerivAt u a s ∧
          ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (u s), a + w + g (p s) = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hd.filter_mono (ae_mono hμ),
      hi.filter_mono (ae_mono hμ)] with s hs hds his
    exact ⟨(hp s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1), d s, hds, his⟩
  obtain ⟨Kx, hKx⟩ := hvl T hT'
  obtain ⟨Ky, hKy⟩ := hwl T hT'
  have hvac : AbsolutelyContinuousOnInterval v 0 T :=
    (by simpa only [Set.uIcc_of_le hT'.le] using hKx :
      LipschitzOnWith Kx v (Set.uIcc 0 T)).absolutelyContinuousOnInterval
  have hwac : AbsolutelyContinuousOnInterval w 0 T :=
    (by simpa only [Set.uIcc_of_le hT'.le] using hKy :
      LipschitzOnWith Ky w (Set.uIcc 0 T)).absolutelyContinuousOnInterval
  exact (adige_v_phase_eq_at φ g hg hT' (position_ac hvc hx') (position_ac hwc hy')
    hvac hwac (hinclusion hx' hv' hxi) (hinclusion hy' hw' hyi) hpos hvel).1

private theorem ball_retraction {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : ℝ) (hR : 0 < R) :
    ∃ r : H → H, LipschitzWith 2 r ∧ Set.MapsTo r Set.univ (Metric.closedBall 0 R) ∧
      Set.EqOn r id (Metric.closedBall 0 R) := by
  let s (x : H) : ℝ := max R ‖x‖
  let r (x : H) : H := (R / s x) • x
  have hs (x : H) : 0 < s x := hR.trans_le (le_max_left _ _)
  have hcoef (x : H) : 0 ≤ R / s x := div_nonneg hR.le (hs x).le
  refine ⟨r, LipschitzWith.of_dist_le_mul ?_, ?_, ?_⟩
  · have hdist {x y : H} (hxy : ‖x‖ ≤ ‖y‖) : ‖r x - r y‖ ≤ 2 * ‖x - y‖ := by
      have hsy : s x ≤ s y := max_le_max_left R hxy
      have hden : s y - s x ≤ ‖x - y‖ := by
        have h := norm_sub_norm_le y x
        rw [norm_sub_rev] at h
        dsimp [s]
        apply sub_le_iff_le_add.mpr
        apply max_le
        · linarith only [le_max_left R ‖x‖, norm_nonneg (x - y)]
        · linarith only [le_max_right R ‖x‖, h]
      have hcs : R / s y ≤ R / s x := div_le_div_of_nonneg_left hR.le (hs x) hsy
      have hcy : R / s y ≤ 1 := (div_le_one (hs y)).mpr (le_max_left _ _)
      have hx : ‖x‖ ≤ s x := le_max_right _ _
      have hres : (R / s x - R / s y) * s x = (R / s y) * (s y - s x) := by
        field_simp [(hs x).ne', (hs y).ne']
      rw [show r x - r y = (R / s y) • (x - y) + (R / s x - R / s y) • x by
        dsimp [r]; rw [smul_sub, sub_smul]; abel]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hcoef y),
        abs_of_nonneg (sub_nonneg.mpr hcs)]
      calc
        _ ≤ (R / s y) * ‖x - y‖ + (R / s x - R / s y) * s x :=
          add_le_add_right (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hcs)) _
        _ ≤ _ := by
          rw [hres]
          have hb := mul_le_mul_of_nonneg_left hden (hcoef y)
          have hc := mul_le_mul_of_nonneg_right hcy (norm_nonneg (x - y))
          linarith only [hb, hc]
    intro x y
    simp only [dist_eq_norm, NNReal.coe_ofNat]
    rcases le_total ‖x‖ ‖y‖ with h | h
    · exact hdist h
    · simpa only [norm_sub_rev] using hdist h
  · intro x _
    rw [Metric.mem_closedBall, dist_zero_right, show r x = (R / s x) • x from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoef x)]
    calc
      _ ≤ (R / s x) * s x := mul_le_mul_of_nonneg_left (le_max_right _ _) (hcoef x)
      _ = R := div_mul_cancel₀ _ (hs x).ne'
  · intro x hx
    have hx' : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
    simp [r, s, max_eq_left hx', hR.ne']

private theorem adige_v_energy_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ f : H → ℝ} {g : H → H}
    (hφ : IsDampingPotential φ)
    (hf : ∀ z, HasGradientAt f (g z) z) (hg : Continuous g)
    {p v : ℝ → H} {T : ℝ} (hT : 0 < T)
    (hp : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt p (v t) (Set.Icc 0 T) t)
    (hv : ContinuousOn v (Set.Icc 0 T)) (hvac : AbsolutelyContinuousOnInterval v 0 T)
    (hinc : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      ∃ d, HasDerivAt v d t ∧
        ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t), d + w + g (p t) = 0) :
    f (p T) + ‖v T‖ ^ 2 / 2 ≤ f (p 0) + ‖v 0‖ ^ 2 / 2 := by
  let I := Set.Icc (0 : ℝ) T
  have hpc : ContinuousOn p I := fun t ht ↦ (hp t ht).continuousWithinAt
  have hdc : ContinuousOn (fun t ↦ inner ℝ (g (p t)) (v t)) I :=
    (hg.comp_continuousOn hpc).inner hv
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hdc).isBounded.exists_norm_le
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (f ∘ p) (inner ℝ (g (p t)) (v t)) I t := by
    exact (hf (p t)).hasFDerivAt.comp_hasDerivWithinAt t (hp t ht)
  have hfac : AbsolutelyContinuousOnInterval (f ∘ p) 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨max C 0, le_max_right _ _⟩)
    rw [Set.uIcc_of_le hT.le]
    apply (convex_Icc (0 : ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun t ↦ inner ℝ (g (p t)) (v t))
    · exact hd
    · intro t ht
      exact (hC _ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hnac : AbsolutelyContinuousOnInterval (fun t ↦ ‖v t‖) 0 T := by
    apply squeeze_zero _ _ hvac
    · intro a
      exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    · intro a
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [dist_eq_norm] using (dist_norm_norm_le (v (a.2 i).1) (v (a.2 i).2))
  let E (t : ℝ) : ℝ := f (p t) + ‖v t‖ ^ 2 / 2
  have hE : AbsolutelyContinuousOnInterval E 0 T := by
    let L : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    simpa [E, Function.comp_def, pow_two, L, div_eq_mul_inv, mul_comm] using
      hfac.add (ac_comp_clm (hnac.mul hnac) L)
  have hder : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), deriv E t ≤ 0 := by
    have hμ : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), t ∈ Set.Ioo 0 T := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hμ, hinc] with t ht htinc
    obtain ⟨d, hdt, w, hw, he⟩ := htinc
    have hd' := (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hE' : HasDerivAt E (inner ℝ (g (p t)) (v t) + (2 * inner ℝ (v t) d) / 2) t :=
      hd'.add (hdt.norm_sq.div_const 2)
    have hw' := (mem_subdifferential_iff _ _ _).mp hw 0
    change (inner ℝ ((0 : H) - v t) w : EReal) + (φ (v t) : EReal) ≤
      (φ 0 : EReal) at hw'
    rw [hφ.2.2.2.1, zero_sub, inner_neg_left, ← EReal.coe_add, EReal.coe_le_coe_iff] at hw'
    rw [real_inner_comm w (v t)] at hw'
    have hnon := hφ.2.2.1 (v t)
    have hsum := congrArg (fun u ↦ inner ℝ u (v t)) he
    simp only [inner_add_left, inner_zero_left] at hsum
    rw [hE'.deriv, real_inner_comm d (v t)]
    linarith only [hw', hnon, hsum]
  have hint := setIntegral_mono_ae_restrict hE.intervalIntegrable_deriv.1
    (intervalIntegrable_const (c := (0 : ℝ))).1 hder
  rw [← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_of_le hT.le,
    hE.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint
  exact sub_nonpos.mp hint

/-- Existence and uniqueness of a strong global ADIGE-V solution. -/
theorem adige_v_global_well_posedness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (gradf : H → H) (x0 x1 : H) (hφ : IsDampingPotential φ)
    (hf : ∀ z, HasGradientAt f (gradf z) z)
    (hgrad_lipschitz_bounded : ∀ C : Set H, Bornology.IsBounded C →
      ∃ L, LipschitzOnWith L gradf C) (hbelow : ∃ m, ∀ z, m ≤ f z) :
    ∃! x : Set.Ici (0 : ℝ) → H, ∃ v a : ℝ → H,
      IsStrongGlobalADIGEVSolution φ f gradf (fun t ↦ x ⟨max t 0, le_max_right t 0⟩) v a ∧
      x ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ = x0 ∧ v 0 = x1 := by
  have hexists : ∃ x : Set.Ici (0 : ℝ) → H, ∃ v a : ℝ → H,
      IsStrongGlobalADIGEVSolution φ f gradf (fun t ↦ x ⟨max t 0, le_max_right t 0⟩) v a ∧
        x ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ = x0 ∧ v 0 = x1 := by
    have hphaseFor (g : H → H) {K : NNReal} (hK : LipschitzWith K g) : ∃ x : Set.Ici (0 : ℝ) → H, ∃ v : ℝ → H,
        x ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ = x0 ∧ v 0 = x1 ∧
        Continuous v ∧
        (∀ T : ℝ, 0 < T →
          AbsolutelyContinuousOnInterval (fun s ↦ x ⟨max s 0, le_max_right s 0⟩) 0 T) ∧
        (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval v 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
          HasDerivAt (fun s ↦ x ⟨max s 0, le_max_right s 0⟩) (v t) t ∧
          ∃ d, HasDerivAt v d t ∧
            ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t),
              d + w + g (x ⟨max t 0, le_max_right t 0⟩) = 0 := by
      let V := WithLp 2 (H × H)
      let P : V →L[ℝ] H := WithLp.fstL 2 ℝ H H
      let U : V →L[ℝ] H := WithLp.sndL 2 ℝ H H
      let E : (H × H) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm
      let Φ : V → ℝ := fun z ↦ φ (U z)
      let F : V → V := fun z ↦ E (-U z, g (P z))
      have hΦ : ConvexOn ℝ Set.univ Φ :=
        hφ.2.1.comp_linearMap U.toLinearMap
      have hEpi : Convex ℝ (ERealFunction.epigraph (fun z ↦ (Φ z : EReal))) := by
        intro a ha b hb c d hc hd hcd
        change (Φ a.1 : EReal) ≤ (a.2 : EReal) at ha
        change (Φ b.1 : EReal) ≤ (b.2 : EReal) at hb
        change (Φ (c • a.1 + d • b.1) : EReal) ≤ ((c * a.2 + d * b.2 : ℝ) : EReal)
        exact EReal.coe_le_coe_iff.mpr
          ((hΦ.2 (Set.mem_univ _) (Set.mem_univ _) hc hd hcd).trans
            (add_le_add (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp ha) hc)
              (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hb) hd)))
      have hF := E.toContinuousLinearMap.lipschitz.comp
        (U.lipschitz.neg.prodMk (hK.comp P.lipschitz))
      obtain ⟨Z, ⟨hZ₀, hZac, D, hZode⟩, _⟩ :=
        lipschitz_perturbed_subdifferential_well_posed Φ F (E (x0, x1)) hEpi
          (hφ.1.comp U.continuous) _ hF
      let z : ℝ → V := fun t ↦ Z ⟨max t 0, le_max_right t 0⟩
      let x : Set.Ici (0 : ℝ) → H := fun t ↦ P (Z t)
      let v : ℝ → H := fun t ↦ U (z t)
      have hzc : Continuous z := by
        rw [continuous_iff_continuousAt]
        intro t
        let T := |t| + 1
        have hT : 0 < T := by dsimp [T]; positivity
        have ht : Set.Iio T ∈ nhds t :=
          Iio_mem_nhds (by dsimp [T]; linarith [le_abs_self t])
        have hmap : Set.MapsTo (fun s : ℝ ↦ max s 0) (Set.Iio T) (Set.uIcc 0 T) := by
          rw [Set.uIcc_of_le hT.le]
          intro s hs
          exact ⟨le_max_right _ _, max_le hs.le hT.le⟩
        have hcont := (hZac T hT).continuousOn.comp
          (continuous_id.max continuous_const).continuousOn hmap
        have hz' : ContinuousOn z (Set.Iio T) := by
          simpa [Function.comp_def, z] using hcont
        exact (hz' t (mem_of_mem_nhds ht)).continuousAt ht
      have hsub (q w : V)
          (hw : w ∈ subdifferential (fun r ↦ (Φ r : EReal)) q) :
          P w = 0 ∧ U w ∈ subdifferential (fun r ↦ (φ r : EReal)) (U q) := by
        have hw' := (mem_subdifferential_iff _ _ _).mp hw
        constructor
        · have hh := hw' (E (P q + P w, U q))
          have he₁ : P (E (P q + P w, U q) - q) = P w := by
            rw [map_sub]
            change P q + P w - P q = P w
            abel
          have he₂ : U (E (P q + P w, U q) - q) = 0 := by
            rw [map_sub]
            change U q - U q = 0
            exact sub_self _
          change (inner ℝ (E (P q + P w, U q) - q) w : EReal) + (Φ q : EReal) ≤
            (Φ q : EReal) at hh
          rw [WithLp.prod_inner_apply] at hh
          change ((inner ℝ (P (E (P q + P w, U q) - q)) (P w) +
            inner ℝ (U (E (P q + P w, U q) - q)) (U w) : ℝ) : EReal) +
            (Φ q : EReal) ≤ (Φ q : EReal) at hh
          rw [he₁, he₂, inner_zero_left, add_zero, ← EReal.coe_add,
            EReal.coe_le_coe_iff, real_inner_self_eq_norm_sq] at hh
          exact norm_eq_zero.mp (by nlinarith only [hh])
        · apply (mem_subdifferential_iff _ _ _).mpr
          intro r
          have hh := hw' (E (P q, r))
          have he₁ : P (E (P q, r) - q) = 0 := by
            rw [map_sub]
            change P q - P q = 0
            exact sub_self _
          have he₂ : U (E (P q, r) - q) = r - U q := by
            rw [map_sub]
            rfl
          rw [WithLp.prod_inner_apply] at hh
          change ((inner ℝ (P (E (P q, r) - q)) (P w) +
            inner ℝ (U (E (P q, r) - q)) (U w) : ℝ) : EReal) +
            (φ (U q) : EReal) ≤ (φ r : EReal) at hh
          simpa only [he₁, he₂, inner_zero_left, zero_add] using hh
      refine ⟨x, v, ?_, ?_, U.continuous.comp hzc, ?_, ?_, ?_⟩
      · change P (Z ⟨0, _⟩) = x0
        rw [hZ₀]
        rfl
      · change U (Z ⟨max (0 : ℝ) 0, _⟩) = x1
        simpa only [max_self, hZ₀] using (show U (E (x0, x1)) = x1 by rfl)
      · exact fun T ht ↦ ac_comp_clm (hZac T ht) P
      · exact fun T ht ↦ ac_comp_clm (hZac T ht) U
      · filter_upwards [hZode] with t ht
        obtain ⟨hd, w, hw, heq⟩ := ht
        obtain ⟨hPw, hUw⟩ := hsub (z t) w hw
        have h₁ := congrArg P heq
        simp only [map_add, hPw, add_zero, F] at h₁
        change P (D t) + -v t = 0 at h₁
        have hPd : P (D t) = v t := by
          simpa using (eq_neg_of_add_eq_zero_left h₁)
        exact ⟨hPd ▸ P.hasFDerivAt.comp_hasDerivAt t hd,
          U (D t), U.hasFDerivAt.comp_hasDerivAt t hd, U w, hUw,
          by simpa only [map_add, F] using congrArg U heq⟩
    have hphase : ∃ x : Set.Ici (0 : ℝ) → H, ∃ v : ℝ → H,
        x ⟨0, (le_rfl : (0 : ℝ) ≤ 0)⟩ = x0 ∧ v 0 = x1 ∧
        Continuous v ∧
        (∀ T : ℝ, 0 < T →
          AbsolutelyContinuousOnInterval (fun s ↦ x ⟨max s 0, le_max_right s 0⟩) 0 T) ∧
        (∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval v 0 T) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
          HasDerivAt (fun s ↦ x ⟨max s 0, le_max_right s 0⟩) (v t) t ∧
          ∃ d, HasDerivAt v d t ∧
            ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t),
              d + w + gradf (x ⟨max t 0, le_max_right t 0⟩) = 0 := by
      by_cases hglobal : ∃ K : NNReal, LipschitzWith K gradf
      · obtain ⟨K, hK⟩ := hglobal
        exact hphaseFor gradf hK
      · classical
        have hg : Continuous gradf := by
          rw [continuous_iff_continuousAt]
          intro z
          let D := Metric.closedBall z 1
          obtain ⟨K, hK⟩ := hgrad_lipschitz_bounded D Metric.isBounded_closedBall
          have hz : D ∈ nhds z := Metric.closedBall_mem_nhds z zero_lt_one
          exact (hK.continuousOn z (mem_of_mem_nhds hz)).continuousAt hz
        obtain ⟨m, hm⟩ := hbelow
        let B : ℝ := Real.sqrt (2 * (f x0 - m) + ‖x1‖ ^ 2)
        have hB : 0 ≤ B := Real.sqrt_nonneg _
        have hBsq : B ^ 2 = 2 * (f x0 - m) + ‖x1‖ ^ 2 :=
          Real.sq_sqrt (by linarith [hm x0, sq_nonneg ‖x1‖])
        let Good (T : ℝ) (p v : ℝ → H) : Prop :=
          p 0 = x0 ∧ v 0 = x1 ∧
          Continuous v ∧
          (∀ S, 0 < S → S ≤ T → AbsolutelyContinuousOnInterval p 0 S) ∧
          (∀ S, 0 < S → S ≤ T → AbsolutelyContinuousOnInterval v 0 S) ∧
          ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
            HasDerivAt p (v t) t ∧ ∃ d, HasDerivAt v d t ∧
              ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t),
                d + w + gradf (p t) = 0
        have hfinite (T : ℝ) (hT : 0 < T) : ∃ p v, Good T p v := by
          let R := ‖x0‖ + B * T + 1
          have hR : 0 < R := by dsimp [R]; positivity
          obtain ⟨r, hrl, hr, hre⟩ := ball_retraction (H := H) R hR
          obtain ⟨K, hK⟩ := hgrad_lipschitz_bounded (Metric.closedBall 0 R)
            Metric.isBounded_closedBall
          have hcut : LipschitzWith (K * 2) (gradf ∘ r) := by
            apply LipschitzWith.of_dist_le_mul
            intro a b
            simp only [Function.comp_apply, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
            exact (hK.dist_le_mul _ (hr (Set.mem_univ a)) _ (hr (Set.mem_univ b))).trans
              (mul_le_mul_of_nonneg_left (hrl.dist_le_mul a b) K.coe_nonneg)
          obtain ⟨x, v, hx₀, hv₀, hvc, hxac, hvac, hinc⟩ := hphaseFor _ hcut
          let p : ℝ → H := fun s ↦ x ⟨max s 0, le_max_right s 0⟩
          have hp₀ : p 0 = x0 := by simpa [p] using hx₀
          have hprim : Set.EqOn p (fun s ↦ x0 + ∫ u in 0..s, v u) (Set.Ici 0) := by
            intro s hs
            rcases (show 0 ≤ s from hs).eq_or_lt with hzero | hs'
            · simpa [← hzero] using hp₀
            have hμ : volume.restrict (Set.Ioc 0 s) ≤ volume.restrict (Set.Ioi 0) :=
              Measure.restrict_mono (fun _ ht ↦ ht.1) le_rfl
            have hd := (hinc.mono fun _ ht ↦ ht.1).filter_mono (ae_mono hμ)
            have he := ac_integral_eq_sub_of_hasDerivAt hs'.le (hxac s hs')
              (hvc.intervalIntegrable 0 s) hd
            change (∫ u in 0..s, v u) = p s - p 0 at he
            change p s = x0 + ∫ u in 0..s, v u
            rw [he, hp₀]
            abel
          have hnorm : Continuous (fun s ↦ ‖p s‖) := by
            have he : p = (fun s ↦ x0 + ∫ u in 0..s, v u) ∘ (fun s : ℝ ↦ max s 0) := by
              funext s
              exact (show p s = p (max s 0) by simp [p]).trans
                (hprim (le_max_right s 0))
            rw [he]
            exact ((continuous_const.add
              (continuous_iff_continuousAt.mpr fun s ↦
                (intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable 0 s)
                  hvc.stronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt).continuousAt)
                ).comp (continuous_id.max continuous_const)).norm
          have hp (s : ℝ) (hs : s ∈ Set.Ici 0) :
              HasDerivWithinAt p (v s) (Set.Ici 0) s := by
            have hd := intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable 0 s)
              hvc.stronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt
            exact (hd.const_add x0).hasDerivWithinAt.congr hprim (hprim hs)
          have horig {s : ℝ} (hs : ∀ t ∈ Set.Icc 0 s, ‖p t‖ ≤ R) :
              ∀ᵐ t ∂volume.restrict (Set.Ioc 0 s),
                HasDerivAt p (v t) t ∧ ∃ d, HasDerivAt v d t ∧
                  ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t),
                    d + w + gradf (p t) = 0 := by
            have hμ : volume.restrict (Set.Ioc 0 s) ≤ volume.restrict (Set.Ioi 0) :=
              Measure.restrict_mono (fun _ ht ↦ ht.1) le_rfl
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hinc.filter_mono (ae_mono hμ)]
              with t ht he
            have hb : p t ∈ Metric.closedBall 0 R := by
              simpa [Metric.mem_closedBall] using hs t ⟨ht.1.le, ht.2⟩
            obtain ⟨hd, a, ha, w, hw, he⟩ := he
            change a + w + gradf (r (p t)) = 0 at he
            rw [hre hb, id_eq] at he
            exact ⟨hd, a, ha, w, hw, he⟩
          have hvel {s : ℝ} (hs₀ : 0 ≤ s) (hs : ∀ t ∈ Set.Icc 0 s, ‖p t‖ ≤ R) :
              ‖v s‖ ≤ B := by
            rcases hs₀.eq_or_lt with hzero | hs'
            · rw [← hzero, hv₀]
              exact le_of_sq_le_sq (by linarith [hBsq, hm x0]) hB
            have he := adige_v_energy_bound hφ hf hg hs'
              (fun t ht ↦ (hp t ht.1).mono (fun _ hr ↦ hr.1)) hvc.continuousOn
              (hvac s hs') ((horig hs).mono fun _ ht ↦ ht.2)
            rw [hp₀, hv₀] at he
            exact le_of_sq_le_sq (by linarith [he, hBsq, hm (p s)]) hB
          have hstay (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖p t‖ < R := by
            by_contra! htR
            let bad := Set.Icc 0 T ∩ (fun s ↦ ‖p s‖) ⁻¹' Set.Ici R
            have hbadc : IsCompact bad :=
              isCompact_Icc.inter_right (isClosed_Ici.preimage hnorm)
            obtain ⟨s, hs, hmin⟩ := hbadc.exists_isMinOn ⟨t, ht, htR⟩ continuous_id.continuousOn
            have hs' : s ∈ Set.Icc 0 T := hs.1
            have hspos : 0 < s := by
              rcases hs'.1.eq_or_lt with hzero | hspos
              · have hbad : R ≤ ‖p s‖ := hs.2
                rw [← hzero, hp₀] at hbad
                dsimp [R] at hbad
                linarith [mul_nonneg hB hT.le]
              · exact hspos
            have hpre (u : ℝ) (hu : u ∈ Set.Ico 0 s) : ‖p u‖ < R := by
              by_contra! huR
              exact (not_le.mpr hu.2) (hmin ⟨⟨hu.1, hu.2.le.trans hs'.2⟩, huR⟩)
            have hnorms : ‖p s‖ ≤ R := by
              have hlim : Filter.Tendsto (fun u ↦ ‖p u‖) (nhdsWithin s (Set.Iio s))
                  (nhds ‖p s‖) := hnorm.continuousAt.continuousWithinAt
              apply le_of_tendsto hlim
              have hnear : Set.Ioi 0 ∈ nhdsWithin s (Set.Iio s) :=
                Filter.mem_inf_of_left (Ioi_mem_nhds hspos)
              filter_upwards [hnear, self_mem_nhdsWithin] with u hu hu'
              exact (hpre u ⟨hu.le, hu'⟩).le
            have hcl (u : ℝ) (hu : u ∈ Set.Icc 0 s) : ‖p u‖ ≤ R := by
              rcases hu.2.eq_or_lt with h | h
              · simpa only [h] using hnorms
              · exact (hpre u ⟨hu.1, h⟩).le
            have hvB (u : ℝ) (hu : u ∈ Set.Icc 0 s) : ‖v u‖ ≤ B :=
              hvel hu.1 (fun q hq ↦ hcl q ⟨hq.1, hq.2.trans hu.2⟩)
            have hi : ‖∫ u in 0..s, v u‖ ≤ B * s := by
              have h := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := (0 : ℝ)) (b := s) (C := B) (f := v)
              have hvB' : ∀ u ∈ Set.uIoc 0 s, ‖v u‖ ≤ B := by
                rw [Set.uIoc_of_le hspos.le]
                exact fun u hu ↦ hvB u ⟨hu.1.le, hu.2⟩
              simpa [abs_of_pos hspos] using h hvB'
            have hpB : ‖p s‖ ≤ ‖x0‖ + B * T := by
              rw [hprim hs'.1]
              exact (norm_add_le _ _).trans
                (add_le_add_right (hi.trans (mul_le_mul_of_nonneg_left hs'.2 hB)) _)
            exact (not_le.mpr (show ‖p s‖ < R from lt_of_le_of_lt hpB (lt_add_one _))) hs.2
          exact ⟨p, v, hp₀, hv₀, hvc, fun s hs _ ↦ hxac s hs, fun s hs _ ↦ hvac s hs,
            horig (fun t ht ↦ (hstay t ht).le)⟩
        let T (n : ℕ) : ℝ := (n : ℝ) + 1
        have hT (n : ℕ) : 0 < T n := by dsimp [T]; positivity
        choose p v hgood using fun n ↦ hfinite (T n) (hT n)
        have agree (n m : ℕ) (s : ℝ) (hs : 0 ≤ s) (hn : s ≤ T n) (hm : s ≤ T m) :
            p n s = p m s ∧ v n s = v m s := by
          rcases hs.eq_or_lt with hzero | hpos
          · rw [← hzero, (hgood n).1, (hgood m).1, (hgood n).2.1, (hgood m).2.1]
            exact ⟨rfl, rfl⟩
          have small {a b : ℝ} (hab : a ≤ b) :
              volume.restrict (Set.Ioc 0 a) ≤ volume.restrict (Set.Ioc 0 b) :=
            Measure.restrict_mono (show Set.Ioc 0 a ⊆ Set.Ioc 0 b from
              fun _ ht ↦ ⟨ht.1, ht.2.trans hab⟩) le_rfl
          obtain ⟨hpn, hvn, _, hpnac, hvnac, hin⟩ := hgood n
          obtain ⟨hpm, hvm, _, hpmac, hvmac, him⟩ := hgood m
          exact adige_v_phase_eq_at φ gradf hgrad_lipschitz_bounded hpos
            (hpnac s hpos hn) (hpmac s hpos hm) (hvnac s hpos hn) (hvmac s hpos hm)
            (hin.filter_mono (ae_mono (small hn))) (him.filter_mono (ae_mono (small hm)))
            (hpn.trans hpm.symm) (hvn.trans hvm.symm)
        have hcover (s : ℝ) : ∃ n, s < T n := by
          obtain ⟨n, hn⟩ := exists_nat_gt s
          exact ⟨n, hn.trans (lt_add_one _)⟩
        let N (s : ℝ) : ℕ := (hcover s).choose
        have hN (s : ℝ) : s < T (N s) := (hcover s).choose_spec
        let x : Set.Ici (0 : ℝ) → H := fun s ↦ p (N s) s
        let z : ℝ → H := fun s ↦ x ⟨max s 0, le_max_right s 0⟩
        let u : ℝ → H := fun s ↦ v (N (max s 0)) (max s 0)
        have hze (n : ℕ) : Set.EqOn z (p n) (Set.Icc 0 (T n)) := by
          intro s hs
          simpa [z, x, max_eq_left hs.1] using
            (agree (N s) n s hs.1 (hN s).le hs.2).1
        have hue (n : ℕ) : Set.EqOn u (v n) (Set.Icc 0 (T n)) := by
          intro s hs
          simpa [u, max_eq_left hs.1] using
            (agree (N s) n s hs.1 (hN s).le hs.2).2
        have hu' (n : ℕ) : Set.EqOn u (fun s ↦ v n (max s 0)) (Set.Iio (T n)) := by
          intro s hs
          have h : max s 0 ≤ T n := max_le hs.le (hT n).le
          exact (agree _ n _ (le_max_right s 0) (hN _).le h).2
        have hac_congr {q r : ℝ → H} {s : ℝ}
            (he : Set.EqOn q r (Set.uIcc 0 s))
            (ha : AbsolutelyContinuousOnInterval r 0 s) :
            AbsolutelyContinuousOnInterval q 0 s := by
          apply ha.congr'
          filter_upwards [Filter.mem_inf_of_right
            (Filter.mem_principal_self (AbsolutelyContinuousOnInterval.disjWithin 0 s))] with a ha
          apply Finset.sum_congr rfl
          intro i hi
          rw [he (ha.1 i hi).1, he (ha.1 i hi).2]
        refine ⟨x, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (hgood (N 0)).1
        · simpa [u] using (hgood (N 0)).2.1
        · rw [continuous_iff_continuousAt]
          intro s
          obtain ⟨n, hn⟩ := hcover s
          have hc : Continuous (fun t ↦ v n (max t 0)) :=
            (hgood n).2.2.1.comp (continuous_id.max continuous_const)
          apply hc.continuousAt.congr
          filter_upwards [Iio_mem_nhds hn] with t ht
          exact (hu' n ht).symm
        · intro s hs
          obtain ⟨n, hn⟩ := hcover s
          apply hac_congr _ ((hgood n).2.2.2.1 s hs hn.le)
          rw [Set.uIcc_of_le hs.le]
          exact (hze n).mono (Set.Icc_subset_Icc_right hn.le)
        · intro s hs
          obtain ⟨n, hn⟩ := hcover s
          apply hac_congr _ ((hgood n).2.2.2.2.1 s hs hn.le)
          rw [Set.uIcc_of_le hs.le]
          exact (hue n).mono (Set.Icc_subset_Icc_right hn.le)
        · have hae (n : ℕ) : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 (T n) →
              HasDerivAt (p n) (v n t) t ∧ ∃ d, HasDerivAt (v n) d t ∧
                ∃ w ∈ subdifferential (fun q ↦ (φ q : EReal)) (v n t),
                  d + w + gradf (p n t) = 0 := by
            rw [← ae_restrict_iff' measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc]
            exact (hgood n).2.2.2.2.2
          have hall := ae_all_iff.mpr hae
          rw [ae_restrict_iff' measurableSet_Ioi]
          filter_upwards [hall] with t ht ht₀
          obtain ⟨n, hn⟩ := hcover t
          have ht' : t ∈ Set.Icc 0 (T n) := ⟨ht₀.le, hn.le⟩
          have hq : z =ᶠ[nhds t] p n :=
            Filter.mem_of_superset (Icc_mem_nhds ht₀ hn) (hze n)
          have hv : u =ᶠ[nhds t] v n :=
            Filter.mem_of_superset (Icc_mem_nhds ht₀ hn) (hue n)
          obtain ⟨hpd, d, hvd, w, hw, he⟩ := ht n ⟨ht₀, hn⟩
          change HasDerivAt z (u t) t ∧ ∃ d, HasDerivAt u d t ∧
            ∃ w ∈ subdifferential (fun q ↦ (φ q : EReal)) (u t),
              d + w + gradf (z t) = 0
          rw [hue n ht', hze n ht']
          exact ⟨hpd.congr_of_eventuallyEq hq, d, hvd.congr_of_eventuallyEq hv, w, hw, he⟩
    obtain ⟨x, v, hx₀, hv₀, hvc, hxac, hvac, hinc⟩ := hphase
    let p : ℝ → H := fun t ↦ x ⟨max t 0, le_max_right t 0⟩
    let a := deriv v
    have hderiv : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
        HasDerivAt v (a t) t ∧
          ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t),
            a t + w + gradf (p t) = 0 := by
      filter_upwards [hinc] with t ht
      obtain ⟨_, d, hd, w, hw, he⟩ := ht
      change HasDerivAt v (deriv v t) t ∧
        ∃ w ∈ subdifferential (fun z ↦ (φ z : EReal)) (v t),
          deriv v t + w + gradf (p t) = 0
      rw [hd.deriv]
      exact ⟨hd, w, hw, he⟩
    have hprimitive : Set.EqOn p (fun t ↦ p 0 + ∫ s in 0..t, v s) (Set.Ici 0) := by
      intro t ht
      have ht₀ : 0 ≤ t := ht
      rcases ht₀.eq_or_lt with hzero | htpos
      · subst t
        simp
      have hμ : volume.restrict (Set.Ioc (0 : ℝ) t) ≤ volume.restrict (Set.Ioi 0) :=
        Measure.restrict_mono (fun _ hs ↦ hs.1) le_rfl
      have hd : ∀ᵐ s ∂volume.restrict (Set.Ioc (0 : ℝ) t), HasDerivAt p (v s) s :=
        (hinc.mono fun _ hs ↦ hs.1).filter_mono (ae_mono hμ)
      change p t = p 0 + ∫ s in 0..t, v s
      rw [ac_integral_eq_sub_of_hasDerivAt htpos.le (hxac t htpos)
        (hvc.intervalIntegrable 0 t) hd]
      abel
    have hxd (t : ℝ) (ht : t ∈ Set.Ici 0) :
        HasDerivWithinAt p (v t) (Set.Ici 0) t := by
      have hdt := intervalIntegral.integral_hasDerivAt_right (hvc.intervalIntegrable 0 t)
        hvc.stronglyMeasurable.stronglyMeasurableAtFilter hvc.continuousAt
      exact (hdt.const_add (p 0)).hasDerivWithinAt.congr hprimitive (hprimitive ht)
    have hg : Continuous gradf := by
      rw [continuous_iff_continuousAt]
      intro z
      let B := Metric.closedBall z 1
      obtain ⟨K, hK⟩ := hgrad_lipschitz_bounded B Metric.isBounded_closedBall
      have hz : B ∈ nhds z := Metric.closedBall_mem_nhds z zero_lt_one
      exact (hK.continuousOn z (mem_of_mem_nhds hz)).continuousAt hz
    have hbound (T : ℝ) (hT : 0 < T) : ∃ C : ℝ, 0 ≤ C ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) T), ‖a t‖ ≤ C := by
      let I := Set.Icc (0 : ℝ) T
      obtain ⟨R, hR⟩ :=
        (isCompact_Icc.image_of_continuousOn hvc.continuousOn).isBounded.exists_norm_le
      obtain ⟨M, hM₀, hM⟩ := damping_subgradients_bounded hφ (max R 0) (le_max_right _ _)
      have hp : ContinuousOn p I := by simpa [I, Set.uIcc_of_le hT.le] using
        (hxac T hT).continuousOn
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc.image_of_continuousOn (hg.comp_continuousOn hp)).isBounded.exists_norm_le
      refine ⟨M + max B 0, add_nonneg hM₀ (le_max_right _ _), ?_⟩
      have hμ : volume.restrict (Set.Ioc (0 : ℝ) T) ≤ volume.restrict (Set.Ioi 0) :=
        Measure.restrict_mono (fun _ ht ↦ ht.1) le_rfl
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hderiv.filter_mono (ae_mono hμ)]
        with t ht hd
      obtain ⟨_, w, hw, he⟩ := hd
      have htI : t ∈ I := ⟨ht.1.le, ht.2⟩
      have ha : a t = -(w + gradf (p t)) :=
        eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using he)
      rw [ha, norm_neg]
      exact (norm_add_le _ _).trans
        (add_le_add (hM _ ((hR _ ⟨t, htI, rfl⟩).trans (le_max_left _ _)) _ hw)
          ((hB _ ⟨t, htI, rfl⟩).trans (le_max_left _ _)))
    have hmeas : StronglyMeasurable a := stronglyMeasurable_deriv v
    refine ⟨x, v, a, ⟨hvc.continuousOn, hxd, fun t _ ↦ hf (p t),
      hderiv.mono fun _ ht ↦ ht.1, ?_, ?_, hderiv.mono fun _ ht ↦ ht.2⟩, hx₀, hv₀⟩
    · intro T hT
      obtain ⟨C, hC, hbound⟩ := hbound T hT
      have hdist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
          dist (v s) (v t) ≤ C * dist s t := by
        have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T :=
          fun _ hr ↦ ⟨hs.trans_lt hr.1, hr.2.trans ht⟩
        have hμ := Measure.restrict_mono hsub (le_refl volume)
        have hC' := hbound.filter_mono (ae_mono hμ)
        have hmem : MemLp a ⊤ (volume.restrict (Set.Ioc s t)) :=
          MemLp.of_bound hmeas.aestronglyMeasurable C hC'
        have hac : AbsolutelyContinuousOnInterval v s t :=
          (hvac T hT).mono (by
            rw [Set.uIcc_of_le hst, Set.uIcc_of_le hT.le]
            exact Set.Icc_subset_Icc hs ht)
        have hint : IntervalIntegrable a volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 (hmem.integrable le_top)
        have hμ' := Measure.restrict_mono (hsub.trans (fun _ hr ↦ hr.1)) (le_refl volume)
        have heq := ac_integral_eq_sub_of_hasDerivAt hst hac hint
          ((hderiv.mono fun _ hr ↦ hr.1).filter_mono (ae_mono hμ'))
        rw [dist_comm (v s), dist_eq_norm, ← heq, Real.dist_eq, abs_sub_comm s t]
        apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
        rw [Set.uIoc_of_le hst, ← ae_restrict_iff' measurableSet_Ioc]
        exact hC'
      refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
      intro s hs t ht
      rcases le_total s t with hst | hts
      · exact hdist hs.1 hst ht.2
      · rw [dist_comm (v s), dist_comm s]
        exact hdist ht.1 hts hs.2
    · intro T hT
      obtain ⟨C, _, hbound⟩ := hbound T hT
      have hsub : Set.Ioo (0 : ℝ) T ⊆ Set.Ioc 0 T :=
        fun _ ht ↦ ⟨ht.1, ht.2.le⟩
      exact MemLp.of_bound hmeas.aestronglyMeasurable C
        (hbound.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  obtain ⟨x, v, a, hx, hpos, hvel⟩ := hexists
  refine ⟨x, ⟨v, a, hx, hpos, hvel⟩, ?_⟩
  rintro y ⟨w, b, hy, hypos, hyvel⟩
  have heq := adige_v_unique_position φ f gradf hgrad_lipschitz_bounded hy hx
    (by simpa using hypos.trans hpos.symm) (hyvel.trans hvel.symm)
  funext s
  have hs₀ : 0 ≤ (s : ℝ) := s.property
  have hs := heq (x := (s : ℝ)) s.property
  simpa only [max_eq_left hs₀, Subtype.coe_eta] using hs
