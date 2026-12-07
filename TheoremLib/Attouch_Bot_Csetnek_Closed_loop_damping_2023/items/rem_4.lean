import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_3

open Filter

/-- Quadratic viscous damping yields weak convergence to a minimizer. -/
theorem hbf_weak_convergence_remark {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x v a : ℝ → H) (gradf : H → H)
    (hC1 : ContDiff ℝ 1 f)
    (hgradf_lipschitz : ∀ R : ℝ, 0 < R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ ⦃u w : H⦄, ‖u‖ ≤ R → ‖w‖ ≤ R → ‖gradf u - gradf w‖ ≤ L * ‖u - w‖)
    (r : ℝ) (hr : 0 < r)
    (hconvex : ConvexOn ℝ Set.univ f) (hmin : ∃ z, ∀ y, f z ≤ f y)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hODE : ∀ t, a t + (2 * r) • v t + gradf (x t) = 0)
    (hderiv : ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t) :
    ∃ xLimit, (∀ y, f xLimit ≤ f y) ∧
      ∀ y, Filter.Tendsto (fun t ↦ inner ℝ (x t) y) Filter.atTop (nhds (inner ℝ xLimit y)) := by
  let k : ℝ := 2 * r
  have hk : 0 < k := by positivity
  let S : Set H := {z | ∀ y, f z ≤ f y}
  obtain ⟨z₀, hz₀⟩ := hmin
  have hsupp (z y : H) : f z + inner ℝ (gradf z) (y - z) ≤ f y := by
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z y
    have hl : (l : ℝ → H) = fun s => z + s • (y - z) := by
      funext s
      rw [AffineMap.lineMap_apply_module']
      abel
    have hd : HasDerivAt (f ∘ l) (inner ℝ (gradf z) (y - z)) 0 := by
      simpa only [Function.comp_def, hl] using hgradf z (y - z)
    have hc : ConvexOn ℝ Set.univ (f ∘ l) := by simpa using hconvex.comp_affineMap l
    have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      zero_lt_one hd
    have he : inner ℝ (gradf z) (y - z) ≤ f y - f z := by
      simpa [slope, l] using hs
    linarith
  have hfd (y q : H) : fderiv ℝ f y q = inner ℝ (gradf y) q := by
    have hd := (hC1.differentiable (by norm_num) y).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => y + s • q) q 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const q).const_add y)
    have hd' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • q) := by simpa using hd
    exact (hd'.comp_hasDerivAt 0 hline).unique (hgradf y q)
  have hfx (t : ℝ) :
      HasDerivAt (fun s => f (x s)) (inner ℝ (gradf (x t)) (v t)) t := by
    simpa only [hfd] using
      ((hC1.differentiable (by norm_num) (x t)).hasFDerivAt.comp_hasDerivAt t (hderiv t).1)
  have ha (t : ℝ) : a t + k • v t = -gradf (x t) := by
    exact eq_neg_of_add_eq_zero_left (hODE t)
  let e : ℝ → ℝ := fun t => ‖v t‖ ^ 2 / 2 + (f (x t) - f z₀)
  have he0 (t : ℝ) : 0 ≤ e t :=
    add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (sub_nonneg.mpr (hz₀ _))
  have heD (t : ℝ) : HasDerivAt e (-k * ‖v t‖ ^ 2) t := by
    have hd := (((hderiv t).2.norm_sq).div_const (2 : ℝ)).add ((hfx t).sub_const (f z₀))
    convert hd using 1
    have hav : a t = -gradf (x t) - k • v t := eq_sub_of_add_eq (ha t)
    rw [hav, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_comm (gradf (x t)) (v t), real_inner_self_eq_norm_sq]
    ring
  have heAnti : Antitone e := by
    apply antitone_of_deriv_nonpos (fun t => (heD t).differentiableAt)
    intro t
    rw [(heD t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _)
  let w : H → ℝ → H := fun z t => v t + k • (x t - z)
  let F : H → ℝ → ℝ := fun z t => ‖w z t‖ ^ 2 / (2 * k) + (f (x t) - f z) / k
  have hF0 (z : H) (hz : z ∈ S) (t : ℝ) : 0 ≤ F z t :=
    add_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (div_nonneg (sub_nonneg.mpr (hz _)) hk.le)
  have hFD (z : H) (t : ℝ) :
      HasDerivAt (F z) (-inner ℝ (x t - z) (gradf (x t))) t := by
    have hw : HasDerivAt (w z) (-gradf (x t)) t := by
      simpa only [ha] using ((hderiv t).2.add (((hderiv t).1.sub_const z).const_smul k))
    have hd := (hw.norm_sq.div_const (2 * k)).add (((hfx t).sub_const (f z)).div_const k)
    convert hd using 1
    simp only [w, inner_add_left, inner_neg_right, real_inner_smul_left]
    rw [real_inner_comm (gradf (x t)) (v t)]
    field_simp [hk.ne']
    <;> ring
  have hFineq (z : H) (hz : z ∈ S) (t : ℝ) :
      -inner ℝ (x t - z) (gradf (x t)) ≤ -(f (x t) - f z) := by
    have hs := hsupp (x t) z
    rw [← neg_sub (x t) z, inner_neg_right, real_inner_comm (x t - z) (gradf (x t))] at hs
    linarith
  have hFanti (z : H) (hz : z ∈ S) : Antitone (F z) := by
    apply antitone_of_deriv_nonpos (fun t => (hFD z t).differentiableAt)
    intro t
    rw [(hFD z t).deriv]
    exact (hFineq z hz t).trans (neg_nonpos.mpr (sub_nonneg.mpr (hz _)))
  let eLim := sInf (Set.range e)
  have helb : BddBelow (Set.range e) := ⟨0, by rintro _ ⟨t, rfl⟩; exact he0 t⟩
  have hel0 : 0 ≤ eLim := le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact he0 t)
  have hel (t : ℝ) : eLim ≤ e t := csInf_le helb (Set.mem_range_self t)
  let J : ℝ → ℝ := fun t => F z₀ t + e t / (2 * k)
  have hJ (t : ℝ) : HasDerivAt J
      (-inner ℝ (x t - z₀) (gradf (x t)) - ‖v t‖ ^ 2 / 2) t := by
    convert (hFD z₀ t).add ((heD t).div_const (2 * k)) using 1
    field_simp [hk.ne']
    <;> ring
  have hJe : Antitone (fun t => J t + eLim * t) := by
    have hd (t : ℝ) := (hJ t).add ((hasDerivAt_id t).const_mul eLim)
    apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
    intro t
    rw [(hd t).deriv]
    have hi := hFineq z₀ hz₀ t
    have hl := hel t
    dsimp [e] at hl
    linarith
  have helzero : eLim = 0 := by
    by_contra hn
    have hp : 0 < eLim := lt_of_le_of_ne hel0 (Ne.symm hn)
    let T := (J 0 + 1) / eLim
    have hJ0 (t : ℝ) : 0 ≤ J t :=
      add_nonneg (hF0 z₀ hz₀ t) (div_nonneg (he0 t) (by positivity))
    have hT : 0 ≤ T := div_nonneg (by linarith [hJ0 0]) hel0
    have hi := hJe hT
    have heq : eLim * T = J 0 + 1 := by
      dsimp [T]
      field_simp [hp.ne']
    change J T + eLim * T ≤ J 0 + eLim * 0 at hi
    rw [heq, mul_zero, add_zero] at hi
    linarith [hJ0 T]
  have heLim : Tendsto e atTop (nhds 0) := by
    rw [← helzero]
    simpa only [eLim, iInf_subtype'] using tendsto_atTop_ciInf heAnti helb
  have hgapLim : Tendsto (fun t => f (x t) - f z₀) atTop (nhds 0) :=
    squeeze_zero (fun t => sub_nonneg.mpr (hz₀ _))
      (fun t => le_add_of_nonneg_left (div_nonneg (sq_nonneg ‖v t‖) (by norm_num))) heLim
  have hfLim : Tendsto (fun t => f (x t)) atTop (nhds (f z₀)) := by
    simpa only [sub_add_cancel, zero_add] using hgapLim.add_const (f z₀)
  have hv0 : Tendsto v atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hs : Tendsto (fun t => ‖v t‖ ^ 2) atTop (nhds 0) := by
      apply squeeze_zero (fun _ => sq_nonneg _) (fun t => ?_)
        (by simpa using heLim.const_mul (2 : ℝ))
      dsimp [e]
      linarith [hz₀ (x t)]
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hs
  have hdist (z : H) (hz : z ∈ S) :
      ∃ l, Tendsto (fun t => ‖x t - z‖) atTop (nhds l) := by
    let L := sInf (Set.range (F z))
    have hLb : BddBelow (Set.range (F z)) :=
      ⟨0, by rintro _ ⟨t, rfl⟩; exact hF0 z hz t⟩
    have hFL : Tendsto (F z) atTop (nhds L) := by
      simpa only [L, iInf_subtype'] using tendsto_atTop_ciInf (hFanti z hz) hLb
    have hval : f z₀ = f z := le_antisymm (hz₀ z) (hz z₀)
    have hWsq : Tendsto (fun t => ‖w z t‖ ^ 2) atTop (nhds (2 * k * L)) := by
      have hh := (hFL.sub (hgapLim.div_const k)).const_mul (2 * k)
      rw [zero_div, sub_zero] at hh
      refine hh.congr' (Eventually.of_forall fun t => ?_)
      dsimp [F, Function.comp_def]
      rw [hval]
      field_simp [hk.ne']
      ring
    have hW : Tendsto (fun t => ‖w z t‖) atTop (nhds (Real.sqrt (2 * k * L))) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto _).comp hWsq
    have hdiff : Tendsto (fun t => ‖k • (x t - z)‖ - ‖w z t‖) atTop (nhds 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hv := tendsto_zero_iff_norm_tendsto_zero.mp hv0
      apply squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hv
      rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show k • (x t - z) - w z t = -v t by simp [w], norm_neg]
    have hout : Tendsto (fun t => ‖k • (x t - z)‖) atTop (nhds (Real.sqrt (2 * k * L))) := by
      simpa only [sub_add_cancel, zero_add] using hdiff.add hW
    refine ⟨Real.sqrt (2 * k * L) / k, ?_⟩
    simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hk, hk.ne'] using hout.div_const k
  have hcluster (z : H) (hz : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∀ M : H →L[ℝ] ℝ, Tendsto (fun n => M (x (t n))) atTop (nhds (M z))) :
      z ∈ S := by
    obtain ⟨t, ht, hweak⟩ := hz
    have hg := (hweak (innerSL ℝ (gradf z))).sub (tendsto_const_nhds (x := inner ℝ (gradf z) z))
    have hh : Tendsto (fun n => f z + inner ℝ (gradf z) (x (t n) - z)) atTop (nhds (f z)) := by
      simpa only [innerSL_apply_apply, inner_sub_right, sub_self, add_zero] using hg.const_add (f z)
    have hmin : f z ≤ f z₀ :=
      le_of_tendsto_of_tendsto' hh (hfLim.comp ht) (fun n => hsupp z (x (t n)))
    exact fun y => hmin.trans (hz₀ y)
  obtain ⟨xLimit, hxLimit, hweak⟩ := opial_lemma_continuous_weak x S ⟨z₀, hz₀⟩ hdist hcluster
  refine ⟨xLimit, hxLimit, fun y => ?_⟩
  simpa only [innerSL_apply_apply, real_inner_comm y] using hweak (innerSL ℝ y)

/-- Quartic damping and a flat convex objective admit a nonconvergent real trajectory. -/
theorem nonlinear_damping_nonconvergent_trajectory :
    ∃ (f φ x v a : ℝ → ℝ), ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 2 f ∧
      (∃ z, ∀ y, f z ≤ f y) ∧ IsDampingPotential φ ∧
      (∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
        HasDerivWithinAt v (a t) (Set.Ici 0) t ∧
        DifferentiableAt ℝ φ (v t) ∧
        a t + deriv φ (v t) + deriv f (x t) = 0) ∧
      ¬ ∃ z, Tendsto x atTop (nhds z) := by
  let φ : ℝ → ℝ := fun u => u ^ 4 / 4
  let x : ℝ → ℝ := fun t => Real.sqrt (2 * t + 1)
  let v : ℝ → ℝ := fun t => (x t)⁻¹
  let a : ℝ → ℝ := fun t => -(v t ^ 3)
  have hφD (u : ℝ) : HasDerivAt φ (u ^ 3) u := by
    convert ((hasDerivAt_id u).pow 4).div_const (4 : ℝ) using 1
    simp only [id_eq]
    ring
  have hφcont : Continuous φ := continuous_iff_continuousAt.mpr fun u => (hφD u).continuousAt
  have hφconv : ConvexOn ℝ Set.univ φ := by
    apply MonotoneOn.convexOn_of_deriv (convex_univ) hφcont.continuousOn
    · exact fun u _ => (hφD u).differentiableAt.differentiableWithinAt
    · intro u _ w _ huw
      rw [(hφD u).deriv, (hφD w).deriv]
      exact (show Odd (3 : ℕ) by decide).strictMono_pow.monotone huw
  have hsupp (u y : ℝ) : u ^ 3 * (y - u) + φ u ≤ φ y := by
    dsimp [φ]
    have h : 0 ≤ (y - u) ^ 2 * ((y + u) ^ 2 + 2 * u ^ 2) := by positivity
    nlinarith only [h]
  have hinner (u w : ℝ) : inner ℝ u w = w * u := by
    calc
      _ = inner ℝ (u • (1 : ℝ)) (w • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = _ := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        simp [mul_comm]
  have hSub (u : ℝ) : u ^ 3 ∈ ERealFunction.subdifferential (fun y => (φ y : EReal)) u := by
    rw [ERealFunction.mem_subdifferential_iff]
    intro y
    change (inner ℝ (y - u) (u ^ 3) : EReal) + (φ u : EReal) ≤ (φ y : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hinner]
    exact hsupp u y
  have hDamp : IsDampingPotential φ := by
    refine ⟨hφcont, hφconv, fun u => by dsimp [φ]; positivity, by norm_num [φ], ?_⟩
    intro R hR
    refine ⟨R ^ 3, fun u hu => ⟨u ^ 3, hSub u, ?_, ?_⟩⟩
    · intro w hw
      rw [ERealFunction.mem_subdifferential_iff] at hw
      have hmin : IsLocalMin (fun y : ℝ => φ y - w * y) u := by
        apply (isMinOn_univ_iff.mpr (fun y => ?_)).isLocalMin (by simp)
        have h := hw y
        change (inner ℝ (y - u) w : EReal) + (φ u : EReal) ≤ (φ y : EReal) at h
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, hinner] at h
        linarith only [h]
      have hd := (hφD u).sub ((hasDerivAt_id u).const_mul w)
      have he := hmin.hasDerivAt_eq_zero hd
      rw [show u ^ 3 = w by simpa using sub_eq_zero.mp he]
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu 3
  refine ⟨0, φ, x, v, a, ?_, by simpa using (contDiff_const (c := (0 : ℝ))), ?_, hDamp, ?_, ?_⟩
  · simpa using (convexOn_const (c := (0 : ℝ)) (convex_univ : Convex ℝ (Set.univ : Set ℝ)))
  · exact ⟨0, fun _ => le_rfl⟩
  · intro t ht
    have hpos : 0 < 2 * t + 1 := by linarith
    have hxpos : 0 < x t := Real.sqrt_pos.2 hpos
    have harg : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 t := by
      simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).add_const 1)
    have hx : HasDerivAt x (v t) t := by
      convert (Real.hasDerivAt_sqrt hpos.ne').comp t harg using 1
      dsimp [v, x]
      field_simp
    have hv : HasDerivAt v (a t) t := by
      convert hx.inv (ne_of_gt hxpos) using 1
      dsimp [v, a]
      field_simp
    exact ⟨hx.hasDerivWithinAt, hv.hasDerivWithinAt, (hφD (v t)).differentiableAt, by
      simp [a, (hφD (v t)).deriv]⟩
  · rintro ⟨z, hz⟩
    have harg : Tendsto (fun t : ℝ => 2 * t + 1) atTop atTop := by
      refine tendsto_atTop.2 (fun B => ?_)
      filter_upwards [eventually_ge_atTop (max B 0)] with t ht
      linarith [le_max_left B 0, le_max_right B 0]
    have hx : Tendsto x atTop atTop := Real.tendsto_sqrt_atTop.comp harg
    have hl : ∀ᶠ t in atTop, x t < z + 1 := hz.eventually (gt_mem_nhds (by linarith))
    have hu : ∀ᶠ t in atTop, z + 1 ≤ x t := hx.eventually (eventually_ge_atTop _)
    obtain ⟨t, ht₁, ht₂⟩ := (hl.and hu).exists
    exact (not_lt_of_ge ht₂) ht₁
