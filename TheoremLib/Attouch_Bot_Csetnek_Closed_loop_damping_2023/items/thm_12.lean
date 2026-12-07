import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_11
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_6
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_thm_8

set_option maxHeartbeats 1400000

private theorem adige_vgh_exponential_convergence_aux {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (x v a : ℝ → H) (gradf gradφ : H → H) (hessf : H → H → H) (xbar : H)
    (β γ α ε r p : ℝ) (hC2f : ContDiff ℝ 2 f)
    (hstrong : StrongConvexOn (Set.univ : Set H) γ f)
    (hmin : ∀ y, f xbar ≤ f y)
    (hgrad_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L : NNReal,
      LipschitzOnWith L gradf C)
    (hC1φ : ContDiff ℝ 1 φ) (hdamping : IsDampingPotential φ)
    (hgradφ_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L : NNReal,
      LipschitzOnWith L gradφ C)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q)) (inner ℝ (gradφ u) q) 0)
    (hhessf : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (hlocal : ∀ u, ‖u‖ ≤ ε → α * ‖u‖ ^ 2 ≤ inner ℝ (gradφ u) u)
    (hglobal : ∀ u, r * ‖u‖ ^ p ≤ φ u) (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α) (hε : 0 < ε) (hr : 0 < r) (hp : 1 ≤ p)
    (hODE : ∀ t, 0 ≤ t →
      a t + gradφ (v t + β • gradf (x t)) + β • hessf (x t) (v t) + gradf (x t) = 0)
    (hderiv : ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ t, 0 ≤ t →
      f (x t) - f xbar ≤ C * Real.exp (-rate * t) ∧ ‖x t - xbar‖ ≤ C * Real.exp (-rate * t) ∧
      ‖v t + β • gradf (x t)‖ ≤ C * Real.exp (-rate * t) ∧ ‖v t‖ ≤ C * Real.exp (-rate * t) ∧
      ‖gradf (x t)‖ ≤ C * Real.exp (-rate * t) := by
  have hgrad_eq_fderiv_apply : ∀ z q, fderiv ℝ f z q = inner ℝ (gradf z) q := by
    intro z q
    have hf : HasFDerivAt f (fderiv ℝ f z) z :=
      (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (fderiv ℝ f z q) 0 := by
      have hpath : HasDerivAt (fun s : ℝ ↦ z + s • q) q 0 := by
        convert AffineMap.hasDerivAt_lineMap (a := z) (b := z + q) (x := (0 : ℝ)) using 1 <;>
          try simp
        funext s
        rw [AffineMap.lineMap_apply_module']
        simp
        abel
      simpa using HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hf hpath (by simp)
    exact hline.unique (hgradf z q)
  have hgrad_chain : ∀ t, HasDerivAt (fun s ↦ gradf (x s))
      (hessf (x t) (v t)) t := by
    have hgrad_eq : gradf = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
      funext z
      apply (InnerProductSpace.toDual ℝ H).injective
      ext q
      simpa [InnerProductSpace.toDual_apply_apply] using
        (hgrad_eq_fderiv_apply z q).symm
    have hgrad_diff : Differentiable ℝ gradf := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
        ((hC2f.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
    intro t
    have hcomp : HasDerivAt (fun s ↦ gradf (x s))
        (fderiv ℝ gradf (x t) (v t)) t := by
      simpa using hgrad_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hderiv t).1
    simpa [hhessf] using hcomp
  have gradphi_support_local : ∀ u z : H,
      inner ℝ (gradφ u) (z - u) ≤ φ z - φ u := by
    intro u z
    let g : ℝ → ℝ := fun s => φ (u + s • (z - u))
    have hgconv : ConvexOn ℝ Set.univ g := by
      convert hdamping.2.1.comp_affineMap (AffineMap.lineMap u z) using 1
      ext s
      simp [g, AffineMap.lineMap_apply, add_comm]
    have hgderiv : HasDerivAt g (inner ℝ (gradφ u) (z - u)) 0 := by
      simpa only [g, zero_smul, add_zero] using hgradφ u (z - u)
    have hslope := hgconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
      zero_lt_one hgderiv
    have hline : inner ℝ (gradφ u) (z - u) ≤ φ z - φ u := by
      have hline' : inner ℝ (gradφ u) (z - u) ≤ φ (u + (z - u)) - φ u := by
        convert hslope using 1 <;> simp [g, slope]
      rw [show u + (z - u) = z by module] at hline'
      exact hline'
    exact hline
  have gradphi_mem_subdifferential_local : ∀ u : H,
      gradφ u ∈ ERealFunction.subdifferential (fun z => (φ z : EReal)) u := by
    intro u
    rw [ERealFunction.mem_subdifferential_iff]
    intro z
    have hreal : inner ℝ (z - u) (gradφ u) + φ u ≤ φ z := by
      rw [real_inner_comm]
      linarith [gradphi_support_local u z]
    simpa [EReal.coe_add] using (EReal.coe_le_coe_iff.mpr hreal)
  let ξ : ℝ → H := fun t => v t + β • gradf (x t)
  have hfirst (t : ℝ) (ht : 0 ≤ t) : ∃ udot w, HasDerivAt ξ udot t ∧
      w ∈ ERealFunction.subdifferential (fun z => (φ z : EReal)) (ξ t) ∧
      udot + w + gradf (x t) = 0 := by
    refine ⟨a t + β • hessf (x t) (v t), gradφ (ξ t), ?_,
      gradphi_mem_subdifferential_local (ξ t), ?_⟩
    · exact (hderiv t).2.add ((hgrad_chain t).const_smul β)
    · simpa [ξ, add_assoc, add_left_comm, add_comm] using hODE t ht
  have hξdef : ∀ t, ξ t = v t + β • gradf (x t) := fun _ => rfl
  have henergy_deriv : ∀ t, 0 ≤ t →
      deriv (fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2 + f (x s)) t +
        φ (ξ t) + β * ‖gradf (x t)‖ ^ 2 ≤ 0 := by
    intro t ht
    rcases hfirst t ht with ⟨udot, w, hξ, hw, hsum⟩
    have hφw : φ (ξ t) ≤ inner ℝ w (ξ t) := by
      have hsub := hw 0
      change (inner ℝ (0 - ξ t) w : EReal) + (φ (ξ t) : EReal) ≤ (φ 0 : EReal) at hsub
      rw [hdamping.2.2.2.1] at hsub
      have hsub' : (φ (ξ t) : EReal) ≤ (inner ℝ w (ξ t) : EReal) := by
        have hsub'' : ((-inner ℝ w (ξ t) + φ (ξ t) : ℝ) : EReal) ≤ (0 : EReal) := by
          simpa [real_inner_comm, EReal.coe_neg, EReal.coe_add] using hsub
        have hsub''' : -inner ℝ w (ξ t) + φ (ξ t) ≤ 0 :=
          EReal.coe_le_coe_iff.mp hsub''
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      exact EReal.coe_le_coe_iff.mp hsub'
    have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2)
        (inner ℝ (ξ t) udot) t := by
      convert (hξ.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
    have hf : HasDerivAt (fun s ↦ f (x s)) (inner ℝ (gradf (x t)) (v t)) t := by
      have hF : HasFDerivAt f (fderiv ℝ f (x t)) (x t) :=
        (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
      have hfd := hF.comp_hasDerivAt t (hderiv t).1
      simpa [hgrad_eq_fderiv_apply] using hfd
    have hE := hkin.add hf
    change deriv ((fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2) + fun s ↦ f (x s)) t +
      φ (ξ t) + β * ‖gradf (x t)‖ ^ 2 ≤ 0
    rw [hE.deriv]
    have hsum' : udot = -w - gradf (x t) := by
      calc
        udot = udot + w + gradf (x t) - w - gradf (x t) := by abel
        _ = -w - gradf (x t) := by rw [hsum]; simp
    rw [hsum']
    calc
      inner ℝ (ξ t) (-w - gradf (x t)) + inner ℝ (gradf (x t)) (v t) +
          φ (ξ t) + β * ‖gradf (x t)‖ ^ 2 ≤
        inner ℝ (ξ t) (-w - gradf (x t)) + inner ℝ (gradf (x t)) (v t) +
          inner ℝ w (ξ t) + β * ‖gradf (x t)‖ ^ 2 := by
        convert
          add_le_add_left (add_le_add_right hφw (β * ‖gradf (x t)‖ ^ 2))
            (inner ℝ (ξ t) (-w - gradf (x t)) + inner ℝ (gradf (x t)) (v t)) using 1 <;>
          ring
      _ = 0 := by
        rw [hξdef]
        simp [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
          inner_smul_right, real_inner_comm]
        ring
  have henergy_interval : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ((1 / 2 : ℝ) * ‖ξ t‖ ^ 2 + f (x t)) +
          ∫ u in Set.Ioc s t, (φ (ξ u) + β * ‖gradf (x u)‖ ^ 2) ≤
        (1 / 2 : ℝ) * ‖ξ s‖ ^ 2 + f (x s) := by
    intro s t hs hst
    let E : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖ξ u‖ ^ 2 + f (x u)
    let D : ℝ → ℝ := fun u ↦ φ (ξ u) + β * ‖gradf (x u)‖ ^ 2
    have hEderiv : ∀ u, 0 ≤ u → deriv E u + D u ≤ 0 := by
      simpa only [E, D, add_assoc] using henergy_deriv
    have hξcont : Continuous ξ := by
      rw [continuous_iff_continuousAt]
      intro u
      exact (hderiv u).2.continuousAt.add ((hgrad_chain u).continuousAt.const_smul β)
    have hxcont : Continuous x := by
      rw [continuous_iff_continuousAt]
      intro u
      exact ((hderiv u).1).continuousAt
    have hgrad_eq : gradf = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
      funext z
      apply (InnerProductSpace.toDual ℝ H).injective
      ext q
      simpa [InnerProductSpace.toDual_apply_apply] using
        (hgrad_eq_fderiv_apply z q).symm
    have hgradcont : Continuous gradf := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp
        (hC2f.fderiv_right (m := 1) (by norm_num)).continuous
    have hDcont : Continuous D := by
      exact (hdamping.1.comp hξcont).add (((hgradcont.comp hxcont).norm.pow 2).const_mul β)
    have hEderivAt : ∀ u, HasDerivAt E (deriv E u) u := by
      intro u
      have hξ : HasDerivAt ξ (a u + β • hessf (x u) (v u)) u :=
        (hderiv u).2.add ((hgrad_chain u).const_smul β)
      let udot := a u + β • hessf (x u) (v u)
      have hkin : HasDerivAt (fun q ↦ (1 / 2 : ℝ) * ‖ξ q‖ ^ 2)
          (inner ℝ (ξ u) udot) u := by
        convert (hξ.norm_sq.const_mul (1 / 2 : ℝ)) using 1 <;> ring
      have hf : HasDerivAt (fun q ↦ f (x q)) (inner ℝ (gradf (x u)) (v u)) u := by
        have hF : HasFDerivAt f (fderiv ℝ f (x u)) (x u) :=
          (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
        simpa [hgrad_eq_fderiv_apply] using hF.comp_hasDerivAt u (hderiv u).1
      have hsum := hkin.add hf
      have hsum_deriv : deriv E u = inner ℝ (ξ u) udot + inner ℝ (gradf (x u)) (v u) := by
        simpa [E] using hsum.deriv
      rw [hsum_deriv]
      change HasDerivAt ((fun q ↦ (1 / 2 : ℝ) * ‖ξ q‖ ^ 2) + fun q ↦ f (x q)) _ u
      exact hsum
    let A : ℝ → ℝ := fun u ↦ ∫ q in 0..u, D q
    have hAderiv : ∀ u, HasDerivAt A (D u) u := by
      intro u
      simpa [A] using (hDcont.integral_hasStrictDerivAt 0 u).hasDerivAt
    have hFderiv : ∀ u, HasDerivAt (fun q ↦ E q + A q) (deriv E u + D u) u := by
      intro u
      exact (hEderivAt u).add (hAderiv u)
    have hFanti : AntitoneOn (fun q ↦ E q + A q) (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun u _ ↦ (hFderiv u).continuousAt.continuousWithinAt)
      · exact fun u _ ↦ (hFderiv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hFderiv u).deriv]
        exact hEderiv u (interior_subset hu)
    have hDInt : IntervalIntegrable D MeasureTheory.volume s t := hDcont.intervalIntegrable s t
    have hint : A s + ∫ u in s..t, D u = A t := by
      simpa [A] using intervalIntegral.integral_add_adjacent_intervals
        (hDcont.intervalIntegrable 0 s) hDInt
    have hle := hFanti hs (hs.trans hst) hst
    rw [← intervalIntegral.integral_of_le hst]
    dsimp [E, D] at hle ⊢
    linarith
  have hgradf_hasFDerivAt : ∀ z : H, HasFDerivAt f (innerSL ℝ (gradf z)) z := by
    intro z
    have hf : HasFDerivAt f (fderiv ℝ f z) z :=
      (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    apply hf.congr_fderiv
    ext q
    simpa [innerSL_apply_apply] using (hgrad_eq_fderiv_apply z q)
  have hstrong_shift : ConvexOn ℝ Set.univ
      (fun y : H ↦ f y - γ / 2 * ‖y‖ ^ 2) :=
    strongConvexOn_iff_convex.mp hstrong
  have strong_convex_support_local : ∀ z w : H,
      f w - f z ≥ inner ℝ (gradf z) (w - z) + (γ / 2) * ‖w - z‖ ^ 2 := by
    intro z w
    let L : ℝ → H := AffineMap.lineMap z w
    have hline : ConvexOn ℝ Set.univ
        (fun q : ℝ ↦ f (L q) - γ / 2 * ‖L q‖ ^ 2) := by
      simpa only [L, Function.comp_apply, Set.preimage_univ] using
        hstrong_shift.comp_affineMap (AffineMap.lineMap z w)
    have hL : HasDerivAt L (w - z) 0 := by
      convert (hasDerivAt_const (x := (0 : ℝ)) z).add
        ((hasDerivAt_id 0).smul_const (w - z)) using 1
      · ext q
        simp [L, AffineMap.lineMap_apply_module']
        module
      · simp
    have hf : HasDerivAt (fun q : ℝ ↦ f (L q))
        (inner ℝ (gradf z) (w - z)) 0 := by
      have hgz : HasFDerivAt f (innerSL ℝ (gradf z)) (L 0) := by
        simpa [L, AffineMap.lineMap_apply_module'] using hgradf_hasFDerivAt z
      simpa [L, AffineMap.lineMap_apply_module', innerSL_apply_apply] using
        hgz.comp_hasDerivAt 0 hL
    have hq : HasDerivAt (fun q : ℝ ↦ γ / 2 * ‖L q‖ ^ 2)
        (γ * inner ℝ z (w - z)) 0 := by
      convert (hL.norm_sq.const_mul (γ / 2 : ℝ)) using 1
      · simp [L, AffineMap.lineMap_apply_module']
        ring
    have hderiv : HasDerivAt (fun q : ℝ ↦ f (L q) - γ / 2 * ‖L q‖ ^ 2)
        (inner ℝ (gradf z) (w - z) - γ * inner ℝ z (w - z)) 0 := by
      convert hf.sub hq using 1
    have hslope := hline.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
      zero_lt_one hderiv
    have hslope' : inner ℝ (gradf z) (w - z) - γ * inner ℝ z (w - z) ≤
        (f w - γ / 2 * ‖w‖ ^ 2) - (f z - γ / 2 * ‖z‖ ^ 2) := by
      simpa [slope, L, AffineMap.lineMap_apply_module', sub_ne_zero.mpr zero_ne_one,
        div_eq_mul_inv] using hslope
    rw [inner_sub_right, inner_sub_right,
      show inner ℝ z w = inner ℝ w z by exact real_inner_comm _ _,
      real_inner_self_eq_norm_sq] at hslope'
    rw [inner_sub_right, norm_sub_sq_real]
    nlinarith
  have gradf_xbar_eq_zero_local : gradf xbar = 0 := by
    have hinner : ∀ q : H, inner ℝ (gradf xbar) q = 0 := by
      intro q
      let g : ℝ → ℝ := fun s ↦ f (xbar + s • q)
      have hgmin : IsMinOn g Set.univ 0 := by
        apply isMinOn_univ_iff.mpr
        intro s
        simpa [g] using hmin (xbar + s • q)
      have hgderiv : HasDerivAt g (inner ℝ (gradf xbar) q) 0 := by
        simpa [g] using hgradf xbar q
      exact hgmin.isLocalMin Filter.univ_mem |>.hasDerivAt_eq_zero hgderiv
    have hnorm : ‖gradf xbar‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hinner (gradf xbar)
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hnorm)
  have hgap : ∀ t : ℝ, 0 ≤ f (x t) - f xbar := by
    intro t
    linarith [hmin (x t)]
  have hgap_xsq : ∀ t : ℝ, (γ / 2) * ‖x t - xbar‖ ^ 2 ≤ f (x t) - f xbar := by
    intro t
    have hs := strong_convex_support_local xbar (x t)
    rw [gradf_xbar_eq_zero_local] at hs
    simp only [inner_zero_left, zero_add] at hs
    linarith
  let E0 : ℝ := (1 / 2 : ℝ) * ‖ξ 0‖ ^ 2 + f (x 0) - f xbar
  have henergy_bound : ∀ t : ℝ, 0 ≤ t →
      (1 / 2 : ℝ) * ‖ξ t‖ ^ 2 + (f (x t) - f xbar) ≤ E0 := by
    intro t ht
    have hE := henergy_interval (s := 0) (t := t) le_rfl ht
    have hDnonneg : 0 ≤ ∫ u in Set.Ioc (0 : ℝ) t,
        (φ (ξ u) + β * ‖gradf (x u)‖ ^ 2) := by
      apply MeasureTheory.integral_nonneg
      intro u
      exact add_nonneg (hdamping.2.2.1 _) (mul_nonneg hβ.le (sq_nonneg _))
    dsimp [E0]
    linarith
  have hE0_nonneg : 0 ≤ E0 := by
    have hE := henergy_bound 0 le_rfl
    have hg := hgap 0
    nlinarith [sq_nonneg ‖ξ 0‖]
  have hxi_sq_bound : ∀ t : ℝ, 0 ≤ t → (1 / 2 : ℝ) * ‖ξ t‖ ^ 2 ≤ E0 := by
    intro t ht
    have hE := henergy_bound t ht
    nlinarith [hgap t]
  have hx_sq_bound : ∀ t : ℝ, 0 ≤ t → (γ / 2) * ‖x t - xbar‖ ^ 2 ≤ E0 := by
    intro t ht
    exact le_trans (hgap_xsq t) (by
      have hE := henergy_bound t ht
      nlinarith [sq_nonneg ‖ξ t‖])
  have hxi_norm_bound : ∀ t : ℝ, 0 ≤ t → ‖ξ t‖ ≤ Real.sqrt (2 * E0) := by
    intro t ht
    apply Real.le_sqrt_of_sq_le
    have hsq := hxi_sq_bound t ht
    nlinarith
  have hx_norm_bound : ∀ t : ℝ, 0 ≤ t →
      ‖x t - xbar‖ ≤ Real.sqrt (2 * E0 / γ) := by
    intro t ht
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hγ).2
    have hsq := hx_sq_bound t ht
    nlinarith
  have hxi_Ici_bounded : Bornology.IsBounded (ξ '' Set.Ici (0 : ℝ)) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * Real.sqrt (2 * E0), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    calc
      dist (ξ s) (ξ t) = ‖ξ s - ξ t‖ := dist_eq_norm _ _
      _ ≤ ‖ξ s‖ + ‖ξ t‖ := by
        simpa only [sub_eq_add_neg, norm_neg] using norm_add_le (ξ s) (-ξ t)
      _ ≤ 2 * Real.sqrt (2 * E0) := by
        nlinarith [hxi_norm_bound s hs, hxi_norm_bound t ht]
  have hx_Ici_bounded : Bornology.IsBounded (x '' Set.Ici (0 : ℝ)) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * Real.sqrt (2 * E0 / γ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    calc
      dist (x s) (x t) = ‖x s - x t‖ := dist_eq_norm _ _
      _ ≤ ‖x s - xbar‖ + ‖x t - xbar‖ := by
        rw [← sub_add_sub_cancel (x s) xbar (x t)]
        simpa only [norm_sub_rev] using norm_add_le (x s - xbar) (xbar - x t)
      _ ≤ 2 * Real.sqrt (2 * E0 / γ) := by
        nlinarith [hx_norm_bound s hs, hx_norm_bound t ht]
  have hxi_deriv : ∀ t : ℝ, HasDerivAt ξ
      (a t + β • hessf (x t) (v t)) t := by
    intro t
    simpa [ξ, add_assoc] using
      (hderiv t).2.add ((hgrad_chain t).const_smul β)
  have hxi_velocity_eq : ∀ t : ℝ, 0 ≤ t → a t + β • hessf (x t) (v t) =
      -gradφ (ξ t) - gradf (x t) := by
    intro t ht
    rw [hξdef]
    calc
      a t + β • hessf (x t) (v t) =
          (a t + gradφ (v t + β • gradf (x t)) +
            β • hessf (x t) (v t) + gradf (x t)) -
            gradφ (v t + β • gradf (x t)) - gradf (x t) := by abel
      _ = -gradφ (v t + β • gradf (x t)) - gradf (x t) := by rw [hODE t ht]; simp
  have hxi_ode : ∀ t : ℝ, 0 ≤ t → deriv ξ t = -gradφ (ξ t) - gradf (x t) := by
    intro t ht
    rw [← hxi_velocity_eq t ht]
    exact (hxi_deriv t).deriv
  have gradphi_zero_local : gradφ 0 = 0 := by
    have hinner : ∀ q : H, inner ℝ (gradφ 0) q = 0 := by
      intro q
      have hmin : IsMinOn (fun s : ℝ ↦ φ (s • q)) Set.univ 0 :=
        isMinOn_univ_iff.mpr fun s ↦ by
          simpa [hdamping.2.2.2.1] using hdamping.2.2.1 (s • q)
      apply hmin.isLocalMin Filter.univ_mem |>.hasDerivAt_eq_zero
      simpa using hgradφ 0 q
    have hnorm : ‖gradφ 0‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hinner (gradφ 0)
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hnorm)
  let Rxi : ℝ := Real.sqrt (2 * E0)
  let Rx : ℝ := Real.sqrt (2 * E0 / γ)
  have hRxi : 0 ≤ Rxi := by simp [Rxi]
  have hRx : 0 ≤ Rx := by simp [Rx]
  let Cxi : Set H := Metric.closedBall (0 : H) Rxi
  let Cx : Set H := Metric.closedBall xbar Rx
  have hCxi : Bornology.IsBounded Cxi := by
    simpa [Cxi] using
      (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : H) Rxi))
  have hCx : Bornology.IsBounded Cx := by
    simpa [Cx] using
      (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall xbar Rx))
  obtain ⟨Lphi, hLphi⟩ := hgradφ_lipschitz Cxi hCxi
  obtain ⟨Lf, hLf⟩ := hgrad_lipschitz Cx hCx
  have hgradphi_norm : ∀ t : ℝ, 0 ≤ t → ‖gradφ (ξ t)‖ ≤ (Lphi : ℝ) * ‖ξ t‖ := by
    intro t ht
    have hxit : ξ t ∈ Cxi := by
      simpa [Cxi, Rxi, dist_zero_right] using hxi_norm_bound t ht
    have hzero : (0 : H) ∈ Cxi := by
      simp [Cxi, Rxi]
    have hdist := hLphi.dist_le_mul (ξ t) hxit 0 hzero
    rw [gradphi_zero_local] at hdist
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  have hgradf_norm : ∀ t : ℝ, 0 ≤ t → ‖gradf (x t)‖ ≤ (Lf : ℝ) * ‖x t - xbar‖ := by
    intro t ht
    have hxt : x t ∈ Cx := by
      simpa [Cx, Rx, dist_eq_norm] using hx_norm_bound t ht
    have hxbar : xbar ∈ Cx := by simpa [Cx] using hRx
    have hdist := hLf.dist_le_mul (x t) hxt xbar hxbar
    rw [gradf_xbar_eq_zero_local] at hdist
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  let K : ℝ := (Lphi : ℝ) * Rxi + (Lf : ℝ) * Rx
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hxi_deriv_bound : ∀ t : ℝ, 0 ≤ t → ‖deriv ξ t‖ ≤ K := by
    intro t ht
    rw [hxi_ode t ht]
    calc
      ‖-gradφ (ξ t) - gradf (x t)‖ ≤ ‖gradφ (ξ t)‖ + ‖gradf (x t)‖ := by
        simpa only [norm_neg] using norm_sub_le (-gradφ (ξ t)) (gradf (x t))
      _ ≤ (Lphi : ℝ) * ‖ξ t‖ + (Lf : ℝ) * ‖x t - xbar‖ := by
        gcongr
        · exact hgradphi_norm t ht
        · exact hgradf_norm t ht
      _ ≤ K := by
        dsimp [K]
        gcongr
        · exact hxi_norm_bound t ht
        · exact hx_norm_bound t ht
  let Knn : NNReal := ⟨K, hK⟩
  have hxi_lip : LipschitzOnWith Knn ξ (Set.Ici (0 : ℝ)) := by
    apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
    · intro t ht
      exact (hxi_deriv t).differentiableAt
    · intro t ht
      exact NNReal.coe_le_coe.2 (hxi_deriv_bound t ht)
  let xi0 : ℝ → H := fun t => ξ (max t 0)
  have hxi0_lip : LipschitzWith Knn xi0 := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    change dist (ξ (max s 0)) (ξ (max t 0)) ≤ (Knn : ℝ) * dist s t
    calc
      dist (ξ (max s 0)) (ξ (max t 0)) ≤ (Knn : ℝ) * dist (max s 0) (max t 0) :=
        hxi_lip.dist_le_mul _ (by simp) _ (by simp)
      _ ≤ (Knn : ℝ) * dist s t := by
        gcongr
        simpa [Real.dist_eq] using abs_max_sub_max_le_abs s t 0
  have hxi_uc : UniformContinuous (fun t : ℝ => ‖xi0 t‖) := by
    exact uniformContinuous_norm.comp hxi0_lip.uniformContinuous
  have hxi_cont : Continuous ξ := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hxi_deriv t).continuousAt
  have hgrad_cont : Continuous (fun t ↦ gradf (x t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hgrad_chain t).continuousAt
  have hphi_cont : Continuous (fun t ↦ φ (ξ t)) := hC1φ.continuous.comp hxi_cont
  have hDcont : Continuous (fun t ↦ φ (ξ t) + β * ‖gradf (x t)‖ ^ 2) :=
    hphi_cont.add ((hgrad_cont.norm.pow 2).const_mul β)
  have hphi_integrable : MeasureTheory.IntegrableOn (fun t ↦ φ (ξ t)) (Set.Ici 0) := by
    have hphiInt : ∀ n : ℕ, MeasureTheory.IntegrableOn (fun t ↦ φ (ξ t))
        (Set.Ioc 0 (n : ℝ)) := by
      intro n
      exact (hphi_cont.continuousOn.integrableOn_compact isCompact_uIcc).mono_set
        (fun y hy ↦ Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hy))
    have hbound : ∀ n : ℕ, (∫ t in 0..(n : ℝ), ‖φ (ξ t)‖) ≤ E0 := by
      intro n
      have henergy := henergy_interval (s := 0) (t := (n : ℝ)) le_rfl (by positivity)
      have hmono : (∫ t in Set.Ioc 0 (n : ℝ), φ (ξ t)) ≤
          ∫ t in Set.Ioc 0 (n : ℝ), (φ (ξ t) + β * ‖gradf (x t)‖ ^ 2) := by
        apply MeasureTheory.integral_mono_ae (hphiInt n)
          (hDcont.continuousOn.integrableOn_compact isCompact_uIcc |>.mono_set
            (fun y hy ↦ Set.Icc_subset_uIcc (Set.Ioc_subset_Icc_self hy)))
        filter_upwards with t
        linarith [mul_nonneg hβ.le (sq_nonneg ‖gradf (x t)‖)]
      have hmono' : (∫ t in 0..(n : ℝ), φ (ξ t)) ≤
          ∫ t in 0..(n : ℝ), (φ (ξ t) + β * ‖gradf (x t)‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ n),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ n)]
        exact hmono
      have habs : (fun t ↦ ‖φ (ξ t)‖) = fun t ↦ φ (ξ t) := by
        funext t
        exact abs_of_nonneg (hdamping.2.2.1 _)
      have henergy' : (1 / 2 : ℝ) * ‖ξ (n : ℝ)‖ ^ 2 + f (x (n : ℝ)) +
          ∫ t in 0..(n : ℝ), (φ (ξ t) + β * ‖gradf (x t)‖ ^ 2) ≤
            (1 / 2 : ℝ) * ‖ξ 0‖ ^ 2 + f (x 0) := by
        simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ n)] using henergy
      rw [habs]
      dsimp [E0]
      linarith only [henergy', hmono', hmin (x (n : ℝ)), sq_nonneg ‖ξ (n : ℝ)‖]
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (f := fun t ↦ φ (ξ t)) (b := fun n : ℕ ↦ (n : ℝ)) (l := Filter.atTop)
      E0 0 hphiInt ?_ ?_
    · exact tendsto_natCast_atTop_atTop
    · exact Filter.Eventually.of_forall hbound
  have hpow_integrable : MeasureTheory.IntegrableOn
      (fun t : ℝ => ‖xi0 t‖ ^ p) (Set.Ici 0) := by
    have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => (1 / r) * φ (ξ t))
        (Set.Ici 0) := hphi_integrable.const_mul (1 / r)
    refine hdom.mono' ?_ ?_
    · exact ((Real.continuous_rpow_const (by linarith [hp])).comp hxi_uc.continuous).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht
      have ht0 : max t 0 = t := max_eq_left ht
      rw [show ‖xi0 t‖ ^ p = ‖ξ t‖ ^ p by simp [xi0, ht0]]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hdiv : ‖ξ t‖ ^ p ≤ φ (ξ t) / r :=
        (le_div_iff₀ hr).2 (by simpa [mul_comm] using hglobal (ξ t))
      convert hdiv using 1 <;> field_simp
  have hxi0_tendsto : Filter.Tendsto (fun t : ℝ => ‖xi0 t‖) Filter.atTop (nhds 0) :=
    integrable_uniformly_continuous_tendsto_zero (fun t : ℝ => ‖xi0 t‖) p
      (fun _ => norm_nonneg _) hp hxi_uc hpow_integrable
  have hxi_tendsto : Filter.Tendsto (fun t : ℝ => ‖ξ t‖) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.congr' ?_ hxi0_tendsto
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simp [xi0, max_eq_left ht]
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.1 hxi_tendsto) ε hε
  let T : ℝ := max 0 T0
  have hT : 0 ≤ T := le_max_left _ _
  have hxi_tail : ∀ t : ℝ, T ≤ t → ‖ξ t‖ ≤ ε := by
    intro t ht
    have hd : dist ‖ξ t‖ 0 < ε := by
      simpa [T] using hT0 t (le_trans (le_max_right 0 T0) ht)
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hd.le
  have hgap_deriv : ∀ t : ℝ, HasDerivAt
      (fun s ↦ f (x s) - f xbar) (inner ℝ (gradf (x t)) (v t)) t := by
    intro t
    have hF : HasFDerivAt f (fderiv ℝ f (x t)) (x t) :=
      (hC2f.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have hfd := hF.comp_hasDerivAt t (hderiv t).1
    simpa [hgrad_eq_fderiv_apply] using hfd.sub_const (f xbar)
  have htail_energy_deriv : ∀ t : ℝ, T ≤ t → HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2 + (f (x s) - f xbar))
        (-inner ℝ (gradφ (ξ t)) (ξ t) - β * ‖gradf (x t)‖ ^ 2) t := by
    intro t ht
    have hkin := (hxi_deriv t).norm_sq.const_mul (1 / 2 : ℝ)
    have hsum := hkin.add (hgap_deriv t)
    rw [hxi_velocity_eq t (hT.trans ht)] at hsum
    convert hsum using 1
    rw [hξdef]
    simp [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_comm]
    ring
  have htail_energy_dissipation : ∀ t : ℝ, T ≤ t →
      deriv (fun s ↦ (1 / 2 : ℝ) * ‖ξ s‖ ^ 2 + (f (x s) - f xbar)) t +
        α * ‖ξ t‖ ^ 2 + β * ‖gradf (x t)‖ ^ 2 ≤ 0 := by
    intro t ht
    rw [(htail_energy_deriv t ht).deriv]
    have hlocal' := hlocal (ξ t) (hxi_tail t ht)
    linarith
  have hcross_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt
      (fun s ↦ inner ℝ (x s - xbar) (ξ s))
        (inner ℝ (v t) (ξ t) +
          inner ℝ (x t - xbar) (-gradφ (ξ t) - gradf (x t))) t := by
    intro t ht
    have hd := ((hderiv t).1.sub_const xbar).inner ℝ (hxi_deriv t)
    rw [hxi_velocity_eq t ht] at hd
    convert hd using 1
    rw [real_inner_comm]
    ring
  have hcross_deriv_expand : ∀ t : ℝ, 0 ≤ t →
      deriv (fun s ↦ inner ℝ (x s - xbar) (ξ s)) t =
        ‖v t‖ ^ 2 + β * deriv (fun s ↦ f (x s) - f xbar) t +
          inner ℝ (xbar - x t) (gradφ (ξ t)) +
          inner ℝ (xbar - x t) (gradf (x t)) := by
    intro t ht
    rw [(hcross_deriv t ht).deriv, (hgap_deriv t).deriv, hξdef]
    simp [inner_add_right, inner_sub_left, inner_sub_right, inner_smul_right,
      real_inner_comm]
    ring
  have hdamping_young : ∀ t : ℝ, T ≤ t →
      inner ℝ (xbar - x t) (gradφ (ξ t)) ≤
        (γ / 2) * ‖x t - xbar‖ ^ 2 +
          ((Lphi : ℝ) ^ 2 / (2 * γ)) * ‖ξ t‖ ^ 2 := by
    intro t ht
    have hinner := real_inner_le_norm (xbar - x t) (gradφ (ξ t))
    have hgrad := hgradphi_norm t (le_trans hT ht)
    have hmul := mul_le_mul_of_nonneg_left hgrad (norm_nonneg (xbar - x t))
    rw [norm_sub_rev] at hinner hmul
    have hsquare := sq_nonneg (γ * ‖x t - xbar‖ - (Lphi : ℝ) * ‖ξ t‖)
    have hYoung : 2 * γ * (‖x t - xbar‖ * ((Lphi : ℝ) * ‖ξ t‖)) ≤
        γ ^ 2 * ‖x t - xbar‖ ^ 2 + (Lphi : ℝ) ^ 2 * ‖ξ t‖ ^ 2 := by
      nlinarith
    have hden : 0 < 2 * γ := by positivity
    have hbound : inner ℝ (xbar - x t) (gradφ (ξ t)) ≤
        ‖x t - xbar‖ * ((Lphi : ℝ) * ‖ξ t‖) :=
      hinner.trans hmul
    have hquot : inner ℝ (xbar - x t) (gradφ (ξ t)) ≤
        (γ ^ 2 * ‖x t - xbar‖ ^ 2 + (Lphi : ℝ) ^ 2 * ‖ξ t‖ ^ 2) / (2 * γ) :=
      (le_div_iff₀ hden).2 (by
        calc
          inner ℝ (xbar - x t) (gradφ (ξ t)) * (2 * γ) ≤
          (‖x t - xbar‖ * ((Lphi : ℝ) * ‖ξ t‖)) * (2 * γ) :=
            mul_le_mul_of_nonneg_right hbound hden.le
          _ = (2 * γ) * (‖x t - xbar‖ * ((Lphi : ℝ) * ‖ξ t‖)) := by ring
          _ ≤ γ ^ 2 * ‖x t - xbar‖ ^ 2 + (Lphi : ℝ) ^ 2 * ‖ξ t‖ ^ 2 := hYoung)
    calc
      inner ℝ (xbar - x t) (gradφ (ξ t)) ≤
          (γ ^ 2 * ‖x t - xbar‖ ^ 2 + (Lphi : ℝ) ^ 2 * ‖ξ t‖ ^ 2) / (2 * γ) := hquot
      _ = (γ / 2) * ‖x t - xbar‖ ^ 2 +
          ((Lphi : ℝ) ^ 2 / (2 * γ)) * ‖ξ t‖ ^ 2 := by field_simp
  have hcross_dissipation : ∀ t : ℝ, T ≤ t →
      deriv (fun s ↦ inner ℝ (x s - xbar) (ξ s)) t ≤
        ‖v t‖ ^ 2 + β * deriv (fun s ↦ f (x s) - f xbar) t +
          ((Lphi : ℝ) ^ 2 / (2 * γ)) * ‖ξ t‖ ^ 2 - (f (x t) - f xbar) := by
    intro t ht
    have hs := strong_convex_support_local (x t) xbar
    rw [norm_sub_rev, real_inner_comm] at hs
    rw [hcross_deriv_expand t (hT.trans ht)]
    linarith [hdamping_young t ht]
  let B : ℝ := 2 + (Lphi : ℝ) ^ 2 / (2 * γ)
  let D : ℝ := β + γ⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let k : ℝ := min (1 / 2) (min (1 / (2 * D)) (min (α / (2 * B)) (1 / (2 * β))))
  have hk : 0 < k := by
    dsimp [k]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hkhalf : k ≤ 1 / 2 := min_le_left _ _
  have hkD : k * D ≤ 1 / 2 := by
    have h : k ≤ 1 / (2 * D) := (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ (show 0 < 2 * D by positivity)).mp h
    linarith
  have hkB : k * B ≤ α / 2 := by
    have h : k ≤ α / (2 * B) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp h
    linarith
  have hkβ : 2 * k * β ^ 2 ≤ β := by
    have h : k ≤ 1 / (2 * β) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (show 0 < 2 * β by positivity)).mp h
    nlinarith [mul_le_mul_of_nonneg_right hh hβ.le]
  let G : ℝ → ℝ := fun t ↦ f (x t) - f xbar
  let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖ξ t‖ ^ 2 + G t
  let Q : ℝ → ℝ := fun t ↦ inner ℝ (x t - xbar) (ξ t)
  let P : ℝ → ℝ := fun t ↦ E t + k * (Q t - β * G t)
  have hyoung (t : ℝ) : |Q t| ≤ ‖ξ t‖ ^ 2 / 2 + γ⁻¹ * G t := by
    have hx : ‖x t - xbar‖ ^ 2 / 2 ≤ γ⁻¹ * G t := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hγ).2
      dsimp [G]
      nlinarith [hgap_xsq t]
    calc
      |Q t| ≤ ‖x t - xbar‖ * ‖ξ t‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ t‖ ^ 2 / 2 + ‖x t - xbar‖ ^ 2 / 2 := by
        nlinarith [sq_nonneg (‖x t - xbar‖ - ‖ξ t‖)]
      _ ≤ _ := add_le_add le_rfl hx
  have hPcomp (t : ℝ) : E t / 2 ≤ P t ∧ P t ≤ 2 * E t := by
    have hQ := abs_le.mp (hyoung t)
    have hh := mul_nonneg (mul_nonneg hk.le hβ.le) (hgap t)
    have hhalf := mul_le_mul_of_nonneg_right hkhalf (sq_nonneg ‖ξ t‖)
    have hDgap := mul_le_mul_of_nonneg_right hkD (hgap t)
    dsimp [P, E, D, G] at *
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hQ.1 hk.le]
    · nlinarith [mul_le_mul_of_nonneg_left hQ.2 hk.le, mul_nonneg hβ.le (hgap t)]
  have hvsq (t : ℝ) : ‖v t‖ ^ 2 ≤ 2 * ‖ξ t‖ ^ 2 + 2 * β ^ 2 * ‖gradf (x t)‖ ^ 2 := by
    have hv : v t = ξ t - β • gradf (x t) := by rw [hξdef]; abel
    have hnorm : ‖v t‖ ≤ ‖ξ t‖ + β * ‖gradf (x t)‖ := by
      conv_lhs => rw [hv]
      simpa [norm_smul, Real.norm_of_nonneg hβ.le] using norm_sub_le (ξ t) (β • gradf (x t))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖ξ t‖ - β * ‖gradf (x t)‖)]
  have hPderiv (t : ℝ) (ht : T ≤ t) : HasDerivAt P (deriv E t +
      k * (deriv Q t - β * deriv G t)) t := by
    have hE : HasDerivAt E (deriv E t) t := (htail_energy_deriv t ht).differentiableAt.hasDerivAt
    exact hE.add (((hcross_deriv t (hT.trans ht)).differentiableAt.hasDerivAt.sub
      ((hgap_deriv t).differentiableAt.hasDerivAt.const_mul β)).const_mul k)
  have hPdecay (t : ℝ) (ht : T ≤ t) : deriv P t ≤ -(α / 2) * ‖ξ t‖ ^ 2 - k * G t := by
    have hcross : deriv Q t - β * deriv G t ≤
        B * ‖ξ t‖ ^ 2 + 2 * β ^ 2 * ‖gradf (x t)‖ ^ 2 - G t := by
      have hc := hcross_dissipation t ht
      dsimp [Q, G, B] at *
      linarith [hvsq t]
    have henergy : deriv E t + α * ‖ξ t‖ ^ 2 + β * ‖gradf (x t)‖ ^ 2 ≤ 0 :=
      htail_energy_dissipation t ht
    rw [(hPderiv t ht).deriv]
    nlinarith [mul_le_mul_of_nonneg_left hcross hk.le,
      mul_le_mul_of_nonneg_right hkB (sq_nonneg ‖ξ t‖),
      mul_le_mul_of_nonneg_right hkβ (sq_nonneg ‖gradf (x t)‖)]
  let μ : ℝ := min α k / 2
  have hμ : 0 < μ := div_pos (lt_min hα hk) (by norm_num)
  have hdiff (t : ℝ) (ht : T ≤ t) : deriv P t + μ * P t ≤ 0 := by
    have hα' : 2 * μ ≤ α := by
      dsimp [μ]
      linarith [min_le_left α k]
    have hk' : 2 * μ ≤ k := by
      dsimp [μ]
      linarith [min_le_right α k]
    have hcmp := mul_le_mul_of_nonneg_left (hPcomp t).2 hμ.le
    dsimp [E] at hcmp
    nlinarith [hPdecay t ht, mul_le_mul_of_nonneg_right hα' (sq_nonneg ‖ξ t‖),
      mul_le_mul_of_nonneg_right hk' (show 0 ≤ G t from hgap t)]
  let W : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * P t
  have hWderiv (t : ℝ) (ht : T ≤ t) :
      HasDerivAt W (Real.exp (μ * t) * (deriv P t + μ * P t)) t := by
    have hexp := ((hasDerivAt_id t).const_mul μ).exp
    have hder := hexp.mul (hPderiv t ht).differentiableAt.hasDerivAt
    convert hder using 1
    simp
    ring
  have hWanti : AntitoneOn W (Set.Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun t ht ↦ (hWderiv t ht).continuousAt.continuousWithinAt)
    · exact fun t ht ↦ (hWderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Ici T := interior_subset ht
      rw [(hWderiv t hmem).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hdiff t hmem)
  let M : ℝ := (E0 + 2 * P T + 1) * Real.exp (μ * T)
  have hPT : 0 ≤ P T :=
    (div_nonneg (add_nonneg (by positivity) (hgap T)) (by norm_num)).trans (hPcomp T).1
  have hM : 0 < M := by dsimp [M]; positivity
  have hEexp (t : ℝ) (ht : 0 ≤ t) : E t ≤ M * Real.exp (-μ * t) := by
    have hEM : E t * Real.exp (μ * t) ≤ M := by
      by_cases htail : T ≤ t
      · have hw := hWanti (Set.mem_Ici.mpr le_rfl) htail htail
        have hp := mul_le_mul_of_nonneg_right (hPcomp t).1 (Real.exp_pos (μ * t)).le
        dsimp [W] at hw
        dsimp [M]
        nlinarith [mul_nonneg hE0_nonneg (Real.exp_pos (μ * T)).le,
          Real.exp_pos (μ * T)]
      · have he : E t ≤ E0 := henergy_bound t ht
        have hex := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge htail) hμ.le)
        calc
          E t * Real.exp (μ * t) ≤ E0 * Real.exp (μ * t) :=
            mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
          _ ≤ E0 * Real.exp (μ * T) := mul_le_mul_of_nonneg_left hex hE0_nonneg
          _ ≤ M := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have heq : Real.exp (μ * t) * Real.exp (-μ * t) = 1 := by
      rw [← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero]
    simpa only [mul_assoc, heq, mul_one] using
      mul_le_mul_of_nonneg_right hEM (Real.exp_pos (-μ * t)).le
  let rate : ℝ := μ / 2
  let X : ℝ := Real.sqrt (2 * M / γ)
  let U : ℝ := Real.sqrt (2 * M)
  let V : ℝ := U + β * ((Lf : ℝ) * X)
  let C : ℝ := M + X + U + V + (Lf : ℝ) * X
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hLfX : 0 ≤ (Lf : ℝ) * X := by positivity
  refine ⟨C, rate, by dsimp [C]; linarith, by dsimp [rate]; positivity, ?_⟩
  intro t ht
  let q := Real.exp (-rate * t)
  have hq : 0 < q := Real.exp_pos _
  have hqone : q ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [rate]; nlinarith)
  have hq2 : q ^ 2 = Real.exp (-μ * t) := by
    change Real.exp (-rate * t) ^ 2 = _
    rw [sq, ← Real.exp_add]
    congr 1
    dsimp [rate]
    ring
  have he : E t ≤ M * q ^ 2 := by rw [hq2]; exact hEexp t ht
  have hgapq : G t ≤ M * q := by
    have hqle : q ^ 2 ≤ q := by nlinarith [mul_le_mul_of_nonneg_left hqone hq.le]
    exact (show G t ≤ E t from le_add_of_nonneg_left (by positivity)).trans
      (he.trans (mul_le_mul_of_nonneg_left hqle hM.le))
  have hxq : ‖x t - xbar‖ ≤ X * q := by
    apply (abs_le_of_sq_le_sq' _ (mul_nonneg hX hq.le)).2
    change _ ≤ (Real.sqrt (2 * M / γ) * q) ^ 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * M / γ)]
    have hx := hgap_xsq t
    have he' : G t ≤ M * q ^ 2 :=
      (show G t ≤ E t from le_add_of_nonneg_left (by positivity)).trans he
    have hsq : ‖x t - xbar‖ ^ 2 ≤ (2 * (M * q ^ 2)) / γ :=
      (le_div_iff₀ hγ).2 (by dsimp [G] at he'; nlinarith)
    convert hsq using 1
    ring
  have huq : ‖ξ t‖ ≤ U * q := by
    apply (abs_le_of_sq_le_sq' _ (mul_nonneg hU hq.le)).2
    change _ ≤ (Real.sqrt (2 * M) * q) ^ 2
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * M)]
    dsimp [E, G] at he
    nlinarith [hgap t]
  have hgq : ‖gradf (x t)‖ ≤ ((Lf : ℝ) * X) * q := by
    rw [mul_assoc]
    exact (hgradf_norm t ht).trans (mul_le_mul_of_nonneg_left hxq (by positivity))
  have hvq : ‖v t‖ ≤ V * q := by
    have hv : v t = ξ t - β • gradf (x t) := by rw [hξdef]; abel
    calc
      ‖v t‖ ≤ ‖ξ t‖ + β * ‖gradf (x t)‖ := by
        conv_lhs => rw [hv]
        simpa [norm_smul, Real.norm_of_nonneg hβ.le] using
          norm_sub_le (ξ t) (β • gradf (x t))
      _ ≤ U * q + β * (((Lf : ℝ) * X) * q) :=
        add_le_add huq (mul_le_mul_of_nonneg_left hgq hβ.le)
      _ = V * q := by dsimp [V]; ring
  rw [← hξdef]
  exact ⟨hgapq.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq.le),
    hxq.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq.le),
    huq.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq.le),
    hvq.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq.le),
    hgq.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hq.le)⟩

private theorem hasDerivAt_forward_splice {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f g df dg : ℝ → H) (hf0 : f 0 = g 0) (hd0 : df 0 = dg 0)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (df t) (Set.Ici 0) t)
    (hg : ∀ t, HasDerivAt g (dg t) t) (t : ℝ) :
    HasDerivAt (fun s ↦ if 0 ≤ s then f s else g s) (if 0 ≤ t then df t else dg t) t := by
  let F := fun s : ℝ ↦ if 0 ≤ s then f s else g s
  have hright : Set.EqOn F f (Set.Ici 0) := fun s hs ↦ if_pos hs
  have hleft : Set.EqOn F g (Set.Iic 0) := by
    intro s hs
    change s ≤ (0 : ℝ) at hs
    rcases lt_or_eq_of_le hs with hs | rfl
    · exact if_neg hs.not_ge
    · simpa [F] using hf0
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [if_neg ht.not_ge]
    exact (((hg t).hasDerivWithinAt (s := Set.Iic 0)).congr_of_mem hleft ht.le).hasDerivAt
      (Iic_mem_nhds ht)
  · rw [if_pos le_rfl]
    have hr := (hf 0 le_rfl).congr_of_mem hright (Set.mem_Ici.mpr le_rfl)
    have hl := ((hg 0).hasDerivWithinAt (s := Set.Iic 0)).congr_of_mem hleft
      (Set.mem_Iic.mpr le_rfl)
    rw [← hd0] at hl
    simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ, F] using hl.union hr
  · rw [if_pos ht.le]
    exact ((hf t ht.le).congr_of_mem hright ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Exponential ADIGE-VGH convergence for strongly convex objectives on the forward half-line. -/
theorem adige_vgh_exponential_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f φ : H → ℝ) (x v a : ℝ → H) (gradf gradφ : H → H) (hessf : H → H → H) (xbar : H)
    (β γ α ε r p : ℝ) (hC2f : ContDiff ℝ 2 f)
    (hstrong : StrongConvexOn (Set.univ : Set H) γ f)
    (hmin : ∀ y, f xbar ≤ f y)
    (hgrad_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L : NNReal,
      LipschitzOnWith L gradf C)
    (hC1φ : ContDiff ℝ 1 φ) (hdamping : IsDampingPotential φ)
    (hgradφ_lipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ L : NNReal,
      LipschitzOnWith L gradφ C)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hgradφ : ∀ u q, HasDerivAt (fun s : ℝ ↦ φ (u + s • q)) (inner ℝ (gradφ u) q) 0)
    (hhessf : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (hlocal : ∀ u, ‖u‖ ≤ ε → α * ‖u‖ ^ 2 ≤ inner ℝ (gradφ u) u)
    (hglobal : ∀ u, r * ‖u‖ ^ p ≤ φ u)
    (hβ : 0 < β) (hγ : 0 < γ) (hα : 0 < α) (hε : 0 < ε) (hr : 0 < r) (hp : 1 ≤ p)
    (hODE : ∀ t, 0 ≤ t →
      a t + gradφ (v t + β • gradf (x t)) + β • hessf (x t) (v t) + gradf (x t) = 0)
    (hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt x (v t) (Set.Ici 0) t ∧
      HasDerivWithinAt v (a t) (Set.Ici 0) t) :
    ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ t, 0 ≤ t →
      f (x t) - f xbar ≤ C * Real.exp (-rate * t) ∧
      ‖x t - xbar‖ ≤ C * Real.exp (-rate * t) ∧
      ‖v t + β • gradf (x t)‖ ≤ C * Real.exp (-rate * t) ∧
      ‖v t‖ ≤ C * Real.exp (-rate * t) ∧ ‖gradf (x t)‖ ≤ C * Real.exp (-rate * t) := by
  -- Match the right derivatives at zero with a quadratic extension for the calculus estimates.
  let X : ℝ → H := fun t ↦ x 0 + t • v 0 + (t ^ 2 / 2) • a 0
  let V : ℝ → H := fun t ↦ v 0 + t • a 0
  let xExt : ℝ → H := fun t ↦ if 0 ≤ t then x t else X t
  let vExt : ℝ → H := fun t ↦ if 0 ≤ t then v t else V t
  let aExt : ℝ → H := fun t ↦ if 0 ≤ t then a t else a 0
  have hX (t : ℝ) : HasDerivAt X (V t) t := by
    have hlin := (hasDerivAt_id t).smul_const (v 0)
    have hquad := (((hasDerivAt_id t).pow 2).div_const 2).smul_const (a 0)
    convert (hlin.const_add (x 0)).add hquad using 1
    simp [V]
  have hV (t : ℝ) : HasDerivAt V (a 0) t := by
    simpa [V] using ((hasDerivAt_id t).smul_const (a 0)).const_add (v 0)
  have hExt (t : ℝ) : HasDerivAt xExt (vExt t) t ∧ HasDerivAt vExt (aExt t) t :=
    ⟨hasDerivAt_forward_splice x X v V (by simp [X]) (by simp [V])
      (fun s hs ↦ (hderiv s hs).1) hX t,
      hasDerivAt_forward_splice v V a (fun _ ↦ a 0) (by simp [V]) rfl
        (fun s hs ↦ (hderiv s hs).2) hV t⟩
  have hExtODE (t : ℝ) (ht : 0 ≤ t) :
      aExt t + gradφ (vExt t + β • gradf (xExt t)) +
        β • hessf (xExt t) (vExt t) + gradf (xExt t) = 0 := by
    simpa [xExt, vExt, aExt, ht] using hODE t ht
  obtain ⟨C, rate, hC, hrate, hest⟩ := adige_vgh_exponential_convergence_aux
    f φ xExt vExt aExt gradf gradφ hessf xbar β γ α ε r p hC2f hstrong hmin
    hgrad_lipschitz hC1φ hdamping hgradφ_lipschitz hgradf hgradφ hhessf hlocal hglobal
    hβ hγ hα hε hr hp hExtODE hExt
  exact ⟨C, rate, hC, hrate, fun t ht ↦ by simpa [xExt, vExt, ht] using hest t ht⟩
