import Mathlib
import Foundation.Optimization.DescentStructures
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_8

open MeasureTheory Filter

theorem regularized_vgh_gradf_eq_riesz_fderiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (gradf : H → H)
    (hf : Differentiable ℝ f)
    (hgrad : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0) :
    ∀ z, gradf z = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
  intro z
  apply (InnerProductSpace.toDual ℝ H).injective
  ext q
  have hf' : HasFDerivAt f (fderiv ℝ f z) z :=
    hf.differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • q) q 0 := by
    convert ((hasDerivAt_const (x := (0 : ℝ)) (c := z)).add
      ((hasDerivAt_id (x := (0 : ℝ)).smul_const q))) using 1
    all_goals simp
  have hfd : HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (fderiv ℝ f z q) 0 := by
    have hfzero : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • q) := by
      simpa using hf'
    simpa using hfzero.comp_hasDerivAt 0 hline
  simpa [InnerProductSpace.toDual_apply_apply] using (hgrad z q).unique hfd

theorem regularized_vgh_gradf_chain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (x v : ℝ → H)
    (gradf : H → H) (hessf : H → H → H) (hC2 : ContDiff ℝ 2 f)
    (hgrad : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hhess : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (hderiv : ∀ t, HasDerivAt x (v t) t) :
    ∀ t, HasDerivAt (fun s ↦ gradf (x s)) (hessf (x t) (v t)) t := by
  have hgrad_eq : gradf = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f z) := by
    funext z
    exact regularized_vgh_gradf_eq_riesz_fderiv f gradf
      (hC2.differentiable (by norm_num)) hgrad z
  have hgrad_diff : Differentiable ℝ gradf := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
      ((hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  intro t
  have hcomp : HasDerivAt (fun s ↦ gradf (x s)) (fderiv ℝ gradf (x t) (v t)) t := by
    simpa using hgrad_diff.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hderiv t)
  simpa [hhess] using hcomp

private theorem convex_hessian_nonneg_of_directional_gradient {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (g z) q) 0)
    (z q : H) : 0 ≤ inner ℝ (fderiv ℝ g z q) q := by
  have hdiff := hf.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hR := regularized_vgh_gradf_eq_riesz_fderiv f g hdiff hg
  have hgd : Differentiable ℝ g := by
    rw [show g = fun y => (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y) by funext y; exact hR y]
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
  let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap z (z + q)
  have hl : (l : ℝ → H) = fun s => z + s • q := by
    funext s
    rw [AffineMap.lineMap_apply_module']
    simp
    abel
  have hlD (s : ℝ) : HasDerivAt l q s := by
    rw [hl]
    simpa using (((hasDerivAt_id s).smul_const q).const_add z)
  have hdir (s : ℝ) : HasDerivAt (f ∘ l) (inner ℝ (g (l s)) q) s := by
    have hfg : HasGradientAt f (g (l s)) (l s) := by
      rw [hR]
      exact hasFDerivAt_iff_hasGradientAt.mp (hdiff (l s)).hasFDerivAt
    exact hfg.hasFDerivAt.comp_hasDerivAt s (hlD s)
  have hconv : ConvexOn ℝ Set.univ (f ∘ l) := by simpa using hc.comp_affineMap l
  have hm : Monotone (fun s => inner ℝ (g (l s)) q) := by
    intro a b hab
    simpa only [(hdir a).deriv, (hdir b).deriv] using
      hconv.monotoneOn_deriv (fun s _ => (hdir s).differentiableAt)
        (Set.mem_univ a) (Set.mem_univ b) hab
  have hD : HasDerivAt (fun s => inner ℝ (g (l s)) q)
      (inner ℝ (fderiv ℝ g z q) q) 0 := by
    have hgD : HasDerivAt (g ∘ l) (fderiv ℝ g (l 0) q) 0 :=
      (hgd (l 0)).hasFDerivAt.comp_hasDerivAt 0 (hlD 0)
    have h := hgD.inner ℝ (hasDerivAt_const (x := (0 : ℝ)) (c := q))
    simpa [l, Function.comp_def] using h
  simpa only [hD.deriv] using (hm.deriv_nonneg (x := (0 : ℝ)))

private theorem damping_potential_le_inner_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (φ : H → ℝ) (hφ : IsDampingPotential φ) (u g : H)
    (hg : HasGradientAt φ g u) : φ u ≤ inner ℝ g u := by
  let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u 0
  have hl : (l : ℝ → H) = fun s => u + s • (0 - u) := by
    funext s
    rw [AffineMap.lineMap_apply_module']
    abel
  have hd : HasDerivAt (φ ∘ l) (inner ℝ g (0 - u)) 0 := by
    have hlD : HasDerivAt l (0 - u) 0 := by
      rw [hl]
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (0 - u)).const_add u)
    have hg' : HasGradientAt φ g (l 0) := by simpa [l] using hg
    exact hg'.hasFDerivAt.comp_hasDerivAt 0 hlD
  have hconv : ConvexOn ℝ Set.univ (φ ∘ l) := by simpa using hφ.2.1.comp_affineMap l
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hd
  simpa [slope, l, hφ.2.2.2.1, inner_sub_right, neg_le_sub_iff_le_add] using h

/-- The mechanical energy dissipates both damping terms before introducing the KL energy. -/
private theorem vgh_mechanical_energy_deriv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f φ : H → ℝ)
    (x v a : ℝ → H) (g gφ : H → H) (hess : H → H → H) (β : ℝ)
    (hf : ContDiff ℝ 2 f) (hc : ConvexOn ℝ Set.univ f) (hφ : IsDampingPotential φ)
    (hβ : 0 ≤ β)
    (hg : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (g z) q) 0)
    (hgφ : ∀ z, HasGradientAt φ (gφ z) z)
    (hhess : ∀ z q, hess z q = fderiv ℝ g z q)
    (t : ℝ) (hODE : a t + gφ (v t) + β • hess (x t) (v t) + g (x t) = 0)
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t) :
    deriv (fun s => ‖v s‖ ^ 2 / 2 + f (x s)) t + φ (v t) ≤ 0 := by
  have hR := regularized_vgh_gradf_eq_riesz_fderiv f g (hf.differentiable (by norm_num)) hg
  have hfD : HasDerivAt (fun s => f (x s)) (inner ℝ (g (x t)) (v t)) t := by
    have hfg : HasGradientAt f (g (x t)) (x t) := by
      rw [hR]
      exact hasFDerivAt_iff_hasGradientAt.mp ((hf.differentiable (by norm_num)) (x t)).hasFDerivAt
    exact hfg.hasFDerivAt.comp_hasDerivAt t hx
  have hkin : HasDerivAt (fun s => ‖v s‖ ^ 2 / 2) (inner ℝ (v t) (a t)) t := by
    convert (hv.norm_sq.div_const (2 : ℝ)) using 1
    ring
  have hD : HasDerivAt (fun s => ‖v s‖ ^ 2 / 2 + f (x s))
      (inner ℝ (v t) (a t) + inner ℝ (g (x t)) (v t)) t := hkin.add hfD
  have hdamp := damping_potential_le_inner_gradient φ hφ (v t) (gφ (v t)) (hgφ (v t))
  have hh := convex_hessian_nonneg_of_directional_gradient f g hf hc hg (x t) (v t)
  have hode := congrArg (fun q => inner ℝ q (v t)) hODE
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hode
  rw [hD.deriv, real_inner_comm (a t) (v t)]
  rw [← hhess] at hh
  linarith [mul_nonneg hβ hh]

set_option maxHeartbeats 1000000 in
/-- The regularized VGH energy estimate and its convergence consequences. -/
theorem regularized_vgh_energy_estimate {N : ℕ} (f φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x v a : ℝ → EuclideanSpace ℝ (Fin N)) (gradf gradφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (gradE : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) →
      WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)))
    (hessf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (β lam γ δ ε c p : ℝ) (hβ : 0 < β) (hC2 : ContDiff ℝ 2 f)
    (hconvex : ConvexOn ℝ Set.univ f) (hinf : ∃ m, ∀ z, m ≤ f z)
    (hgrad_lipschitz_bounded : ∀ C : Set (EuclideanSpace ℝ (Fin N)), Bornology.IsBounded C →
      ∃ L : NNReal, LipschitzOnWith L gradf C)
    (hhess_lipschitz_bounded : ∀ C : Set (EuclideanSpace ℝ (Fin N)), Bornology.IsBounded C →
      ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ gradf) C)
    (hγ : 0 < γ) (hδ : 0 < δ) (hε : 0 < ε) (hc : 0 < c) (hp : 1 ≤ p)
    (hlam : 0 < lam) (hlamβ : lam ≤ β)
    (hsmall : ∃ B : ℝ, (∀ t ≥ 0, ‖fderiv ℝ gradf (x t)‖ ≤ B) ∧
      lam * (δ + β * B) ^ 2 ≤ γ)
    (hKL : HasKLProperty
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ↦
        let q := WithLp.ofLp z
        ‖q.2‖ ^ 2 / 2 + f q.1 + lam * inner ℝ (gradf q.1) q.2) gradE)
    (hdampingPotential : IsDampingPotential φ)
    (hgradf : ∀ z q, HasDerivAt (fun s : ℝ ↦ f (z + s • q)) (inner ℝ (gradf z) q) 0)
    (hgradφ : ∀ z, HasGradientAt φ (gradφ z) z)
    (hhessf : ∀ z q, hessf z q = fderiv ℝ gradf z q)
    (hlocal : ∀ u, ‖u‖ ≤ ε → γ * ‖u‖ ^ 2 ≤ φ u ∧ ‖gradφ u‖ ≤ δ * ‖u‖)
    (hglobal : ∀ u, c * ‖u‖ ^ p ≤ φ u)
    (hODE : ∀ t > 0, a t + gradφ (v t) + β • hessf (x t) (v t) + gradf (x t) = 0)
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (v t) (Set.Ici 0) t ∧ HasDerivWithinAt v (a t) (Set.Ici 0) t)
    (hbounded : Bornology.IsBounded (x '' Set.Ici 0)) :
    let energy := fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
      let q := WithLp.ofLp z
      ‖q.2‖ ^ 2 / 2 + f q.1 + lam * inner ℝ (gradf q.1) q.2
    let z := fun t => WithLp.toLp 2 (x t, v t)
    ∃ xLimit, Filter.Tendsto x Filter.atTop (nhds xLimit) ∧ gradf xLimit = 0 ∧
      MeasureTheory.IntegrableOn (fun t ↦ ‖v t‖) (Set.Ici 0) ∧ Filter.Tendsto v Filter.atTop (nhds 0) ∧
      let zLimit := WithLp.toLp 2 (xLimit, (0 : EuclideanSpace ℝ (Fin N)))
      ∃ α > 0, ∃ η > 0, ∃ U ∈ nhds zLimit, ∃ θ : ℝ → ℝ,
        ContinuousOn θ (Set.Ico 0 η) ∧ ConcaveOn ℝ (Set.Ico 0 η) θ ∧
        MonotoneOn θ (Set.Ico 0 η) ∧ (∀ s ∈ Set.Ico 0 η, 0 ≤ θ s) ∧ θ 0 = 0 ∧
        (∃ θext : ℝ → ℝ, (∀ s : Set.Ico 0 η, θext s = θ s) ∧
          ContDiffOn ℝ 1 θext (Set.Ioo 0 η) ∧
          ∀ w ∈ U, energy zLimit < energy w → energy w < energy zLimit + η →
            1 ≤ deriv θext (energy w - energy zLimit) * ‖gradE w‖) ∧
        (∀ᶠ t in atTop, α * ‖gradE (z t)‖ * ‖v t‖ ≤ -deriv (energy ∘ z) t) ∧
        ∀ᶠ t in atTop, ‖x t - xLimit‖ ≤ (1 / α) * θ (energy (z t) - energy zLimit) := by
  let E : ℝ → ℝ := fun t => ‖v t‖ ^ 2 / 2 + f (x t)
  have henergy (t : ℝ) (ht : 0 < t) : deriv E t + φ (v t) ≤ 0 :=
    vgh_mechanical_energy_deriv f φ x v a gradf gradφ hessf β
      hC2 hconvex hdampingPotential hβ.le hgradf hgradφ hhessf t (hODE t ht)
      ((hderiv t ht.le).1.hasDerivAt (Ici_mem_nhds ht))
      ((hderiv t ht.le).2.hasDerivAt (Ici_mem_nhds ht))
  have hxcont : ContinuousOn x (Set.Ici 0) := fun t ht => (hderiv t ht).1.continuousWithinAt
  have hvcont : ContinuousOn v (Set.Ici 0) := fun t ht => (hderiv t ht).2.continuousWithinAt
  have hEcont : ContinuousOn E (Set.Ici 0) :=
    (hvcont.norm.pow 2 |>.div_const 2).add (hC2.continuous.comp_continuousOn hxcont)
  have hEdiff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ E t := by
    intro t ht
    have h := hderiv t (Set.Ioi_subset_Ici_self ht)
    exact (((h.2.hasDerivAt (Ici_mem_nhds ht)).norm_sq.div_const (2 : ℝ)).add
      ((hC2.differentiable (by norm_num) (x t)).hasFDerivAt.comp_hasDerivAt t
        (h.1.hasDerivAt (Ici_mem_nhds ht)))).differentiableAt
  have hEnonpos (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : deriv E t ≤ 0 := by
    linarith [henergy t ht, hdampingPotential.2.2.1 (v t)]
  have hEanti : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hEcont
    · rw [interior_Ici]
      exact fun t ht => (hEdiff t ht).differentiableWithinAt
    · simpa only [interior_Ici] using hEnonpos
  obtain ⟨m, hm⟩ := hinf
  let Eforward : ℝ → ℝ := fun t => E (max t 0)
  have hEbelow : BddBelow (Set.range Eforward) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (hm _).trans (le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (by norm_num)))
  have hEforward : Antitone Eforward := fun s t hst =>
    hEanti (le_max_right s 0) (le_max_right t 0) (max_le_max hst le_rfl)
  have hElim : Tendsto E atTop (nhds (sInf (Set.range Eforward))) := by
    have h : Tendsto Eforward atTop (nhds (sInf (Set.range Eforward))) := by
      simpa only [iInf_subtype'] using tendsto_atTop_ciInf hEforward hEbelow
    exact h.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      by simp [Eforward, max_eq_left ht])
  have hderivInt : IntegrableOn (deriv E) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos (hEcont 0 (Set.mem_Ici.mpr le_rfl))
      (fun t ht => (hEdiff t ht).hasDerivAt) hEnonpos hElim
  have hφmeas : AEStronglyMeasurable (fun t => φ (v t)) (volume.restrict (Set.Ioi 0)) :=
    ((hdampingPotential.1.comp_continuousOn hvcont).mono Set.Ioi_subset_Ici_self)
      |>.aestronglyMeasurable measurableSet_Ioi
  have hφInt : IntegrableOn (fun t => φ (v t)) (Set.Ioi 0) := by
    apply hderivInt.neg.mono' hφmeas
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hdampingPotential.2.2.1 _)]
    change φ (v t) ≤ -deriv E t
    linarith [henergy t ht]
  have hvpow : IntegrableOn (fun t => ‖v t‖ ^ p) (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun t => ‖v t‖ ^ p) (volume.restrict (Set.Ioi 0)) :=
      ((hvcont.norm.rpow_const (fun t _ => Or.inr (lt_of_lt_of_le zero_lt_one hp).le)).mono
        Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    apply (hφInt.const_mul c⁻¹).mono' hmeas
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact hglobal _
  have hvBound : ∃ V : ℝ, 0 < V ∧ ∀ t ≥ 0, ‖v t‖ ≤ V := by
    let V : ℝ := 1 + Real.sqrt (2 * (E 0 - m))
    refine ⟨V, by dsimp [V]; positivity, fun t ht => ?_⟩
    have he := hEanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have hsq : ‖v t‖ ^ 2 ≤ 2 * (E 0 - m) := by
      change ‖v t‖ ^ 2 / 2 + f (x t) ≤ E 0 at he
      linarith [hm (x t)]
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _)] at hs
    dsimp [V]
    linarith
  obtain ⟨V, hV, hvle⟩ := hvBound
  have hRg := regularized_vgh_gradf_eq_riesz_fderiv f gradf
    (hC2.differentiable (by norm_num)) hgradf
  have hgcont : Continuous gradf := by
    rw [show gradf = _ from funext hRg]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hC2.continuous_fderiv (by norm_num))
  have hxcompact := hbounded.isCompact_closure
  obtain ⟨G, hG⟩ := hxcompact.bddAbove_image hgcont.norm.continuousOn
  have hgLe (t : ℝ) (ht : 0 ≤ t) : ‖gradf (x t)‖ ≤ G :=
    hG ⟨x t, subset_closure ⟨t, ht, rfl⟩, rfl⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hgLe 0 le_rfl)
  let M : ℝ := G * V + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hfx (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => f (x s)) (inner ℝ (gradf (x t)) (v t)) t := by
    have hg : HasGradientAt f (gradf (x t)) (x t) := by
      rw [hRg]
      exact hasFDerivAt_iff_hasGradientAt.mp
        ((hC2.differentiable (by norm_num)) (x t)).hasFDerivAt
    exact hg.hasFDerivAt.comp_hasDerivAt t ((hderiv t ht.le).1.hasDerivAt (Ici_mem_nhds ht))
  have hfxD (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => f (x s) + M * s) (inner ℝ (gradf (x t)) (v t) + M) t := by
    simpa using (hfx t ht).add ((hasDerivAt_id t).const_mul M)
  have hfxMono : MonotoneOn (fun t => f (x t) + M * t) (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((hC2.continuous.comp_continuousOn hxcont).add (continuous_const.mul continuous_id).continuousOn)
    · intro t ht
      rw [interior_Ici] at ht
      exact (hfxD t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      change 0 ≤ deriv (fun s => f (x s) + M * s) t
      rw [(hfxD t ht).deriv]
      have hi := abs_real_inner_le_norm (gradf (x t)) (v t)
      have hb := mul_le_mul (hgLe t ht.le) (hvle t ht.le) (norm_nonneg _) hG0
      dsimp [M]
      linarith [neg_le_abs (inner ℝ (gradf (x t)) (v t))]
  -- A speed bounded away from zero at time t forces a fixed positive drop
  -- in the mechanical energy over a short interval ending at t.
  have hv0 : Tendsto v atTop (nhds 0) := by
    apply Metric.tendsto_atTop.2
    intro η hη
    let d : ℝ := η ^ 2 / (4 * M)
    let κ : ℝ := c * (η / 2) ^ p
    have hd : 0 < d := by dsimp [d]; positivity
    have hκ : 0 < κ := mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hElim (κ * d / 3) (by positivity)
    refine ⟨max T 0 + d, fun t ht => ?_⟩
    rw [dist_zero_right]
    by_contra! hvbad
    have hsT : T ≤ t - d := by linarith [le_max_left T 0]
    have hs0 : 0 ≤ t - d := by linarith [le_max_right T 0]
    have hst : t - d ≤ t := by linarith
    have hdM : M * d = η ^ 2 / 4 := by
      dsimp [d]
      field_simp [hM.ne']
    have hspeed (u : ℝ) (hu : u ∈ Set.Icc (t - d) t) : η / 2 ≤ ‖v u‖ := by
      have hu0 := hs0.trans hu.1
      have hEt := hEanti hu0 (hu0.trans hu.2) hu.2
      have hft := hfxMono hu0 (hu0.trans hu.2) hu.2
      change ‖v t‖ ^ 2 / 2 + f (x t) ≤ ‖v u‖ ^ 2 / 2 + f (x u) at hEt
      have hMu := mul_le_mul_of_nonneg_left (show t - u ≤ d by linarith [hu.1]) hM.le
      have hηsq := pow_le_pow_left₀ hη.le hvbad 2
      have hsq : η ^ 2 / 2 ≤ ‖v u‖ ^ 2 := by
        change f (x u) + M * u ≤ f (x t) + M * t at hft
        linarith only [hEt, hft, hMu, hdM, hηsq]
      by_contra! hsmall
      have hsmallSq := pow_le_pow_left₀ (norm_nonneg (v u)) hsmall.le 2
      nlinarith only [hsmallSq, hsq, pow_pos hη 2]
    have hEDκ (u : ℝ) (hu : 0 < u) :
        HasDerivAt (fun s => E s + κ * s) (deriv E u + κ) u := by
      simpa using ((hEdiff u hu).hasDerivAt.add ((hasDerivAt_id u).const_mul κ))
    have hdrop : AntitoneOn (fun s => E s + κ * s) (Set.Icc (t - d) t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        ((hEcont.mono (fun u hu => hs0.trans hu.1)).add (continuous_const.mul continuous_id).continuousOn)
      · intro u hu
        rw [interior_Icc] at hu
        exact (hEDκ u (hs0.trans_lt hu.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 := hs0.trans_lt hu.1
        change deriv (fun s => E s + κ * s) u ≤ 0
        rw [(hEDκ u hu0).deriv]
        have hpw := Real.rpow_le_rpow (show 0 ≤ η / 2 by positivity)
          (hspeed u ⟨hu.1.le, hu.2.le⟩) (zero_le_one.trans hp)
        have hlower := (mul_le_mul_of_nonneg_left hpw hc.le).trans (hglobal (v u))
        change κ ≤ φ (v u) at hlower
        linarith [henergy u hu0]
    have hgap := hdrop ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
    change E t + κ * t ≤ E (t - d) + κ * (t - d) at hgap
    have hleft := hT (t - d) hsT
    have hright := hT t (hsT.trans hst)
    rw [Real.dist_eq, abs_lt] at hleft hright
    linarith only [hgap, hleft.2, hright.1, mul_pos hκ hd]
  have hgC1 : ContDiff ℝ 1 gradf := by
    rw [show gradf = _ from funext hRg]
    exact (InnerProductSpace.toDual ℝ _).symm.contDiff.comp
      (hC2.fderiv_right (m := 1) (by norm_num))
  have hgD (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => gradf (x s)) (hessf (x t) (v t)) t := by
    rw [hhessf]
    exact ((hgC1.differentiable (by norm_num) (x t)).hasFDerivAt).comp_hasDerivAt t
      ((hderiv t ht.le).1.hasDerivAt (Ici_mem_nhds ht))
  have hg0 : Tendsto (fun t => gradf (x t)) atTop (nhds 0) := by
    obtain ⟨L, hL⟩ := hgrad_lipschitz_bounded _ hbounded
    apply Metric.tendsto_atTop.2
    intro η hη
    let K : ℝ := 2 + (β + 1) * (L : ℝ) + δ
    have hK : 0 < K := by
      dsimp [K]
      positivity
    let b : ℝ := min ε (η / (2 * K))
    have hb : 0 < b := lt_min hε (by positivity)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hv0 b hb
    refine ⟨max T 1, fun t ht => ?_⟩
    rw [dist_zero_right]
    have htT : T ≤ t := (le_max_left T 1).trans ht
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right T 1).trans ht)
    have hunit : t ≤ t + 1 := by linarith
    have hvsmall (s : ℝ) (hs : t ≤ s) : ‖v s‖ ≤ b := by
      have h := hT s (htT.trans hs)
      rw [dist_zero_right] at h
      exact h.le
    have hgdiff (s : ℝ) (hs : s ∈ Set.Icc t (t + 1)) :
        ‖gradf (x s) - gradf (x t)‖ ≤ (L : ℝ) * b := by
      have hxs : ‖x s - x t‖ ≤ b := by
        have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Set.Icc t (t + 1)) (f := x) (f' := v)
          (fun u hu => ((hderiv u (ht0.le.trans hu.1)).1.hasDerivAt
            (Ici_mem_nhds (ht0.trans_le hu.1))).hasDerivWithinAt)
          (fun u hu => hvsmall u hu.1) (convex_Icc t (t + 1)) ⟨le_rfl, hunit⟩ hs
        have htime : ‖s - t‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        exact h.trans (mul_le_of_le_one_right hb.le htime)
      exact (hL.norm_sub_le ⟨s, ht0.le.trans hs.1, rfl⟩ ⟨t, ht0.le, rfl⟩).trans
        (mul_le_mul_of_nonneg_left hxs L.coe_nonneg)
    let y := fun s => v s + β • gradf (x s)
    have hyD (s : ℝ) (hs : 0 < s) :
        HasDerivAt y (-gradφ (v s) - gradf (x s)) s := by
      have hvD := (hderiv s hs.le).2.hasDerivAt (Ici_mem_nhds hs)
      have heq : a s + β • hessf (x s) (v s) = -gradφ (v s) - gradf (x s) := by
        calc
          _ = (a s + gradφ (v s) + β • hessf (x s) (v s) + gradf (x s)) -
              gradφ (v s) - gradf (x s) := by abel
          _ = _ := by rw [hODE s hs, zero_sub]
      simpa only [heq] using hvD.add ((hgD s hs).const_smul β)
    let w := fun s : ℝ => y s + (s - t) • gradf (x t)
    have hwD (s : ℝ) (hs : s ∈ Set.Icc t (t + 1)) :
        HasDerivWithinAt w (-gradφ (v s) - (gradf (x s) - gradf (x t)))
          (Set.Icc t (t + 1)) s := by
      have hlin := ((hasDerivAt_id s).sub_const t).smul_const (gradf (x t))
      convert ((hyD s (ht0.trans_le hs.1)).add hlin).hasDerivWithinAt using 1
      simp only [one_smul]
      abel
    have hwbound (s : ℝ) (hs : s ∈ Set.Icc t (t + 1)) :
        ‖-gradφ (v s) - (gradf (x s) - gradf (x t))‖ ≤ δ * b + (L : ℝ) * b := by
      have hvε : ‖v s‖ ≤ ε := (hvsmall s hs.1).trans (min_le_left _ _)
      calc
        _ ≤ ‖-gradφ (v s)‖ + ‖gradf (x s) - gradf (x t)‖ := norm_sub_le _ _
        _ ≤ δ * b + (L : ℝ) * b := by
          rw [norm_neg]
          exact add_le_add ((hlocal (v s) hvε).2.trans
            (mul_le_mul_of_nonneg_left (hvsmall s hs.1) hδ.le)) (hgdiff s hs)
    have hwinc := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hwD hwbound
      (convex_Icc t (t + 1)) ⟨le_rfl, hunit⟩ ⟨hunit, le_rfl⟩
    have hwinc' : ‖y (t + 1) - y t + gradf (x t)‖ ≤ δ * b + (L : ℝ) * b := by
      have hone : t + 1 - t = 1 := by ring
      simp only [hone, norm_one, mul_one, w, one_smul, sub_self, zero_smul, add_zero] at hwinc
      convert hwinc using 2
      abel
    have hyinc : ‖y (t + 1) - y t‖ ≤ 2 * b + β * ((L : ℝ) * b) := by
      have heq : y (t + 1) - y t =
          (v (t + 1) - v t) + β • (gradf (x (t + 1)) - gradf (x t)) := by
        dsimp [y]
        rw [smul_sub]
        abel
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · linarith [norm_sub_le (v (t + 1)) (v t), hvsmall (t + 1) hunit, hvsmall t le_rfl]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
        exact mul_le_mul_of_nonneg_left (hgdiff (t + 1) ⟨hunit, le_rfl⟩) hβ.le
    have habs : ‖gradf (x t)‖ ≤ K * b := by
      have h := norm_sub_le (y (t + 1) - y t + gradf (x t)) (y (t + 1) - y t)
      rw [add_sub_cancel_left] at h
      calc
        _ ≤ _ := h
        _ ≤ (δ * b + (L : ℝ) * b) + (2 * b + β * ((L : ℝ) * b)) :=
          add_le_add hwinc' hyinc
        _ = K * b := by dsimp [K]; ring
    have hhalf : K * b ≤ η / 2 := by
      calc
        K * b ≤ K * (η / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        _ = η / 2 := by field_simp [hK.ne']
    linarith
  obtain ⟨xbar, -, σ, hσ, hxσ⟩ :=
    hxcompact.tendsto_subseq (x := fun n : ℕ => x n) (fun n =>
      subset_closure ⟨(n : ℝ), Set.mem_Ici.mpr (Nat.cast_nonneg n), rfl⟩)
  have htimeσ : Tendsto (fun n : ℕ => (σ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop
  have hxbar : gradf xbar = 0 := tendsto_nhds_unique
    (hgcont.continuousAt.tendsto.comp hxσ) (hg0.comp htimeσ)
  have hflim : Tendsto (fun t => f (x t)) atTop (nhds (sInf (Set.range Eforward))) := by
    have hkin := (hv0.norm.pow 2).div_const (2 : ℝ)
    simpa [E] using hElim.sub hkin
  have hElimit : sInf (Set.range Eforward) = f xbar := tendsto_nhds_unique
    (hflim.comp htimeσ) (hC2.continuous.continuousAt.tendsto.comp hxσ)
  rw [hElimit] at hflim hElim
  let Epert := fun μ t => E t + μ * inner ℝ (gradf (x t)) (v t)
  have hEpertLim (μ : ℝ) : Tendsto (Epert μ) atTop (nhds (f xbar)) := by
    have hcross := (hg0.inner hv0).const_mul μ
    simpa [Epert] using hElim.add hcross
  obtain ⟨B, hHbound, hlamD⟩ := hsmall
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hv0 ε hε
  let D := δ + β * B
  have hEpertDecrease (μ : ℝ) (hμ : 0 < μ) (hμβ : μ ≤ β) (hμD : μ * D ^ 2 ≤ γ)
      (t : ℝ) (ht : max T 1 ≤ t) :
      deriv (Epert μ) t ≤ -(γ / 2 * ‖v t‖ ^ 2 + μ / 2 * ‖gradf (x t)‖ ^ 2) := by
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right T 1).trans ht)
    have hvt := hT t ((le_max_left T 1).trans ht)
    rw [dist_zero_right] at hvt
    have hloc := hlocal (v t) hvt.le
    have hvD := (hderiv t ht0.le).2.hasDerivAt (Ici_mem_nhds ht0)
    have hkin : HasDerivAt (fun s => ‖v s‖ ^ 2 / 2) (inner ℝ (v t) (a t)) t := by
      convert (hvD.norm_sq.div_const (2 : ℝ)) using 1
      ring
    have hEpertD := (hkin.add (hfx t ht0)).add
      (((hgD t ht0).inner ℝ hvD).const_mul μ)
    have hh : 0 ≤ inner ℝ (hessf (x t) (v t)) (v t) := by
      rw [hhessf]
      exact convex_hessian_nonneg_of_directional_gradient f gradf hC2 hconvex hgradf (x t) (v t)
    let r := gradφ (v t) + β • hessf (x t) (v t)
    have hr : ‖r‖ ≤ D * ‖v t‖ := by
      have hHV := (fderiv ℝ gradf (x t)).le_opNorm (v t)
      rw [← hhessf] at hHV
      calc
        ‖r‖ ≤ ‖gradφ (v t)‖ + ‖β • hessf (x t) (v t)‖ := norm_add_le _ _
        _ ≤ δ * ‖v t‖ + β * (B * ‖v t‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hβ]
          exact add_le_add hloc.2 (mul_le_mul_of_nonneg_left
            (hHV.trans (mul_le_mul_of_nonneg_right (hHbound t ht0.le) (norm_nonneg _))) hβ.le)
        _ = D * ‖v t‖ := by dsimp [D]; ring
    have ha : a t = -r - gradf (x t) := by
      calc
        _ = (a t + gradφ (v t) + β • hessf (x t) (v t) + gradf (x t)) -
            r - gradf (x t) := by dsimp [r]; abel
        _ = _ := by rw [hODE t ht0, zero_sub]
    have hcross : inner ℝ (gradf (x t)) (a t) ≤
        D * ‖v t‖ * ‖gradf (x t)‖ - ‖gradf (x t)‖ ^ 2 := by
      rw [ha, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq]
      have hinner := (neg_le_abs (inner ℝ (gradf (x t)) r)).trans
        (abs_real_inner_le_norm _ _)
      have hmul := mul_le_mul_of_nonneg_left hr (norm_nonneg (gradf (x t)))
      linarith only [hinner, hmul, mul_comm (‖gradf (x t)‖) (D * ‖v t‖)]
    have hdamp := hloc.1.trans
      (damping_potential_le_inner_gradient φ hdampingPotential (v t) (gradφ (v t)) (hgradφ (v t)))
    have hodeInner := congrArg (fun q => inner ℝ q (v t)) (hODE t ht0)
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hodeInner
    have hYoung : μ * (D * ‖v t‖ * ‖gradf (x t)‖) ≤
        γ / 2 * ‖v t‖ ^ 2 + μ / 2 * ‖gradf (x t)‖ ^ 2 := by
      nlinarith only [mul_nonneg hμ.le (sq_nonneg (D * ‖v t‖ - ‖gradf (x t)‖)),
        mul_nonneg (sub_nonneg.mpr hμD) (sq_nonneg ‖v t‖)]
    rw [show deriv (Epert μ) t = _ from hEpertD.deriv, real_inner_comm (a t) (v t)]
    nlinarith only [hodeInner, hdamp, hYoung,
      mul_le_mul_of_nonneg_left hcross hμ.le, mul_nonneg (sub_nonneg.mpr hμβ) hh]
  let S := max T 1
  have hEpertAnti (μ : ℝ) (hμ : 0 < μ) (hμβ : μ ≤ β) (hμD : μ * D ^ 2 ≤ γ) :
      AntitoneOn (Epert μ) (Set.Ici S) := by
    have hS : 0 < S := zero_lt_one.trans_le (le_max_right T 1)
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact (hEcont.add (((hgcont.comp_continuousOn hxcont).inner hvcont).const_mul μ)).mono
        (fun t ht => hS.le.trans ht)
    · rw [interior_Ici]
      intro t ht
      have ht0 : 0 < t := hS.trans ht
      have hvD := (hderiv t ht0.le).2.hasDerivAt (Ici_mem_nhds ht0)
      exact ((hEdiff t ht0).add
        (((hgD t ht0).inner ℝ hvD).const_mul μ).differentiableAt).differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      exact (hEpertDecrease μ hμ hμβ hμD t ht.le).trans
        (neg_nonpos.mpr (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_nonneg (by positivity) (sq_nonneg _))))
  let phase := fun t : ℝ => WithLp.toLp 2 (x t, v t)
  let zbar := WithLp.toLp 2 (xbar, (0 : EuclideanSpace ℝ (Fin N)))
  have hphaseGradient (z q : WithLp 2 (EuclideanSpace ℝ (Fin N) ×
      EuclideanSpace ℝ (Fin N))) :
      inner ℝ (gradE z) q =
        inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp q).2 +
          inner ℝ (gradf (WithLp.ofLp z).1) (WithLp.ofLp q).1 +
          lam * (inner ℝ (gradf (WithLp.ofLp z).1) (WithLp.ofLp q).2 +
            inner ℝ (fderiv ℝ gradf (WithLp.ofLp z).1 (WithLp.ofLp q).1)
              (WithLp.ofLp z).2) := by
    let Ephase := fun z : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) =>
      let u := WithLp.ofLp z
      ‖u.2‖ ^ 2 / 2 + f u.1 + lam * inner ℝ (gradf u.1) u.2
    have hline (u w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :
        HasDerivAt (fun s : ℝ => u + s • w) w 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u)
    have hKL' : HasKLProperty Ephase gradE := hKL
    have hgradD : HasDerivAt (fun s : ℝ => Ephase (z + s • q))
        (inner ℝ (gradE z) q) 0 := by
      have hF : HasFDerivAt Ephase (fderiv ℝ Ephase z) (z + (0 : ℝ) • q) := by
        simpa using (hKL'.1 z).hasFDerivAt
      have h := hF.comp_hasDerivAt 0 (hline z q)
      simpa only [zero_smul, add_zero, hKL'.2.1] using h
    let X := fun s : ℝ => (WithLp.ofLp z).1 + s • (WithLp.ofLp q).1
    let V := fun s : ℝ => (WithLp.ofLp z).2 + s • (WithLp.ofLp q).2
    have hX : HasDerivAt X (WithLp.ofLp q).1 0 := by
      simpa [X] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.ofLp q).1).const_add (WithLp.ofLp z).1)
    have hV : HasDerivAt V (WithLp.ofLp q).2 0 := by
      simpa [V] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.ofLp q).2).const_add (WithLp.ofLp z).2)
    have hkin : HasDerivAt (fun s => ‖V s‖ ^ 2 / 2)
        (inner ℝ (WithLp.ofLp z).2 (WithLp.ofLp q).2) 0 := by
      convert hV.norm_sq.div_const (2 : ℝ) using 1
      simp [V] <;> ring
    have hXf : HasGradientAt f (gradf (X 0)) (X 0) := by
      rw [hRg]
      exact hasFDerivAt_iff_hasGradientAt.mp
        ((hC2.differentiable (by norm_num)) (X 0)).hasFDerivAt
    have hfD := hXf.hasFDerivAt.comp_hasDerivAt 0 hX
    have hgD' := (hgC1.differentiable (by norm_num) (X 0)).hasFDerivAt.comp_hasDerivAt 0 hX
    have henergyD := (hkin.add hfD).add ((hgD'.inner ℝ hV).const_mul lam)
    apply hgradD.unique
    simpa only [X, V, zero_smul, add_zero, Pi.add_apply, Function.comp_apply] using henergyD
  have hphaseCritical : gradE zbar = 0 := by
    have h := hphaseGradient zbar (gradE zbar)
    simpa [zbar, hxbar] using h
  have hphaseNorm (t : ℝ) (ht : 0 ≤ t) :
      ‖gradE (phase t)‖ ≤
        (1 + |lam| * (B + 1)) * (‖v t‖ + ‖gradf (x t)‖) := by
    let q := gradE (phase t)
    have hq := hphaseGradient (phase t) q
    change inner ℝ q q = inner ℝ (v t) (WithLp.ofLp q).2 +
      inner ℝ (gradf (x t)) (WithLp.ofLp q).1 +
      lam * (inner ℝ (gradf (x t)) (WithLp.ofLp q).2 +
        inner ℝ (fderiv ℝ gradf (x t) (WithLp.ofLp q).1) (v t)) at hq
    have hfst : ‖(WithLp.ofLp q).1‖ ≤ ‖q‖ := WithLp.norm_fst_le (p := 2) (α := _) q
    have hsnd : ‖(WithLp.ofLp q).2‖ ≤ ‖q‖ := WithLp.norm_snd_le (p := 2) (α := _) q
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hHbound t ht)
    have hvdir := (le_abs_self _).trans (abs_real_inner_le_norm (v t) (WithLp.ofLp q).2)
    have hgdir := (le_abs_self _).trans
      (abs_real_inner_le_norm (gradf (x t)) (WithLp.ofLp q).1)
    have hhdir := (abs_real_inner_le_norm
      (fderiv ℝ gradf (x t) (WithLp.ofLp q).1) (v t)).trans
      (mul_le_mul_of_nonneg_right
        (((fderiv ℝ gradf (x t)).le_opNorm (WithLp.ofLp q).1).trans
          (mul_le_mul (hHbound t ht) hfst (norm_nonneg _) hB0)) (norm_nonneg _))
    have hcross := (abs_add_le _ _).trans
      (add_le_add ((abs_real_inner_le_norm (gradf (x t)) (WithLp.ofLp q).2).trans
        (mul_le_mul_of_nonneg_left hsnd (norm_nonneg _))) hhdir)
    have hcross' := mul_le_mul_of_nonneg_left hcross (abs_nonneg lam)
    have hcross'' := le_abs_self
      (lam * (inner ℝ (gradf (x t)) (WithLp.ofLp q).2 +
        inner ℝ (fderiv ℝ gradf (x t) (WithLp.ofLp q).1) (v t)))
    rw [abs_mul] at hcross''
    have hnormsq : ‖q‖ ^ 2 ≤
        (1 + |lam| * (B + 1)) * (‖v t‖ + ‖gradf (x t)‖) * ‖q‖ := by
      rw [real_inner_self_eq_norm_sq] at hq
      nlinarith only [hq, hvdir, hgdir, hcross', hcross'',
        mul_le_mul_of_nonneg_left hsnd (norm_nonneg (v t)),
        mul_le_mul_of_nonneg_left hfst (norm_nonneg (gradf (x t))),
        mul_nonneg (abs_nonneg lam) (mul_nonneg (norm_nonneg (v t)) (norm_nonneg q)),
        mul_nonneg (abs_nonneg lam) (mul_nonneg hB0
          (mul_nonneg (norm_nonneg (gradf (x t))) (norm_nonneg q)))]
    change ‖q‖ ≤ _
    rcases eq_or_lt_of_le (norm_nonneg q) with hzero | hpos
    · rw [← hzero]
      positivity
    · exact (mul_le_mul_iff_of_pos_right hpos).mp (by simpa only [pow_two] using hnormsq)
  let K := 1 + |lam| * (B + 1)
  have hangle (hlam : 0 < lam) (hlamβ : lam ≤ β) (hlamD : lam * D ^ 2 ≤ γ) :
      ∃ α > 0, ∀ t ≥ S, α * ‖gradE (phase t)‖ * ‖v t‖ ≤ -deriv (Epert lam) t := by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hHbound 0 le_rfl)
    have hK : 0 < K := by dsimp [K]; positivity
    let m := min γ lam / 2
    have hm : 0 < m := half_pos (lt_min hγ hlam)
    have hmγ : m ≤ γ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hmlam : m ≤ lam / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    let α := m / (2 * K)
    have hα : 0 < α := by dsimp [α]; positivity
    refine ⟨α, hα, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T 1).trans ht)
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hphaseNorm t ht0) hα.le) (norm_nonneg (v t))
    have hcoeff : α * K = m / 2 := by dsimp [α]; field_simp [hK.ne']
    change α * ‖gradE (phase t)‖ * ‖v t‖ ≤
      α * (K * (‖v t‖ + ‖gradf (x t)‖)) * ‖v t‖ at hprod
    rw [← mul_assoc α K, hcoeff] at hprod
    have hquad : m / 2 * (‖v t‖ + ‖gradf (x t)‖) * ‖v t‖ ≤
        m * ‖v t‖ ^ 2 + m * ‖gradf (x t)‖ ^ 2 := by
      nlinarith only [mul_nonneg hm.le (sq_nonneg (‖v t‖ - ‖gradf (x t)‖)),
        mul_nonneg hm.le (sq_nonneg ‖v t‖), mul_nonneg hm.le (sq_nonneg ‖gradf (x t)‖)]
    have hdiss := hEpertDecrease lam hlam hlamβ hlamD t ht
    linarith only [hprod, hquad, hdiss,
      mul_le_mul_of_nonneg_right hmγ (sq_nonneg ‖v t‖),
      mul_le_mul_of_nonneg_right hmlam (sq_nonneg ‖gradf (x t)‖)]
  obtain ⟨η, hη, U, hU, θ, hθcont, hθconcave, hθmono, hθnonneg, hθzero,
    θext, hθeq, hθsmooth, hθKL⟩ := hKL.2.2 zbar hphaseCritical
  let gap := fun t => Epert lam t - f xbar
  have hlocalSpeed {α : ℝ} (hα : 0 < α)
      (hangle' : ∀ t ≥ S, α * ‖gradE (phase t)‖ * ‖v t‖ ≤ -deriv (Epert lam) t)
      (t : ℝ) (ht : S ≤ t) (hUt : phase t ∈ U) (hgap : gap t ∈ Set.Ioo 0 η) :
      α * ‖v t‖ ≤ -deriv (θext ∘ gap) t := by
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right T 1).trans ht)
    have hpos : f xbar < Epert lam t := sub_pos.mp hgap.1
    have hlt : Epert lam t < f xbar + η := by linarith [hgap.2]
    have hkl := hθKL (phase t) hUt
      (by simpa [phase, zbar, Epert, E] using hpos)
      (by simpa [phase, zbar, Epert, E] using hlt)
    have hkl' : 1 ≤ deriv θext (gap t) * ‖gradE (phase t)‖ := by
      simpa [phase, zbar, gap, Epert, E] using hkl
    have hθDnonneg : 0 ≤ deriv θext (gap t) := by
      by_contra! h
      linarith only [hkl', mul_nonpos_of_nonpos_of_nonneg h.le
        (norm_nonneg (gradE (phase t)))]
    have hvD := (hderiv t ht0.le).2.hasDerivAt (Ici_mem_nhds ht0)
    have hEPdiff : DifferentiableAt ℝ (Epert lam) t :=
      (hEdiff t ht0).add (((hgD t ht0).inner ℝ hvD).const_mul lam).differentiableAt
    have hgapD : HasDerivAt gap (deriv (Epert lam) t) t := hEPdiff.hasDerivAt.sub_const _
    have hθD : HasDerivAt θext (deriv θext (gap t)) (gap t) :=
      ((hθsmooth.differentiableOn one_ne_zero (gap t) hgap).differentiableAt
        (isOpen_Ioo.mem_nhds hgap)).hasDerivAt
    rw [(hθD.comp t hgapD).deriv]
    calc
      α * ‖v t‖ ≤ (deriv θext (gap t) * ‖gradE (phase t)‖) * (α * ‖v t‖) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hkl'
          (mul_nonneg hα.le (norm_nonneg _))
      _ = deriv θext (gap t) * (α * ‖gradE (phase t)‖ * ‖v t‖) := by ring
      _ ≤ deriv θext (gap t) * (-deriv (Epert lam) t) :=
        mul_le_mul_of_nonneg_left (hangle' t ht) hθDnonneg
      _ = _ := mul_neg _ _
  obtain ⟨α, hα, hαangle⟩ := hangle hlam hlamβ hlamD
  have hgapnonneg (t : ℝ) (ht : S ≤ t) : 0 ≤ gap t := by
    have htail := hEpertAnti lam hlam hlamβ hlamD
    apply sub_nonneg.mpr
    exact le_of_tendsto (hEpertLim lam) ((eventually_ge_atTop t).mono fun s hs =>
      htail ht (ht.trans hs) hs)
  let Θ := θext ∘ gap
  have hgapcont : ContinuousOn gap (Set.Ici 0) :=
    (hEcont.add (((hgcont.comp_continuousOn hxcont).inner hvcont).const_mul lam)).sub continuousOn_const
  have hlocalDistance {r s : ℝ} (hr : S ≤ r) (hrs : r ≤ s)
      (hdom : ∀ t ∈ Set.Icc r s, gap t ∈ Set.Ico 0 η)
      (hgood : ∀ t ∈ Set.Ioo r s, phase t ∈ U ∧ gap t ∈ Set.Ioo 0 η) :
      α * ‖x s - x r‖ ≤ Θ r - Θ s := by
    let q := x s - x r
    have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_right T 1).trans hr)
    have hΘcont : ContinuousOn Θ (Set.Icc r s) := by
      apply (hθcont.comp (hgapcont.mono fun t ht => hr0.le.trans ht.1) hdom).congr
      intro t ht
      exact hθeq ⟨gap t, hdom t ht⟩
    have hθD (t : ℝ) (ht : t ∈ Set.Ioo r s) : HasDerivAt Θ (deriv Θ t) t := by
      have ht0 := hr0.trans ht.1
      have hvD := (hderiv t ht0.le).2.hasDerivAt (Ici_mem_nhds ht0)
      have hEPdiff : DifferentiableAt ℝ (Epert lam) t :=
        (hEdiff t ht0).add (((hgD t ht0).inner ℝ hvD).const_mul lam).differentiableAt
      have hgapD := hEPdiff.hasDerivAt.sub_const (f xbar)
      have hmem := (hgood t ht).2
      have hθDiff := (hθsmooth.differentiableOn one_ne_zero (gap t) hmem).differentiableAt
        (isOpen_Ioo.mem_nhds hmem)
      exact (hθDiff.comp t hgapD.differentiableAt).hasDerivAt
    let W := fun t => α * inner ℝ q (x t) + ‖q‖ * Θ t
    have hWcont : ContinuousOn W (Set.Icc r s) :=
      ((continuousOn_const.inner (hxcont.mono fun t ht => hr0.le.trans ht.1)).const_mul α).add
        (hΘcont.const_mul ‖q‖)
    have hWD (t : ℝ) (ht : t ∈ Set.Ioo r s) :
        HasDerivAt W (α * inner ℝ q (v t) + ‖q‖ * deriv Θ t) t := by
      have ht0 := hr0.trans ht.1
      have hxD := (hderiv t ht0.le).1.hasDerivAt (Ici_mem_nhds ht0)
      simpa using (((hasDerivAt_const t q).inner ℝ hxD).const_mul α).add
        ((hθD t ht).const_mul ‖q‖)
    have hWanti : AntitoneOn W (Set.Icc r s) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc r s) hWcont
      · rw [interior_Icc]
        intro t ht
        exact (hWD t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hWD t ht).deriv]
        have hspeed := hlocalSpeed hα hαangle t (hr.trans ht.1.le)
          (hgood t ht).1 (hgood t ht).2
        have hinner := (le_abs_self _).trans (abs_real_inner_le_norm q (v t))
        change α * ‖v t‖ ≤ -deriv Θ t at hspeed
        nlinarith only [mul_le_mul_of_nonneg_left hinner hα.le,
          mul_le_mul_of_nonneg_left hspeed (norm_nonneg q)]
    have hend := hWanti ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
    have hsq : α * ‖q‖ ^ 2 ≤ ‖q‖ * (Θ r - Θ s) := by
      change α * inner ℝ q (x s) + ‖q‖ * Θ s ≤
        α * inner ℝ q (x r) + ‖q‖ * Θ r at hend
      have hinner : inner ℝ q (x s) - inner ℝ q (x r) = ‖q‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      linarith only [hend, congrArg (α * ·) hinner]
    change α * ‖q‖ ≤ Θ r - Θ s
    rcases eq_or_lt_of_le (norm_nonneg q) with hzero | hq
    · rw [← hzero, mul_zero, sub_nonneg]
      have hreact := hEpertAnti lam hlam hlamβ hlamD hr (hr.trans hrs) hrs
      have hgs : gap s ≤ gap r := sub_le_sub_right hreact _
      change θext (gap s) ≤ θext (gap r)
      rw [hθeq ⟨gap s, hdom s ⟨hrs, le_rfl⟩⟩, hθeq ⟨gap r, hdom r ⟨le_rfl, hrs⟩⟩]
      exact hθmono (hdom s ⟨hrs, le_rfl⟩) (hdom r ⟨le_rfl, hrs⟩) hgs
    · apply (mul_le_mul_iff_of_pos_left hq).mp
      simpa only [pow_two, mul_left_comm, mul_assoc] using hsq
  have hSpos : 0 < S := zero_lt_one.trans_le (le_max_right T 1)
  have htailInt (r : ℝ) (hr : 0 ≤ r)
      (htail : IntegrableOn (fun t => ‖v t‖) (Set.Ioi r)) :
      IntegrableOn (fun t => ‖v t‖) (Set.Ici 0) := by
    have hprefix : IntegrableOn (fun t => ‖v t‖) (Set.Icc 0 r) :=
      (hvcont.norm.mono (fun _ ht => ht.1)).integrableOn_Icc
    refine (hprefix.union htail).mono_set ?_
    intro t ht
    rcases le_or_gt t r with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  by_cases hhit : ∃ r ≥ S, gap r = 0
  · obtain ⟨r, hr, hzero⟩ := hhit
    have hflat (t : ℝ) (ht : r ≤ t) : Epert lam t = f xbar := by
      have hanti := hEpertAnti lam hlam hlamβ hlamD hr (hr.trans ht) ht
      have hnonneg := hgapnonneg t (hr.trans ht)
      change Epert lam r - f xbar = 0 at hzero
      change 0 ≤ Epert lam t - f xbar at hnonneg
      linarith only [hanti, hnonneg, hzero]
    have hvz (t : ℝ) (ht : r < t) : v t = 0 := by
      have heq : Epert lam =ᶠ[nhds t] fun _ => f xbar := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        exact hflat u (Set.mem_Ioi.mp hu).le
      have hd := ((hasDerivAt_const t (f xbar)).congr_of_eventuallyEq heq).deriv
      have hdiss := hEpertDecrease lam hlam hlamβ hlamD t (hr.trans ht.le)
      rw [hd] at hdiss
      by_contra hn
      linarith only [hdiss, mul_pos (half_pos hγ) (pow_pos (norm_pos_iff.mpr hn) 2),
        mul_nonneg (half_pos hlam).le (sq_nonneg ‖gradf (x t)‖)]
    have hxflat (t : ℝ) (ht : r + 1 ≤ t) : x t = x (r + 1) := by
      have hr' : r < r + 1 := lt_add_of_pos_right r zero_lt_one
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Set.Icc (r + 1) t) (f := x) (f' := v) (C := 0)
        (fun u hu => (hderiv u (hSpos.le.trans (hr.trans (hr'.le.trans hu.1)))).1.mono
          (fun _ hz => hSpos.le.trans (hr.trans (hr'.le.trans hz.1))))
        (fun u hu => by simp [hvz u (hr'.trans_le hu.1)])
        (convex_Icc (r + 1) t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
    have hxr : Tendsto x atTop (nhds (x (r + 1))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop (r + 1)).mono fun t ht => (hxflat t ht).symm)
    have hsame : x (r + 1) = xbar := tendsto_nhds_unique (hxr.comp htimeσ) hxσ
    have hint : IntegrableOn (fun t => ‖v t‖) (Set.Ioi r) :=
      integrableOn_zero.congr_fun (fun t ht => by simp [hvz t ht]) measurableSet_Ioi
    refine ⟨xbar, hsame ▸ hxr, hxbar, htailInt r (hSpos.le.trans hr) hint, hv0,
      α, hα, η, hη, U, hU, θ, hθcont, hθconcave, hθmono, hθnonneg, hθzero,
      ⟨θext, hθeq, hθsmooth, hθKL⟩, (eventually_ge_atTop S).mono hαangle, ?_⟩
    filter_upwards [eventually_ge_atTop (r + 1)] with t ht
    have hrt : r ≤ t := (le_add_of_nonneg_right zero_le_one).trans ht
    suffices h : ‖x t - xbar‖ ≤ (1 / α) * θ (gap t) by
      simpa [gap, Epert, E] using h
    have hgzero : gap t = 0 := sub_eq_zero.mpr (hflat t hrt)
    simp [hxflat t ht, hsame, hgzero, hθzero]
  have hpositive (t : ℝ) (ht : S ≤ t) : 0 < gap t :=
    lt_of_le_of_ne (hgapnonneg t ht) (fun hz => hhit ⟨t, ht, hz.symm⟩)
  have hgLim : Tendsto gap atTop (nhds 0) := by
    simpa [gap] using (hEpertLim lam).sub_const (f xbar)
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 hgLim η hη
  have hdom (t : ℝ) (ht : max S R ≤ t) : gap t ∈ Set.Ico 0 η := by
    refine ⟨hgapnonneg t ((le_max_left S R).trans ht), ?_⟩
    exact (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hR t ((le_max_right S R).trans ht))
  have hΘlim : Tendsto Θ atTop (nhds 0) := by
    have hevent : ∀ᶠ t in atTop, gap t ∈ Set.Ico 0 η :=
      (eventually_ge_atTop (max S R)).mono fun t ht => hdom t ht
    have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within gap hgLim hevent
    have hcomp := (hθcont 0 ⟨le_rfl, hη⟩).tendsto.comp hwithin
    rw [hθzero] at hcomp
    exact hcomp.congr' (hevent.mono fun t ht => (hθeq ⟨gap t, ht⟩).symm)
  obtain ⟨b, hb, hbU⟩ := Metric.mem_nhds_iff.mp hU
  let d := b / 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hball (t : ℝ) (hx : ‖x t - xbar‖ < d) (hv : ‖v t‖ < d) : phase t ∈ U := by
    apply hbU
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : phase t - zbar =
        WithLp.toLp 2 (x t - xbar, (0 : EuclideanSpace ℝ (Fin N))) +
        WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin N)), v t) := by
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> simp [phase, zbar, WithLp.equiv]
    rw [heq]
    have hnorm := norm_add_le
      (WithLp.toLp 2 (x t - xbar, (0 : EuclideanSpace ℝ (Fin N))))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin N)), v t))
    have hnorm' : ‖WithLp.toLp 2 (x t - xbar, (0 : EuclideanSpace ℝ (Fin N))) +
          WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin N)), v t)‖ ≤
        ‖x t - xbar‖ + ‖v t‖ := by simpa using hnorm
    exact hnorm'.trans_lt (by dsimp [d] at hx hv; linarith)
  obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.1 hv0 d hd
  obtain ⟨P, hP⟩ := Metric.tendsto_atTop.1 hΘlim (α * (d / 2)) (by positivity)
  have hnear : ∀ᶠ n in atTop, ‖x (σ n) - xbar‖ < d / 2 := by
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hxσ (d / 2) (by positivity)
    exact (eventually_ge_atTop J).mono fun n hn => by simpa [dist_eq_norm] using hJ n hn
  obtain ⟨n, hn, hxn⟩ := ((htimeσ.eventually
    (eventually_ge_atTop (max (max S R) (max Q P)))).and hnear).exists
  let r : ℝ := σ n
  have hr : max S R ≤ r := (le_max_left _ _).trans hn
  have hrS : S ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := hSpos.trans_le hrS
  have hrQ : Q ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hrP : P ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hrsmall : Θ r < α * (d / 2) :=
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hP r hrP)
  let xforward := fun t : ℝ => x (max t 0)
  have hxf : Continuous xforward := by
    apply hxcont.comp_continuous (continuous_id.max continuous_const)
    intro t
    exact Set.mem_Ici.mpr (le_max_right t 0)
  have htrap (t : ℝ) (ht : r ≤ t) : ‖x t - xbar‖ < d := by
    by_contra! hbad
    let bad := Set.Icc r t ∩ {u | d ≤ ‖xforward u - xbar‖}
    have hclosed : IsClosed {u | d ≤ ‖xforward u - xbar‖} :=
      isClosed_le continuous_const (hxf.sub continuous_const).norm
    have hbadmem : t ∈ bad := ⟨⟨ht, le_rfl⟩, by
      simpa [xforward, max_eq_left (hr0.le.trans ht)] using hbad⟩
    obtain ⟨s, hs, hsmin⟩ := (isCompact_Icc.inter_right hclosed).exists_isMinOn
      ⟨t, hbadmem⟩ continuous_id.continuousOn
    have hs' : s ∈ bad := hs
    have hrs : r ≤ s := hs'.1.1
    have hdist := hlocalDistance hrS hrs (fun u hu => hdom u (hr.trans hu.1)) (by
      intro u hu
      have hur : r ≤ u := hu.1.le
      have hu0 := hr0.le.trans hur
      have ht' := hdom u (hr.trans hur)
      have hvsmall : ‖v u‖ < d := by simpa using hQ u (hrQ.trans hur)
      refine ⟨hball u ?_ hvsmall, hpositive u (hrS.trans hur), ht'.2⟩
      by_contra! h
      have huBad : u ∈ bad := ⟨⟨hur, hu.2.le.trans hs'.1.2⟩, by
        simpa [xforward, max_eq_left hu0] using h⟩
      exact (not_le_of_gt hu.2) (hsmin huBad))
    have hΘs : 0 ≤ Θ s := by
      change 0 ≤ θext (gap s)
      rw [hθeq ⟨gap s, hdom s (hr.trans hrs)⟩]
      exact hθnonneg _ (hdom s (hr.trans hrs))
    have hxs : ‖x s - x r‖ < d / 2 :=
      (mul_lt_mul_iff_of_pos_left hα).mp (by linarith only [hdist, hrsmall, hΘs])
    have htri : ‖x s - xbar‖ ≤ ‖x s - x r‖ + ‖x r - xbar‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsbad : d ≤ ‖x s - xbar‖ := by
      simpa [xforward, max_eq_left (hr0.le.trans hrs)] using hs'.2
    linarith only [htri, hxs, hxn, hsbad]
  have hgood (t : ℝ) (ht : r ≤ t) : phase t ∈ U ∧ gap t ∈ Set.Ioo 0 η :=
    ⟨hball t (htrap t ht) (by simpa using hQ t (hrQ.trans ht)),
      hpositive t (hrS.trans ht), (hdom t (hr.trans ht)).2⟩
  have hΘdiff (t : ℝ) (ht : r ≤ t) : HasDerivAt Θ (deriv Θ t) t := by
    have ht0 := hr0.trans_le ht
    have hvD := (hderiv t ht0.le).2.hasDerivAt (Ici_mem_nhds ht0)
    have hEPdiff : DifferentiableAt ℝ (Epert lam) t :=
      (hEdiff t ht0).add (((hgD t ht0).inner ℝ hvD).const_mul lam).differentiableAt
    have hgapD := hEPdiff.hasDerivAt.sub_const (f xbar)
    have hmem := (hgood t ht).2
    exact (((hθsmooth.differentiableOn one_ne_zero (gap t) hmem).differentiableAt
      (isOpen_Ioo.mem_nhds hmem)).comp t hgapD.differentiableAt).hasDerivAt
  have hspeed (t : ℝ) (ht : r ≤ t) : α * ‖v t‖ ≤ -deriv Θ t :=
    hlocalSpeed hα hαangle t (hrS.trans ht) (hgood t ht).1 (hgood t ht).2
  have hΘint : IntegrableOn (deriv Θ) (Set.Ioi r) :=
    integrableOn_Ioi_deriv_of_nonpos' hΘdiff (fun t ht => by
      linarith only [hspeed t (Set.mem_Ioi.mp ht).le, mul_nonneg hα.le (norm_nonneg (v t))]) hΘlim
  have hspeedInt : IntegrableOn (fun t => ‖v t‖) (Set.Ioi r) := by
    have hvcontTail : ContinuousOn (fun t => ‖v t‖) (Set.Ioi r) :=
      hvcont.norm.mono fun t ht => hr0.le.trans (Set.mem_Ioi.mp ht).le
    apply (hΘint.neg.const_mul α⁻¹).mono'
      (hvcontTail.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := r))] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← div_eq_inv_mul, le_div_iff₀ hα, mul_comm]
    exact hspeed t (Set.mem_Ioi.mp ht).le
  have hrate (t : ℝ) (ht : r ≤ t) : α * ‖x t - xbar‖ ≤ Θ t := by
    have hconstX : Tendsto (fun _ : ℕ => x t) atTop (nhds (x t)) := tendsto_const_nhds
    have hseq : Tendsto (fun j : ℕ => α * ‖x (σ j) - x t‖) atTop
        (nhds (α * ‖xbar - x t‖)) :=
      (hxσ.sub hconstX).norm.const_mul α
    have hdist (j : ℕ) (hj : t ≤ (σ j : ℝ)) :
        α * ‖x (σ j) - x t‖ ≤ Θ t - Θ (σ j) :=
      hlocalDistance (hrS.trans ht) hj (fun u hu => hdom u (hr.trans (ht.trans hu.1)))
        (fun u hu => hgood u (ht.trans hu.1.le))
    have hconstΘ : Tendsto (fun _ : ℕ => Θ t) atTop (nhds (Θ t)) := tendsto_const_nhds
    have hlimit := le_of_tendsto_of_tendsto hseq
      (hconstΘ.sub (hΘlim.comp htimeσ))
      ((htimeσ.eventually (eventually_ge_atTop t)).mono fun j hj => hdist j hj)
    simpa [norm_sub_rev] using hlimit
  have hxlim : Tendsto x atTop (nhds xbar) := by
    apply Metric.tendsto_atTop.2
    intro e he
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hΘlim (α * e) (mul_pos hα he)
    refine ⟨max r K, fun t ht => ?_⟩
    rw [dist_eq_norm]
    apply (mul_lt_mul_iff_of_pos_left hα).mp
    exact (hrate t ((le_max_left r K).trans ht)).trans_lt
      ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hK t ((le_max_right r K).trans ht)))
  refine ⟨xbar, hxlim, hxbar, htailInt r hr0.le hspeedInt, hv0,
    α, hα, η, hη, U, hU, θ, hθcont, hθconcave, hθmono, hθnonneg, hθzero,
    ⟨θext, hθeq, hθsmooth, hθKL⟩, (eventually_ge_atTop S).mono hαangle, ?_⟩
  filter_upwards [eventually_ge_atTop r] with t ht
  suffices h : ‖x t - xbar‖ ≤ (1 / α) * θ (gap t) by
    simpa [gap, Epert, E] using h
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hα).mpr
  rw [mul_comm]
  have h := hrate t ht
  change α * ‖x t - xbar‖ ≤ θext (gap t) at h
  rwa [hθeq ⟨gap t, hdom t (hr.trans ht)⟩] at h
