import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_12

open Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem strong_support {f : H → ℝ} {γ : ℝ}
    (hf : Differentiable ℝ f) (hstrong : StrongConvexOn (univ : Set H) γ f) (z w : H) :
    inner ℝ (gradient f z) (w - z) + γ / 2 * ‖w - z‖ ^ 2 ≤ f w - f z := by
  let p : ℝ → H := AffineMap.lineMap z w
  have hconvex : ConvexOn ℝ univ (fun s : ℝ ↦ f (p s) - γ / 2 * ‖p s‖ ^ 2) := by
    simpa only [p, Function.comp_apply, preimage_univ] using
      (strongConvexOn_iff_convex.mp hstrong).comp_affineMap (AffineMap.lineMap z w)
  have hp : HasDerivAt p (w - z) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) z).add
      ((hasDerivAt_id 0).smul_const (w - z)) using 1
    · ext s
      simp [p, AffineMap.lineMap_apply_module']
      module
    · simp
  have hfz := (hasGradientAt_iff_hasFDerivAt.mp ((hf z).hasGradientAt))
  have hfp : HasDerivAt (fun s ↦ f (p s)) (inner ℝ (gradient f z) (w - z)) 0 := by
    have hp0 : p 0 = z := by simp [p]
    have hfz' : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f z)) (p 0) := by
      rwa [hp0]
    simpa only [InnerProductSpace.toDual_apply_apply] using hfz'.comp_hasDerivAt 0 hp
  have hqp : HasDerivAt (fun s ↦ γ / 2 * ‖p s‖ ^ 2) (γ * inner ℝ z (w - z)) 0 := by
    convert hp.norm_sq.const_mul (γ / 2) using 1
    simp [p]
    ring
  have hslope := hconvex.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1)
    zero_lt_one (hfp.sub hqp)
  have hslope' : inner ℝ (gradient f z) (w - z) - γ * inner ℝ z (w - z) ≤
      (f w - γ / 2 * ‖w‖ ^ 2) - (f z - γ / 2 * ‖z‖ ^ 2) := by
    simpa [slope, p] using hslope
  simp only [inner_sub_right, real_inner_self_eq_norm_sq] at hslope' ⊢
  rw [norm_sub_sq_real]
  rw [real_inner_comm w z] at hslope'
  nlinarith

omit [CompleteSpace H] in
private theorem young_damping (u g d : H) {L θ : ℝ}
    (hθ : 0 < θ) (hL : ‖d‖ ≤ L * ‖u‖) :
    -inner ℝ d g ≤ θ / 2 * ‖g‖ ^ 2 + L ^ 2 / (2 * θ) * ‖u‖ ^ 2 := by
  have hcross : -inner ℝ d g ≤ L * ‖u‖ * ‖g‖ := calc
    -inner ℝ d g = inner ℝ (-d) g := (inner_neg_left ..).symm
    _ ≤ ‖-d‖ * ‖g‖ := real_inner_le_norm _ _
    _ ≤ L * ‖u‖ * ‖g‖ := by
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  refine hcross.trans ?_
  apply (mul_le_mul_iff_left₀ (show 0 < 2 * θ by positivity)).mp
  have heq : (θ / 2 * ‖g‖ ^ 2 + L ^ 2 / (2 * θ) * ‖u‖ ^ 2) * (2 * θ) =
      θ ^ 2 * ‖g‖ ^ 2 + L ^ 2 * ‖u‖ ^ 2 := by
    field_simp
  rw [heq]
  nlinarith [sq_nonneg (θ * ‖g‖ - L * ‖u‖)]

private theorem exponential_energy {E D : ℝ → ℝ} {T μ : ℝ} (hT : 0 ≤ T)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (D t) (Ici 0) t)
    (hdec : ∀ t, T ≤ t → D t + μ * E t ≤ 0) :
    ∀ t, T ≤ t → E t ≤ E T * Real.exp (-μ * (t - T)) := by
  let W (t : ℝ) := Real.exp (μ * t) * E t
  have hW (t : ℝ) (ht : t ∈ Ici T) :
      HasDerivWithinAt W (Real.exp (μ * t) * (D t + μ * E t)) (Ici T) t := by
    have hex := ((hasDerivAt_id t).const_mul μ).exp.hasDerivWithinAt (s := Ici T)
    have hs : Ici T ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hT
    convert hex.mul ((hE t (hT.trans ht)).mono hs) using 1
    simp
    ring
  have hanti : AntitoneOn W (Ici T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun t ht ↦ (hW t ht).continuousWithinAt)
      (fun t ht ↦ (hW t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (hdec t (interior_subset ht)))
  intro t ht
  have h := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  change Real.exp (μ * t) * E t ≤ Real.exp (μ * T) * E T at h
  have hex : Real.exp (-μ * (t - T)) * Real.exp (μ * t) = Real.exp (μ * T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (μ * t))).mp
  calc
    E t * Real.exp (μ * t) ≤ Real.exp (μ * T) * E T := by simpa [mul_comm] using h
    _ = E T * Real.exp (-μ * (t - T)) * Real.exp (μ * t) := by rw [mul_assoc, hex, mul_comm]

/-- Remark 8 for the explicit Hessian-damped dynamics with damping on the velocity.
The pointwise estimate uses the two damping bounds at the time in question.
Uniform bounds on a tail and positive dissipation coefficients give the rates. -/
theorem alternative_system_rate_remark
    (f φ : H → ℝ) (x v a : ℝ → H) (xbar : H)
    (α β L θ γ : ℝ) (_hα : 0 < α) (hβ : 0 < β) (_hL : 0 ≤ L) (hθ : 0 < θ) (hγ : 0 < γ)
    (hf : ContDiff ℝ 2 f) (_hφ : Differentiable ℝ φ) (_hdamping : IsDampingPotential φ)
    (hstrong : StrongConvexOn (univ : Set H) γ f) (hmin : ∀ z, f xbar ≤ f z)
    (hlipschitz : ∀ C : Set H, Bornology.IsBounded C → ∃ K : NNReal,
      LipschitzOnWith K (gradient f) C)
    (hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt x (v t) (Ici 0) t ∧
      HasDerivWithinAt v (a t) (Ici 0) t)
    (hODE : ∀ t, 0 ≤ t →
      a t + gradient φ (v t) + β • fderiv ℝ (gradient f) (x t) (v t) +
        gradient f (x t) = 0) :
    let g (t : ℝ) := gradient f (x t)
    let d (t : ℝ) := gradient φ (v t)
    let E (t : ℝ) := 1 / 2 * ‖v t + β • g t‖ ^ 2 + f (x t) - f xbar
    let D (t : ℝ) := -inner ℝ (v t) (d t) - β * inner ℝ (d t) (g t) - β * ‖g t‖ ^ 2
    let kv := α - β * L ^ 2 / (2 * θ)
    let kg := β * (1 - θ / 2)
    (∀ t, 0 ≤ t → HasDerivWithinAt E (D t) (Ici 0) t ∧
      (α * ‖v t‖ ^ 2 ≤ inner ℝ (v t) (d t) → ‖d t‖ ≤ L * ‖v t‖ →
        D t ≤ -α * ‖v t‖ ^ 2 + β * θ / 2 * ‖g t‖ ^ 2 +
          β * L ^ 2 / (2 * θ) * ‖v t‖ ^ 2 - β * ‖g t‖ ^ 2 ∧
        D t ≤ -kv * ‖v t‖ ^ 2 - kg * ‖g t‖ ^ 2)) ∧
    (∀ T, 0 ≤ T → 0 < kv → 0 < kg →
      (∀ t, T ≤ t → α * ‖v t‖ ^ 2 ≤ inner ℝ (v t) (d t) ∧ ‖d t‖ ≤ L * ‖v t‖) →
      ∃ C rate : ℝ, 0 < C ∧ 0 < rate ∧ ∀ t, T ≤ t →
        f (x t) - f xbar ≤ C * Real.exp (-rate * (t - T)) ∧
        ‖x t - xbar‖ ≤ C * Real.exp (-rate * (t - T)) ∧
        ‖v t + β • g t‖ ≤ C * Real.exp (-rate * (t - T)) ∧
        ‖v t‖ ≤ C * Real.exp (-rate * (t - T)) ∧
        ‖g t‖ ≤ C * Real.exp (-rate * (t - T))) := by
  dsimp only
  let g (t : ℝ) := gradient f (x t)
  let d (t : ℝ) := gradient φ (v t)
  let ξ (t : ℝ) := v t + β • g t
  let E (t : ℝ) := 1 / 2 * ‖ξ t‖ ^ 2 + f (x t) - f xbar
  let D (t : ℝ) := -inner ℝ (v t) (d t) - β * inner ℝ (d t) (g t) - β * ‖g t‖ ^ 2
  let kv := α - β * L ^ 2 / (2 * θ)
  let kg := β * (1 - θ / 2)
  have hfd := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ (gradient f) := by
    have h := hf.fderiv_right (m := 1) (by norm_num)
    exact (InnerProductSpace.toDual ℝ H).symm.differentiable.comp (h.differentiable (by norm_num))
  have hE (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (D t) (Ici 0) t := by
    obtain ⟨hx, hv⟩ := hderiv t ht
    have hg := (hgd (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx
    have hξ : HasDerivWithinAt ξ (-d t - g t) (Ici 0) t := by
      have heq : a t + β • fderiv ℝ (gradient f) (x t) (v t) = -d t - g t := by
        have h := hODE t ht
        change a t + d t + β • fderiv ℝ (gradient f) (x t) (v t) + g t = 0 at h
        calc
          _ = (a t + d t + β • fderiv ℝ (gradient f) (x t) (v t) + g t) - d t - g t := by
            abel
          _ = _ := by rw [h, zero_sub]
      rw [← heq]
      exact hv.add (hg.const_smul β)
    have hfx : HasDerivWithinAt (fun s ↦ f (x s)) (inner ℝ (g t) (v t)) (Ici 0) t := by
      simpa [g, InnerProductSpace.toDual_apply_apply] using
        (hasGradientAt_iff_hasFDerivAt.mp (hfd (x t)).hasGradientAt).comp_hasDerivWithinAt t hx
    convert ((hξ.norm_sq.const_mul (1 / 2 : ℝ)).add hfx).sub_const (f xbar) using 1
    simp only [ξ, D, inner_add_left, inner_sub_right, inner_neg_right, real_inner_smul_left,
      real_inner_comm (v t) (g t), real_inner_comm (g t) (d t), real_inner_self_eq_norm_sq]
    ring
  have hestimate (t : ℝ) (hal : α * ‖v t‖ ^ 2 ≤ inner ℝ (v t) (d t))
      (hl : ‖d t‖ ≤ L * ‖v t‖) :
      D t ≤ -α * ‖v t‖ ^ 2 + β * θ / 2 * ‖g t‖ ^ 2 +
        β * L ^ 2 / (2 * θ) * ‖v t‖ ^ 2 - β * ‖g t‖ ^ 2 ∧
      D t ≤ -kv * ‖v t‖ ^ 2 - kg * ‖g t‖ ^ 2 := by
    have hy := mul_le_mul_of_nonneg_left (young_damping (v t) (g t) (d t) hθ hl) hβ.le
    have hi : D t ≤ -α * ‖v t‖ ^ 2 + β * θ / 2 * ‖g t‖ ^ 2 +
        β * L ^ 2 / (2 * θ) * ‖v t‖ ^ 2 - β * ‖g t‖ ^ 2 := by
      calc
        D t ≤ -(α * ‖v t‖ ^ 2) + β * (θ / 2 * ‖g t‖ ^ 2 +
            L ^ 2 / (2 * θ) * ‖v t‖ ^ 2) - β * ‖g t‖ ^ 2 := by
          dsimp [D]
          linarith only [hal, hy]
        _ = _ := by ring
    refine ⟨hi, hi.trans_eq ?_⟩
    dsimp [kv, kg]
    ring
  refine ⟨fun t ht ↦ ⟨hE t ht, hestimate t⟩, ?_⟩
  intro T hT hkv hkg htail
  have hzero : gradient f xbar = 0 := by
    have hloc : IsLocalMin f xbar := Filter.Eventually.of_forall hmin
    have hz := hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.mp (hfd xbar).hasGradientAt)
    have hi := DFunLike.congr_fun hz (gradient f xbar)
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.zero_apply,
      real_inner_self_eq_norm_sq] at hi
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hi)
  have hlower (t : ℝ) : γ / 2 * ‖x t - xbar‖ ^ 2 ≤ f (x t) - f xbar := by
    simpa [hzero] using strong_support hfd hstrong xbar (x t)
  have hgap (t : ℝ) : 0 ≤ f (x t) - f xbar := sub_nonneg.mpr (hmin _)
  have hnonneg (t : ℝ) : 0 ≤ E t := by
    have hkin : 0 ≤ 1 / 2 * ‖ξ t‖ ^ 2 := by positivity
    dsimp only [E]
    linarith [hgap t]
  have hupper (t : ℝ) : f (x t) - f xbar ≤ (1 / (2 * γ)) * ‖g t‖ ^ 2 := by
    have hs := strong_support hfd hstrong (x t) xbar
    have hi : -inner ℝ (g t) (xbar - x t) ≤ ‖g t‖ * ‖x t - xbar‖ := by
      simpa [g, inner_neg_left, norm_neg, norm_sub_rev xbar (x t)] using
        real_inner_le_norm (-g t) (xbar - x t)
    have hb : f (x t) - f xbar ≤ ‖g t‖ * ‖x t - xbar‖ - γ / 2 * ‖x t - xbar‖ ^ 2 := by
      change inner ℝ (g t) (xbar - x t) + _ ≤ _ at hs
      rw [norm_sub_rev xbar (x t)] at hs
      linarith
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * γ by positivity)).mp
    calc
      _ ≤ (‖g t‖ * ‖x t - xbar‖ - γ / 2 * ‖x t - xbar‖ ^ 2) * (2 * γ) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ ‖g t‖ ^ 2 := by nlinarith [sq_nonneg (‖g t‖ - γ * ‖x t - xbar‖)]
      _ = _ := by field_simp
  let B : ℝ := β ^ 2 + 1 / (2 * γ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hcomp (t : ℝ) : E t ≤ ‖v t‖ ^ 2 + B * ‖g t‖ ^ 2 := by
    have htriangle : ‖ξ t‖ ≤ ‖v t‖ + β * ‖g t‖ := by
      simpa [ξ, norm_smul, Real.norm_of_nonneg hβ.le] using norm_add_le (v t) (β • g t)
    have hsq := mul_self_le_mul_self (norm_nonneg _) htriangle
    dsimp only [E, B]
    nlinarith [hupper t, sq_nonneg (‖v t‖ - β * ‖g t‖)]
  let μ : ℝ := min kv (kg / B)
  have hμ : 0 < μ := lt_min hkv (div_pos hkg hB)
  have hμv : μ ≤ kv := min_le_left _ _
  have hμg : μ * B ≤ kg := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hdec (t : ℝ) (ht : T ≤ t) : D t + μ * E t ≤ 0 := by
    obtain ⟨hal, hl⟩ := htail t ht
    have hd := (hestimate t hal hl).2
    have hc := mul_le_mul_of_nonneg_left (hcomp t) hμ.le
    have hv := mul_le_mul_of_nonneg_right hμv (sq_nonneg ‖v t‖)
    have hg := mul_le_mul_of_nonneg_right hμg (sq_nonneg ‖g t‖)
    nlinarith only [hd, hc, hv, hg]
  have he := exponential_energy hT hE hdec
  let M := E T + 1
  have hM : 0 < M := by dsimp [M]; linarith [hnonneg T]
  have hsq_decay (q A s : ℝ) (hA : 0 ≤ A) (hq : q ^ 2 ≤ A * Real.exp (-μ * s)) :
      q ≤ (A + 1) * Real.exp (-(μ / 2) * s) := by
    have hex : Real.exp (-(μ / 2) * s) ^ 2 = Real.exp (-μ * s) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hconst : A ≤ (A + 1) ^ 2 := by nlinarith [sq_nonneg A]
    have hrhs : 0 ≤ (A + 1) * Real.exp (-(μ / 2) * s) := by positivity
    have hs := mul_le_mul_of_nonneg_right hconst (Real.exp_pos (-μ * s)).le
    have hsq : q ^ 2 ≤ ((A + 1) * Real.exp (-(μ / 2) * s)) ^ 2 := by
      rw [mul_pow, hex]
      exact hq.trans hs
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < q + (A + 1) * Real.exp (-(μ / 2) * s) by linarith)]
  have henergy (t : ℝ) (ht : T ≤ t) : E t ≤ M * Real.exp (-μ * (t - T)) :=
    (he t ht).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (Real.exp_pos _).le)
  let A := 2 * M / γ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdist (t : ℝ) (ht : T ≤ t) : ‖x t - xbar‖ ≤ (A + 1) * Real.exp (-(μ / 2) * (t - T)) := by
    apply hsq_decay _ _ _ hA
    have hgE : f (x t) - f xbar ≤ E t := by
      have : 0 ≤ 1 / 2 * ‖ξ t‖ ^ 2 := by positivity
      dsimp only [E]
      linarith
    have hl := (hlower t).trans (hgE.trans (henergy t ht))
    apply (mul_le_mul_iff_right₀ hγ).mp
    have hAγ : γ * A = 2 * M := by dsimp [A]; field_simp
    rw [← mul_assoc, hAγ]
    linarith only [hl]
  have hshift (t : ℝ) (ht : T ≤ t) :
      ‖ξ t‖ ≤ (2 * M + 1) * Real.exp (-(μ / 2) * (t - T)) := by
    apply hsq_decay _ _ _ (by positivity)
    have he' := henergy t ht
    dsimp only [E] at he'
    linarith [hgap t]
  let S := Metric.closedBall xbar (A + 1)
  obtain ⟨K, hK⟩ := hlipschitz S Metric.isBounded_closedBall
  have hgrad (t : ℝ) (ht : T ≤ t) :
      ‖g t‖ ≤ (K : ℝ) * (A + 1) * Real.exp (-(μ / 2) * (t - T)) := by
    have hex : Real.exp (-(μ / 2) * (t - T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr ht))
    have hxS : x t ∈ S := by
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      calc
        _ ≤ (A + 1) * Real.exp (-(μ / 2) * (t - T)) := hdist t ht
        _ ≤ A + 1 := by simpa using mul_le_mul_of_nonneg_left hex (show 0 ≤ A + 1 by linarith)
    have hxbarS : xbar ∈ S := Metric.mem_closedBall.mpr (by simp; linarith)
    have hi : ‖g t‖ ≤ (K : ℝ) * ‖x t - xbar‖ := by
      simpa [g, hzero] using hK.norm_sub_le hxS hxbarS
    exact hi.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdist t ht) K.coe_nonneg)
  let C := M + (A + 1) + (2 * M + 1) + (β + 1) * (K : ℝ) * (A + 1)
  have hKnonneg : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, μ / 2, hC, by positivity, fun t ht ↦ ?_⟩
  let e := Real.exp (-(μ / 2) * (t - T))
  have hepos : 0 ≤ e := (Real.exp_pos _).le
  have hsmall : Real.exp (-μ * (t - T)) ≤ e := by
    dsimp [e]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr ht)]
  have hfv : f (x t) - f xbar ≤ M * e := by
    have henergy' := (henergy t ht).trans (mul_le_mul_of_nonneg_left hsmall hM.le)
    dsimp only [E] at henergy'
    linarith only [henergy', show 0 ≤ 1 / 2 * ‖ξ t‖ ^ 2 by positivity]
  have hvel : ‖v t‖ ≤ (2 * M + 1 + β * ((K : ℝ) * (A + 1))) * e := by
    have hn : ‖v t‖ ≤ ‖ξ t‖ + β * ‖g t‖ := by
      simpa [ξ, norm_smul, Real.norm_of_nonneg hβ.le] using norm_sub_le (ξ t) (β • g t)
    have hg := mul_le_mul_of_nonneg_left (hgrad t ht) hβ.le
    change β * ‖g t‖ ≤ β * ((K : ℝ) * (A + 1) * e) at hg
    have hs : ‖ξ t‖ ≤ (2 * M + 1) * e := hshift t ht
    nlinarith only [hn, hg, hs]
  have hkA : 0 ≤ (K : ℝ) * (A + 1) := by positivity
  have hβkA := mul_nonneg hβ.le hkA
  have lift (b q : ℝ) (hb : b ≤ C) (hq : q ≤ b * e) : q ≤ C * e :=
    hq.trans (mul_le_mul_of_nonneg_right hb hepos)
  dsimp only [C] at lift
  exact ⟨lift M _ (by nlinarith only [hA, hM, hkA, hβkA]) hfv,
    lift (A + 1) _ (by nlinarith only [hM, hkA, hβkA]) (hdist t ht),
    lift (2 * M + 1) _ (by nlinarith only [hA, hM, hkA, hβkA]) (hshift t ht),
    lift (2 * M + 1 + β * ((K : ℝ) * (A + 1))) _
      (by nlinarith only [hA, hM, hkA]) hvel,
    lift ((K : ℝ) * (A + 1)) _ (by nlinarith only [hA, hM, hβkA]) (hgrad t ht)⟩
