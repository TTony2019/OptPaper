import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_7
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_4
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_5
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_thm_3
import Foundation.Analysis.ExtendedRealFunctions

open scoped Gradient Pointwise

set_option maxHeartbeats 600000

private lemma cdc_tendsto_zero_of_summable_norm_sq {H : Type*} [NormedAddCommGroup H]
    (u : ℕ → H) (hsq : Summable (fun k => ‖u k‖ ^ 2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

/-- Descent inequality for an `L`-smooth function (standard descent lemma). -/
private theorem cdc_descent_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (u v : H) :
    f v ≤ f u + inner ℝ (grad u) (v - u) + (L / 2) * ‖v - u‖ ^ 2 := by
  rcases hL with ⟨hDiff, hderiv, hLip⟩
  let line : ℝ → H := fun t => AffineMap.lineMap u v t
  let rem : ℝ → ℝ := fun t =>
    f (line t) - f u - t * inner ℝ (grad u) (v - u) -
      (L / 2) * t ^ 2 * ‖v - u‖ ^ 2
  have hrem0 : rem 0 = 0 := by simp [rem, line]
  have hline_f (t0 : ℝ) : HasDerivAt (fun t : ℝ => f (line t))
      (inner ℝ (grad (line t0)) (v - u)) t0 := by
    have hline : HasDerivAt line (v - u) t0 := by
      simpa [line] using AffineMap.hasDerivAt_lineMap (a := u) (b := v) (x := t0)
    have hgrad : HasFDerivAt f (innerSL ℝ (grad (line t0))) (line t0) := by
      convert (hDiff (line t0)).hasFDerivAt using 1
      ext w
      simpa [innerSL_apply_apply] using (hderiv (line t0) w).symm
    simpa using hgrad.comp_hasDerivAt t0 hline
  have hrem_deriv (t : ℝ) : HasDerivAt rem
      (inner ℝ (grad (line t) - grad u) (v - u) - L * t * ‖v - u‖ ^ 2) t := by
    have h2 : HasDerivAt (fun _ : ℝ => f u) 0 t := hasDerivAt_const t (f u)
    have h3 : HasDerivAt (fun w : ℝ => w * inner ℝ (grad u) (v - u))
        (inner ℝ (grad u) (v - u)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (grad u) (v - u))
    have h4 : HasDerivAt (fun w : ℝ => (L / 2) * w ^ 2 * ‖v - u‖ ^ 2)
        (L * t * ‖v - u‖ ^ 2) t := by
      have hw : HasDerivAt (fun w : ℝ => w ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      convert (hw.const_mul (L / 2)).mul_const (‖v - u‖ ^ 2) using 1 ; ring
    simpa [rem, sub_sub, inner_sub_left] using (((hline_f t).sub h2).sub h3).sub h4
  have hrem_diff (t : ℝ) : DifferentiableAt ℝ rem t := (hrem_deriv t).differentiableAt
  have hrem_cont : Continuous rem := continuous_iff_continuousAt.mpr fun t =>
    (hrem_diff t).continuousAt
  have hrem_deriv_nonpos {t : ℝ} (ht : 0 < t) :
      inner ℝ (grad (line t) - grad u) (v - u) - L * t * ‖v - u‖ ^ 2 ≤ 0 := by
    have hcauchy := real_inner_le_norm (grad (line t) - grad u) (v - u)
    have hlip : ‖grad (line t) - grad u‖ ≤ L * ‖line t - u‖ := by
      simpa [dist_eq_norm] using hLip (line t) u
    have hnorm_line : ‖line t - u‖ = t * ‖v - u‖ := by
      have hdist : dist u (AffineMap.lineMap u v t) = ‖t‖ * dist u v :=
        dist_left_lineMap u v t
      simpa [line, dist_eq_norm, norm_sub_rev, abs_of_pos ht, mul_comm] using hdist
    have hinner_bound : inner ℝ (grad (line t) - grad u) (v - u) ≤
        L * t * ‖v - u‖ ^ 2 := by
      calc
        inner ℝ (grad (line t) - grad u) (v - u) ≤
            ‖grad (line t) - grad u‖ * ‖v - u‖ := hcauchy
        _ ≤ (L * ‖line t - u‖) * ‖v - u‖ := by
          nlinarith [hlip, norm_nonneg (v - u)]
        _ = L * t * ‖v - u‖ ^ 2 := by rw [hnorm_line]; ring
    linarith
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope rem (by norm_num : (0 : ℝ) < 1)
    hrem_cont.continuousOn (fun t _ => (hrem_diff t).differentiableWithinAt)
  have hderiv_c : deriv rem c =
      inner ℝ (grad (line c) - grad u) (v - u) - L * c * ‖v - u‖ ^ 2 :=
    (hrem_deriv c).deriv
  have hderiv_c_nonpos : deriv rem c ≤ 0 := by
    rw [hderiv_c]
    exact hrem_deriv_nonpos hc.1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hrem0, sub_zero] at hc_eq
  have hrem1_nonpos : rem 1 ≤ 0 := by linarith
  simp [rem, line] at hrem1_nonpos
  linarith

private theorem cdc_prox_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → Set.Ioi (⊥ : EReal))
    (hg : g ∈ Γ₀(H)) (lam : ERealFunction.PosReal) (x : H) :
    (lam : ℝ)⁻¹ • (x - ERealFunction.scaledProximityOperator g hg lam x) ∈
      ERealFunction.subdifferential g (ERealFunction.scaledProximityOperator g hg lam x) := by
  let p := ERealFunction.scaledProximityOperator g hg lam x
  have hscaled := ERealFunction.smul_mem_gammaZero g hg lam
  have hp : ERealFunction.IsProxPoint (lam • g) x p :=
    ERealFunction.proximityOperator_isProxPoint _ _ _
  have hv : x - p ∈ ERealFunction.subdifferential (lam • g) p :=
    (ERealFunction.isProxPoint_iff_forall_inner_add_le _ hscaled.2 x p).mp hp
  rw [ERealFunction.subdifferential_posReal_smul_eq_smul g lam] at hv
  change x - p ∈ (lam : ℝ) • ERealFunction.subdifferential g p at hv
  rwa [Set.mem_smul_set_iff_inv_smul_mem₀ lam.2.ne'] at hv

/-- Theorem 6.2 for the extended-real Moreau envelopes. The descent argument
    uses a lower bound on their difference and the KL clause uses a bounded orbit.
    The effective-domain hypotheses make properness explicit. They follow from
    `(ERealFunction.mem_gammaZero_iff.mp hg).2.nonempty` and its analogue for `hq`. -/
theorem thm_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y : ℕ → H) (g q : H → Set.Ioi (⊥ : EReal))
    (hg : g ∈ Γ₀(H)) (hq : q ∈ Γ₀(H))
    (_hgDom : (ERealFunction.effectiveDomain g).Nonempty)
    (_hqDom : (ERealFunction.effectiveDomain q).Nonempty)
    (φ : H → ℝ) (r h γ β : ℝ) (lam : ERealFunction.PosReal)
    (hdf : DryFriction r φ) (hr : 0 < r) (hφ : φ.toEReal ∈ Γ₀(H))
    (hh : 0 < h) (hγ : 0 < γ) (hβ : 0 < β)
    (hparam : h / (lam : ℝ) ≤ γ / (γ * β + 1))
    (hstep : 0 < h / (1 + γ * h))
    (hbdd : BddBelow (Set.range (def_4 g q lam)))
    (hgen : algo_7 x y g q hg hq φ hφ h γ β lam hstep) :
    let ψ := def_4 g q lam
    let gradD := ∇ ψ
    let proxG := ERealFunction.scaledProximityOperator g hg lam
    let proxQ := ERealFunction.scaledProximityOperator q hq lam
    (∃ N, ∀ k ≥ N, h⁻¹ • (x (k + 1) - x k) + β • gradD (x k) = 0) ∧
    (Summable fun k : ℕ => ‖gradD (x (k + 1))‖ ^ 2) ∧
    (Summable fun k : ℕ => ‖x (k + 2) - x (k + 1)‖ ^ 2) ∧
    (∀ [FiniteDimensional ℝ H], HasKLProperty ψ gradD →
      Bornology.IsBounded (Set.range x) →
      ∃ xLim : H, Filter.Tendsto x Filter.atTop (nhds xLim) ∧
        proxG xLim = proxQ xLim ∧
        ∃ v, v ∈ ERealFunction.subdifferential g (proxG xLim) ∧
          v ∈ ERealFunction.subdifferential q (proxG xLim)) := by
  dsimp only
  let ψ := def_4 g q lam
  let gradD := ∇ ψ
  let proxG := ERealFunction.scaledProximityOperator g hg lam
  let proxQ := ERealFunction.scaledProximityOperator q hq lam
  let mu : ERealFunction.PosReal := ⟨h / (1 + γ * h), hstep⟩
  let proxφ := ERealFunction.scaledProximityOperator φ.toEReal hφ mu
  have hproxφ : ∀ u, ERealFunction.IsProxPoint (mu • φ.toEReal) u (proxφ u) :=
    fun u => ERealFunction.proximityOperator_isProxPoint _ _ u
  have hgradAt (u : H) : HasGradientAt ψ
      ((lam : ℝ)⁻¹ • (u - proxG u) - (lam : ℝ)⁻¹ • (u - proxQ u)) u := by
    have hgAt := ERealFunction.moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero g lam hg u
    have hqAt := ERealFunction.moreauEnvelope_toReal_hasGradientAt_of_mem_gammaZero q lam hq u
    rw [hasGradientAt_iff_hasFDerivAt, map_sub]
    exact hgAt.hasFDerivAt.sub hqAt.hasFDerivAt
  have hgradD (u : H) : gradD u = -(lam : ℝ)⁻¹ • (proxG u - proxQ u) := by
    change (∇ ψ) u = _
    rw [(hgradAt u).gradient]
    module
  have hDiffGrad (u : H) : HasGradientAt ψ (gradD u) u := by
    change HasGradientAt ψ ((∇ ψ) u) u
    rw [(hgradAt u).gradient]
    exact hgradAt u
  have hSmooth : HasDifferentiableLipschitzGradient ψ (2 / (lam : ℝ)) gradD := by
    have hLip := (def_4_gradient g q lam hg hq).2.1
    refine ⟨fun u => (hDiffGrad u).differentiableAt, ?_, ?_⟩
    · intro u v
      rw [(hDiffGrad u).hasFDerivAt.fderiv]
      simp [InnerProductSpace.toDual_apply_apply]
    · intro u v
      have hnonneg : 0 ≤ 2 / (lam : ℝ) := div_nonneg (by norm_num) lam.2.le
      have hdist := hLip.dist_le_mul u v
      rw [Real.coe_toNNReal _ hnonneg] at hdist
      exact hdist
  have hCFL : h * (2 / (lam : ℝ)) ≤ 2 * γ / (γ * β + 1) := by
    linarith [show h * (2 / (lam : ℝ)) = 2 * (h / (lam : ℝ)) by ring,
      show 2 * γ / (γ * β + 1) = 2 * (γ / (γ * β + 1)) by ring]
  have hgenC1 (k : ℕ) (hk : 1 ≤ k) :
      y k = h⁻¹ • (x k - x (k - 1)) + β • gradD (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • gradD (x k) + h • proxφ
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • gradD (x k)) := by
    have hprev : k - 1 + 1 = k := by omega
    have hnext : k - 1 + 2 = k + 1 := by omega
    have hraw := hgen (k - 1)
    change _ ∧ _ at hraw
    rcases hraw with ⟨hy, hx⟩
    change y (k - 1 + 1) = h⁻¹ • (x (k - 1 + 1) - x (k - 1)) -
      (β / (lam : ℝ)) • (proxG (x (k - 1)) - proxQ (x (k - 1))) at hy
    change x (k - 1 + 2) = x (k - 1 + 1) + (β * h / (lam : ℝ)) •
      (proxG (x (k - 1 + 1)) - proxQ (x (k - 1 + 1))) + h • proxφ
        ((1 + γ * h)⁻¹ • y (k - 1 + 1) -
          (((γ * β - 1) * h) / ((lam : ℝ) * (1 + γ * h))) •
          (proxG (x (k - 1 + 1)) - proxQ (x (k - 1 + 1)))) at hx
    rw [hprev] at hy
    rw [hnext, hprev] at hx
    constructor
    · rw [hy, hgradD]
      simp only [div_eq_mul_inv, smul_smul]
      module
    · rw [hx, hgradD]
      congr 1
      · simp only [div_eq_mul_inv, smul_smul]
        module
      · congr 2
        simp only [div_eq_mul_inv, mul_inv_rev, smul_smul]
        module
  have hsums := thm_1 x y ψ φ gradD proxφ (2 / (lam : ℝ)) r h γ β hSmooth
    hdf hr hbdd ⟨hh, hγ, hβ⟩ hCFL hstep hproxφ hgenC1
  have hthreshold := (lem_1 r (h / (1 + γ * h)) φ proxφ hdf hstep
    (def_2_of_isProxPoint hproxφ)).2
  have hid : ∃ N, ∀ k ≥ N, h⁻¹ • (x (k + 1) - x k) + β • gradD (x k) = 0 := by
    have hgrad0 := cdc_tendsto_zero_of_summable_norm_sq (fun k => gradD (x k))
      ((summable_nat_add_iff 1).mp hsums.2.1)
    have hstep0 := cdc_tendsto_zero_of_summable_norm_sq (fun k => x (k + 1) - x k)
      ((summable_nat_add_iff 1).mp hsums.2.2)
    have hy_succ : Filter.Tendsto (fun k => y (k + 1)) Filter.atTop (nhds 0) := by
      have ht : Filter.Tendsto
          (fun k => h⁻¹ • (x (k + 1) - x k) + β • gradD (x k)) Filter.atTop (nhds 0) := by
        simpa using (hstep0.const_smul h⁻¹).add (hgrad0.const_smul β)
      apply ht.congr
      intro k
      simpa only [Nat.add_sub_cancel] using ((hgenC1 (k + 1) (by omega)).1).symm
    have hy0 := (Filter.tendsto_add_atTop_iff_nat 1).mp hy_succ
    let z : ℕ → H := fun k => (1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • gradD (x k)
    have hz0 : Filter.Tendsto z Filter.atTop (nhds 0) := by
      simpa [z] using (hy0.const_smul ((1 + γ * h)⁻¹)).add
        (hgrad0.const_smul (((γ * β - 1) * h) / (1 + γ * h)))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz0 _ (mul_pos hstep hr)
    refine ⟨max N 1, fun k hk => ?_⟩
    have hprox0 : proxφ (z k) = 0 := hthreshold (z k)
      (by simpa using (hN k (le_trans (le_max_left _ _) hk)).le)
    have hx : x (k + 1) = x k - (β * h) • gradD (x k) := by
      have hupdate := (hgenC1 k (le_trans (le_max_right _ _) hk)).2
      change x (k + 1) = x k - (β * h) • gradD (x k) + h • proxφ (z k) at hupdate
      simpa only [hprox0, smul_zero, add_zero] using hupdate
    rw [hx, sub_right_comm, sub_self, zero_sub, smul_neg, smul_smul,
      show h⁻¹ * (β * h) = β by field_simp [hh.ne'], neg_add_cancel]
  refine ⟨hid, hsums.2.1, hsums.2.2, ?_⟩
  · intro _ hkl hbounded
    rcases hid with ⟨k0, hk0⟩
    let xt : ℕ → H := fun n => x (k0 + n)
    let s : ℝ := h * β
    have hspos : 0 < s := mul_pos hh hβ
    have hsLam : s < (lam : ℝ) := by
      have hclear := (div_le_div_iff₀ lam.2 (by positivity : 0 < γ * β + 1)).mp hparam
      exact lt_of_mul_lt_mul_right (show s * γ < (lam : ℝ) * γ by dsimp [s]; nlinarith) hγ.le
    have hxt : ∀ n, xt (n + 1) = xt n - s • gradD (xt n) := by
      intro n
      have hz := congrArg (fun v : H => h • v) (hk0 (k0 + n) (Nat.le_add_right _ _))
      simp only [smul_add, smul_smul, mul_inv_cancel₀ hh.ne', one_smul, smul_zero] at hz
      dsimp [xt, s]
      rw [← Nat.add_assoc]
      exact sub_eq_zero.mp (by convert hz using 1 <;> abel)
    have hgrad_cont : Continuous gradD := by
      have hlip : LipschitzWith ⟨2 / lam, (div_pos (by norm_num : 0 < (2 : ℝ)) lam.2).le⟩ gradD := by
        refine LipschitzWith.of_dist_le_mul ?_
        intro u v
        exact hSmooth.2.2 u v
      exact hlip.continuous
    have hdiff : Differentiable ℝ ψ := hkl.1
    have hdecrease : ∃ a : ℝ, 0 < a ∧
        ∀ k, ψ (xt (k + 1)) + a * ‖xt (k + 1) - xt k‖ ^ 2 ≤ ψ (xt k) := by
      refine ⟨1 / s - 1 / (lam : ℝ), ?_, ?_⟩
      · have hformula : 1 / s - 1 / (lam : ℝ) = ((lam : ℝ) - s) / (s * (lam : ℝ)) := by
          field_simp [hspos.ne', lam.2.ne']
        rw [hformula]
        exact div_pos (sub_pos.mpr hsLam) (mul_pos hspos lam.2)
      · intro k
        have hdes := cdc_descent_local ψ gradD (2 / (lam : ℝ)) hSmooth (xt k) (xt (k + 1))
        have hinner : inner ℝ (gradD (xt k)) (xt (k + 1) - xt k) = -s * ‖gradD (xt k)‖ ^ 2 := by
          rw [hxt k]
          abel_nf
          simpa [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hnorm : ‖xt (k + 1) - xt k‖ ^ 2 = s ^ 2 * ‖gradD (xt k)‖ ^ 2 := by
          rw [hxt k]
          abel_nf
          simp [norm_smul, abs_of_pos hspos]
          ring
        rw [hinner, hnorm] at hdes
        have hLhalf : (2 / (lam : ℝ)) / 2 = 1 / (lam : ℝ) := by ring
        rw [hLhalf] at hdes
        rw [hnorm]
        rw [← mul_assoc]
        have hcoef : (1 / s - 1 / (lam : ℝ)) * s ^ 2 = s - (1 / (lam : ℝ)) * s ^ 2 := by
          rw [sub_mul]
          rw [show (1 / s) * s ^ 2 = s by field_simp [ne_of_gt hspos]]
        rw [hcoef]
        nlinarith [hdes]
    have herror : ∃ b : ℝ, 0 < b ∧
        ∀ k, ‖gradD (xt (k + 1))‖ ≤ b * ‖xt (k + 1) - xt k‖ := by
      have hpos_s : 0 < 1 / s := div_pos zero_lt_one hspos
      have hLpos : 0 < 2 / (lam : ℝ) := div_pos (by norm_num) lam.2
      refine ⟨2 / lam + 1 / s, ?_, ?_⟩
      · nlinarith
      · intro k
        have hlipk : ‖gradD (xt (k + 1)) - gradD (xt k)‖ ≤ (2 / (lam : ℝ)) * ‖xt (k + 1) - xt k‖ := by
          simpa [dist_eq_norm] using hSmooth.2.2 (xt (k + 1)) (xt k)
        have hnorm' : ‖xt (k + 1) - xt k‖ = s * ‖gradD (xt k)‖ := by
          rw [hxt k]
          abel_nf
          simp [norm_smul, abs_of_pos hspos]
        have hgrad0 : ‖gradD (xt k)‖ = ‖xt (k + 1) - xt k‖ / s := by
          rw [hnorm']
          field_simp [ne_of_gt hspos]
        have hb' : ‖gradD (xt (k + 1))‖ ≤ (2 / (lam : ℝ)) * ‖xt (k + 1) - xt k‖ + ‖gradD (xt k)‖ := by
          have hn := norm_add_le (gradD (xt (k + 1)) - gradD (xt k)) (gradD (xt k))
          rw [sub_add_cancel] at hn
          linarith [hlipk, hn]
        have hb'' : (2 / (lam : ℝ)) * ‖xt (k + 1) - xt k‖ + ‖gradD (xt k)‖ ≤
            (2 / lam + 1 / s) * ‖xt (k + 1) - xt k‖ := by
          rw [hgrad0]
          have hdiv : ‖xt (k + 1) - xt k‖ / s = (1 / s) * ‖xt (k + 1) - xt k‖ := by
            rw [div_eq_mul_inv ‖xt (k + 1) - xt k‖ s]
            rw [one_div, mul_comm ‖xt (k + 1) - xt k‖ s⁻¹]
          rw [hdiv, add_mul]
        exact hb'.trans hb''
    have hbounded3 : ∃ xbar : H, ∃ (kj : ℕ → ℕ),
        StrictMono kj ∧ Filter.Tendsto (xt ∘ kj) Filter.atTop (nhds xbar) ∧
        Filter.Tendsto (ψ ∘ xt ∘ kj) Filter.atTop (nhds (ψ xbar)) := by
      have hxtrange : Set.range xt ⊆ Set.range x := by
        rintro y ⟨n, rfl⟩
        exact Set.mem_range_self (k0 + n)
      have hxtbounded : Bornology.IsBounded (Set.range xt) := hbounded.subset hxtrange
      obtain ⟨xbar, _hxcl, kj, hkj, hxkj⟩ := tendsto_subseq_of_bounded hxtbounded
        (fun n => Set.mem_range_self n)
      have hfxkj : Filter.Tendsto (fun n => ψ (xt (kj n))) Filter.atTop
          (nhds (ψ xbar)) := by
        simpa [Function.comp_def] using (hdiff.continuous.tendsto xbar).comp hxkj
      exact ⟨xbar, kj, hkj, hxkj, hfxkj⟩
    obtain ⟨xLim, hxLim, hcrit⟩ := ext_thm_3_generic ψ gradD xt s hkl hgrad_cont
      hxt hdecrease herror hbounded3
    have hxLim' : Filter.Tendsto (fun n => x (n + k0)) Filter.atTop (nhds xLim) := by
      simpa [xt, Nat.add_comm] using hxLim
    have hxtend : Filter.Tendsto x Filter.atTop (nhds xLim) :=
      (Filter.tendsto_add_atTop_iff_nat k0).mp hxLim'
    have hproxEq : proxG xLim = proxQ xLim := by
      change gradD xLim = 0 at hcrit
      rw [hgradD] at hcrit
      exact sub_eq_zero.mp ((smul_eq_zero.mp hcrit).resolve_left
        (neg_ne_zero.mpr (inv_ne_zero lam.2.ne')))
    refine ⟨xLim, hxtend, hproxEq, (lam : ℝ)⁻¹ • (xLim - proxG xLim), ?_, ?_⟩
    · exact cdc_prox_subgradient g hg lam xLim
    · change (lam : ℝ)⁻¹ • (xLim - proxG xLim) ∈ ERealFunction.subdifferential q (proxG xLim)
      rw [hproxEq]
      exact cdc_prox_subgradient q hq lam xLim
