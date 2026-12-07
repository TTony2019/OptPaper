import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_thm_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_thm_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_thm_3

set_option maxHeartbeats 600000

private theorem ipahdd_c1_descent_local {H : Type*} [NormedAddCommGroup H]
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


private lemma ipahdd_eventually_gradient_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (f φ : H → ℝ) (grad prox : H → H)
    (L r h γ β : ℝ) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction r φ) (hr : 0 < r) (hbdd : BddBelow (Set.range f))
    (hpos : 0 < h ∧ 0 < γ ∧ 0 < β)
    (hparams : h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h)) (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → x (k + 1) = x k - (h * β) • grad (x k) := by
  rcases thm_2 x y f φ grad prox L r h γ β hL hdf hr hbdd hpos hparams hlam hprox hgen with
    ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk => ?_⟩
  have hz := hk₀ k hk
  have hs := congrArg (fun z : H => h • z) hz
  simp only [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos.1), one_smul] at hs
  simp only [smul_zero] at hs
  have hd : x (k + 1) - x k = -((h * β) • grad (x k)) := eq_neg_of_add_eq_zero_left hs
  calc
    x (k + 1) = (x (k + 1) - x k) + x k := (sub_add_cancel _ _).symm
    _ = x k - (h * β) • grad (x k) := by rw [hd]; module

/-- Theorem 3.1: after a finite dry-friction transient, IPAHDD-C1 is fixed-step
    gradient descent. The finite-dimensional KL clause includes trajectory boundedness. -/
theorem thm_3 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ)
    (L r h γ β μ : ℝ) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hLpos : 0 < L) (hdf : DryFriction r φ) (hr : 0 < r) (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h)) (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    ((ConvexOn ℝ Set.univ f ∧ ∃ xm : H, ∀ z, f xm ≤ f z) → ∃ xm : H,
      (∀ z, f xm ≤ f z) ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k))
        Filter.atTop (nhds (toWeakSpace ℝ H xm))) ∧
    (IsStronglyConvexFirstOrder μ f grad → 0 < μ →
      (h * β = 1 / L ∨ h * β ≤ 2 / (μ + L)) →
      ∃ xmin : H, (∀ z, f xmin ≤ f z) ∧ (∀ z, (∀ w, f z ≤ f w) → z = xmin) ∧
      Filter.Tendsto x Filter.atTop (nhds xmin) ∧
      ∃ k₀ : ℕ, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ k, k₀ ≤ k →
        ‖x k - xmin‖ ≤ q ^ (k - k₀) * ‖x k₀ - xmin‖) ∧
    (∀ [FiniteDimensional ℝ H], HasKLProperty f grad →
      Bornology.IsBounded (Set.range x) →
      ∃ xLim : H, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ IsCriticalPoint grad xLim) := by
  rcases hparams with ⟨hh, hγ, hβ, hparam⟩
  obtain ⟨k₀, hgd⟩ := ipahdd_eventually_gradient_step x y f φ grad prox L r h γ β hL hdf hr hbdd
    ⟨hh, hγ, hβ⟩ hparam hlam hprox hgen
  have hspos : 0 < h * β := mul_pos hh hβ
  have hden : 0 < γ * β + 1 := by positivity
  have hfrac : 2 * γ / (γ * β + 1) < 2 / β := by
    apply (div_lt_div_iff₀ hden hβ).mpr
    nlinarith [mul_pos hγ hβ]
  have hmul : h * L < 2 / β := lt_of_le_of_lt hparam hfrac
  have hprod : (h * β) * L < 2 := by
    have hmul' : (h * L) * β < 2 := (lt_div_iff₀ hβ).mp hmul
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
  have hslt : h * β < 2 / L := (lt_div_iff₀ hLpos).mpr (by nlinarith [hprod])
  let xt : ℕ → H := fun n => x (k₀ + n)
  let s : ℝ := h * β
  have hs : 0 < s ∧ s < 2 / L := ⟨hspos, hslt⟩
  have hxt : ∀ n, xt (n + 1) = xt n - s • grad (xt n) := by
    intro n
    simpa [xt, s, Nat.add_assoc] using hgd (k₀ + n) (Nat.le_add_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hconv, xmin, hmin⟩
    obtain ⟨xlim, hxlim, htend⟩ := ext_thm_1 f grad L (h * β) xt xmin hconv hL ⟨hspos, hslt⟩ hmin hxt
    refine ⟨xlim, hxlim, ?_⟩
    have htend' : Filter.Tendsto (fun n => toWeakSpace ℝ H (x (k₀ + n))) Filter.atTop
        (nhds (toWeakSpace ℝ H xlim)) := by simpa [xt] using htend
    apply (Filter.tendsto_add_atTop_iff_nat k₀).mp
    simpa [Nat.add_comm] using htend'
  · intro hstrong hμ hstep
    have hstep' : h * β = 1 / L ∨ (0 < h * β ∧ h * β ≤ 2 / (μ + L)) := by
      rcases hstep with hstep | hstep
      · exact Or.inl hstep
      · exact Or.inr ⟨hspos, hstep⟩
    obtain ⟨xmin, hmin, huniq, hlim, q, hq0, hq1, hq⟩ :=
      AttouchAdlyLe2023.ext_thm_2 f grad μ L s xt hμ hLpos hstrong hL hxt hstep'
    refine ⟨xmin, hmin, huniq, (Filter.tendsto_add_atTop_iff_nat k₀).mp ?_, k₀, q, hq0, hq1, ?_⟩
    · simpa [xt, Nat.add_comm] using hlim
    intro k hk
    have hk' : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
    simpa [xt, hk'] using hq (k - k₀)
  · intro _ hkl hbounded
    have hgrad_cont : Continuous grad := by
      have hlip : LipschitzWith ⟨L, hLpos.le⟩ grad := by
        refine LipschitzWith.of_dist_le_mul ?_
        intro u v
        simpa using hL.2.2 u v
      exact hlip.continuous
    have hdiff : Differentiable ℝ f := hkl.1
    have hdecrease : ∃ a : ℝ, 0 < a ∧
        ∀ k, f (xt (k + 1)) + a * ‖xt (k + 1) - xt k‖ ^ 2 ≤ f (xt k) := by
      refine ⟨1 / s - L / 2, ?_, ?_⟩
      · have hsL : s * L < 2 := (lt_div_iff₀ hLpos).mp hs.2
        have hden : 0 < 2 * s := mul_pos (by norm_num : 0 < (2 : ℝ)) hs.1
        have hformula : 1 / s - L / 2 = (2 - s * L) / (2 * s) := by
          field_simp [ne_of_gt hs.1]
        rw [hformula]
        exact div_pos (by nlinarith) hden
      · intro k
        have hdes := ipahdd_c1_descent_local f grad L hL (xt k) (xt (k + 1))
        have hinner : inner ℝ (grad (xt k)) (xt (k + 1) - xt k) =
            -s * ‖grad (xt k)‖ ^ 2 := by
          rw [hxt k]
          abel_nf
          simpa [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hnorm : ‖xt (k + 1) - xt k‖ ^ 2 = s ^ 2 * ‖grad (xt k)‖ ^ 2 := by
          rw [hxt k]
          abel_nf
          simp [norm_smul, abs_of_pos hs.1]
          ring
        rw [hinner, hnorm] at hdes
        rw [hnorm]
        rw [← mul_assoc]
        have hcoef : (1 / s - L / 2) * s ^ 2 = s - (L / 2) * s ^ 2 := by
          rw [sub_mul]
          rw [show (1 / s) * s ^ 2 = s by field_simp [ne_of_gt hs.1]]
        rw [hcoef]
        nlinarith [hdes]
    have herror : ∃ b : ℝ, 0 < b ∧
        ∀ k, ‖grad (xt (k + 1))‖ ≤ b * ‖xt (k + 1) - xt k‖ := by
      have hpos_s : 0 < 1 / s := div_pos zero_lt_one hs.1
      refine ⟨L + 1 / s, ?_, ?_⟩
      · nlinarith
      · intro k
        have hlipk : ‖grad (xt (k + 1)) - grad (xt k)‖ ≤ L * ‖xt (k + 1) - xt k‖ := by
          simpa [dist_eq_norm] using hL.2.2 (xt (k + 1)) (xt k)
        have hnorm' : ‖xt (k + 1) - xt k‖ = s * ‖grad (xt k)‖ := by
          rw [hxt k]
          abel_nf
          simp [norm_smul, abs_of_pos hs.1]
        have hgrad0 : ‖grad (xt k)‖ = ‖xt (k + 1) - xt k‖ / s := by
          rw [hnorm']
          field_simp [ne_of_gt hs.1]
        have hb' : ‖grad (xt (k + 1))‖ ≤ L * ‖xt (k + 1) - xt k‖ + ‖grad (xt k)‖ := by
          have hn := norm_add_le (grad (xt (k + 1)) - grad (xt k)) (grad (xt k))
          rw [sub_add_cancel] at hn
          linarith [hlipk, hn]
        have hb'' : L * ‖xt (k + 1) - xt k‖ + ‖grad (xt k)‖ ≤
            (L + 1 / s) * ‖xt (k + 1) - xt k‖ := by
          rw [hgrad0]
          have hdiv : ‖xt (k + 1) - xt k‖ / s = (1 / s) * ‖xt (k + 1) - xt k‖ := by
            rw [div_eq_mul_inv ‖xt (k + 1) - xt k‖ s]
            rw [one_div, mul_comm ‖xt (k + 1) - xt k‖ s⁻¹]
          rw [hdiv, add_mul]
        exact hb'.trans hb''
    have hbounded3 : ∃ xbar : H, ∃ (kj : ℕ → ℕ),
        StrictMono kj ∧ Filter.Tendsto (xt ∘ kj) Filter.atTop (nhds xbar) ∧
        Filter.Tendsto (f ∘ xt ∘ kj) Filter.atTop (nhds (f xbar)) := by
      have hxtrange : Set.range xt ⊆ Set.range x := by
        rintro y ⟨n, rfl⟩
        exact Set.mem_range_self (k₀ + n)
      have hxtbounded : Bornology.IsBounded (Set.range xt) := hbounded.subset hxtrange
      obtain ⟨xbar, _hxcl, kj, hkj, hxkj⟩ := tendsto_subseq_of_bounded hxtbounded
        (fun n => Set.mem_range_self n)
      have hfxkj : Filter.Tendsto (fun n => f (xt (kj n))) Filter.atTop (nhds (f xbar)) := by
        simpa [Function.comp_def] using (hdiff.continuous.tendsto xbar).comp hxkj
      exact ⟨xbar, kj, hkj, hxkj, hfxkj⟩
    obtain ⟨xLim, hxLim, hcrit⟩ := ext_thm_3_generic f grad xt s hkl hgrad_cont hxt
      hdecrease herror hbounded3
    have hxLim' : Filter.Tendsto (fun n => x (n + k₀)) Filter.atTop (nhds xLim) := by
      simpa [xt, Nat.add_comm] using hxLim
    exact ⟨xLim, (Filter.tendsto_add_atTop_iff_nat k₀).mp hxLim', hcrit⟩
