import Mathlib.Topology.MetricSpace.Contracting
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_3

/-! The paper's item is `AttouchAdlyLe2023.ext_thm_2`. The unqualified
`ext_thm_2` is a compatibility alias for the estimate used in `thm_3`. -/

private theorem smooth_upper_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (_hLpos : 0 < L)
    (hderiv : ∀ z v, fderiv ℝ f z v = inner ℝ (grad z) v)
    (hDiff : Differentiable ℝ f)
    (hLip : ∀ x y, dist (grad x) (grad y) ≤ L * dist x y) (x y : H) :
    f y ≤ f x + inner ℝ (grad x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  let phi : ℝ → H := fun t => AffineMap.lineMap x y t
  let r : ℝ → ℝ := fun t =>
    f (phi t) - f x - t * inner ℝ (grad x) (y - x) -
      (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hr0 : r 0 = 0 := by simp [r, phi]
  have hline_f (t0 : ℝ) : HasDerivAt (fun t : ℝ => f (phi t))
      (inner ℝ (grad (phi t0)) (y - x)) t0 := by
    have hline : HasDerivAt phi (y - x) t0 := by
      simpa [phi] using AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t0)
    have hgrad : HasFDerivAt f (innerSL ℝ (grad (phi t0))) (phi t0) := by
      convert (hDiff (phi t0)).hasFDerivAt using 1
      ext v
      simpa [innerSL_apply_apply] using (hderiv (phi t0) v).symm
    simpa using hgrad.comp_hasDerivAt t0 hline
  have hr_deriv (t : ℝ) : HasDerivAt r
      (inner ℝ (grad (phi t) - grad x) (y - x) - L * t * ‖y - x‖ ^ 2) t := by
    have h2 : HasDerivAt (fun _ : ℝ => f x) 0 t := hasDerivAt_const t (f x)
    have h3 : HasDerivAt (fun u : ℝ => u * inner ℝ (grad x) (y - x))
        (inner ℝ (grad x) (y - x)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (grad x) (y - x))
    have h4 : HasDerivAt (fun u : ℝ => (L / 2) * u ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hu : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      convert (hu.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2) using 1
      all_goals ring
    simpa [r, sub_sub, inner_sub_left] using (((hline_f t).sub h2).sub h3).sub h4
  have hr_diff (t : ℝ) : DifferentiableAt ℝ r t := (hr_deriv t).differentiableAt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun t =>
    (hr_diff t).continuousAt
  have hr_deriv_nonpos {t : ℝ} (ht : 0 < t) :
      inner ℝ (grad (phi t) - grad x) (y - x) - L * t * ‖y - x‖ ^ 2 ≤ 0 := by
    have h_cauchy := real_inner_le_norm (grad (phi t) - grad x) (y - x)
    have h_lip : ‖grad (phi t) - grad x‖ ≤ L * ‖phi t - x‖ := by
      simpa [dist_eq_norm] using hLip (phi t) x
    have h_norm_phi : ‖phi t - x‖ = t * ‖y - x‖ := by
      have hdist : dist x (AffineMap.lineMap x y t) = ‖t‖ * dist x y :=
        dist_left_lineMap x y t
      simpa [phi, dist_eq_norm, norm_sub_rev, abs_of_pos ht, mul_comm] using hdist
    have h_inner_bound : inner ℝ (grad (phi t) - grad x) (y - x) ≤
        L * t * ‖y - x‖ ^ 2 := by
      calc
        inner ℝ (grad (phi t) - grad x) (y - x) ≤
            ‖grad (phi t) - grad x‖ * ‖y - x‖ := h_cauchy
        _ ≤ (L * ‖phi t - x‖) * ‖y - x‖ := by
          nlinarith [h_lip, norm_nonneg (y - x)]
        _ = L * t * ‖y - x‖ ^ 2 := by rw [h_norm_phi]; ring
    linarith
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope r (by norm_num : (0 : ℝ) < 1)
    hr_cont.continuousOn (fun t _ => (hr_diff t).differentiableWithinAt)
  have h_deriv_c : deriv r c =
      inner ℝ (grad (phi c) - grad x) (y - x) - L * c * ‖y - x‖ ^ 2 :=
    (hr_deriv c).deriv
  have h_deriv_c_nonpos : deriv r c ≤ 0 := by
    rw [h_deriv_c]
    exact hr_deriv_nonpos hc.1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hr0, sub_zero] at hc_eq
  have hr1_nonpos : r 1 ≤ 0 := by linarith
  simp [r, phi] at hr1_nonpos
  linarith

private theorem cocoercive_of_support_smooth_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → ℝ) (G : H → H) (C : ℝ) (hC : 0 ≤ C)
    (hsupport : ∀ a b, F a + inner ℝ (G a) (b - a) ≤ F b)
    (hsmooth : ∀ a b, F b ≤ F a + inner ℝ (G a) (b - a) +
      (C / 2) * ‖b - a‖ ^ 2) (a b : H) :
    ‖G a - G b‖ ^ 2 ≤ C * inner ℝ (G a - G b) (a - b) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · have heq : ∀ u v : H, F v = F u + inner ℝ (G u) (v - u) := by
      intro u v
      apply le_antisymm
      · simpa using hsmooth u v
      · exact hsupport u v
    let d : H := G a - G b
    have h1 := heq a (a + d)
    have h2 := heq b (a + d)
    have hab := heq a b
    have hba := heq b a
    have h1' : F (a + d) = F a + inner ℝ (G a) d := by
      rw [show a + d - a = d by module] at h1
      exact h1
    have h2' : F (a + d) = F b + inner ℝ (G b) ((a - b) + d) := by
      rw [show a + d - b = (a - b) + d by module] at h2
      exact h2
    have hdorth : inner ℝ d (b - a) = 0 := by
      have hba' : F a = F b - inner ℝ (G b) (b - a) := by
        rw [show a - b = -(b - a) by module, inner_neg_right] at hba
        linarith
      dsimp [d]
      rw [inner_sub_left]
      nlinarith [hab, hba']
    have hdnorm : ‖d‖ ^ 2 = 0 := by
      have hscalar : inner ℝ (G a) d = inner ℝ (G b) d := by
        have h2'' : F (a + d) = F b + inner ℝ (G b) (a - b) + inner ℝ (G b) d := by
          rw [inner_add_right] at h2'
          linarith
        have hab' : F b = F a - inner ℝ (G a) (a - b) := by
          rw [show b - a = -(a - b) by module, inner_neg_right] at hab
          linarith
        have hdorth' : inner ℝ (G a) (a - b) = inner ℝ (G b) (a - b) := by
          dsimp [d] at hdorth
          rw [inner_sub_left] at hdorth
          linarith
        nlinarith [h1', h2'', hab', hdorth']
      have hself : inner ℝ d d = 0 := by
        dsimp [d] at hscalar ⊢
        rw [inner_sub_left]
        nlinarith
      simpa [real_inner_self_eq_norm_sq] using hself
    simp [d, hdnorm]
  · have hBregman : ∀ u v : H,
        (2 * C)⁻¹ * ‖G u - G v‖ ^ 2 ≤
          F u - F v - inner ℝ (G v) (u - v) := by
      intro u v
      let d : H := G u - G v
      let w : H := u - C⁻¹ • d
      have h := (hsupport v w).trans (hsmooth u w)
      have hwu : w - u = -(C⁻¹ • d) := by dsimp [w]; module
      have hwv : w - v = u - v - C⁻¹ • d := by dsimp [w]; module
      have hgd : inner ℝ (G u) d - inner ℝ (G v) d = ‖d‖ ^ 2 := by
        dsimp [d]
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have hkey : C⁻¹ * ‖d‖ ^ 2 - (C / 2) * ‖-(C⁻¹ • d)‖ ^ 2 ≤
          F u - F v - inner ℝ (G v) (u - v) := by
        rw [hwv, hwu, inner_sub_right, real_inner_smul_right] at h
        rw [show -(C⁻¹ • d) = -C⁻¹ • d by module,
          real_inner_smul_right] at h
        have hscaled := congrArg (fun t : ℝ => C⁻¹ * t) hgd
        ring_nf at h hscaled
        have hscaled' : C⁻¹ * inner ℝ (G u) d - C⁻¹ * inner ℝ (G v) d =
            C⁻¹ * ‖d‖ ^ 2 := by linarith [hscaled]
        rw [← hscaled']
        have hhalf : (C / 2) * ‖-(C⁻¹ • d)‖ ^ 2 =
            C * ‖-(C⁻¹ • d)‖ ^ 2 * (1 / 2) := by ring
        have hneg : -C⁻¹ • d = -(C⁻¹ • d) := by module
        rw [hhalf]
        have h' :
            (C⁻¹ * inner ℝ (G u) d - C⁻¹ * inner ℝ (G v) d -
                C * ‖-(C⁻¹ • d)‖ ^ 2 * (1 / 2)) +
              (F v + inner ℝ (G v) (u - v)) ≤ F u := by
          calc
            _ = F v + inner ℝ (G v) (u - v) - C⁻¹ * inner ℝ (G v) d +
                C⁻¹ * inner ℝ (G u) d - C * ‖-(C⁻¹ • d)‖ ^ 2 * (1 / 2) := by ring
            _ ≤ (C * ‖-(C⁻¹ • d)‖ ^ 2 * (1 / 2) - C⁻¹ * inner ℝ (G u) d + F u) +
                C⁻¹ * inner ℝ (G u) d - C * ‖-(C⁻¹ • d)‖ ^ 2 * (1 / 2) := by
              convert sub_le_sub_right
                (add_le_add_right h (C⁻¹ * inner ℝ (G u) d))
                (C * ‖-(C⁻¹ • d)‖ ^ 2 * (1 / 2)) using 1 <;>
                (try rw [hneg, norm_neg]) <;> ring
            _ = F u := by ring
        linarith [h']
      have hinv : 0 < C⁻¹ := inv_pos.mpr hCpos
      have hnorm : ‖-(C⁻¹ • d)‖ ^ 2 = (C⁻¹) ^ 2 * ‖d‖ ^ 2 := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
        ring
      rw [hnorm] at hkey
      have hCne : C ≠ 0 := ne_of_gt hCpos
      have hcoef : C⁻¹ * ‖d‖ ^ 2 - (C / 2) * (C⁻¹) ^ 2 * ‖d‖ ^ 2 =
          (2 * C)⁻¹ * ‖d‖ ^ 2 := by
        field_simp [hCne]
        ring
      calc
        (2 * C)⁻¹ * ‖G u - G v‖ ^ 2 =
            C⁻¹ * ‖d‖ ^ 2 - (C / 2) * (C⁻¹) ^ 2 * ‖d‖ ^ 2 := by
              rw [hcoef]
        _ ≤ F u - F v - inner ℝ (G v) (u - v) := by
              convert hkey using 1
              all_goals ring
    have hab := hBregman a b
    have hba := hBregman b a
    have hsum := add_le_add hab hba
    have hnorm : ‖G b - G a‖ ^ 2 = ‖G a - G b‖ ^ 2 := by
      rw [show G b - G a = -(G a - G b) by abel, norm_neg]
    rw [hnorm] at hsum
    have hinner :
        (F a - F b - inner ℝ (G b) (a - b)) +
            (F b - F a - inner ℝ (G a) (b - a)) =
          inner ℝ (G a - G b) (a - b) := by
      rw [show b - a = -(a - b) by abel, inner_neg_right, inner_sub_left]
      ring
    rw [hinner] at hsum
    have hCne : C ≠ 0 := ne_of_gt hCpos
    have hcoef :
        (2 * C)⁻¹ * ‖G a - G b‖ ^ 2 +
            (2 * C)⁻¹ * ‖G a - G b‖ ^ 2 =
          C⁻¹ * ‖G a - G b‖ ^ 2 := by
      field_simp [hCne]
      ring
    rw [hcoef] at hsum
    have := mul_le_mul_of_nonneg_left hsum (le_of_lt hCpos)
    field_simp [hCne] at this
    simpa [real_inner_comm] using this

private theorem gradient_step_contraction_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (μ L s : ℝ)
    (hμ : 0 < μ) (hLpos : 0 < L) (hstrong : IsStronglyConvexFirstOrder μ f grad) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hstep : s = 1 / L ∨ (0 < s ∧ s ≤ 2 / (μ + L))) :
    0 < s ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ u v : H, ‖(u - s • grad u) - (v - s • grad v)‖ ≤ q * ‖u - v‖ := by
  rcases hL with ⟨hDiff, hderiv, hLipDist⟩
  have hs : 0 < s := by
    rcases hstep with rfl | hs
    · exact one_div_pos.mpr hLpos
    · exact hs.1
  by_cases hsub : Subsingleton H
  · letI : Subsingleton H := hsub
    refine ⟨hs, 0, le_rfl, zero_lt_one, ?_⟩
    intro u v
    rw [Subsingleton.elim (u - s • grad u) (v - s • grad v)]
    simp
  · rcases hstrong with ⟨_, _, hstrong⟩
    have hnontriv : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    letI : Nontrivial H := hnontriv
    obtain ⟨u, v, huv⟩ := exists_pair_ne H
    have hmono : μ * ‖u - v‖ ^ 2 ≤ inner ℝ (grad u - grad v) (u - v) := by
      have h := add_le_add (hstrong u v) (hstrong v u)
      rw [show v - u = -(u - v) by abel, norm_neg, inner_neg_right] at h
      rw [inner_sub_left]
      nlinarith
    have hnormpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
    have hmu_le_L : μ ≤ L := by
      have hcauchy := real_inner_le_norm (grad u - grad v) (u - v)
      have hlip : ‖grad u - grad v‖ ≤ L * ‖u - v‖ := by
        simpa [dist_eq_norm] using hLipDist u v
      have hbound : inner ℝ (grad u - grad v) (u - v) ≤ L * ‖u - v‖ ^ 2 := by
        calc
          inner ℝ (grad u - grad v) (u - v) ≤ ‖grad u - grad v‖ * ‖u - v‖ := hcauchy
          _ ≤ (L * ‖u - v‖) * ‖u - v‖ := by gcongr
          _ = L * ‖u - v‖ ^ 2 := by ring
      nlinarith
    have hCnonneg : 0 ≤ L - μ := sub_nonneg.mpr hmu_le_L
    have hquad (a b : H) :
        ‖b‖ ^ 2 = ‖a‖ ^ 2 + 2 * inner ℝ a (b - a) + ‖b - a‖ ^ 2 := by
      have h := norm_add_sq_real a (b - a)
      rw [show a + (b - a) = b by abel] at h
      exact h
    let F : H → ℝ := fun z => f z - (μ / 2) * ‖z‖ ^ 2
    let G : H → H := fun z => grad z - μ • z
    have hFsupport (a b : H) :
        F a + inner ℝ (G a) (b - a) ≤ F b := by
      have hs := hstrong a b
      dsimp [F, G]
      rw [hquad a b, inner_sub_left, real_inner_smul_left]
      nlinarith
    have hFsmooth (a b : H) :
        F b ≤ F a + inner ℝ (G a) (b - a) +
          ((L - μ) / 2) * ‖b - a‖ ^ 2 := by
      have hs := smooth_upper_local f grad L hLpos hderiv hDiff hLipDist a b
      dsimp [F, G]
      rw [hquad a b, inner_sub_left, real_inner_smul_left]
      nlinarith
    have hstrongCocoDivFree (a b : H) :
        ‖grad a - grad b‖ ^ 2 + μ * L * ‖a - b‖ ^ 2 ≤
          (μ + L) * inner ℝ (grad a - grad b) (a - b) := by
      have h := cocoercive_of_support_smooth_local F G (L - μ) hCnonneg
        hFsupport hFsmooth a b
      have hGdiff : G a - G b =
          (grad a - grad b) - μ • (a - b) := by
        dsimp [G]
        module
      rw [hGdiff, norm_sub_sq_real] at h
      have hcross : inner ℝ (grad a - grad b) (μ • (a - b)) =
          μ * inner ℝ (grad a - grad b) (a - b) := by
        rw [real_inner_smul_right]
      have hnorm : ‖μ • (a - b)‖ ^ 2 = μ ^ 2 * ‖a - b‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
        ring
      have hright : inner ℝ ((grad a - grad b) - μ • (a - b)) (a - b) =
          inner ℝ (grad a - grad b) (a - b) - μ * ‖a - b‖ ^ 2 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [hcross, hnorm, hright] at h
      ring_nf at h ⊢
      nlinarith
    have hsumPos : 0 < μ + L := add_pos hμ hLpos
    have hsRange : 0 < s ∧ s ≤ 2 / (μ + L) := by
      rcases hstep with hs | hs
      · subst s
        refine ⟨one_div_pos.mpr hLpos, ?_⟩
        exact (div_le_div_iff₀ hLpos hsumPos).mpr (by nlinarith [hmu_le_L])
      · exact hs
    have hprod : 4 * μ * L ≤ (μ + L) ^ 2 := by
      nlinarith [sq_nonneg (μ - L)]
    have hsClear : s * (μ + L) ≤ 2 :=
      (le_div_iff₀ hsumPos).mp hsRange.2
    have hrad : 0 ≤ 1 - 2 * s * μ * L / (μ + L) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hsumPos).mpr
      have hscaled := mul_le_mul_of_nonneg_left hsClear
        (show 0 ≤ 2 * μ * L by positivity)
      nlinarith
    have hradLt : 1 - 2 * s * μ * L / (μ + L) < 1 := by
      have hnum : 0 < 2 * s * μ * L :=
        mul_pos (mul_pos (mul_pos (by norm_num) hsRange.1) hμ) hLpos
      have : 0 < 2 * s * μ * L / (μ + L) := div_pos hnum hsumPos
      linarith
    let q : ℝ := Real.sqrt (1 - 2 * s * μ * L / (μ + L))
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq1 : q < 1 := by
      dsimp [q]
      calc
        √(1 - 2 * s * μ * L / (μ + L)) < √1 := Real.sqrt_lt_sqrt hrad hradLt
        _ = 1 := Real.sqrt_one
    have hqsq : q ^ 2 = 1 - 2 * s * μ * L / (μ + L) := by
      dsimp [q]
      exact Real.sq_sqrt hrad
    have hsq_step (u v : H) :
        ‖(u - s • grad u) - (v - s • grad v)‖ ^ 2 ≤ q ^ 2 * ‖u - v‖ ^ 2 := by
      have hc := hstrongCocoDivFree u v
      have hcScaled := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * s by positivity)
      have hcoefScaled := mul_le_mul_of_nonneg_right hsClear
        (show 0 ≤ s * ‖grad u - grad v‖ ^ 2 by positivity)
      have hupdate : (u - s • grad u) - (v - s • grad v) =
          (u - v) - s • (grad u - grad v) := by module
      rw [hupdate, norm_sub_sq_real, norm_smul, real_inner_smul_right]
      simp only [Real.norm_eq_abs, abs_of_pos hsRange.1]
      rw [hqsq]
      have hinner : inner ℝ (u - v) (grad u - grad v) =
          inner ℝ (grad u - grad v) (u - v) := real_inner_comm _ _
      rw [hinner]
      field_simp [hsumPos.ne']
      ring_nf at hcScaled hcoefScaled ⊢
      linarith only [hcScaled, hcoefScaled]
    refine ⟨hs, q, hq0, hq1, fun u v => ?_⟩
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq0 (norm_nonneg _))).mp
    rw [mul_pow]
    exact hsq_step u v

private theorem gradient_zero_of_minimizer_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {grad : H → H} {L : ℝ} {xmin : H}
    (hL : HasDifferentiableLipschitzGradient f L grad) (hmin : ∀ z, f xmin ≤ f z) :
    grad xmin = 0 := by
  have hminOn : IsMinOn f Set.univ xmin := fun z _ => hmin z
  have hfderiv_zero : fderiv ℝ f xmin = 0 :=
    (hminOn.isLocalMin (by simp)).fderiv_eq_zero
  apply (InnerProductSpace.toDualMap ℝ H).injective
  ext v
  have h := hL.2.1 xmin v
  rw [hfderiv_zero] at h
  simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using h.symm

private theorem geometric_bound_local {H : Type*} [NormedAddCommGroup H]
    {T : H → H} {x : ℕ → H} {xmin : H} {q : ℝ} (hq : 0 ≤ q)
    (hcontract : ∀ u v, ‖T u - T v‖ ≤ q * ‖u - v‖)
    (hfixed : T xmin = xmin) (hiter : ∀ k, x (k + 1) = T (x k)) :
    ∀ k, ‖x k - xmin‖ ≤ q ^ k * ‖x 0 - xmin‖ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        ‖x (k + 1) - xmin‖ ≤ q * ‖x k - xmin‖ := by
          simpa only [hiter k, hfixed] using hcontract (x k) xmin
        _ ≤ q * (q ^ k * ‖x 0 - xmin‖) := mul_le_mul_of_nonneg_left ih hq
        _ = q ^ (k + 1) * ‖x 0 - xmin‖ := by rw [pow_succ]; ring

/-- Gradient descent on a real Hilbert space converges linearly to the unique minimizer. -/
theorem AttouchAdlyLe2023.ext_thm_2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (μ L s : ℝ) (x : ℕ → H)
    (hμ : 0 < μ) (hLpos : 0 < L) (hstrong : IsStronglyConvexFirstOrder μ f grad)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hiter : ∀ k, x (k + 1) = x k - s • grad (x k))
    (hstep : s = 1 / L ∨ (0 < s ∧ s ≤ 2 / (μ + L))) :
    ∃ xmin : H, (∀ z, f xmin ≤ f z) ∧ (∀ z, (∀ w, f z ≤ f w) → z = xmin) ∧
      Filter.Tendsto x Filter.atTop (nhds xmin) ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ k, ‖x k - xmin‖ ≤ q ^ k * ‖x 0 - xmin‖ := by
  obtain ⟨hs, q, hq0, hq1, hcontract⟩ :=
    gradient_step_contraction_local f grad μ L s hμ hLpos hstrong hL hstep
  let T : H → H := fun z => z - s • grad z
  let Q : NNReal := ⟨q, hq0⟩
  have hT : ContractingWith Q T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hq1
    · simpa only [dist_eq_norm] using hcontract
  let xmin : H := hT.fixedPoint T
  have hfixed : T xmin = xmin := hT.fixedPoint_isFixedPt
  have hgrad : grad xmin = 0 := by
    have hzero : s • grad xmin = 0 := by
      apply add_left_cancel (a := xmin)
      calc
        xmin + s • grad xmin = xmin := (sub_eq_iff_eq_add.mp hfixed).symm
        _ = xmin + 0 := (add_zero _).symm
    exact (smul_eq_zero.mp hzero).resolve_left hs.ne'
  have hmin (z : H) : f xmin ≤ f z := by
    have h := hstrong.2.2 xmin z
    rw [hgrad, inner_zero_left, add_zero] at h
    linarith [mul_nonneg (show 0 ≤ μ / 2 by positivity) (sq_nonneg ‖z - xmin‖)]
  have huniq (z : H) (hz : ∀ w, f z ≤ f w) : z = xmin := by
    apply hT.fixedPoint_unique
    show T z = z
    simp [T, gradient_zero_of_minimizer_local hL hz]
  have hbound := geometric_bound_local hq0 hcontract hfixed hiter
  refine ⟨xmin, hmin, huniq, ?_, q, hq0, hq1, hbound⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _) hbound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x 0 - xmin‖)

/-- The geometric bound when a minimizer is already given. -/
theorem AttouchAdlyLe2023.gradient_descent_rate_of_minimizer
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (μ L s : ℝ) (x : ℕ → H) (xmin : H)
    (hμ : 0 < μ) (hLpos : 0 < L) (hstrong : IsStronglyConvexFirstOrder μ f grad)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hmin : ∀ z, f xmin ≤ f z) (hiter : ∀ k, x (k + 1) = x k - s • grad (x k))
    (hstep : s = 1 / L ∨ (0 < s ∧ s ≤ 2 / (μ + L))) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ k, ‖x k - xmin‖ ≤ q ^ k * ‖x 0 - xmin‖ := by
  obtain ⟨_, q, hq0, hq1, hcontract⟩ :=
    gradient_step_contraction_local f grad μ L s hμ hLpos hstrong hL hstep
  have hfixed : (fun z => z - s • grad z) xmin = xmin := by
    simp [gradient_zero_of_minimizer_local hL hmin]
  exact ⟨q, hq0, hq1, geometric_bound_local hq0 hcontract hfixed hiter⟩

/-- Compatibility name for the geometric estimate used in `thm_3`. -/
alias ext_thm_2 := AttouchAdlyLe2023.gradient_descent_rate_of_minimizer
