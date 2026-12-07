import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_3
set_option Elab.async false
set_option maxHeartbeats 3500000

private lemma prox_inner_add_phi_le_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (prox : H → H) (lam : ℝ) (hlam : 0 < lam)
    (hconv : ConvexOn ℝ Set.univ φ) (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨lam, hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) (z w : H) :
    inner ℝ (w - prox z) (z - prox z) + lam * φ (prox z) ≤ lam * φ w := by
  refine le_of_forall_pos_le_add fun eps heps => ?_
  let delta : ℝ := min 1 (2 * eps / (‖w - prox z‖ ^ 2 + 1))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    refine lt_min (by norm_num) ?_
    positivity
  rcases exists_nat_one_div_lt hdelta_pos with ⟨n, hn⟩
  let alpha : ℝ := 1 / (n + 1 : ℝ)
  have halpha : 0 < alpha := by
    dsimp [alpha]
    positivity
  have halpha_lt_delta : alpha < delta := by simpa [alpha] using hn
  have halpha_one : alpha < 1 :=
    lt_of_lt_of_le halpha_lt_delta (min_le_left _ _)
  have halpha_eps : (alpha / 2) * ‖w - prox z‖ ^ 2 ≤ eps := by
    have halpha_lt : alpha < 2 * eps / (‖w - prox z‖ ^ 2 + 1) :=
      lt_of_lt_of_le halpha_lt_delta (min_le_right _ _)
    have hden_pos : 0 < ‖w - prox z‖ ^ 2 + 1 := by positivity
    have hmain : alpha * (‖w - prox z‖ ^ 2 + 1) < 2 * eps :=
      (lt_div_iff₀ hden_pos).mp halpha_lt
    have hle : alpha * ‖w - prox z‖ ^ 2 ≤ alpha * (‖w - prox z‖ ^ 2 + 1) := by
      nlinarith [show 0 ≤ alpha by exact halpha.le]
    have haux : alpha * ‖w - prox z‖ ^ 2 < 2 * eps :=
      lt_of_le_of_lt hle hmain
    nlinarith
  let u : H := (1 - alpha) • prox z + alpha • w
  have hphi_u : φ u ≤ (1 - alpha) * φ (prox z) + alpha * φ w := by
    simpa [u, add_comm, add_left_comm, add_assoc] using
      hconv.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr halpha_one.le)
        halpha.le (by ring)
  have hstep :
      lam * φ (prox z) + ‖z - prox z‖ ^ 2 / 2 ≤
        (lam * ((1 - alpha) * φ (prox z) + alpha * φ w)) + ‖z - u‖ ^ 2 / 2 :=
    le_trans (def_2_of_isProxPoint hprox z u) (add_le_add (mul_le_mul_of_nonneg_left hphi_u hlam.le) le_rfl)
  have hnorm : ‖z - u‖ ^ 2 = ‖z - prox z‖ ^ 2
      - 2 * alpha * inner ℝ (w - prox z) (z - prox z)
      + alpha ^ 2 * ‖w - prox z‖ ^ 2 := by
    have hu : z - u = (z - prox z) - alpha • (w - prox z) := by
      dsimp [u]
      module
    rw [hu]
    simpa [sub_smul, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg halpha.le, pow_two, mul_assoc, mul_left_comm, mul_comm,
      real_inner_comm] using
      (norm_sub_sq_real (z - prox z) (alpha • (w - prox z)))
  have hscaled :
      alpha * (inner ℝ (w - prox z) (z - prox z) + lam * φ (prox z)) ≤
        alpha * (lam * φ w + (alpha / 2) * ‖w - prox z‖ ^ 2) := by
    nlinarith [hstep, hnorm]
  have hbound :
      inner ℝ (w - prox z) (z - prox z) + lam * φ (prox z) ≤
        lam * φ w + (alpha / 2) * ‖w - prox z‖ ^ 2 := by
    exact le_of_mul_le_mul_left hscaled halpha
  nlinarith

private lemma prox_first_order_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (gradφ prox : H → H) (lam : ℝ)
    (hlam : 0 < lam) (hφdiff : Differentiable ℝ φ)
    (hφgrad : ∀ u v, fderiv ℝ φ u v = inner ℝ (gradφ u) v)
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨lam, hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) (z : H) :
    z - prox z = lam • gradφ (prox z) := by
  let g : H → ℝ := fun w => lam * φ w + ‖z - w‖ ^ 2 / 2
  have hmin : IsLocalMin g (prox z) := by
    apply IsMinOn.isLocalMin (s := Set.univ)
      (show IsMinOn g Set.univ (prox z) from fun w _ => def_2_of_isProxPoint hprox z w)
    exact (show Set.univ ∈ nhds (prox z) from
      Filter.Eventually.of_forall (fun w : H => Set.mem_univ w))
  have hφ : HasFDerivAt φ (innerSL ℝ (gradφ (prox z))) (prox z) := by
    convert (hφdiff (prox z)).hasFDerivAt using 1
    ext v
    simpa [innerSL_apply_apply] using (hφgrad (prox z) v).symm
  have hsub : HasFDerivAt (fun w : H => z - w) (-ContinuousLinearMap.id ℝ H) (prox z) := by
    simpa using ((hasFDerivAt_const (x := prox z) (c := z)).sub
      (hasFDerivAt_id (𝕜 := ℝ) (x := prox z)))
  have hg : HasFDerivAt g
      (lam • innerSL ℝ (gradφ (prox z)) +
        (1 / 2 : ℝ) • (2 • (innerSL ℝ (z - prox z)).comp (-ContinuousLinearMap.id ℝ H)))
      (prox z) := by
    simpa [g, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (hφ.const_mul lam).add ((hsub.norm_sq).const_mul (1 / 2 : ℝ))
  have hzero := hmin.hasFDerivAt_eq_zero hg
  have heval := congrArg (fun q : H →L[ℝ] ℝ =>
    q (z - prox z - lam • gradφ (prox z))) hzero
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    innerSL_apply_apply, real_inner_comm] at heval
  have hself : inner ℝ (z - prox z - lam • gradφ (prox z))
      (z - prox z - lam • gradφ (prox z)) = 0 := by
    have haeq : inner ℝ (z - prox z) (z - prox z - lam • gradφ (prox z)) =
        lam * inner ℝ (gradφ (prox z)) (z - prox z - lam • gradφ (prox z)) := by
      rw [inner_sub_left]
      linarith [heval]
    calc
      _ = inner ℝ (z - prox z) (z - prox z - lam • gradφ (prox z)) -
          lam * inner ℝ (gradφ (prox z))
            (z - prox z - lam • gradφ (prox z)) := by
              rw [inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [haeq]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private lemma ipahdd_c1_y_succ_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (grad prox : H → H)
    (h γ β : ℝ) (hh : 0 < h)
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) ∧
    x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)) := by
  rcases hgen k hk with ⟨_, hx⟩
  rcases hgen (k + 1) (by omega) with ⟨hy, _⟩
  simp only [Nat.add_sub_cancel] at hy
  rw [hx] at hy
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
  have hinv_bh : h⁻¹ * (β * h) = β := by field_simp
  constructor
  · calc
      y (k + 1) = h⁻¹ • (x k - (β * h) • grad (x k) + h • prox
          ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) - x k) +
          β • grad (x k) := hy
      _ = prox ((1 + γ * h)⁻¹ • y k +
          (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) := by
        simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
        abel
  · rw [show y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) by
      calc
        y (k + 1) = h⁻¹ • (x k - (β * h) • grad (x k) + h • prox
            ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) - x k) +
            β • grad (x k) := hy
        _ = prox ((1 + γ * h)⁻¹ • y k +
            (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) := by
          simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
          abel]
    rw [hx]
    simp only [smul_sub, smul_smul]
    rw [mul_comm h β]
    abel

private theorem smooth_descent_upper_local {H : Type*} [NormedAddCommGroup H]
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
      convert (hw.const_mul (L / 2)).mul_const (‖v - u‖ ^ 2) using 1
      all_goals ring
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

private lemma ipahdd_c1_discrete_balance_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (φ : H → ℝ) (grad prox : H → H)
    (h γ β : ℝ) (hφconvex : ConvexOn ℝ Set.univ φ) (hφzero : φ 0 = 0)
    (hh : 0 < h) (hγ : 0 < γ) (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (γ / h) * ‖x (k + 1) - x k‖ ^ 2 +
        (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        h * φ (y (k + 1)) + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
  rcases ipahdd_c1_y_succ_local x y grad prox h γ β hh hgen k hk with ⟨hy, hd⟩
  let z := (1 + γ * h)⁻¹ • y k +
    (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)
  have ha : 0 < 1 + γ * h := by nlinarith [mul_pos hγ hh]
  have ha0 : 1 + γ * h ≠ 0 := ne_of_gt ha
  have hvar := prox_inner_add_phi_le_local φ prox (h / (1 + γ * h)) hlam hφconvex hprox z 0
  rw [← hy, hφzero] at hvar
  have haz : (1 + γ * h) • z =
      y k + ((γ * β - 1) * h) • grad (x k) := by
    dsimp [z]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    congr 1
    field_simp [ha0]
  have hvar' := mul_le_mul_of_nonneg_left hvar ha.le
  have hinner : (1 + γ * h) * inner ℝ z (y (k + 1)) =
      inner ℝ (y k + ((γ * β - 1) * h) • grad (x k)) (y (k + 1)) := by
    rw [← real_inner_smul_left, haz]
  have hprox_core : h * φ (y (k + 1)) + (1 + γ * h) * ‖y (k + 1)‖ ^ 2 ≤
      inner ℝ (y k + ((γ * β - 1) * h) • grad (x k)) (y (k + 1)) := by
    simp only [zero_sub, inner_sub_right, inner_neg_left,
      real_inner_self_eq_norm_sq] at hvar'
    rw [real_inner_comm] at hvar'
    ring_nf at hvar'
    simp only [Nat.add_comm] at hvar'
    have hcoef : γ * h ^ 2 * (1 + γ * h)⁻¹ + h * (1 + γ * h)⁻¹ = h := by
      field_simp [ha0]
      ring
    have hvar'' :
        -(1 + γ * h) * inner ℝ z (y (k + 1)) +
          (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) ≤ 0 := by
      calc
        -(1 + γ * h) * inner ℝ z (y (k + 1)) +
            (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) =
            -(γ * h * inner ℝ z (y (k + 1))) + γ * h * ‖y (k + 1)‖ ^ 2 +
              (γ * h ^ 2 * (1 + γ * h)⁻¹ + h * (1 + γ * h)⁻¹) *
                φ (y (k + 1)) - inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by
              rw [hcoef]
              ring
        _ =
            -(γ * h * inner ℝ z (y (k + 1))) + γ * h * ‖y (k + 1)‖ ^ 2 +
              γ * h ^ 2 * (1 + γ * h)⁻¹ * φ (y (k + 1)) +
                h * (1 + γ * h)⁻¹ * φ (y (k + 1)) -
                  inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by
              ring
        _ ≤ 0 := hvar'
    nlinarith [hvar'', hinner]
  have hh0 : h ≠ 0 := ne_of_gt hh
  rw [hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hnorm : ‖y (k + 1) - β • grad (x k)‖ ^ 2 =
      ‖y (k + 1)‖ ^ 2 - 2 * inner ℝ (y (k + 1)) (β • grad (x k)) +
        ‖β • grad (x k)‖ ^ 2 := norm_sub_sq_real _ _
  have hsq : (h * ‖y (k + 1) - β • grad (x k)‖) ^ 2 =
      h ^ 2 * ‖y (k + 1) - β • grad (x k)‖ ^ 2 := by ring
  rw [hsq, hnorm, real_inner_smul_left, inner_sub_left, real_inner_smul_right]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hbnorm : ‖β • grad (x k)‖ ^ 2 = β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|β| * ‖grad (x k)‖) ^ 2 = |β| ^ 2 * ‖grad (x k)‖ ^ 2 := by ring
      _ = β ^ 2 * ‖grad (x k)‖ ^ 2 := by rw [sq_abs]
  rw [hbnorm]
  rw [inner_add_left, real_inner_smul_left] at hprox_core
  have hA : inner ℝ (y k) (y (k + 1)) ≤
      (‖y k‖ ^ 2 + ‖y (k + 1)‖ ^ 2) / 2 := by
    have hc := real_inner_le_norm (y k) (y (k + 1))
    nlinarith [sq_nonneg (‖y k‖ - ‖y (k + 1)‖)]
  rw [← real_inner_comm (grad (x k)) (y (k + 1))] at hprox_core
  field_simp [hh0] at *
  ring_nf at *
  nlinarith

private lemma ipahdd_c1_nonlinear_energy_step_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : ℕ → H)
    (f φ : H → ℝ) (grad prox : H → H) (L h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hφconvex : ConvexOn ℝ Set.univ φ) (hφzero : φ 0 = 0)
    (hh : 0 < h) (hγ : 0 < γ) (hβ : 0 < β)
    (hres : 0 ≤ γ / h - (γ * β + 1) * (L / 2))
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
      β * h * ‖grad (x k)‖ ^ 2 +
      (γ / h - (γ * β + 1) * (L / 2)) *
        ‖x (k + 1) - x k‖ ^ 2 + h * φ (y (k + 1)) ≤ 0 := by
  have hbal := ipahdd_c1_discrete_balance_local x y φ grad prox h γ β
    hφconvex hφzero hh hγ hlam hprox hgen k hk
  have hsmooth := smooth_descent_upper_local f grad L hL (x k) (x (k + 1))
  have hweight : 0 ≤ γ * β + 1 := by positivity
  have hfdiff : (γ * β + 1) * (f (x (k + 1)) - f (x k)) ≤
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        (γ * β + 1) * (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [real_inner_comm]
    nlinarith
  nlinarith

private lemma summable_of_nonnegative_le_successive_difference_local
    (E a : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a k ≤ E k - E (k + 1)) : Summable a := by
  apply summable_of_sum_range_le ha
  intro n
  calc
    ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range n, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = E 0 - E n := by rw [Finset.sum_range_sub']
    _ ≤ E 0 := sub_le_self _ (hE n)

private lemma summable_norm_rpow_tendsto_zero_local
    {a : ℕ → ℝ} {p : ℝ} (ha : ∀ k, 0 ≤ a k) (hp : 0 < p)
    (hs : Summable (fun k => a k ^ p)) : Filter.Tendsto a Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  have htend : Filter.Tendsto (fun k => a k ^ p) Filter.atTop (nhds 0) :=
    hs.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  rcases htend (ε ^ p) hεp with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  simp only [sub_zero, abs_of_nonneg (ha n)]
  by_contra hnot
  have hle : ε ≤ a n := le_of_not_gt hnot
  have hpowl : ε ^ p ≤ a n ^ p := Real.rpow_le_rpow hε.le hle hp.le
  have hsmall : dist (a n ^ p) 0 < ε ^ p := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (ha n) p)] at hsmall
  linarith

private lemma bounded_range_of_tendsto_zero_local {H : Type*} [NormedAddCommGroup H]
    (a : ℕ → H) (ha : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Bornology.IsBounded (Set.range a) := by
  exact Metric.isBounded_range_of_tendsto a ha

private lemma gradφ_zero_of_min_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (gradφ : H → H) (hφdiff : Differentiable ℝ φ)
    (hφgrad : ∀ u v, fderiv ℝ φ u v = inner ℝ (gradφ u) v)
    (hφmin : ∀ u, φ 0 ≤ φ u) : gradφ 0 = 0 := by
  have hmin : IsLocalMin φ 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ)
      (show IsMinOn φ Set.univ 0 from fun u _ => hφmin u)
    exact (show Set.univ ∈ nhds (0 : H) from
      Filter.Eventually.of_forall fun u => Set.mem_univ u)
  have hderiv : HasFDerivAt φ (innerSL ℝ (gradφ 0)) 0 := by
    convert (hφdiff 0).hasFDerivAt using 1
    ext u
    simpa [innerSL_apply_apply] using (hφgrad 0 u).symm
  have hzero := hmin.hasFDerivAt_eq_zero hderiv
  have heval := congrArg (fun q : H →L[ℝ] ℝ => q (gradφ 0)) hzero
  simpa [innerSL_apply_apply] using (inner_self_eq_zero.mp heval)

private lemma ipahdd_c1_implicit_recurrence_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : ℕ → H)
    (φ : H → ℝ) (grad gradφ prox : H → H) (h γ β : ℝ) (hh : 0 < h)
    (hγ : 0 < γ) (hlam : 0 < h / (1 + γ * h))
    (hφdiff : Differentiable ℝ φ)
    (hφgrad : ∀ u v, fderiv ℝ φ u v = inner ℝ (gradφ u) v)
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    y (k + 1) - y k = -γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k) := by
  rcases ipahdd_c1_y_succ_local x y grad prox h γ β hh hgen k hk with ⟨hy, hd⟩
  let z := (1 + γ * h)⁻¹ • y k +
    (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)
  have ha : 0 < 1 + γ * h := by nlinarith [mul_pos hγ hh]
  have ha0 : 1 + γ * h ≠ 0 := ne_of_gt ha
  have hfirst := prox_first_order_local φ gradφ prox (h / (1 + γ * h))
    hlam hφdiff hφgrad hprox z
  rw [← hy] at hfirst
  have hz : (1 + γ * h) • (z - y (k + 1)) =
      h • gradφ (y (k + 1)) := by
    rw [hfirst]
    simp only [smul_sub, smul_smul]
    field_simp [ha0]
  rw [hd]
  dsimp [z] at hz
  rw [smul_sub, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha0,
    one_smul] at hz
  field_simp [ha0] at hz
  have hz' : y k + ((γ * β - 1) * h) • grad (x k) =
      h • gradφ (y (k + 1)) + (1 + γ * h) • y (k + 1) :=
    sub_eq_iff_eq_add.mp (by simpa [mul_comm] using hz)
  have hyk : y k = h • gradφ (y (k + 1)) +
      (1 + γ * h) • y (k + 1) - ((γ * β - 1) * h) • grad (x k) := by
    apply eq_sub_iff_add_eq.mpr
    simpa [add_comm] using hz'
  rw [hyk]
  module

private lemma mixed_energy_cross_increment_identity_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : ℕ → H)
    (xmin : H) (grad gradφ : H → H) (h γ : ℝ)
    (himplicit : y (k + 1) - y k = -γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k)) :
    inner ℝ (x (k + 1) - xmin) (y (k + 1)) -
        inner ℝ (x k - xmin) (y k) =
      inner ℝ (x (k + 1) - x k) (y (k + 1)) +
        inner ℝ (x k - xmin) (-γ • (x (k + 1) - x k) -
          h • gradφ (y (k + 1)) - h • grad (x k)) := by
  have hx : x (k + 1) - xmin = (x (k + 1) - x k) + (x k - xmin) := by
    abel
  have hinner : inner ℝ (x k - xmin) (y (k + 1)) -
      inner ℝ (x k - xmin) (y k) =
      inner ℝ (x k - xmin) (-γ • (x (k + 1) - x k) -
        h • gradφ (y (k + 1)) - h • grad (x k)) := by
    rw [← inner_sub_right]
    exact congrArg (inner ℝ (x k - xmin)) himplicit
  rw [hx, inner_add_left]
  linarith

private lemma ipahdd_c1_local_coercive_energy_step_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : ℕ → H)
    (grad gradφ : H → H) (α h γ β : ℝ) (hh : 0 < h) (hγ : 0 ≤ γ) (k : ℕ)
    (himplicit : y (k + 1) - y k = -γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (hcoerc : inner ℝ (gradφ (y (k + 1))) (y (k + 1)) ≥
      α * ‖y (k + 1)‖ ^ 2) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
  have hinner := congrArg (inner ℝ (y (k + 1))) himplicit
  have hpolar : inner ℝ (y (k + 1) - y k) (y (k + 1)) =
      ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        ‖y (k + 1) - y k‖ ^ 2 / 2 := by
    have hsq := norm_sub_sq_real (y (k + 1)) (y k)
    rw [real_inner_comm (y k) (y (k + 1))] at hsq
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [hsq]
  have hstep : h • y (k + 1) = x (k + 1) - x k +
      (β * h) • grad (x k) := by
    rw [hd]
    module
  have hxy : h * inner ℝ (x (k + 1) - x k) (y (k + 1)) =
      ‖x (k + 1) - x k‖ ^ 2 + β * h *
        inner ℝ (x (k + 1) - x k) (grad (x k)) := by
    rw [← real_inner_smul_right, hstep, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right]
  have hyg : h * inner ℝ (grad (x k)) (y (k + 1)) =
      inner ℝ (grad (x k)) (x (k + 1) - x k) + β * h *
        ‖grad (x k)‖ ^ 2 := by
    rw [← real_inner_smul_right, hstep, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [inner_sub_right, inner_sub_right] at hinner
  simp only [real_inner_self_eq_norm_sq, real_inner_smul_right] at hinner
  simp only [inner_sub_right, inner_neg_right, real_inner_smul_right] at hinner
  have hgd : inner ℝ (grad (x k)) (x (k + 1) - x k) =
      inner ℝ (x (k + 1) - x k) (grad (x k)) := by
    rw [real_inner_comm]
  have hdy : inner ℝ (y (k + 1)) (x (k + 1) - x k) =
      inner ℝ (x (k + 1) - x k) (y (k + 1)) := by
    rw [real_inner_comm]
  have hφy : inner ℝ (y (k + 1)) (gradφ (y (k + 1))) =
      inner ℝ (gradφ (y (k + 1))) (y (k + 1)) := by
    rw [real_inner_comm]
  have hpolar' : inner ℝ (y (k + 1)) (y (k + 1) - y k) =
      ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        ‖y (k + 1) - y k‖ ^ 2 / 2 := by
    rw [real_inner_comm]
    exact hpolar
  rw [← inner_sub_right, hdy, hφy] at hinner
  rw [hgd] at hyg
  rw [real_inner_comm] at hinner
  rw [real_inner_comm (y (k + 1)) (y k),
    real_inner_comm (grad (x k)) (y (k + 1))] at hinner
  rw [inner_sub_right] at hpolar'
  rw [real_inner_self_eq_norm_sq] at hpolar'
  have hresidual :
      h * (‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2) =
      -(γ * ‖x (k + 1) - x k‖ ^ 2) -
        h ^ 2 * (inner ℝ (gradφ (y (k + 1))) (y (k + 1)) -
          α * ‖y (k + 1)‖ ^ 2) -
        (h / 2) * ‖y (k + 1) - y k‖ ^ 2 := by
    linear_combination -h * hpolar' + h * hinner - γ * hxy - h * hyg
  have hgamma_d : 0 ≤ γ * ‖x (k + 1) - x k‖ ^ 2 :=
    mul_nonneg hγ (sq_nonneg _)
  have hcoerc_slack : 0 ≤
      inner ℝ (gradφ (y (k + 1))) (y (k + 1)) - α * ‖y (k + 1)‖ ^ 2 :=
    sub_nonneg.mpr hcoerc
  have hpolar_sq : 0 ≤ (h / 2) * ‖y (k + 1) - y k‖ ^ 2 := by positivity
  have hscaled : h * (‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2) ≤ 0 := by
    rw [hresidual]
    nlinarith [mul_nonneg (sq_nonneg h) hcoerc_slack]
  apply nonpos_of_mul_nonpos_left (by simpa [mul_comm] using hscaled) hh

/-- Strong convexity: the gradient vanishes at the global minimizer. -/
private lemma sc_grad_xmin_zero_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (f : H → ℝ) (grad : H → H) (xmin : H)
    (hstrong : IsStronglyConvexFirstOrder μ f grad) (hmin : ∀ z, f xmin ≤ f z) :
    grad xmin = 0 := by
  have hmin' : IsLocalMin f xmin := by
    apply IsMinOn.isLocalMin (s := Set.univ)
      (show IsMinOn f Set.univ xmin from fun u _ => hmin u)
    exact (show Set.univ ∈ nhds (xmin : H) from
      Filter.Eventually.of_forall fun u => Set.mem_univ u)
  have hderiv : HasFDerivAt f (innerSL ℝ (grad xmin)) xmin := by
    convert (hstrong.1 xmin).hasFDerivAt using 1
    ext u
    simpa [innerSL_apply_apply] using (hstrong.2.1 xmin u).symm
  have hzero := hmin'.hasFDerivAt_eq_zero hderiv
  have heval := congrArg (fun q : H →L[ℝ] ℝ => q (grad xmin)) hzero
  simpa [innerSL_apply_apply] using (inner_self_eq_zero.mp heval)

/-- Strong convexity: quadratic gap from the minimizer. -/
private lemma sc_fgap_sq_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (f : H → ℝ) (grad : H → H) (xmin x : H)
    (hstrong : IsStronglyConvexFirstOrder μ f grad) (hmin : ∀ z, f xmin ≤ f z) :
    (μ / 2) * ‖x - xmin‖ ^ 2 ≤ f x - f xmin := by
  have hzero : grad xmin = 0 := sc_grad_xmin_zero_local μ f grad xmin hstrong hmin
  have h := hstrong.2.2 xmin x
  have hmain : f xmin + (μ / 2) * ‖x - xmin‖ ^ 2 ≤ f x := by
    simpa [hzero] using h
  nlinarith

/-- Strong convexity: convex-like gap inequality `⟨grad x, y - x⟩ ≤ f y - f x`. -/
private lemma sc_convex_gap_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (f : H → ℝ) (grad : H → H) (x y : H)
    (hμ : 0 ≤ μ) (hstrong : IsStronglyConvexFirstOrder μ f grad) :
    inner ℝ (grad x) (y - x) ≤ f y - f x := by
  have h := hstrong.2.2 x y
  have hsq : 0 ≤ (μ / 2) * ‖y - x‖ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith

/-- Young's inequality in the form `uv ≤ (c/2)u² + v²/(2c)` for `c > 0`. -/
private lemma two_mul_le_sq_add_sq_local {c u v : ℝ} (hc : 0 < c) :
    u * v ≤ (c / 2) * u ^ 2 + v ^ 2 / (2 * c) := by
  have h : 0 ≤ c * (u - v / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have h' : 0 ≤ c * u ^ 2 - 2 * u * v + v ^ 2 / c := by
    calc
      0 ≤ c * (u - v / c) ^ 2 := h
      _ = c * u ^ 2 - 2 * u * v + v ^ 2 / c := by
        field_simp [ne_of_gt hc]
        ring
  have h2 : 2 * u * v ≤ c * u ^ 2 + v ^ 2 / c := by
    nlinarith
  have hm := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  field_simp [ne_of_gt hc] at hm ⊢
  exact hm

/-- Strong convexity: gradient dominance `f x - f xmin ≤ ‖grad x‖² / (2μ)`. -/
private lemma sc_grad_dominance_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (f : H → ℝ) (grad : H → H) (xmin x : H)
    (hμ : 0 < μ) (hstrong : IsStronglyConvexFirstOrder μ f grad)
    (hmin : ∀ z, f xmin ≤ f z) :
    f x - f xmin ≤ (1 / (2 * μ)) * ‖grad x‖ ^ 2 := by
  have hzero : grad xmin = 0 := sc_grad_xmin_zero_local μ f grad xmin hstrong hmin
  have h := hstrong.2.2 x xmin
  have hmain : inner ℝ (grad x) (xmin - x) + (μ / 2) * ‖xmin - x‖ ^ 2 ≤
      f xmin - f x := by
    nlinarith [h]
  have hrev' : inner ℝ (grad x) (xmin - x) = -inner ℝ (grad x) (x - xmin) := by
    have hsub : x - xmin = -(xmin - x) := by abel
    rw [hsub, inner_neg_right]
    ring
  have hnorm : ‖xmin - x‖ ^ 2 = ‖x - xmin‖ ^ 2 := by
    rw [norm_sub_rev]
  have hmain' : -inner ℝ (grad x) (x - xmin) + (μ / 2) * ‖x - xmin‖ ^ 2 ≤
      f xmin - f x := by
    rw [hrev', hnorm] at hmain
    exact hmain
  have hle : inner ℝ (grad x) (x - xmin) ≤ ‖grad x‖ * ‖x - xmin‖ :=
    real_inner_le_norm (grad x) (x - xmin)
  have hy := two_mul_le_sq_add_sq_local (c := μ) (u := ‖x - xmin‖) (v := ‖grad x‖) hμ
  have hcg : (1 / (2 * μ)) * ‖grad x‖ ^ 2 = ‖grad x‖ ^ 2 / (2 * μ) := by
    ring
  nlinarith [hmain', hle, hy, hcg]

/-- Strong convexity: cross bound `⟨x - xmin, grad x⟩ + f xmin - f x ≤ ‖grad x‖²/(2μ)`. -/
private lemma sc_cross_bound_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (f : H → ℝ) (grad : H → H) (xmin x : H)
    (hμ : 0 < μ) (hstrong : IsStronglyConvexFirstOrder μ f grad)
    (hmin : ∀ z, f xmin ≤ f z) :
    inner ℝ (x - xmin) (grad x) + f xmin - f x ≤
      (1 / (2 * μ)) * ‖grad x‖ ^ 2 := by
  have hgap := sc_fgap_sq_local μ f grad xmin x hstrong hmin
  have hy := two_mul_le_sq_add_sq_local (c := μ) (u := ‖x - xmin‖) (v := ‖grad x‖) hμ
  have hle : inner ℝ (x - xmin) (grad x) ≤ ‖x - xmin‖ * ‖grad x‖ :=
    real_inner_le_norm (x - xmin) (grad x)
  have hcg : (1 / (2 * μ)) * ‖grad x‖ ^ 2 = ‖grad x‖ ^ 2 / (2 * μ) := by
    ring
  nlinarith [hgap, hy, hle, hcg]

/-- PL-type bound `‖grad x‖² ≤ 2L(f x - f xmin)` from smooth strong convexity. -/
private lemma sc_grad_sq_pl_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (μ : ℝ) (f : H → ℝ) (grad : H → H) (L : ℝ)
    (x xmin : H) (hstrong : IsStronglyConvexFirstOrder μ f grad)
    (hmin : ∀ z, f xmin ≤ f z) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hLnonneg : 0 ≤ L) :
    ‖grad x‖ ^ 2 ≤ 2 * L * (f x - f xmin) := by
  by_cases hLz : L = 0
  · rw [hLz]
    have hzx : grad xmin = 0 := sc_grad_xmin_zero_local μ f grad xmin hstrong hmin
    have hxx : grad x = grad xmin := by
      have hLip := hL.2.2
      have hd0 : dist (grad x) (grad xmin) = 0 := by
        apply le_antisymm
        · simpa [hLz] using hLip x xmin
        · exact dist_nonneg
      exact dist_eq_zero.mp hd0
    rw [hxx, hzx]
    simp
  · have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (fun h : 0 = L => hLz h.symm)
    have hdes := smooth_descent_upper_local f grad L hL x (x + (-(1 / L)) • grad x)
    have hd' : (x + (-(1 / L)) • grad x) - x = -(1 / L) • grad x := by
      simp [sub_eq_add_neg]
    have h1 : inner ℝ (grad x) ((x + (-(1 / L)) • grad x) - x) =
        -(1 / L) * ‖grad x‖ ^ 2 := by
      rw [hd', real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h2 : ‖(x + (-(1 / L)) • grad x) - x‖ ^ 2 = (1 / L) ^ 2 * ‖grad x‖ ^ 2 := by
      rw [hd', norm_smul]
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L)]
      exact mul_pow (1 / L) ‖grad x‖ 2
    have hdes' : f (x + (-(1 / L)) • grad x) ≤ f x - (1 / (2 * L)) * ‖grad x‖ ^ 2 := by
      rw [h1, h2] at hdes
      have hfield : -(1 / L) * ‖grad x‖ ^ 2 + (L / 2) * ((1 / L) ^ 2 * ‖grad x‖ ^ 2) =
          -(1 / (2 * L)) * ‖grad x‖ ^ 2 := by
        field_simp [ne_of_gt hLpos]
        ring
      nlinarith [hdes, hfield]
    have hminv : f xmin ≤ f (x + (-(1 / L)) • grad x) := hmin _
    have hlead : f xmin ≤ f x - (1 / (2 * L)) * ‖grad x‖ ^ 2 := le_trans hminv hdes'
    have hlead' : (1 / (2 * L)) * ‖grad x‖ ^ 2 ≤ f x - f xmin := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlead' (by positivity : (0 : ℝ) ≤ 2 * L)
    have hcancel : 2 * L * ((1 / (2 * L)) * ‖grad x‖ ^ 2) = ‖grad x‖ ^ 2 := by
      field_simp [ne_of_gt hLpos] <;> ring
    nlinarith [hmul, hcancel]

/-- Bound on `‖x (k + 1) - x k‖` from the scheme `x (k + 1) - x k = h(y(k+1) - β grad(x k))`. -/
private lemma ipahdd_c1_norm_dx_bound_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (grad : H → H) (h β : ℝ)
    (hh : 0 < h) (hβ : 0 ≤ β) (k : ℕ)
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k))) :
    ‖x (k + 1) - x k‖ ≤ h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖ := by
  calc
    ‖x (k + 1) - x k‖ = ‖h • (y (k + 1) - β • grad (x k))‖ := by rw [hd]
    _ = h * ‖y (k + 1) - β • grad (x k)‖ := by
      rw [norm_smul]
      rw [Real.norm_eq_abs, abs_of_nonneg hh.le]
    _ ≤ h * (‖y (k + 1)‖ + ‖β • grad (x k)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hh.le
    _ = h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖ := by
      have hb : ‖β‖ = β := by
        rw [Real.norm_eq_abs, abs_of_nonneg hβ]
      rw [norm_smul, hb]
      ring

/-- Local coercive energy step with the balance term `(γ/h)‖x(k+1) - x k‖²`. -/
private lemma ipahdd_c1_local_coercive_energy_gamma_step_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : ℕ → H)
    (grad gradφ : H → H) (α h γ β : ℝ) (hh : 0 < h) (hγ : 0 ≤ γ) (k : ℕ)
    (himplicit : y (k + 1) - y k = -γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (hcoerc : inner ℝ (gradφ (y (k + 1))) (y (k + 1)) ≥
      α * ‖y (k + 1)‖ ^ 2) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ / h) * ‖x (k + 1) - x k‖ ^ 2 +
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
  have hinner := congrArg (inner ℝ (y (k + 1))) himplicit
  have hpolar : inner ℝ (y (k + 1) - y k) (y (k + 1)) =
      ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        ‖y (k + 1) - y k‖ ^ 2 / 2 := by
    have hsq := norm_sub_sq_real (y (k + 1)) (y k)
    rw [real_inner_comm (y k) (y (k + 1))] at hsq
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [hsq]
  have hstep : h • y (k + 1) = x (k + 1) - x k +
      (β * h) • grad (x k) := by
    rw [hd]
    module
  have hxy : h * inner ℝ (x (k + 1) - x k) (y (k + 1)) =
      ‖x (k + 1) - x k‖ ^ 2 + β * h *
        inner ℝ (x (k + 1) - x k) (grad (x k)) := by
    rw [← real_inner_smul_right, hstep, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_smul_right]
  have hyg : h * inner ℝ (grad (x k)) (y (k + 1)) =
      inner ℝ (grad (x k)) (x (k + 1) - x k) + β * h *
        ‖grad (x k)‖ ^ 2 := by
    rw [← real_inner_smul_right, hstep, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [inner_sub_right, inner_sub_right] at hinner
  simp only [real_inner_self_eq_norm_sq, real_inner_smul_right] at hinner
  simp only [inner_sub_right, inner_neg_right, real_inner_smul_right] at hinner
  have hgd : inner ℝ (grad (x k)) (x (k + 1) - x k) =
      inner ℝ (x (k + 1) - x k) (grad (x k)) := by
    rw [real_inner_comm]
  have hdy : inner ℝ (y (k + 1)) (x (k + 1) - x k) =
      inner ℝ (x (k + 1) - x k) (y (k + 1)) := by
    rw [real_inner_comm]
  have hφy : inner ℝ (y (k + 1)) (gradφ (y (k + 1))) =
      inner ℝ (gradφ (y (k + 1))) (y (k + 1)) := by
    rw [real_inner_comm]
  have hpolar' : inner ℝ (y (k + 1)) (y (k + 1) - y k) =
      ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        ‖y (k + 1) - y k‖ ^ 2 / 2 := by
    rw [real_inner_comm]
    exact hpolar
  rw [← inner_sub_right, hdy, hφy] at hinner
  rw [hgd] at hyg
  rw [real_inner_comm] at hinner
  rw [real_inner_comm (y (k + 1)) (y k),
    real_inner_comm (grad (x k)) (y (k + 1))] at hinner
  rw [inner_sub_right] at hpolar'
  rw [real_inner_self_eq_norm_sq] at hpolar'
  have hresidual :
      h * (‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2) =
      -(γ * ‖x (k + 1) - x k‖ ^ 2) -
        h ^ 2 * (inner ℝ (gradφ (y (k + 1))) (y (k + 1)) -
          α * ‖y (k + 1)‖ ^ 2) -
        (h / 2) * ‖y (k + 1) - y k‖ ^ 2 := by
    linear_combination -h * hpolar' + h * hinner - γ * hxy - h * hyg
  have hxynorm : h * ((γ / h) * ‖x (k + 1) - x k‖ ^ 2) =
      γ * ‖x (k + 1) - x k‖ ^ 2 := by
    field_simp [ne_of_gt hh] <;> ring
  have hresidual' :
      h * (‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (γ / h) * ‖x (k + 1) - x k‖ ^ 2 +
        (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2) =
      -h ^ 2 * (inner ℝ (gradφ (y (k + 1))) (y (k + 1)) -
          α * ‖y (k + 1)‖ ^ 2) -
        (h / 2) * ‖y (k + 1) - y k‖ ^ 2 := by
    nlinarith [hresidual, hxynorm]
  have hcoerc_slack : 0 ≤
      inner ℝ (gradφ (y (k + 1))) (y (k + 1)) - α * ‖y (k + 1)‖ ^ 2 :=
    sub_nonneg.mpr hcoerc
  have hpolar_sq : 0 ≤ (h / 2) * ‖y (k + 1) - y k‖ ^ 2 := by positivity
  have hscaled : h * (‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ / h) * ‖x (k + 1) - x k‖ ^ 2 +
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2) ≤ 0 := by
    rw [hresidual']
    nlinarith [mul_nonneg (sq_nonneg h) hcoerc_slack]
  apply nonpos_of_mul_nonpos_left (by simpa [mul_comm] using hscaled) hh

/-- Local f-gap energy step: `Δ(f∘x) + coercive terms ≤ 0` under the balance condition. -/
private lemma ipahdd_c1_local_fgap_energy_step_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y : ℕ → H) (f : H → ℝ)
    (grad gradφ : H → H) (L α h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hh : 0 < h)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hres : 0 ≤ γ / h - (γ * β + 1) * (L / 2)) (k : ℕ)
    (himplicit : y (k + 1) - y k = -γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (hcoerc : inner ℝ (gradφ (y (k + 1))) (y (k + 1)) ≥
      α * ‖y (k + 1)‖ ^ 2) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
  have hbal := ipahdd_c1_local_coercive_energy_gamma_step_local x y grad gradφ α h γ β
    hh hγ k himplicit hd hcoerc
  have hΔf : f (x (k + 1)) - f (x k) ≤
      inner ℝ (grad (x k)) (x (k + 1) - x k) + (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    nlinarith [smooth_descent_upper_local f grad L hL (x k) (x (k + 1))]
  have hγβ : 0 ≤ γ * β + 1 := by positivity
  have hΔfc : (γ * β + 1) * (f (x (k + 1)) - f (x k)) ≤
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        (γ * β + 1) * (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hΔf hγβ
    rw [real_inner_comm] at hm
    nlinarith [hm]
  have hres' : (γ * β + 1) * (L / 2) - γ / h ≤ 0 := by
    nlinarith [hres]
  have hresD : ((γ * β + 1) * (L / 2) - γ / h) * ‖x (k + 1) - x k‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hres' (sq_nonneg _)
  nlinarith [hbal, hΔfc, hresD]

/-- Cross-term bound: `ε⟨x(k+1)-xmin, y(k+1)⟩ - ε⟨xk-xmin, yk⟩` in terms of the
    squared increments and f-gaps (used to prove the decrement (3.2)). -/
private lemma epsilon_cross_term_bound_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (xmin : H) (f : H → ℝ)
    (grad gradφ : H → H) (μ K ε h γ β : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hh : 0 < h) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsc : IsStronglyConvexFirstOrder μ f grad)
    (hk : ‖gradφ (y (k + 1))‖ ≤ K * ‖y (k + 1)‖)
    (himplicit : y (k + 1) - y k = -γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k))) :
    ε * (inner ℝ (x (k + 1) - xmin) (y (k + 1)) - inner ℝ (x k - xmin) (y k)) ≤
      (ε / h + ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 +
        ε * β * (f (x (k + 1)) - f (x k)) + ε * h * (f xmin - f (x k)) +
          (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 := by
  have hcross := mixed_energy_cross_increment_identity_local x y xmin grad gradφ h γ himplicit
  have hyk : y (k + 1) = h⁻¹ • (x (k + 1) - x k) + β • grad (x k) := by
    rw [hd]
    have hh0 : h ≠ 0 := ne_of_gt hh
    rw [inv_smul_smul₀ hh0, sub_add_cancel]
  have hinner_dy : inner ℝ (x (k + 1) - x k) (y (k + 1)) =
      h⁻¹ * ‖x (k + 1) - x k‖ ^ 2 + β * inner ℝ (x (k + 1) - x k) (grad (x k)) := by
    rw [hyk, inner_add_right]
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hneg : -γ • (x (k + 1) - x k) = γ • (x k - x (k + 1)) := by
    module
  have hinner_imp : inner ℝ (x k - xmin) (-γ • (x (k + 1) - x k) -
      h • gradφ (y (k + 1)) - h • grad (x k)) =
      γ * inner ℝ (x k - xmin) (x k - x (k + 1)) -
        h * inner ℝ (x k - xmin) (gradφ (y (k + 1))) -
          h * inner ℝ (x k - xmin) (grad (x k)) := by
    rw [hneg, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right]
  rw [hcross, hinner_dy, hinner_imp]
  have hconv' : inner ℝ (x (k + 1) - x k) (grad (x k)) ≤ f (x (k + 1)) - f (x k) := by
    have h := sc_convex_gap_local μ f grad (x k) (x (k + 1)) (le_of_lt hμ) hsc
    rwa [real_inner_comm] at h
  have h1 : ε * β * inner ℝ (x (k + 1) - x k) (grad (x k)) ≤
      ε * β * (f (x (k + 1)) - f (x k)) := by
    exact mul_le_mul_of_nonneg_left hconv' (mul_nonneg hε hβ)
  have h2 : ε * γ * inner ℝ (x k - xmin) (x k - x (k + 1)) ≤
      ε * γ * (‖x k - xmin‖ * ‖x (k + 1) - x k‖) := by
    have hεγ : 0 ≤ ε * γ := mul_nonneg hε hγ
    have h2' : inner ℝ (x k - xmin) (x k - x (k + 1)) ≤
        ‖x k - xmin‖ * ‖x (k + 1) - x k‖ := by
      simpa [norm_sub_rev] using real_inner_le_norm (x k - xmin) (x k - x (k + 1))
    exact mul_le_mul_of_nonneg_left h2' hεγ
  have h3 : -ε * h * inner ℝ (x k - xmin) (gradφ (y (k + 1))) ≤
      ε * h * K * (‖x k - xmin‖ * ‖y (k + 1)‖) := by
    have hinn3 := real_inner_le_norm (x k - xmin) (-gradφ (y (k + 1)))
    rw [inner_neg_right, norm_neg] at hinn3
    have hk' : ‖x k - xmin‖ * ‖gradφ (y (k + 1))‖ ≤
        ‖x k - xmin‖ * (K * ‖y (k + 1)‖) :=
      mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    have hinn3' : -inner ℝ (x k - xmin) (gradφ (y (k + 1))) ≤
        ‖x k - xmin‖ * (K * ‖y (k + 1)‖) := le_trans hinn3 hk'
    have hmul := mul_le_mul_of_nonneg_left hinn3' (mul_nonneg hε hh.le)
    nlinarith only [hmul]
  have h4' : inner ℝ (xmin - x k) (grad (x k)) + (μ / 2) * ‖x k - xmin‖ ^ 2 ≤
      f xmin - f (x k) := by
    have h := hsc.2.2 (x k) xmin
    rw [real_inner_comm] at h
    have hnorm : ‖xmin - x k‖ ^ 2 = ‖x k - xmin‖ ^ 2 := by rw [norm_sub_rev]
    rw [hnorm] at h
    linarith only [h]
  have h4 : ε * h * (inner ℝ (xmin - x k) (grad (x k)) + (μ / 2) * ‖x k - xmin‖ ^ 2) ≤
      ε * h * (f xmin - f (x k)) := by
    exact mul_le_mul_of_nonneg_left h4' (mul_nonneg hε hh.le)
  have hneg_inner : inner ℝ (xmin - x k) (grad (x k)) =
      -inner ℝ (x k - xmin) (grad (x k)) := by
    have hsub : x k - xmin = -(xmin - x k) := by abel
    rw [hsub, inner_neg_left]
    ring
  have hneg_inner' : ε * h * inner ℝ (xmin - x k) (grad (x k)) =
      -ε * h * inner ℝ (x k - xmin) (grad (x k)) := by
    rw [hneg_inner]
    ring
  have hc : 0 < h * μ / 2 := by positivity
  have hy1 := two_mul_le_sq_add_sq_local (c := h * μ / 2)
    (u := ‖x k - xmin‖) (v := γ * ‖x (k + 1) - x k‖) hc
  have hmul1 := mul_le_mul_of_nonneg_left hy1 hε
  have hb1 : ε * (((h * μ / 2) / 2) * ‖x k - xmin‖ ^ 2) =
      (ε * h * μ / 4) * ‖x k - xmin‖ ^ 2 := by
    ring
  have hb2 : ε * ((γ * ‖x (k + 1) - x k‖) ^ 2 / (2 * (h * μ / 2))) =
      (ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 := by
    field_simp [ne_of_gt hh, ne_of_gt hμ] <;> ring
  have hyoung1 : ε * γ * (‖x k - xmin‖ * ‖x (k + 1) - x k‖) ≤
      (ε * h * μ / 4) * ‖x k - xmin‖ ^ 2 + (ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 := by
    nlinarith only [hmul1, hb1, hb2]
  have hy2 := two_mul_le_sq_add_sq_local (c := h * μ / 2)
    (u := ‖x k - xmin‖) (v := h * K * ‖y (k + 1)‖) hc
  have hmul2 := mul_le_mul_of_nonneg_left hy2 hε
  have hb3 : ε * ((h * K * ‖y (k + 1)‖) ^ 2 / (2 * (h * μ / 2))) =
      (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 := by
    field_simp [ne_of_gt hh, ne_of_gt hμ] <;> ring
  have hyoung2 : ε * h * K * (‖x k - xmin‖ * ‖y (k + 1)‖) ≤
      (ε * h * μ / 4) * ‖x k - xmin‖ ^ 2 + (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 := by
    nlinarith only [hmul2, hb1, hb3]
  have h2y : ε * γ * inner ℝ (x k - xmin) (x k - x (k + 1)) ≤
      (ε * h * μ / 4) * ‖x k - xmin‖ ^ 2 +
        (ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 := by
    nlinarith only [h2, hyoung1]
  have h3y : -ε * h * inner ℝ (x k - xmin) (gradφ (y (k + 1))) ≤
      (ε * h * μ / 4) * ‖x k - xmin‖ ^ 2 + (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 := by
    nlinarith only [h3, hyoung2]
  have hbD : (ε / h) * ‖x (k + 1) - x k‖ ^ 2 = ε * h⁻¹ * ‖x (k + 1) - x k‖ ^ 2 := by
    field_simp [ne_of_gt hh] <;> ring
  have hyoung : ε * γ * inner ℝ (x k - xmin) (x k - x (k + 1)) -
      ε * h * inner ℝ (x k - xmin) (gradφ (y (k + 1))) -
        ε * h * inner ℝ (x k - xmin) (grad (x k)) ≤
      (ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 + (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 +
        ε * h * (f xmin - f (x k)) := by
    nlinarith only [h2y, h3y, h4, hneg_inner']
  nlinarith only [h1, hyoung, hbD]

/-- Local decrement (3.2): one-step decay of the ε-Lyapunov energy
    `Eε k = ‖yk‖²/2 + (1-εβ+γβ)(f(xk) - fxmin) + ε⟨xk - xmin, yk⟩`. -/
private lemma epsilon_lyapunov_lower_step_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (xmin : H) (f : H → ℝ)
    (grad gradφ : H → H) (K α ε h μ γ β : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hh : 0 < h)
    (hμ : 0 < μ)
    (hEε : ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2 ≤ 0)
    (hcross : ε * (inner ℝ (x (k + 1) - xmin) (y (k + 1)) -
        inner ℝ (x k - xmin) (y k)) ≤
      (ε / h + ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 +
        ε * β * (f (x (k + 1)) - f (x k)) + ε * h * (f xmin - f (x k)) +
          (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2)
    (hdx : ‖x (k + 1) - x k‖ ^ 2 ≤ 2 * h ^ 2 * ‖y (k + 1)‖ ^ 2 +
      2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2)
    (hεy : ε * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ) ≤ α / 2)
    (hεg : ε * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ) ≤ β / 2) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (1 - ε * β + γ * β) * (f (x (k + 1)) - f (x k)) +
        ε * (inner ℝ (x (k + 1) - xmin) (y (k + 1)) - inner ℝ (x k - xmin) (y k)) ≤
      -(h * α / 2) * ‖y (k + 1)‖ ^ 2 - (β * h / 2) * ‖grad (x k)‖ ^ 2 -
        ε * h * (f (x k) - f xmin) := by
  have hcoef0 : 0 ≤ ε / h + ε * γ ^ 2 / (h * μ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdx hcoef0
  have hc1 : (ε / h + ε * γ ^ 2 / (h * μ)) * (2 * h ^ 2 * ‖y (k + 1)‖ ^ 2) =
      (2 * ε * h + 2 * ε * γ ^ 2 * h / μ) * ‖y (k + 1)‖ ^ 2 := by
    field_simp [ne_of_gt hh, ne_of_gt hμ] <;> ring
  have hc2 : (ε / h + ε * γ ^ 2 / (h * μ)) *
      (2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2) =
      (2 * ε * h * β ^ 2 + 2 * ε * γ ^ 2 * h * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 := by
    field_simp [ne_of_gt hh, ne_of_gt hμ] <;> ring
  have hdxbound : (ε / h + ε * γ ^ 2 / (h * μ)) * ‖x (k + 1) - x k‖ ^ 2 ≤
      (2 * ε * h + 2 * ε * γ ^ 2 * h / μ) * ‖y (k + 1)‖ ^ 2 +
        (2 * ε * h * β ^ 2 + 2 * ε * γ ^ 2 * h * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 := by
    nlinarith only [hmul, hc1, hc2]
  have hεy' : ε * h * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ) ≤ h * α / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hεy hh.le]
  have hεg' : ε * h * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ) ≤ h * β / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hεg hh.le]
  have hεyY0 : ε * h * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 ≤
      h * α / 2 * ‖y (k + 1)‖ ^ 2 := by
    have hsqY : 0 ≤ ‖y (k + 1)‖ ^ 2 := sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hεy' hsqY]
  have hεyY : (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 + 2 * ε * h * ‖y (k + 1)‖ ^ 2 +
      (2 * ε * γ ^ 2 * h / μ) * ‖y (k + 1)‖ ^ 2 ≤ h * α / 2 * ‖y (k + 1)‖ ^ 2 := by
    have hbY : ε * h * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 =
        (ε * h * K ^ 2 / μ + 2 * ε * h + 2 * ε * γ ^ 2 * h / μ) * ‖y (k + 1)‖ ^ 2 := by
      field_simp [ne_of_gt hμ] <;> ring
    nlinarith only [hεyY0, hbY]
  have hεgG0 : ε * h * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 ≤
      h * β / 2 * ‖grad (x k)‖ ^ 2 := by
    have hsqG : 0 ≤ ‖grad (x k)‖ ^ 2 := sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hεg' hsqG]
  have hεgG : (2 * ε * h * β ^ 2) * ‖grad (x k)‖ ^ 2 +
      (2 * ε * γ ^ 2 * h * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 ≤ h * β / 2 * ‖grad (x k)‖ ^ 2 := by
    have hbG : ε * h * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 =
        (2 * ε * h * β ^ 2 + 2 * ε * γ ^ 2 * h * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 := by
      field_simp [ne_of_gt hμ] <;> ring
    nlinarith only [hεgG0, hbG]
  have hsplitY : h * α / 2 * ‖y (k + 1)‖ ^ 2 + h * α / 2 * ‖y (k + 1)‖ ^ 2 =
      h * α * ‖y (k + 1)‖ ^ 2 := by ring
  have hsplitG : β * h / 2 * ‖grad (x k)‖ ^ 2 + β * h / 2 * ‖grad (x k)‖ ^ 2 =
      β * h * ‖grad (x k)‖ ^ 2 := by ring
  have hYparts : (ε * h * K ^ 2 / μ) * ‖y (k + 1)‖ ^ 2 + 2 * ε * h * ‖y (k + 1)‖ ^ 2 +
      (2 * ε * γ ^ 2 * h / μ) * ‖y (k + 1)‖ ^ 2 + h * α / 2 * ‖y (k + 1)‖ ^ 2 ≤
      h * α * ‖y (k + 1)‖ ^ 2 := by
    nlinarith only [hεyY, hsplitY]
  have hGparts : (2 * ε * h * β ^ 2) * ‖grad (x k)‖ ^ 2 +
      (2 * ε * γ ^ 2 * h * β ^ 2 / μ) * ‖grad (x k)‖ ^ 2 +
        β * h / 2 * ‖grad (x k)‖ ^ 2 ≤ β * h * ‖grad (x k)‖ ^ 2 := by
    nlinarith only [hεgG, hsplitG]
  have hstep1 : ε * (inner ℝ (x (k + 1) - xmin) (y (k + 1)) - inner ℝ (x k - xmin) (y k)) -
      ε * β * (f (x (k + 1)) - f (x k)) + ε * h * (f (x k) - f xmin) ≤
      (h * α / 2) * ‖y (k + 1)‖ ^ 2 + (β * h / 2) * ‖grad (x k)‖ ^ 2 := by
    clear hcoef0 hmul hc1 hc2 hεy' hεg' hεyY0 hεyY hεgG0 hεgG hsplitY hsplitG hdx hεy hεg
    nlinarith only [hcross, hdxbound, hYparts, hGparts]
  clear hcross hdxbound hYparts hGparts
  nlinarith only [hEε, hstep1]

/-- Expansion identity: recombine `Eε(k+1)` into increments, cross terms and f-gaps. -/
private lemma epsilon_lyapunov_expansion_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (xmin : H) (f : H → ℝ) (grad : H → H)
    (ε h γ β : ℝ) (hh : 0 < h) (k : ℕ)
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k))) :
    ‖y (k + 1)‖ ^ 2 / 2 + (1 - ε * β + γ * β) * (f (x (k + 1)) - f xmin) +
        ε * inner ℝ (x (k + 1) - xmin) (y (k + 1)) =
      ‖y (k + 1)‖ ^ 2 / 2 + (1 - ε * β + γ * β) * (f (x (k + 1)) - f (x k)) +
        ε * inner ℝ (x (k + 1) - x k) (y (k + 1)) +
          (ε / h) * inner ℝ (x k - xmin) (x (k + 1) - x k) +
            (1 + γ * β) * (f (x k) - f xmin) +
              ε * β * (inner ℝ (x k - xmin) (grad (x k)) + f xmin - f (x k)) := by
  have hyk : y (k + 1) = h⁻¹ • (x (k + 1) - x k) + β • grad (x k) := by
    rw [hd]
    have hh0 : h ≠ 0 := ne_of_gt hh
    rw [inv_smul_smul₀ hh0, sub_add_cancel]
  have hx : x (k + 1) - xmin = (x (k + 1) - x k) + (x k - xmin) := by abel
  have hinner1 : inner ℝ (x (k + 1) - xmin) (y (k + 1)) =
      inner ℝ (x (k + 1) - x k) (y (k + 1)) +
        inner ℝ (x k - xmin) (y (k + 1)) := by
    rw [hx, inner_add_left]
  have hinner2 : inner ℝ (x k - xmin) (y (k + 1)) =
      h⁻¹ * inner ℝ (x k - xmin) (x (k + 1) - x k) +
        β * inner ℝ (x k - xmin) (grad (x k)) := by
    rw [hyk, inner_add_right]
    simp only [real_inner_smul_right]
  have hinner1ε : ε * inner ℝ (x (k + 1) - xmin) (y (k + 1)) =
      ε * inner ℝ (x (k + 1) - x k) (y (k + 1)) +
        ε * inner ℝ (x k - xmin) (y (k + 1)) := by
    rw [hinner1]
    ring
  have hinner2ε : ε * inner ℝ (x k - xmin) (y (k + 1)) =
      (ε / h) * inner ℝ (x k - xmin) (x (k + 1) - x k) +
        ε * β * inner ℝ (x k - xmin) (grad (x k)) := by
    rw [hinner2]
    field_simp [ne_of_gt hh] <;> ring
  nlinarith only [hinner1ε, hinner2ε]

/-- Local (3.3): upper bound `Eε(k+1) ≤ CY·‖y(k+1)‖² + CG·‖grad(xk)‖² + CF·F`. -/
private lemma epsilon_lyapunov_upper_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (xmin : H) (f : H → ℝ) (grad : H → H)
    (L ε h μ γ β : ℝ) (k : ℕ) (hL : 0 ≤ L) (hε : 0 ≤ ε) (hh : 0 < h) (hμ : 0 < μ)
    (hβ : 0 ≤ β) (hεcon : 0 ≤ 1 - ε * β + γ * β)
    (hsmooth : f (x (k + 1)) ≤ f (x k) + inner ℝ (grad (x k)) (x (k + 1) - x k) +
      (L / 2) * ‖x (k + 1) - x k‖ ^ 2)
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (hsc1 : (μ / 2) * ‖x k - xmin‖ ^ 2 ≤ f (x k) - f xmin)
    (hsc3 : inner ℝ (x k - xmin) (grad (x k)) + f xmin - f (x k) ≤
      (1 / (2 * μ)) * ‖grad (x k)‖ ^ 2) :
    ‖y (k + 1)‖ ^ 2 / 2 + (1 - ε * β + γ * β) * (f (x (k + 1)) - f xmin) +
        ε * inner ℝ (x (k + 1) - xmin) (y (k + 1)) ≤
      (1 / 2 + (1 - ε * β + γ * β) * (h / 2 + L * h ^ 2) + ε * (2 * h + h * β / 2)) *
          ‖y (k + 1)‖ ^ 2 +
        ((1 - ε * β + γ * β) * (h / 2 + h * β + L * h ^ 2 * β ^ 2) +
          ε * (h * β / 2 + h * β ^ 2) + ε * β / (2 * μ)) * ‖grad (x k)‖ ^ 2 +
        ((1 + γ * β) + ε / (h * μ)) * (f (x k) - f xmin) := by
  rw [epsilon_lyapunov_expansion_local x y xmin f grad ε h γ β hh k hd]
  have hdx : ‖x (k + 1) - x k‖ ≤ h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖ :=
    ipahdd_c1_norm_dx_bound_local x y grad h β hh hβ k hd
  have hdxsq : ‖x (k + 1) - x k‖ ^ 2 ≤
      2 * h ^ 2 * ‖y (k + 1)‖ ^ 2 + 2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    have hsq : ‖x (k + 1) - x k‖ ^ 2 ≤ (h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖) ^ 2 := by
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact hdx)
    have hsq' : (h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖) ^ 2 ≤
        2 * h ^ 2 * ‖y (k + 1)‖ ^ 2 + 2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
      nlinarith only [sq_nonneg (h * ‖y (k + 1)‖ - h * β * ‖grad (x k)‖)]
    exact le_trans hsq hsq'
  have h1 : (1 - ε * β + γ * β) * (f (x (k + 1)) - f (x k)) ≤
      (1 - ε * β + γ * β) * (inner ℝ (grad (x k)) (x (k + 1) - x k) +
        (L / 2) * ‖x (k + 1) - x k‖ ^ 2) := by
    have hΔ : f (x (k + 1)) - f (x k) ≤
        inner ℝ (grad (x k)) (x (k + 1) - x k) + (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
      nlinarith only [hsmooth]
    exact mul_le_mul_of_nonneg_left hΔ hεcon
  have hgy : ‖grad (x k)‖ * ‖y (k + 1)‖ ≤
      (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) / 2 := by
    nlinarith only [sq_nonneg (‖grad (x k)‖ - ‖y (k + 1)‖)]
  have hgdy : h * (‖grad (x k)‖ * ‖y (k + 1)‖) ≤
      h * ((‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hgy hh.le
  have hgd : inner ℝ (grad (x k)) (x (k + 1) - x k) ≤
      h * (‖grad (x k)‖ * ‖y (k + 1)‖) + h * β * ‖grad (x k)‖ ^ 2 := by
    have hle := real_inner_le_norm (grad (x k)) (x (k + 1) - x k)
    have hm : ‖grad (x k)‖ * ‖x (k + 1) - x k‖ ≤
        ‖grad (x k)‖ * (h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖) := by
      exact mul_le_mul_of_nonneg_left hdx (norm_nonneg (grad (x k)))
    nlinarith only [hle, hm]
  have hLd : (L / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      L * h ^ 2 * ‖y (k + 1)‖ ^ 2 + L * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    have hL0' : 0 ≤ L / 2 := div_nonneg hL (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hdxsq hL0'
    have hbL1 : (L / 2) * (2 * h ^ 2 * ‖y (k + 1)‖ ^ 2) = L * h ^ 2 * ‖y (k + 1)‖ ^ 2 := by ring
    have hbL2 : (L / 2) * (2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2) =
        L * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by ring
    nlinarith only [hmul, hbL1, hbL2]
  have hgdall : inner ℝ (grad (x k)) (x (k + 1) - x k) + (L / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
      (h / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) + h * β * ‖grad (x k)‖ ^ 2 +
        L * h ^ 2 * ‖y (k + 1)‖ ^ 2 + L * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    have hgd2 : h * (‖grad (x k)‖ * ‖y (k + 1)‖) + h * β * ‖grad (x k)‖ ^ 2 ≤
        (h / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) + h * β * ‖grad (x k)‖ ^ 2 := by
      nlinarith only [hgdy]
    nlinarith only [hgd, hgd2, hLd]
  have h2 : (1 - ε * β + γ * β) * (inner ℝ (grad (x k)) (x (k + 1) - x k) +
      (L / 2) * ‖x (k + 1) - x k‖ ^ 2) ≤
      (1 - ε * β + γ * β) * ((h / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) +
        h * β * ‖grad (x k)‖ ^ 2 + L * h ^ 2 * ‖y (k + 1)‖ ^ 2 +
          L * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2) := by
    exact mul_le_mul_of_nonneg_left hgdall hεcon
  have h3 : ε * inner ℝ (x (k + 1) - x k) (y (k + 1)) ≤
      ε * (h * ‖y (k + 1)‖ ^ 2 + (h * β / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2)) := by
    have hle := real_inner_le_norm (x (k + 1) - x k) (y (k + 1))
    have hdy : ‖x (k + 1) - x k‖ * ‖y (k + 1)‖ ≤
        h * ‖y (k + 1)‖ ^ 2 + h * β * (‖grad (x k)‖ * ‖y (k + 1)‖) := by
      have hm : ‖x (k + 1) - x k‖ * ‖y (k + 1)‖ ≤
          (h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖) * ‖y (k + 1)‖ := by
        exact mul_le_mul_of_nonneg_right hdx (norm_nonneg (y (k + 1)))
      nlinarith only [hm]
    have hβgy : h * β * (‖grad (x k)‖ * ‖y (k + 1)‖) ≤
        (h * β / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hgy (by positivity : (0 : ℝ) ≤ h * β)
      nlinarith only [hm]
    have hd3 : inner ℝ (x (k + 1) - x k) (y (k + 1)) ≤
        h * ‖y (k + 1)‖ ^ 2 + (h * β / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) := by
      nlinarith only [hle, hdy, hβgy]
    exact mul_le_mul_of_nonneg_left hd3 hε
  have hquad : inner ℝ (x k - xmin) (x (k + 1) - x k) ≤
      (‖x k - xmin‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) / 2 := by
    have hsq := norm_sub_sq_real (x k - xmin) (x (k + 1) - x k)
    nlinarith only [hsq, sq_nonneg ‖x k - xmin - (x (k + 1) - x k)‖]
  have h4a : (ε / h) * inner ℝ (x k - xmin) (x (k + 1) - x k) ≤
      (ε / (2 * h)) * (‖x k - xmin‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) := by
    have hεh : 0 ≤ ε / h := div_nonneg hε hh.le
    have hmul := mul_le_mul_of_nonneg_left hquad hεh
    have hb : (ε / h) * ((‖x k - xmin‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) / 2) =
        (ε / (2 * h)) * (‖x k - xmin‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) := by
      field_simp [ne_of_gt hh] <;> ring
    nlinarith only [hmul, hb]
  have hF1 : (ε / (2 * h)) * ‖x k - xmin‖ ^ 2 ≤
      (ε / (h * μ)) * (f (x k) - f xmin) := by
    have hdiv : 0 < 2 / μ := by positivity
    have hb1 : (2 / μ) * ((μ / 2) * ‖x k - xmin‖ ^ 2) = ‖x k - xmin‖ ^ 2 := by
      field_simp [ne_of_gt hμ] <;> ring
    have h1 := mul_le_mul_of_nonneg_left hsc1 hdiv.le
    have hnormle : ‖x k - xmin‖ ^ 2 ≤ (2 / μ) * (f (x k) - f xmin) := by
      nlinarith only [h1, hb1]
    have hε2h : 0 ≤ ε / (2 * h) := div_nonneg hε (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hnormle hε2h
    have hb2 : (ε / (2 * h)) * ((2 / μ) * (f (x k) - f xmin)) =
        (ε / (h * μ)) * (f (x k) - f xmin) := by
      field_simp [ne_of_gt hh, ne_of_gt hμ] <;> ring
    nlinarith only [h2, hb2]
  have hD1 : (ε / (2 * h)) * ‖x (k + 1) - x k‖ ^ 2 ≤
      ε * h * ‖y (k + 1)‖ ^ 2 + ε * h * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    have hε2h : 0 ≤ ε / (2 * h) := div_nonneg hε (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hdxsq hε2h
    have hc1 : (ε / (2 * h)) * (2 * h ^ 2 * ‖y (k + 1)‖ ^ 2) = ε * h * ‖y (k + 1)‖ ^ 2 := by
      field_simp [ne_of_gt hh] <;> ring
    have hc2 : (ε / (2 * h)) * (2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2) =
        ε * h * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
      field_simp [ne_of_gt hh] <;> ring
    nlinarith only [hmul, hc1, hc2]
  have h4b : (ε / (2 * h)) * (‖x k - xmin‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) ≤
      (ε / (h * μ)) * (f (x k) - f xmin) + ε * h * ‖y (k + 1)‖ ^ 2 +
        ε * h * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    have hb4 : (ε / (2 * h)) * (‖x k - xmin‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) =
        (ε / (2 * h)) * ‖x k - xmin‖ ^ 2 + (ε / (2 * h)) * ‖x (k + 1) - x k‖ ^ 2 := by
      ring
    nlinarith only [hF1, hD1, hb4]
  have h6 : ε * β * (inner ℝ (x k - xmin) (grad (x k)) + f xmin - f (x k)) ≤
      (ε * β / (2 * μ)) * ‖grad (x k)‖ ^ 2 := by
    have hεβ : 0 ≤ ε * β := mul_nonneg hε hβ
    have h6' := mul_le_mul_of_nonneg_left hsc3 hεβ
    have hb : ε * β * ((1 / (2 * μ)) * ‖grad (x k)‖ ^ 2) =
        (ε * β / (2 * μ)) * ‖grad (x k)‖ ^ 2 := by
      ring
    nlinarith only [h6', hb]
  have h123 : (1 - ε * β + γ * β) * (f (x (k + 1)) - f (x k)) +
      ε * inner ℝ (x (k + 1) - x k) (y (k + 1)) ≤
      (1 - ε * β + γ * β) * ((h / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2) +
          h * β * ‖grad (x k)‖ ^ 2 + L * h ^ 2 * ‖y (k + 1)‖ ^ 2 +
            L * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2) +
        ε * (h * ‖y (k + 1)‖ ^ 2 + (h * β / 2) * (‖grad (x k)‖ ^ 2 + ‖y (k + 1)‖ ^ 2)) := by
    nlinarith only [h1, h2, h3]
  have h45 : (ε / h) * inner ℝ (x k - xmin) (x (k + 1) - x k) ≤
      (ε / (h * μ)) * (f (x k) - f xmin) + ε * h * ‖y (k + 1)‖ ^ 2 +
        ε * h * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    nlinarith only [h4a, h4b]
  have hA0 : 0 ≤ ‖y (k + 1)‖ ^ 2 := sq_nonneg _
  have hAslack : ε * h * ‖y (k + 1)‖ ^ 2 ≤ 2 * ε * h * ‖y (k + 1)‖ ^ 2 := by
    nlinarith only [mul_nonneg (mul_nonneg hε hh.le) hA0]
  have hF0 : 0 ≤ f (x k) - f xmin := by
    have hpos : 0 ≤ (μ / 2) * ‖x k - xmin‖ ^ 2 := by positivity
    exact le_trans hpos hsc1
  have hFslack : -(ε * β) * (f (x k) - f xmin) ≤
      (ε / (h * μ)) * (f (x k) - f xmin) := by
    have hcoef : 0 ≤ ε * β + ε / (h * μ) := by positivity
    nlinarith only [mul_nonneg hcoef hF0]
  clear hdx hdxsq h1 hgy hgdy hgd hLd hgdall h2 h3 hquad h4a hF1 hD1 h4b hA0 hF0
  clear hsmooth hd hsc1 hsc3 hL hε hh hμ hβ hεcon
  linarith [h123, h45, h6, hAslack, hFslack]

/-- Lower bound `C4 ≤ Eε k`: `(1/2-ε/2)‖yk‖² + (1-εβ+γβ-ε/μ)(f(xk)-fxmin) ≤ Eε k`. -/
private lemma epsilon_lyapunov_lower_bound_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (xmin : H) (f : H → ℝ) (grad : H → H)
    (μ ε β γ : ℝ) (k : ℕ) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hsc1 : (μ / 2) * ‖x k - xmin‖ ^ 2 ≤ f (x k) - f xmin) :
    (1 / 2 - ε / 2) * ‖y k‖ ^ 2 + (1 - ε * β + γ * β - ε / μ) * (f (x k) - f xmin) ≤
      ‖y k‖ ^ 2 / 2 + (1 - ε * β + γ * β) * (f (x k) - f xmin) +
        ε * inner ℝ (x k - xmin) (y k) := by
  have hinner : -ε * inner ℝ (x k - xmin) (y k) ≤
      (ε / 2) * ‖x k - xmin‖ ^ 2 + (ε / 2) * ‖y k‖ ^ 2 := by
    have hsq := norm_add_sq_real (x k - xmin) (y k)
    have hle : -2 * inner ℝ (x k - xmin) (y k) ≤
        ‖x k - xmin‖ ^ 2 + ‖y k‖ ^ 2 := by
      nlinarith only [hsq, sq_nonneg ‖x k - xmin + y k‖]
    have hm := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ε / 2)
    nlinarith only [hm]
  have hsc1' : (ε / 2) * ‖x k - xmin‖ ^ 2 ≤ (ε / μ) * (f (x k) - f xmin) := by
    have hdiv : 0 < 2 / μ := by positivity
    have hb1 : (2 / μ) * ((μ / 2) * ‖x k - xmin‖ ^ 2) = ‖x k - xmin‖ ^ 2 := by
      field_simp [ne_of_gt hμ] <;> ring
    have h1 := mul_le_mul_of_nonneg_left hsc1 hdiv.le
    have hnormle : ‖x k - xmin‖ ^ 2 ≤ (2 / μ) * (f (x k) - f xmin) := by
      nlinarith only [h1, hb1]
    have h2 := mul_le_mul_of_nonneg_left hnormle (by positivity : (0 : ℝ) ≤ ε / 2)
    have hb2 : (ε / 2) * ((2 / μ) * (f (x k) - f xmin)) = (ε / μ) * (f (x k) - f xmin) := by
      field_simp [ne_of_gt hμ] <;> ring
    nlinarith only [h2, hb2]
  nlinarith only [hinner, hsc1']

/-- Existence of a small enough `ε > 0` satisfying the coefficient conditions of
    Theorem 3.2: `εβ + ε/μ ≤ (1+γβ)/2`, `ε(K²/μ + 2 + 2γ²/μ) ≤ α/2`,
    `ε(2β² + 2γ²β²/μ) ≤ β/2`. -/
private lemma exists_small_epsilon_local {μ K α γ β : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hK : 0 < K) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ε * (β + 1 / μ) ≤ (1 + γ * β) / 2 ∧
      ε * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ) ≤ α / 2 ∧
      ε * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ) ≤ β / 2 := by
  let a : ℝ := (1 + γ * β) / (2 * (β + 1 / μ))
  let b : ℝ := α / (2 * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ))
  let c : ℝ := β / (2 * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ))
  let ε : ℝ := min (1 / 2) (min a (min b c))
  refine ⟨ε, ?pos, ?h1, ?h2, ?h3, ?h4⟩
  · dsimp [ε]
    have ha : 0 < a := by
      dsimp [a]
      positivity
    have hb : 0 < b := by
      dsimp [b]
      positivity
    have hc0 : 0 < c := by
      dsimp [c]
      positivity
    exact lt_min (by norm_num) (lt_min ha (lt_min hb hc0))
  · dsimp [ε]
    exact min_le_left _ _
  · dsimp [ε]
    have hεa : ε ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
    have hden : 0 < 2 * (β + 1 / μ) := by positivity
    have hεa' : ε * (2 * (β + 1 / μ)) ≤ 1 + γ * β := (le_div_iff₀ hden).mp hεa
    nlinarith only [hεa']
  · dsimp [ε]
    have hεb : ε ≤ b :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hden : 0 < 2 * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ) := by positivity
    have hεb' : ε * (2 * (K ^ 2 / μ + 2 + 2 * γ ^ 2 / μ)) ≤ α :=
      (le_div_iff₀ hden).mp hεb
    nlinarith only [hεb']
  · dsimp [ε]
    have hεc : ε ≤ c :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hden : 0 < 2 * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ) := by positivity
    have hεc' : ε * (2 * (2 * β ^ 2 + 2 * γ ^ 2 * β ^ 2 / μ)) ≤ β :=
      (le_div_iff₀ hden).mp hεc
    nlinarith only [hεc']

/-- Reindexing: `∑_{k=1}^{n} a^k = a · ∑_{k=0}^{n-1} a^k`. -/
private lemma sum_Icc_one_range_mul_local {α : Type*} [CommSemiring α] (a : α) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, a ^ k) = a * (∑ k ∈ Finset.range n, a ^ k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (∑ k ∈ Finset.Icc 1 (n + 1), a ^ k) =
            (∑ k ∈ Finset.Icc 1 n, a ^ k) + a ^ (n + 1) := by
          exact Finset.sum_Icc_succ_top (a := 1) (b := n) (by norm_num) (fun k => a ^ k)
        _ = a * (∑ k ∈ Finset.range n, a ^ k) + a ^ (n + 1) := by rw [ih]
        _ = a * (∑ k ∈ Finset.range (n + 1), a ^ k) := by
          rw [Finset.sum_range_succ]
          rw [mul_add, pow_succ]
          ring

/-- Truncated geometric series: `∑_{k=1}^{n} a^k ≤ a/(1-a)` for `0 ≤ a < 1`. -/
private lemma geom_sum_le_div_one_sub_local {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, a ^ k) ≤ a / (1 - a) := by
  have hden : 0 < 1 - a := sub_pos.mpr ha1
  have hgeom := geom_sum_mul a n
  have hsum_le : (∑ k ∈ Finset.range n, a ^ k) ≤ 1 / (1 - a) := by
    have hgeom' : (∑ k ∈ Finset.range n, a ^ k) * (1 - a) = 1 - a ^ n := by
      calc
        (∑ k ∈ Finset.range n, a ^ k) * (1 - a) =
            -((∑ k ∈ Finset.range n, a ^ k) * (a - 1)) := by ring
        _ = -(a ^ n - 1) := by rw [hgeom]
        _ = 1 - a ^ n := by ring
    have hle1 : (∑ k ∈ Finset.range n, a ^ k) * (1 - a) ≤ 1 := by
      have h1 : 0 ≤ a ^ n := pow_nonneg ha0 n
      nlinarith only [hgeom', h1]
    exact (le_div_iff₀ hden).mpr hle1
  calc
    (∑ k ∈ Finset.Icc 1 n, a ^ k) = a * (∑ k ∈ Finset.range n, a ^ k) :=
      sum_Icc_one_range_mul_local a n
    _ ≤ a * (1 / (1 - a)) := mul_le_mul_of_nonneg_left hsum_le ha0
    _ = a / (1 - a) := by ring

/-- Polynomial-times-geometric bound: `n · c^n ≤ c/(1-c)` for `0 ≤ c < 1`. -/
private lemma nat_mul_pow_le_div_one_sub_local {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (n : ℕ) : (n : ℝ) * c ^ n ≤ c / (1 - c) := by
  have hstep : ∀ k ∈ Finset.Icc 1 n, c ^ n ≤ c ^ k := by
    intro k hk
    exact pow_le_pow_of_le_one hc0 hc1.le (Finset.mem_Icc.mp hk).2
  have hsum : (n : ℝ) * c ^ n ≤ (∑ k ∈ Finset.Icc 1 n, c ^ k) := by
    calc
      (n : ℝ) * c ^ n = (∑ _k ∈ Finset.Icc 1 n, c ^ n) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hcard : n + 1 - 1 = n := by omega
        simp [hcard]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, c ^ k := by
        exact Finset.sum_le_sum hstep
  exact le_trans hsum (geom_sum_le_div_one_sub_local hc0 hc1 n)

/-- Index shift: `∑_{k=1}^{n} f (k-1) = ∑_{k=0}^{n-1} f k`. -/
private lemma sum_shift_local {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f (k - 1)) = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (∑ k ∈ Finset.Icc 1 (n + 1), f (k - 1)) =
            (∑ k ∈ Finset.Icc 1 n, f (k - 1)) + f ((n + 1) - 1) := by
          exact Finset.sum_Icc_succ_top (a := 1) (b := n) (by norm_num) (fun k => f (k - 1))
        _ = (∑ k ∈ Finset.range n, f k) + f ((n + 1) - 1) := by rw [ih]
        _ = ∑ k ∈ Finset.range (n + 1), f k := by
          rw [Finset.sum_range_succ]
          simp

/-- Case `m * r < 1` of the weighted-ratio bound in the ergodic part of Theorem 3.2. -/
private lemma weighted_ratio_lt_one_local {m r R : ℝ} (hm : 1 < m) (hr0 : 0 ≤ r)
    (hmr1 : m * r < 1) (hR0 : 0 ≤ R) (hRm : 1 / m ≤ R) :
    ∃ M > 0, ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ M * R ^ n := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hmr0 : 0 ≤ m * r := mul_nonneg hm0.le hr0
  have hd1 : 0 < 1 - m * r := sub_pos.mpr hmr1
  have hden_ge : ∀ n, 1 ≤ n → m ^ n ≤ ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    exact Finset.single_le_sum (fun k hk => pow_nonneg hm0.le k)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hden_pos : ∀ n, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    exact lt_of_lt_of_le (pow_pos hm0 n) (hden_ge n hn)
  have hminv : ∀ n, (1 / m) ^ n * m ^ n = 1 := by
    intro n
    rw [div_pow]
    field_simp [pow_ne_zero n (ne_of_gt hm0)]
    simp
  let C : ℝ := (m * r) / (1 - m * r)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C + 1, by positivity, ?_⟩
  intro n hn
  have hnum1 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) ≤ C := by
    dsimp [C]
    exact geom_sum_le_div_one_sub_local hmr0 hmr1 n
  have hle1 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) ≤ C * (1 / m) ^ n *
      (∑ k ∈ Finset.Icc 1 n, m ^ k) := by
    calc
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) ≤ C := hnum1
      _ = C * (1 / m) ^ n * m ^ n := by
        rw [mul_assoc, hminv n]
        ring
      _ ≤ C * (1 / m) ^ n * (∑ k ∈ Finset.Icc 1 n, m ^ k) := by
        exact mul_le_mul_of_nonneg_left (hden_ge n hn)
          (mul_nonneg hC0 (pow_nonneg (one_div_pos.mpr hm0).le n))
  have hratio1 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) /
      (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ C * (1 / m) ^ n :=
    (div_le_iff₀ (hden_pos n hn)).mpr hle1
  have hpowR : (1 / m) ^ n ≤ R ^ n := pow_le_pow_left₀ (one_div_pos.mpr hm0).le hRm n
  calc
    (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤
        C * (1 / m) ^ n := hratio1
    _ ≤ C * R ^ n := mul_le_mul_of_nonneg_left hpowR hC0
    _ ≤ (C + 1) * R ^ n := by
      have hRn : 0 ≤ R ^ n := pow_nonneg hR0 n
      nlinarith only [hRn]

/-- Case `m * r = 1` of the weighted-ratio bound in the ergodic part of Theorem 3.2. -/
private lemma weighted_ratio_eq_one_local {m r R : ℝ} (hm : 1 < m) (heq : m * r = 1)
    (hR0 : 0 ≤ R) (hRs : 1 / Real.sqrt m ≤ R) :
    ∃ M > 0, ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ M * R ^ n := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hden_ge : ∀ n, 1 ≤ n → m ^ n ≤ ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    exact Finset.single_le_sum (fun k hk => pow_nonneg hm0.le k)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hden_pos : ∀ n, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    exact lt_of_lt_of_le (pow_pos hm0 n) (hden_ge n hn)
  have hminv : ∀ n, (1 / m) ^ n * m ^ n = 1 := by
    intro n
    rw [div_pow]
    field_simp [pow_ne_zero n (ne_of_gt hm0)]
    simp
  let q : ℝ := 1 / Real.sqrt m
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hsqm : 1 < Real.sqrt m := by
    simpa using (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hm)
  have hq1 : q < 1 := by
    dsimp [q]
    exact (div_lt_one₀ (Real.sqrt_pos.mpr hm0)).mpr hsqm
  have hd1q : 0 < 1 - q := sub_pos.mpr hq1
  have hC0 : 0 ≤ q / (1 - q) := by positivity
  refine ⟨q / (1 - q) + 1, by positivity, ?_⟩
  intro n hn
  have hqq : q * q = 1 / m := by
    dsimp [q]
    rw [div_mul_div_comm, one_mul]
    have hsq : Real.sqrt m * Real.sqrt m = m := by
      simpa [pow_two] using Real.sq_sqrt hm0.le
    rw [hsq]
  have hqqpow : (q * q) ^ n = (1 / m) ^ n := by rw [hqq]
  have hnat : (n : ℝ) * q ^ n ≤ q / (1 - q) := nat_mul_pow_le_div_one_sub_local hq0 hq1 n
  have hfac : (n : ℝ) * (q * q) ^ n = ((n : ℝ) * q ^ n) * q ^ n := by
    rw [mul_pow]
    ring
  have hnm : (n : ℝ) * (1 / m) ^ n ≤ (q / (1 - q)) * q ^ n := by
    calc
      (n : ℝ) * (1 / m) ^ n = (n : ℝ) * (q * q) ^ n := by rw [← hqqpow]
      _ = ((n : ℝ) * q ^ n) * q ^ n := hfac
      _ ≤ (q / (1 - q)) * q ^ n := mul_le_mul_of_nonneg_right hnat (pow_nonneg hq0 n)
  have hnum2 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) = (n : ℝ) := by
    simp [heq, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hden2 : (n : ℝ) ≤ (n : ℝ) * (1 / m) ^ n * (∑ k ∈ Finset.Icc 1 n, m ^ k) := by
    calc
      (n : ℝ) = (n : ℝ) * (1 / m) ^ n * m ^ n := by
        rw [mul_assoc, hminv n]
        ring
      _ ≤ (n : ℝ) * (1 / m) ^ n * (∑ k ∈ Finset.Icc 1 n, m ^ k) := by
        exact mul_le_mul_of_nonneg_left (hden_ge n hn)
          (mul_nonneg hn0 (pow_nonneg (one_div_pos.mpr hm0).le n))
  have hratio2 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) /
      (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ (n : ℝ) * (1 / m) ^ n := by
    rw [hnum2]
    exact (div_le_iff₀ (hden_pos n hn)).mpr hden2
  have hqR : q ^ n ≤ R ^ n := pow_le_pow_left₀ hq0 hRs n
  calc
    (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤
        (n : ℝ) * (1 / m) ^ n := hratio2
    _ ≤ (q / (1 - q)) * q ^ n := hnm
    _ ≤ (q / (1 - q)) * R ^ n := mul_le_mul_of_nonneg_left hqR hC0
    _ ≤ (q / (1 - q) + 1) * R ^ n := by
      have hRn : 0 ≤ R ^ n := pow_nonneg hR0 n
      nlinarith only [hRn]

/-- Case `m * r > 1` of the weighted-ratio bound in the ergodic part of Theorem 3.2. -/
private lemma weighted_ratio_gt_one_local {m r R : ℝ} (hm : 1 < m) (hr0 : 0 ≤ r)
    (hgt : 1 < m * r) (hR0 : 0 ≤ R) (hRr : r ≤ R) :
    ∃ M > 0, ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ M * R ^ n := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hden_ge : ∀ n, 1 ≤ n → m ^ n ≤ ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    exact Finset.single_le_sum (fun k hk => pow_nonneg hm0.le k)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hden_pos : ∀ n, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    exact lt_of_lt_of_le (pow_pos hm0 n) (hden_ge n hn)
  have hdenm : 0 < m * r - 1 := sub_pos.mpr hgt
  have hmr0 : 0 ≤ m * r := le_of_lt (lt_trans zero_lt_one hgt)
  let C : ℝ := (m * r) / (m * r - 1)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C + 1, by positivity, ?_⟩
  intro n hn
  have hS : (∑ k ∈ Finset.range n, (m * r) ^ k) = ((m * r) ^ n - 1) / (m * r - 1) := by
    rw [eq_div_iff (ne_of_gt hdenm)]
    exact geom_sum_mul (m * r) n
  have hnum3 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) ≤
      (m * r) * (m * r) ^ n / (m * r - 1) := by
    calc
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) =
          (m * r) * (∑ k ∈ Finset.range n, (m * r) ^ k) :=
        sum_Icc_one_range_mul_local (m * r) n
      _ = (m * r) * (((m * r) ^ n - 1) / (m * r - 1)) := by rw [hS]
      _ = (m * r) * ((m * r) ^ n - 1) / (m * r - 1) := by ring
      _ ≤ (m * r) * (m * r) ^ n / (m * r - 1) := by
        have hle : (m * r) * ((m * r) ^ n - 1) ≤ (m * r) * (m * r) ^ n := by
          nlinarith only [sub_le_self ((m * r) * (m * r) ^ n) hmr0]
        exact div_le_div_of_nonneg_right hle hdenm.le
  have hmrpow : (m * r) ^ n / m ^ n = r ^ n := by
    rw [← div_pow]
    have hdiv : (m * r) / m = r := by
      field_simp [ne_of_gt hm0]
    rw [hdiv]
  have hmrpown : (m * r) ^ n = r ^ n * m ^ n := by
    rw [← hmrpow]
    field_simp [pow_ne_zero n (ne_of_gt hm0)]
  have hle3 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) ≤ C * r ^ n *
      (∑ k ∈ Finset.Icc 1 n, m ^ k) := by
    calc
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) ≤ (m * r) * (m * r) ^ n / (m * r - 1) := hnum3
      _ = C * (m * r) ^ n := by
        dsimp [C]
        ring
      _ = C * r ^ n * m ^ n := by
        rw [hmrpown]
        ring
      _ ≤ C * r ^ n * (∑ k ∈ Finset.Icc 1 n, m ^ k) := by
        exact mul_le_mul_of_nonneg_left (hden_ge n hn)
          (mul_nonneg hC0 (pow_nonneg hr0 n))
  have hratio3 : (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) /
      (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ C * r ^ n :=
    (div_le_iff₀ (hden_pos n hn)).mpr hle3
  have hrR : r ^ n ≤ R ^ n := pow_le_pow_left₀ hr0 hRr n
  calc
    (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤
        C * r ^ n := hratio3
    _ ≤ C * R ^ n := mul_le_mul_of_nonneg_left hrR hC0
    _ ≤ (C + 1) * R ^ n := by
      have hRn : 0 ≤ R ^ n := pow_nonneg hR0 n
      nlinarith only [hRn]

/-- Weighted-ratio bound: `∑ (m·r)^k / ∑ m^k ≤ M · R^n` for all `n ≥ 1`, provided
    `R` dominates `r`, `1/m` and `1/√m`. -/
private lemma weighted_ratio_uniform_local {m r R : ℝ} (hm : 1 < m) (hr0 : 0 ≤ r)
    (hR0 : 0 ≤ R) (hRr : r ≤ R) (hRm : 1 / m ≤ R) (hRs : 1 / Real.sqrt m ≤ R) :
    ∃ M > 0, ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (m * r) ^ k) / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ M * R ^ n := by
  by_cases hlt : m * r < 1
  · exact weighted_ratio_lt_one_local hm hr0 hlt hR0 hRm
  · by_cases heq : m * r = 1
    · exact weighted_ratio_eq_one_local hm heq hR0 hRs
    · have hge : 1 ≤ m * r := le_of_not_gt hlt
      have hgt : 1 < m * r := lt_of_le_of_ne hge (Ne.symm heq)
      exact weighted_ratio_gt_one_local hm hr0 hgt hR0 hRr

/-- Theorem 3.2: exponential convergence under strong convexity and nonlinear friction.
    Assumes `xmin` is the unique minimizer of `f` and `∇φ` is Lipschitz on bounded subsets.
    If additionally `1/h - L*β ≥ 0`, exponential convergence holds in an ergodic sense. -/
theorem thm_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (xmin : H) (f φ : H → ℝ) (grad gradφ prox : H → H)
    (μ L p r h γ β : ℝ) (hstrong : IsStronglyConvexFirstOrder μ f grad)
    (hμ : 0 < μ)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hmin : ∀ z, f xmin ≤ f z)
    (hφconvex : ConvexOn ℝ Set.univ φ) (hφdiff : Differentiable ℝ φ)
    (hφgrad : ∀ u v, fderiv ℝ φ u v = inner ℝ (gradφ u) v)
    (hφmin : (∀ u, φ 0 ≤ φ u) ∧ φ 0 = 0)
    (hlocal : ∃ α > 0, ∃ δ > 0, ∀ u, ‖u‖ < δ → inner ℝ (gradφ u) u ≥ α * ‖u‖ ^ 2)
    (hgradφLipschitz : ∀ (B : Set H), Bornology.IsBounded B → ∃ K > 0,
      ∀ u ∈ B, ∀ v ∈ B, ‖gradφ u - gradφ v‖ ≤ K * ‖u - v‖)
    (hp : 1 ≤ p) (hr : 0 < r) (hfriction : ∀ u, φ u ≥ r * ‖u‖ ^ p)
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ γ / h - L * (γ * β + 1) / 2 ≥ 0)
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    (∃ A > 0, ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ k, f (x k) - f xmin ≤ A * q ^ k) ∧
    (∃ C > 0, ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ k, ‖x k - xmin‖ ≤ C * q ^ k) ∧
    (∃ C > 0, ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ k, ‖y k‖ ≤ C * q ^ k) ∧
    (1 / h - L * β ≥ 0 → ∃ C > 1, ∃ M > 0, ∀ (n : ℕ), n ≥ 1 →
      ((1 / h ^ 2 - L * β / h) * (∑ k ∈ Finset.Icc 1 n, ((1 + h / (2 * β)) ^ k * ‖x k - x (k - 1)‖ ^ 2)) /
        (∑ k ∈ Finset.Icc 1 n, (1 + h / (2 * β)) ^ k) +
      β ^ 2 * (∑ k ∈ Finset.Icc 1 n, ((1 + h / (2 * β)) ^ k * ‖grad (x (k - 1))‖ ^ 2)) /
        (∑ k ∈ Finset.Icc 1 n, (1 + h / (2 * β)) ^ k)) ≤ M / C ^ n) := by
  rcases hparams with ⟨hh, hγ, hβ, hres0⟩
  have hres : 0 ≤ γ / h - (γ * β + 1) * (L / 2) := by
    calc
      γ / h - (γ * β + 1) * (L / 2) = γ / h - L * (γ * β + 1) / 2 := by ring
      _ ≥ 0 := hres0
  let E : ℕ → ℝ := fun k => ‖y k‖ ^ 2 / 2 +
    (γ * β + 1) * (f (x k) - f xmin)
  have hE : ∀ k, 0 ≤ E k := by
    intro k
    dsimp [E]
    have hweight : 0 ≤ γ * β + 1 := by positivity
    have hgap : 0 ≤ f (x k) - f xmin := sub_nonneg.mpr (hmin (x k))
    positivity
  have hstep : ∀ k, 1 ≤ k → h * r * ‖y (k + 1)‖ ^ p ≤ E k - E (k + 1) := by
    intro k hk
    have henergy := ipahdd_c1_nonlinear_energy_step_local x y f φ grad prox L h γ β
      hL hφconvex hφmin.2 hh hγ hβ hres hlam hprox hgen k hk
    have hφ : r * ‖y (k + 1)‖ ^ p ≤ φ (y (k + 1)) := hfriction _
    have hfric : h * r * ‖y (k + 1)‖ ^ p ≤ h * φ (y (k + 1)) :=
      by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hφ hh.le
    have hgrad : 0 ≤ β * h * ‖grad (x k)‖ ^ 2 := by positivity
    have hrem : 0 ≤ (γ / h - (γ * β + 1) * (L / 2)) *
        ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg hres (sq_nonneg _)
    dsimp [E]
    nlinarith only [henergy, hfric, hgrad, hrem]
  have hsum : Summable (fun k : ℕ => h * r * ‖y (k + 1)‖ ^ p) := by
    apply (summable_nat_add_iff 1).mp
    exact summable_of_nonnegative_le_successive_difference_local (fun k => E (k + 1)) _
      (fun k => hE (k + 1)) (fun k => by positivity) (fun k => hstep (k + 1) (by omega))
  have hhr : 0 < h * r := mul_pos hh hr
  have hpow : Summable (fun k => ‖y (k + 1)‖ ^ p) := by
    have hdiv := hsum.div_const (h * r)
    convert hdiv using 1 <;> field_simp [ne_of_gt hhr]
  have hy_tail : Filter.Tendsto (fun k => ‖y (k + 1)‖) Filter.atTop (nhds 0) :=
    summable_norm_rpow_tendsto_zero_local (fun k => norm_nonneg _) (lt_of_lt_of_le zero_lt_one hp) hpow
  have hy_shift : Filter.Tendsto (fun k => y (k + 1)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hy_tail
  have hy : Filter.Tendsto y Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp (by simpa [Nat.add_comm] using hy_shift)
  have hy_bounded : Bornology.IsBounded (Set.range y) :=
    bounded_range_of_tendsto_zero_local y hy
  obtain ⟨K, hK, hKlip⟩ := hgradφLipschitz (insert 0 (Set.range y)) (hy_bounded.insert 0)
  have hgradφ_zero : gradφ 0 = 0 :=
    gradφ_zero_of_min_local φ gradφ hφdiff hφgrad hφmin.1
  have hgradφ_bound : ∀ j, ‖gradφ (y j)‖ ≤ K * ‖y j‖ := by
    intro j
    have hyj : y j ∈ insert 0 (Set.range y) := Set.mem_insert_iff.mpr (Or.inr ⟨j, rfl⟩)
    have hzero : (0 : H) ∈ insert 0 (Set.range y) := Set.mem_insert _ _
    have h := hKlip (y j) hyj 0 hzero
    simpa [hgradφ_zero] using h
  rcases hlocal with ⟨α, hα, δ, hδ, hcoerc⟩
  rcases (Metric.tendsto_atTop.mp hy δ hδ) with ⟨N₀, hN⟩
  let N := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left _ _
  have hcoerc_tail : ∀ k ≥ N,
      inner ℝ (gradφ (y (k + 1))) (y (k + 1)) ≥ α * ‖y (k + 1)‖ ^ 2 := by
    intro k hk
    have hle : N₀ ≤ k := le_trans (le_max_right 1 N₀) hk
    exact hcoerc _ (by simpa using hN (k + 1) (by omega))
  have hdx : ∀ k, x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)) := by
    intro k
    rw [(hgen (k + 1) (by omega)).1]
    simp [smul_smul, mul_inv_cancel₀ hh.ne']
  have himplicit : ∀ k, 1 ≤ k → y (k + 1) - y k =
      -γ • (x (k + 1) - x k) - h • gradφ (y (k + 1)) - h • grad (x k) := by
    intro k hk
    exact ipahdd_c1_implicit_recurrence_local x y φ grad gradφ prox h γ β hh hγ hlam
      hφdiff hφgrad hprox hgen k hk
  have hlocal_energy : ∀ k ≥ N,
      ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
    intro k hk
    exact ipahdd_c1_local_coercive_energy_step_local x y grad gradφ α h γ β
      hh hγ.le k (himplicit k (le_trans hN1 hk)) (hdx k)
      (hcoerc_tail k hk)
  -- ============ L0-machinery: smooth descent with L0 := max L 0 ============
  let L0 : ℝ := max L 0
  have hL0 : 0 ≤ L0 := le_max_right L 0
  have hLle : L ≤ L0 := le_max_left L 0
  have hL0_lip : HasDifferentiableLipschitzGradient f L0 grad := by
    refine ⟨hL.1, hL.2.1, ?_⟩
    intro x y
    have h := hL.2.2 x y
    have hmul := mul_le_mul_of_nonneg_right hLle (dist_nonneg (x := x) (y := y))
    nlinarith only [h, hmul]
  have hsmooth0 : ∀ u v, f v ≤ f u + inner ℝ (grad u) (v - u) + (L0 / 2) * ‖v - u‖ ^ 2 := by
    intro u v
    have h := smooth_descent_upper_local f grad L hL u v
    have hmul := mul_le_mul_of_nonneg_right hLle (sq_nonneg ‖v - u‖)
    nlinarith only [h, hmul]
  have hpl : ∀ x, ‖grad x‖ ^ 2 ≤ 2 * L0 * (f x - f xmin) := by
    intro x
    exact sc_grad_sq_pl_local μ f grad L0 x xmin hstrong hmin hL0_lip hL0
  have hsc_fgap : ∀ x, (μ / 2) * ‖x - xmin‖ ^ 2 ≤ f x - f xmin := by
    intro x
    exact sc_fgap_sq_local μ f grad xmin x hstrong hmin
  have hsc_cross : ∀ x, inner ℝ (x - xmin) (grad x) + f xmin - f x ≤
      (1 / (2 * μ)) * ‖grad x‖ ^ 2 := by
    intro x
    exact sc_cross_bound_local μ f grad xmin x hμ hstrong hmin
  have hdxsq : ∀ k, ‖x (k + 1) - x k‖ ^ 2 ≤ 2 * h ^ 2 * ‖y (k + 1)‖ ^ 2 +
      2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    intro k
    have hdx_bound := ipahdd_c1_norm_dx_bound_local x y grad h β hh hβ.le k (hdx k)
    have hsq : ‖x (k + 1) - x k‖ ^ 2 ≤ (h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖) ^ 2 := by
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact hdx_bound)
    have hsq' : (h * ‖y (k + 1)‖ + h * β * ‖grad (x k)‖) ^ 2 ≤
        2 * h ^ 2 * ‖y (k + 1)‖ ^ 2 + 2 * h ^ 2 * β ^ 2 * ‖grad (x k)‖ ^ 2 := by
      nlinarith only [sq_nonneg (h * ‖y (k + 1)‖ - h * β * ‖grad (x k)‖)]
    exact le_trans hsq hsq'
  have hfgap_local_energy : ∀ k ≥ N, ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
      h * α * ‖y (k + 1)‖ ^ 2 + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
    intro k hk
    exact ipahdd_c1_local_fgap_energy_step_local x y f grad gradφ L α h γ β hL hh hγ.le
      hβ.le hres k (himplicit k (le_trans hN1 hk)) (hdx k) (hcoerc_tail k hk)
  obtain ⟨ε, hε_pos, hε_half, hε_f, hε_y, hε_g⟩ := exists_small_epsilon_local hμ hα hβ hγ hK
  have hε0 : 0 ≤ ε := hε_pos.le
  have hε_μ : 0 ≤ ε / μ := div_nonneg hε0 hμ.le
  have hεβ0 : 0 ≤ ε * β := mul_nonneg hε0 hβ.le
  have hγβ1 : 0 < 1 + γ * β := by positivity
  have hγβ0 : 0 ≤ γ * β := mul_nonneg hγ.le hβ.le
  have hε_f' : ε * β + ε / μ ≤ (1 + γ * β) / 2 := by
    ring_nf at hε_f ⊢
    exact hε_f
  have hε_con : 0 ≤ 1 - ε * β + γ * β := by
    nlinarith only [hε_f', hε_μ, hγβ0]
  have hε_con_half : (1 + γ * β) / 2 ≤ 1 - ε * β + γ * β - ε / μ := by
    nlinarith only [hε_f']
  have h1e_pos : 0 < 1 - ε := by nlinarith only [hε_half]
  have h1e : 0 ≤ 1 - ε := h1e_pos.le
  let c' : ℝ := 1 - ε * β + γ * β - ε / μ
  have hc0c : 0 < c' := by dsimp [c']; nlinarith only [hε_con_half, hγβ1]
  have hc0 : 0 ≤ c' := hc0c.le
  let Eε : ℕ → ℝ := fun k => ‖y k‖ ^ 2 / 2 +
    (1 - ε * β + γ * β) * (f (x k) - f xmin) + ε * inner ℝ (x k - xmin) (y k)
  have hEε_nonneg : ∀ k, 0 ≤ Eε k := by
    intro k
    have hlb := epsilon_lyapunov_lower_bound_local x y xmin f grad μ ε β γ k hε0 hμ
      (hsc_fgap (x k))
    have h12 : 0 ≤ 1 / 2 - ε / 2 := by nlinarith only [hε_half]
    have hY : 0 ≤ (1 / 2 - ε / 2) * ‖y k‖ ^ 2 := mul_nonneg h12 (sq_nonneg _)
    have hF : 0 ≤ (1 - ε * β + γ * β - ε / μ) * (f (x k) - f xmin) :=
      mul_nonneg hc0c.le (sub_nonneg.mpr (hmin (x k)))
    dsimp [Eε]
    nlinarith only [hlb, hY, hF]
  have hEεN_nonneg : 0 ≤ Eε N := hEε_nonneg N
  let Einit : ℝ := max (E 0) (E 1)
  have hEinit_nonneg : 0 ≤ Einit := le_trans (hE 0) (le_max_left _ _)
  -- ============ C1, C2, C3 ============
  let C1 : ℝ := min (h * α / 2) (min (β * h / 2) (ε * h))
  let CY : ℝ := 1 / 2 + (1 - ε * β + γ * β) * (h / 2 + L0 * h ^ 2) + ε * (2 * h + h * β / 2)
  let CG : ℝ := (1 - ε * β + γ * β) * (h / 2 + h * β + L0 * h ^ 2 * β ^ 2) +
    ε * (h * β / 2 + h * β ^ 2) + ε * β / (2 * μ)
  let CF : ℝ := (1 + γ * β) + ε / (h * μ)
  let C2 : ℝ := CY + CG + CF
  let C3 : ℝ := C2 / (C1 + C2)
  have hC1_pos : 0 < C1 := by
    dsimp [C1]
    refine lt_min ?_ (lt_min ?_ ?_) <;> positivity
  have hC1_y : 0 ≤ h * α / 2 - C1 := by
    dsimp [C1]
    exact sub_nonneg.mpr (min_le_left (h * α / 2) (min (β * h / 2) (ε * h)))
  have hC1_g : 0 ≤ β * h / 2 - C1 := by
    dsimp [C1]
    exact sub_nonneg.mpr (le_trans (min_le_right (h * α / 2) (min (β * h / 2) (ε * h)))
      (min_le_left (β * h / 2) (ε * h)))
  have hC1_f : 0 ≤ ε * h - C1 := by
    dsimp [C1]
    exact sub_nonneg.mpr (le_trans (min_le_right (h * α / 2) (min (β * h / 2) (ε * h)))
      (min_le_right (β * h / 2) (ε * h)))
  have hC2_pos : 0 < C2 := by
    dsimp [C2, CY, CG, CF]
    positivity
  have hC3_ge0 : 0 ≤ C3 := by
    dsimp [C3]
    exact div_nonneg hC2_pos.le (by positivity)
  have hC3_pos : 0 < C3 := by
    dsimp [C3]
    exact div_pos hC2_pos (by positivity)
  have hC3_lt1 : C3 < 1 := by
    dsimp [C3]
    rw [div_lt_one (by positivity : (0 : ℝ) < C1 + C2)]
    nlinarith only [hC1_pos]
  have hC3_ne : C3 ≠ 0 := ne_of_gt hC3_pos
  let S : ℕ → ℝ := fun k => ‖y (k + 1)‖ ^ 2 + ‖grad (x k)‖ ^ 2 + (f (x k) - f xmin)
  have hC2_upper : ∀ k, Eε (k + 1) ≤ C2 * S k := by
    intro k
    have hd := hdx k
    have h3 := epsilon_lyapunov_upper_local x y xmin f grad L0 ε h μ γ β k hL0 hε0 hh hμ
      hβ.le hε_con (hsmooth0 (x k) (x (k + 1))) hd (hsc_fgap (x k)) (hsc_cross (x k))
    have hY : CY * ‖y (k + 1)‖ ^ 2 ≤ CY * S k := by
      have hsub : ‖y (k + 1)‖ ^ 2 ≤ S k := by
        dsimp [S]
        nlinarith only [sq_nonneg ‖grad (x k)‖, sub_nonneg.mpr (hmin (x k))]
      exact mul_le_mul_of_nonneg_left hsub (by dsimp [CY]; positivity)
    have hG : CG * ‖grad (x k)‖ ^ 2 ≤ CG * S k := by
      have hsub : ‖grad (x k)‖ ^ 2 ≤ S k := by
        dsimp [S]
        nlinarith only [sq_nonneg ‖y (k + 1)‖, sub_nonneg.mpr (hmin (x k))]
      exact mul_le_mul_of_nonneg_left hsub (by dsimp [CG]; positivity)
    have hF : CF * (f (x k) - f xmin) ≤ CF * S k := by
      have hsub : f (x k) - f xmin ≤ S k := by
        dsimp [S]
        nlinarith only [sq_nonneg ‖y (k + 1)‖, sq_nonneg ‖grad (x k)‖]
      exact mul_le_mul_of_nonneg_left hsub (by dsimp [CF]; positivity)
    have hsum1 : CY * ‖y (k + 1)‖ ^ 2 + CG * ‖grad (x k)‖ ^ 2 + CF * (f (x k) - f xmin) ≤
        C2 * S k := by
      have h1 := add_le_add (add_le_add hY hG) hF
      have h2 : CY * S k + CG * S k + CF * S k = C2 * S k := by
        dsimp [C2]
        ring
      nlinarith only [h1, h2]
    exact le_trans h3 hsum1
  have hstep3 : ∀ k ≥ N, Eε (k + 1) - Eε k ≤ -C1 * S k := by
    intro k hk
    have hd := hdx k
    have hcross := epsilon_cross_term_bound_local x y xmin f grad gradφ μ K ε h γ β k hε0 hμ
      hh hβ.le hγ.le hstrong (hgradφ_bound (k + 1)) (himplicit k (le_trans hN1 hk)) hd
    have hstep2 := epsilon_lyapunov_lower_step_local x y xmin f grad gradφ K α ε h μ γ β k hε0
      hh hμ (hfgap_local_energy k hk) hcross (hdxsq k) hε_y hε_g
    have hstep2' : Eε (k + 1) - Eε k ≤ -(h * α / 2) * ‖y (k + 1)‖ ^ 2 -
        (β * h / 2) * ‖grad (x k)‖ ^ 2 - ε * h * (f (x k) - f xmin) := by
      dsimp [Eε]
      nlinarith only [hstep2]
    have hY : 0 ≤ (h * α / 2 - C1) * ‖y (k + 1)‖ ^ 2 := mul_nonneg hC1_y (sq_nonneg _)
    have hG : 0 ≤ (β * h / 2 - C1) * ‖grad (x k)‖ ^ 2 := mul_nonneg hC1_g (sq_nonneg _)
    have hF : 0 ≤ (ε * h - C1) * (f (x k) - f xmin) :=
      mul_nonneg hC1_f (sub_nonneg.mpr (hmin (x k)))
    dsimp [S]
    nlinarith only [hstep2', hY, hG, hF]
  have hcontr : ∀ k ≥ N, Eε (k + 1) ≤ C3 * Eε k := by
    intro k hk
    set Y : ℝ := ‖y (k + 1)‖ ^ 2 with hYdef
    set G : ℝ := ‖grad (x k)‖ ^ 2 with hGdef
    set F : ℝ := f (x k) - f xmin with hFdef
    set T : ℝ := Y + G + F with hTdef
    have hS : S k = T := by
      dsimp [S]
    set U : ℝ := Eε (k + 1) with hUdef
    set V : ℝ := Eε k with hVdef
    have h31 : U ≤ V - C1 * T := by
      rw [hUdef, hVdef]
      have h' : Eε (k + 1) - Eε k ≤ -C1 * T := by
        simpa [hS] using hstep3 k hk
      nlinarith only [h']
    have hA : C2 * U ≤ C2 * (V - C1 * T) := mul_le_mul_of_nonneg_left h31 hC2_pos.le
    have hU2 : U ≤ C2 * T := by
      rw [hUdef]
      simpa [hS] using hC2_upper k
    have hB : C1 * U ≤ C1 * (C2 * T) := mul_le_mul_of_nonneg_left hU2 hC1_pos.le
    have hsum : (C1 + C2) * U ≤ C2 * V := by
      rw [add_mul]
      exact le_trans (add_le_add hB hA)
        (le_of_eq (by ring : C1 * (C2 * T) + C2 * (V - C1 * T) = C2 * V))
    have hsum2 : U ≤ (C2 * V) / (C1 + C2) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < C1 + C2)).mpr (by
        simpa [mul_comm] using hsum)
    calc
      U ≤ (C2 * V) / (C1 + C2) := hsum2
      _ = C3 * V := by
        dsimp [C3]
        ring
  clear_value C3 C2 C1 CG CF CY
  have hEε_iter : ∀ k ≥ N, Eε k ≤ Eε N * C3 ^ (k - N) := by
    have hshift : ∀ j, Eε (N + j) ≤ Eε N * C3 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hk : N + j ≥ N := by omega
        have hstep := hcontr (N + j) hk
        calc
          Eε (N + (j + 1)) = Eε ((N + j) + 1) := by rw [Nat.add_assoc]
          _ ≤ C3 * Eε (N + j) := hstep
          _ ≤ C3 * (Eε N * C3 ^ j) := mul_le_mul_of_nonneg_left ih hC3_ge0
          _ = Eε N * C3 ^ (j + 1) := by
            rw [pow_succ']
            ring
    intro k hk
    have hindex : N + (k - N) = k := by omega
    calc
      Eε k = Eε (N + (k - N)) := by
        rw [hindex]
      _ ≤ Eε N * C3 ^ (k - N) := hshift (k - N)
  have hE_y_sq : ∀ k, (1 - ε) * ‖y k‖ ^ 2 / 2 ≤ Eε k := by
    intro k
    have hlb := epsilon_lyapunov_lower_bound_local x y xmin f grad μ ε β γ k hε0 hμ
      (hsc_fgap (x k))
    have hF2 : 0 ≤ (1 - ε * β + γ * β - ε / μ) * (f (x k) - f xmin) :=
      mul_nonneg hc0c.le (sub_nonneg.mpr (hmin (x k)))
    dsimp [Eε]
    nlinarith only [hlb, hF2]
  have hF_c' : ∀ k, c' * (f (x k) - f xmin) ≤ Eε k := by
    intro k
    have hlb := epsilon_lyapunov_lower_bound_local x y xmin f grad μ ε β γ k hε0 hμ
      (hsc_fgap (x k))
    have h12 : 0 ≤ 1 / 2 - ε / 2 := by nlinarith only [hε_half]
    have hY : 0 ≤ (1 / 2 - ε / 2) * ‖y k‖ ^ 2 := mul_nonneg h12 (sq_nonneg _)
    dsimp [c', Eε]
    nlinarith only [hlb, hY]
  clear_value Eε c'
  have hF_E : ∀ k, (γ * β + 1) * (f (x k) - f xmin) ≤ E k := by
    intro k
    dsimp [E]
    have hY0 : 0 ≤ ‖y k‖ ^ 2 / 2 := by positivity
    nlinarith only [hY0]
  have hE_dec : ∀ k, 1 ≤ k → E (k + 1) ≤ E k := by
    intro k hk
    have hp' : 0 ≤ h * r * ‖y (k + 1)‖ ^ p := by positivity
    nlinarith only [hstep k hk, hp']
  have hEinit : ∀ k, E k ≤ Einit := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      by_cases hk : 1 ≤ k
      · exact le_trans (hE_dec k hk) ih
      · have hzero : k = 0 := by omega
        subst k
        exact le_max_right _ _
  -- ============ Part 1: function gap ============
  let a1 : ℝ := Eε N / (c' * C3 ^ N)
  let a2 : ℝ := Einit / ((γ * β + 1) * C3 ^ N)
  let A1 : ℝ := a1 + a2 + 1
  have ha1_ge0 : 0 ≤ a1 := by dsimp [a1]; positivity
  have ha2_ge0 : 0 ≤ a2 := by
    exact div_nonneg hEinit_nonneg (le_of_lt (mul_pos (add_pos_of_nonneg_of_pos hγβ0 zero_lt_one) (pow_pos hC3_pos N)))
  have hA1_ge0 : 0 ≤ A1 := by dsimp [A1]; positivity
  have hA1_pos : 0 < A1 := by dsimp [A1]; nlinarith only [ha1_ge0, ha2_ge0]
  have hfgap_N : ∀ k ≥ N, f (x k) - f xmin ≤ a1 * C3 ^ k := by
    intro k hk
    have hF1 : f (x k) - f xmin ≤ (Eε N * C3 ^ (k - N)) / c' := by
      have h1 := le_trans (hF_c' k) (hEε_iter k hk)
      exact (le_div_iff₀ hc0c).mpr (by simpa [mul_comm] using h1)
    have hF2 : (Eε N * C3 ^ (k - N)) / c' ≤ a1 * C3 ^ k := by
      have hF2' : (Eε N * C3 ^ (k - N)) / c' = a1 * C3 ^ k := by
        calc
          (Eε N * C3 ^ (k - N)) / c' = (Eε N / c') * C3 ^ (k - N) := by ring
          _ = (Eε N / c') * (C3 ^ k / C3 ^ N) := by
            rw [pow_sub₀ C3 hC3_ne (by omega : N ≤ k), ← div_eq_mul_inv]
          _ = (Eε N / (c' * C3 ^ N)) * C3 ^ k := by
            field_simp [hc0c.ne', pow_ne_zero N hC3_ne] <;> ring
          _ = a1 * C3 ^ k := rfl
      exact le_of_eq hF2'
    exact le_trans hF1 hF2
  have hfgap_ltN : ∀ k, k < N → f (x k) - f xmin ≤ a2 * C3 ^ k := by
    intro k hk
    have hkN' : k ≤ N := by omega
    have hFle : f (x k) - f xmin ≤ Einit / (γ * β + 1) := by
      have h1 : (γ * β + 1) * (f (x k) - f xmin) ≤ Einit := le_trans (hF_E k) (hEinit k)
      have h1' : (f (x k) - f xmin) * (γ * β + 1) ≤ Einit := by simpa [mul_comm] using h1
      exact (le_div_iff₀ (add_pos_of_nonneg_of_pos hγβ0 zero_lt_one)).mpr h1'
    have hC3kN : C3 ^ N ≤ C3 ^ k := by
      exact pow_le_pow_of_le_one hC3_ge0 hC3_lt1.le hkN'
    have ha2N : a2 * C3 ^ N = Einit / (γ * β + 1) := by
      dsimp [a2]
      field_simp [hγβ1.ne', pow_ne_zero N hC3_ne] <;> ring
    have hmul := mul_le_mul_of_nonneg_left hC3kN ha2_ge0
    have ha2k : Einit / (γ * β + 1) ≤ a2 * C3 ^ k := by
      nlinarith only [ha2N, hmul]
    exact le_trans hFle ha2k
  have hpart1 : ∀ k, f (x k) - f xmin ≤ A1 * C3 ^ k := by
    intro k
    by_cases hkN : k ≥ N
    · have h1 := hfgap_N k hkN
      have hA : a1 ≤ A1 := by dsimp [A1]; nlinarith only [ha2_ge0]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hA (pow_nonneg hC3_ge0 k))
    · have h1 := hfgap_ltN k (by omega)
      have hA : a2 ≤ A1 := by dsimp [A1]; nlinarith only [ha1_ge0]
      exact le_trans h1 (mul_le_mul_of_nonneg_right hA (pow_nonneg hC3_ge0 k))
  clear_value A1
  -- ============ Part 2: distance to minimizer ============
  let q2 : ℝ := Real.sqrt C3
  have hq2_ge0 : 0 ≤ q2 := by dsimp [q2]; exact Real.sqrt_nonneg C3
  have hq2_lt1 : q2 < 1 := by
    dsimp [q2]
    exact (Real.sqrt_lt_sqrt hC3_ge0 hC3_lt1).trans_eq Real.sqrt_one
  let A2 : ℝ := Real.sqrt (2 * A1 / μ)
  have hA2_ge0 : 0 ≤ A2 := by dsimp [A2]; exact Real.sqrt_nonneg (2 * A1 / μ)
  have hA2_pos : 0 < A2 := by
    dsimp [A2]
    exact Real.sqrt_pos.mpr (div_pos (by positivity : (0 : ℝ) < 2 * A1) hμ)
  have hpart2 : ∀ k, ‖x k - xmin‖ ≤ A2 * q2 ^ k := by
    intro k
    have hF := hpart1 k
    have hsc := hsc_fgap (x k)
    have hd2' : ‖x k - xmin‖ ^ 2 ≤ (A1 * C3 ^ k) / (μ / 2) :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < μ / 2)).mpr (by nlinarith only [hsc, hF])
    have hd2 : ‖x k - xmin‖ ^ 2 ≤ (2 / μ) * A1 * C3 ^ k := by
      calc
        ‖x k - xmin‖ ^ 2 ≤ (A1 * C3 ^ k) / (μ / 2) := hd2'
        _ = (2 / μ) * A1 * C3 ^ k := by
          rw [div_eq_mul_inv, inv_div]
          ring
    have hA2sq : A2 ^ 2 = 2 * A1 / μ := by
      dsimp [A2]
      rw [Real.sq_sqrt (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * A1) hμ.le)]
    have hsq2 : ‖x k - xmin‖ ^ 2 ≤ (A2 * q2 ^ k) ^ 2 := by
      calc
        ‖x k - xmin‖ ^ 2 ≤ (2 / μ) * A1 * C3 ^ k := hd2
        _ = (2 * A1 / μ) * C3 ^ k := by ring
        _ = (A2 * q2 ^ k) ^ 2 := by
          rw [mul_pow, ← pow_mul (q2) k 2, mul_comm k 2, pow_mul (q2) 2 k,
            Real.sq_sqrt hC3_ge0, hA2sq]
    have hA2q : 0 ≤ A2 * q2 ^ k := mul_nonneg hA2_ge0 (pow_nonneg hq2_ge0 k)
    have habs : |‖x k - xmin‖| ≤ |A2 * q2 ^ k| := sq_le_sq.mp hsq2
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hA2q] at habs
    exact habs
  -- ============ Part 3: velocity ============
  let b1 : ℝ := Real.sqrt (2 * Eε N / ((1 - ε) * C3 ^ N))
  let b2 : ℝ := Real.sqrt (2 * Einit) / C3 ^ N
  let A3 : ℝ := b1 + b2 + 1
  have hb1_ge0 : 0 ≤ b1 := by dsimp [b1]; exact Real.sqrt_nonneg _
  have hb2_ge0 : 0 ≤ b2 := by dsimp [b2]; positivity
  have hA3_ge0 : 0 ≤ A3 := by dsimp [A3]; positivity
  have hA3_pos : 0 < A3 := by dsimp [A3]; nlinarith only [hb1_ge0, hb2_ge0]
  have hpart3_geN : ∀ k, k ≥ N → ‖y k‖ ≤ b1 * q2 ^ k := by
    intro k hkN
    have hE_iter := hEε_iter k hkN
    have hEyl : (1 - ε) * ‖y k‖ ^ 2 / 2 ≤ Eε k := hE_y_sq k
    have hsq0 : (1 - ε) * ‖y k‖ ^ 2 / 2 ≤ Eε N * C3 ^ (k - N) := le_trans hEyl hE_iter
    have hsq : ‖y k‖ ^ 2 ≤ 2 * Eε N * C3 ^ (k - N) / (1 - ε) := by
      have hle : ‖y k‖ ^ 2 ≤ (Eε N * C3 ^ (k - N)) / ((1 - ε) / 2) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (1 - ε) / 2)).mpr (by
          calc
            ‖y k‖ ^ 2 * ((1 - ε) / 2) = (1 - ε) * ‖y k‖ ^ 2 / 2 := by ring
            _ ≤ Eε N * C3 ^ (k - N) := hsq0)
      have hrew : (Eε N * C3 ^ (k - N)) / ((1 - ε) / 2) = 2 * Eε N * C3 ^ (k - N) / (1 - ε) := by
        rw [div_eq_mul_inv, inv_div]
        ring
      exact le_trans hle (le_of_eq hrew)
    have hb1sq : b1 ^ 2 = 2 * Eε N / ((1 - ε) * C3 ^ N) := by
      dsimp [b1]
      rw [Real.sq_sqrt (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Eε N)
        (by positivity : (0 : ℝ) ≤ (1 - ε) * C3 ^ N))]
    have hcc : C3 ^ (k - N) * C3 ^ N ≤ C3 ^ k := by
      have heq : C3 ^ (k - N) * C3 ^ N = C3 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkN]
      exact le_of_eq heq
    have hnonneg : 0 ≤ 2 * Eε N / (1 - ε) := div_nonneg (by positivity : (0 : ℝ) ≤ 2 * Eε N) h1e
    have hle : C3 ^ (k - N) ≤ C3 ^ k / C3 ^ N :=
      (le_div_iff₀ (pow_pos hC3_pos N)).mpr hcc
    have hm' : (2 * Eε N / (1 - ε)) * C3 ^ (k - N) ≤
        (2 * Eε N / (1 - ε)) * (C3 ^ k / C3 ^ N) :=
      mul_le_mul_of_nonneg_left hle hnonneg
    have hL : 2 * Eε N * C3 ^ (k - N) / (1 - ε) = (2 * Eε N / (1 - ε)) * C3 ^ (k - N) := by ring
    have hR : (2 * Eε N / ((1 - ε) * C3 ^ N)) * C3 ^ k =
        (2 * Eε N / (1 - ε)) * (C3 ^ k / C3 ^ N) := by
      field_simp [h1e_pos.ne', pow_ne_zero N hC3_ne] <;> ring
    have hmain : 2 * Eε N * C3 ^ (k - N) / (1 - ε) ≤
        (2 * Eε N / ((1 - ε) * C3 ^ N)) * C3 ^ k := by
      rw [hL, hR]
      exact hm'
    have hsq2 : ‖y k‖ ^ 2 ≤ (b1 * q2 ^ k) ^ 2 := by
      rw [mul_pow, ← pow_mul (q2) k 2, mul_comm k 2, pow_mul (q2) 2 k, Real.sq_sqrt hC3_ge0, hb1sq]
      exact le_trans hsq hmain
    have hb1q : 0 ≤ b1 * q2 ^ k := mul_nonneg hb1_ge0 (pow_nonneg hq2_ge0 k)
    have habs : |‖y k‖| ≤ |b1 * q2 ^ k| := sq_le_sq.mp hsq2
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hb1q] at habs
    exact habs
  have hpart3_ltN : ∀ k, k < N → ‖y k‖ ≤ b2 * q2 ^ k := by
    intro k hk
    have hEk : E k ≤ Einit := hEinit k
    have hE_k : ‖y k‖ ^ 2 / 2 ≤ E k := by
      dsimp [E]
      have hF : 0 ≤ (γ * β + 1) * (f (x k) - f xmin) :=
        mul_nonneg (add_pos_of_nonneg_of_pos hγβ0 zero_lt_one).le (sub_nonneg.mpr (hmin (x k)))
      nlinarith only [hF]
    have hysq : ‖y k‖ ^ 2 ≤ 2 * Einit := by nlinarith only [hEk, hE_k]
    have hyle : ‖y k‖ ≤ Real.sqrt (2 * Einit) :=
      (Real.le_sqrt (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 2 * Einit)).mpr hysq
    have hq2kN : q2 ^ N ≤ q2 ^ k := by
      exact pow_le_pow_of_le_one hq2_ge0 hq2_lt1.le (by omega)
    have hq2_C3 : C3 ≤ q2 := by
      dsimp [q2]
      exact (Real.le_sqrt hC3_ge0 hC3_ge0).mpr (by
        have hle : C3 * C3 ≤ C3 := mul_le_of_le_one_right hC3_ge0 hC3_lt1.le
        nlinarith only [hle])
    have hq2N_C3N : C3 ^ N ≤ q2 ^ N := pow_le_pow_left₀ hC3_ge0 hq2_C3 N
    have hb2N : b2 * q2 ^ N = Real.sqrt (2 * Einit) * (q2 ^ N / C3 ^ N) := by
      dsimp [b2]
      ring
    have hq : 1 ≤ q2 ^ N / C3 ^ N := (one_le_div₀ (pow_pos hC3_pos N)).mpr hq2N_C3N
    have hsqrt : Real.sqrt (2 * Einit) ≤ Real.sqrt (2 * Einit) * (q2 ^ N / C3 ^ N) := by
      have hm := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ Real.sqrt (2 * Einit))
      nlinarith only [hm]
    have hb2le : Real.sqrt (2 * Einit) ≤ b2 * q2 ^ N := by
      nlinarith only [hb2N, hsqrt]
    have hyle2 : ‖y k‖ ≤ b2 * q2 ^ N := le_trans hyle hb2le
    have hmul := mul_le_mul_of_nonneg_left hq2kN hb2_ge0
    exact le_trans hyle2 hmul
  have hpart3 : ∀ k, ‖y k‖ ≤ A3 * q2 ^ k := by
    intro k
    by_cases hkN : k ≥ N
    · have hmain := hpart3_geN k hkN
      have hA : b1 ≤ A3 := by dsimp [A3]; nlinarith only [hb2_ge0]
      exact le_trans hmain (mul_le_mul_of_nonneg_right hA (pow_nonneg hq2_ge0 k))
    · have hmain := hpart3_ltN k (by omega)
      have hA : b2 ≤ A3 := by dsimp [A3]; nlinarith only [hb1_ge0]
      exact le_trans hmain (mul_le_mul_of_nonneg_right hA (pow_nonneg hq2_ge0 k))
  clear_value A3
  refine ⟨⟨A1, hA1_pos, C3, hC3_ge0, hC3_lt1, hpart1⟩, ⟨A2, hA2_pos, q2, hq2_ge0, hq2_lt1,
    hpart2⟩, ⟨A3, hA3_pos, q2, hq2_ge0, hq2_lt1, hpart3⟩, ?_⟩
  -- ============ Part 4: ergodic convergence ============
  intro herg
  have hc0coef : 0 ≤ 1 / h ^ 2 - L * β / h := by
    have hp : 0 ≤ 1 / h := by positivity
    have hprod := mul_nonneg hp herg
    have hrew : (1 / h) * (1 / h - L * β) = 1 / h ^ 2 - L * β / h := by
      ring
    rwa [← hrew]
  let m : ℝ := 1 + h / (2 * β)
  have hm : 1 < m := by
    dsimp [m]
    have hp : 0 < h / (2 * β) := by positivity
    nlinarith only [hp]
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have hm1 : (1 : ℝ) < m := hm
  let R : ℝ := max (1 / Real.sqrt m) (max (1 / m) C3)
  have hR_C3 : C3 ≤ R := by
    dsimp [R]
    exact le_trans (le_max_right (1 / m) C3) (le_max_right (1 / Real.sqrt m) (max (1 / m) C3))
  have hR_m : 1 / m ≤ R := by
    dsimp [R]
    exact le_trans (le_max_left (1 / m) C3) (le_max_right (1 / Real.sqrt m) (max (1 / m) C3))
  have hR_s : 1 / Real.sqrt m ≤ R := by
    dsimp [R]
    exact le_max_left (1 / Real.sqrt m) (max (1 / m) C3)
  have hR0 : 0 ≤ R := le_trans hC3_ge0 hR_C3
  have hsqrt_lt : (1 : ℝ) < Real.sqrt m := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hm1
  have hR_lt1 : R < 1 := by
    dsimp [R]
    apply max_lt
    · exact (div_lt_one (Real.sqrt_pos.mpr hm0)).mpr hsqrt_lt
    · apply max_lt
      · exact (div_lt_one hm0).mpr hm
      · exact hC3_lt1
  have hR_pos : 0 < R := by
    have h1 : 0 < 1 / Real.sqrt m := div_pos zero_lt_one (Real.sqrt_pos.mpr hm0)
    exact lt_of_lt_of_le h1 hR_s
  have hS_pos : ∀ n, 1 ≤ n → 0 < ∑ k ∈ Finset.Icc 1 n, m ^ k := by
    intro n hn
    refine lt_of_lt_of_le (pow_pos hm0 n) ?_
    refine Finset.single_le_sum (s := Finset.Icc 1 n) (f := fun k => m ^ k) ?_ ?_
    · intro j hj
      exact pow_nonneg hm0.le j
    · simp [hn]
  have hSinv : ∀ n, 1 ≤ n → 1 / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ R ^ n := by
    intro n hn
    have hS : 0 < ∑ k ∈ Finset.Icc 1 n, m ^ k := hS_pos n hn
    have hpowpos : 0 < m ^ n := pow_pos hm0 n
    have h1 : 1 / (∑ k ∈ Finset.Icc 1 n, m ^ k) ≤ 1 / m ^ n :=
      (div_le_div_iff₀ hS hpowpos).mpr (by
        simpa using (Finset.single_le_sum (s := Finset.Icc 1 n) (f := fun k => m ^ k)
          (by intro j hj; exact pow_nonneg hm0.le j) (by simp [hn])))
    have h2 : 1 / m ^ n ≤ R ^ n := by
      calc
        1 / m ^ n = (1 / m) ^ n := by rw [div_pow, one_pow]
        _ ≤ R ^ n := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / m) hR_m n
    exact le_trans h1 h2
  obtain ⟨M2, hM2_pos, hM2⟩ := weighted_ratio_uniform_local hm hC3_ge0 hR0 hR_C3 hR_m hR_s
  have hreindex : ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) ≤ m * (1 + ∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) := by
    intro n hn
    have hper : ∀ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1) = m * (m * C3) ^ (k - 1) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hmm : m ^ k = m * m ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      calc
        m ^ k * C3 ^ (k - 1) = (m * m ^ (k - 1)) * C3 ^ (k - 1) := by rw [hmm]
        _ = m * (m * C3) ^ (k - 1) := by
          rw [mul_assoc, ← mul_pow]
    have hsum := Finset.sum_congr rfl (by intro k hk; exact hper k hk)
    have hshift : (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ (k - 1)) = ∑ k ∈ Finset.range n, (m * C3) ^ k :=
      sum_shift_local (fun k => (m * C3) ^ k) n
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext j
      by_cases hj : j = 0
      · subst j
        simp
      · have hj' : 1 ≤ j := by omega
        rw [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
    have hsum' : (∑ k ∈ Finset.range (n + 1), (m * C3) ^ k) =
        1 + ∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k := by
      rw [hsplit]
      simp
    have hrange : (∑ k ∈ Finset.range n, (m * C3) ^ k) ≤
        1 + ∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k := by
      have hsub : Finset.range n ⊆ Finset.range (n + 1) :=
        (Finset.range_subset_range).mpr (by omega)
      have hle0 : (∑ k ∈ Finset.range n, (m * C3) ^ k) ≤ ∑ k ∈ Finset.range (n + 1), (m * C3) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro i hi hnot; positivity)
      exact le_trans hle0 (le_of_eq hsum')
    calc
      (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) =
          ∑ k ∈ Finset.Icc 1 n, m * (m * C3) ^ (k - 1) := hsum
      _ = m * (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ (k - 1)) := by
        rw [← Finset.mul_sum (s := Finset.Icc 1 n) (f := fun k => (m * C3) ^ (k - 1)) (a := m)]
      _ = m * (∑ k ∈ Finset.range n, (m * C3) ^ k) := by rw [hshift]
      _ ≤ m * (1 + ∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) := mul_le_mul_of_nonneg_left hrange hm0.le
  have hgk' : ∀ k, 1 ≤ k → ‖grad (x (k - 1))‖ ^ 2 ≤ 2 * L0 * A1 * C3 ^ (k - 1) := by
    intro k hk
    have hm := mul_le_mul_of_nonneg_left (hpart1 (k - 1)) (by positivity : (0 : ℝ) ≤ 2 * L0)
    nlinarith only [hpl (x (k - 1)), hm]
  have hdxk : ∀ k, 1 ≤ k → ‖x k - x (k - 1)‖ ^ 2 ≤
      2 * h ^ 2 * A3 ^ 2 * C3 ^ k + 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * C3 ^ (k - 1) := by
    intro k hk
    have hdx_bound := ipahdd_c1_norm_dx_bound_local x y grad h β hh hβ.le (k - 1) (hdx (k - 1))
    have hdx' : ‖x k - x (k - 1)‖ ≤ h * ‖y k‖ + h * β * ‖grad (x (k - 1))‖ := by
      simpa [Nat.sub_add_cancel hk] using hdx_bound
    have hsq : ‖x k - x (k - 1)‖ ^ 2 ≤ (h * ‖y k‖ + h * β * ‖grad (x (k - 1))‖) ^ 2 := by
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
        exact hdx')
    have hsq' : (h * ‖y k‖ + h * β * ‖grad (x (k - 1))‖) ^ 2 ≤
        2 * h ^ 2 * ‖y k‖ ^ 2 + 2 * h ^ 2 * β ^ 2 * ‖grad (x (k - 1))‖ ^ 2 := by
      nlinarith only [sq_nonneg (h * ‖y k‖ - h * β * ‖grad (x (k - 1))‖)]
    have hyk : ‖y k‖ ^ 2 ≤ A3 ^ 2 * C3 ^ k := by
      have hsqle : ‖y k‖ ^ 2 ≤ (A3 * q2 ^ k) ^ 2 := by
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hA3_ge0 (pow_nonneg hq2_ge0 k))]
          exact hpart3 k)
      have hsq' : (A3 * q2 ^ k) ^ 2 = A3 ^ 2 * C3 ^ k := by
        rw [mul_pow, ← pow_mul (q2) k 2, mul_comm k 2, pow_mul (q2) 2 k, Real.sq_sqrt hC3_ge0]
      exact le_trans hsqle (le_of_eq hsq')
    have hgk : ‖grad (x (k - 1))‖ ^ 2 ≤ 2 * L0 * A1 * C3 ^ (k - 1) := hgk' k hk
    have hmul1 := mul_le_mul_of_nonneg_left hyk (by positivity : (0 : ℝ) ≤ 2 * h ^ 2)
    have hmul2 := mul_le_mul_of_nonneg_left hgk (by positivity : (0 : ℝ) ≤ 2 * h ^ 2 * β ^ 2)
    have hmain : 2 * h ^ 2 * ‖y k‖ ^ 2 + 2 * h ^ 2 * β ^ 2 * ‖grad (x (k - 1))‖ ^ 2 ≤
        2 * h ^ 2 * A3 ^ 2 * C3 ^ k + 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * C3 ^ (k - 1) := by
      nlinarith only [hmul1, hmul2]
    exact le_trans (le_trans hsq hsq') hmain
  have hN1 : ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖x k - x (k - 1)‖ ^ 2) ≤
        2 * h ^ 2 * A3 ^ 2 * (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) +
          2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) := by
    intro n hn
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        m ^ k * ‖x k - x (k - 1)‖ ^ 2 ≤
          2 * h ^ 2 * A3 ^ 2 * (m * C3) ^ k +
            2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (m ^ k * C3 ^ (k - 1)) := by
      intro k hk
      have hd := hdxk k (Finset.mem_Icc.mp hk).1
      have hmk0 : 0 ≤ m ^ k := pow_nonneg hm0.le k
      have hmul := mul_le_mul_of_nonneg_left hd hmk0
      have hmm : m ^ k * C3 ^ k = (m * C3) ^ k := by
        rw [mul_pow]
      have h1 : m ^ k * (2 * h ^ 2 * A3 ^ 2 * C3 ^ k) = 2 * h ^ 2 * A3 ^ 2 * (m * C3) ^ k := by
        rw [← hmm]
        ring
      have h2 : m ^ k * (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * C3 ^ (k - 1)) =
          2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (m ^ k * C3 ^ (k - 1)) := by
        ring
      calc
        m ^ k * ‖x k - x (k - 1)‖ ^ 2 ≤
            m ^ k * (2 * h ^ 2 * A3 ^ 2 * C3 ^ k +
              2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * C3 ^ (k - 1)) := hmul
        _ = m ^ k * (2 * h ^ 2 * A3 ^ 2 * C3 ^ k) +
            m ^ k * (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * C3 ^ (k - 1)) := by ring
        _ = 2 * h ^ 2 * A3 ^ 2 * (m * C3) ^ k +
            2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (m ^ k * C3 ^ (k - 1)) := by
          rw [h1, h2]
    have hsum0 := Finset.sum_le_sum hterm
    have hsplit : (∑ k ∈ Finset.Icc 1 n,
          (2 * h ^ 2 * A3 ^ 2 * (m * C3) ^ k +
            2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (m ^ k * C3 ^ (k - 1)))) =
        2 * h ^ 2 * A3 ^ 2 * (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) +
          2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) := by
      rw [Finset.sum_add_distrib]
      rw [← Finset.mul_sum (s := Finset.Icc 1 n) (f := fun k => (m * C3) ^ k)
        (a := 2 * h ^ 2 * A3 ^ 2)]
      rw [← Finset.mul_sum (s := Finset.Icc 1 n) (f := fun k => m ^ k * C3 ^ (k - 1))
        (a := 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1))]
    exact le_trans hsum0 (le_of_eq hsplit)
  have hN2 : ∀ n, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖grad (x (k - 1))‖ ^ 2) ≤
        (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) := by
    intro n hn
    have hterm : ∀ k ∈ Finset.Icc 1 n,
        m ^ k * ‖grad (x (k - 1))‖ ^ 2 ≤ (2 * L0 * A1) * (m ^ k * C3 ^ (k - 1)) := by
      intro k hk
      have hg := hgk' k (Finset.mem_Icc.mp hk).1
      have hmk0 : 0 ≤ m ^ k := pow_nonneg hm0.le k
      have hmul := mul_le_mul_of_nonneg_left hg hmk0
      calc
        m ^ k * ‖grad (x (k - 1))‖ ^ 2 ≤ m ^ k * (2 * L0 * A1 * C3 ^ (k - 1)) := hmul
        _ = (2 * L0 * A1) * (m ^ k * C3 ^ (k - 1)) := by ring
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  let M' : ℝ := (1 / h ^ 2 - L * β / h) *
      (2 * h ^ 2 * A3 ^ 2 * M2 + 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * (1 + M2)) +
    β ^ 2 * ((2 * L0 * A1) * m * (1 + M2))
  have hWbound : ∀ n, 1 ≤ n →
      ((1 / h ^ 2 - L * β / h) * (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖x k - x (k - 1)‖ ^ 2) /
          (∑ k ∈ Finset.Icc 1 n, m ^ k) +
        β ^ 2 * (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖grad (x (k - 1))‖ ^ 2) /
          (∑ k ∈ Finset.Icc 1 n, m ^ k)) ≤ M' * R ^ n := by
    intro n hn
    let S : ℝ := ∑ k ∈ Finset.Icc 1 n, m ^ k
    have hS : 0 < S := by simpa [S] using hS_pos n hn
    have hSinv' : 1 / S ≤ R ^ n := by simpa [S] using hSinv n hn
    have hM2' : (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) / S ≤ M2 * R ^ n := by
      simpa [S] using hM2 n hn
    let r1 : ℝ := (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) / S
    let r0 : ℝ := 1 / S + r1
    have hR1 : r1 ≤ M2 * R ^ n := by
      dsimp [r1]
      exact hM2'
    have hR0 : r0 ≤ (1 + M2) * R ^ n := by
      dsimp [r0]
      have h1 : 1 / S ≤ R ^ n := hSinv'
      have h2 : (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) / S ≤ M2 * R ^ n := hR1
      nlinarith only [h1, h2]
    have hre' : (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) / S ≤ m * r0 := by
      have hle := div_le_div_of_nonneg_right (hreindex n hn) hS.le
      calc
        (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) / S ≤
            m * (1 + ∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) / S := hle
        _ = m * r0 := by
          rw [mul_div_assoc, add_div]
    have hN1r : (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖x k - x (k - 1)‖ ^ 2) / S ≤
        2 * h ^ 2 * A3 ^ 2 * r1 + 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0 := by
      have hdiv := div_le_div_of_nonneg_right (hN1 n hn) hS.le
      have hrew : (2 * h ^ 2 * A3 ^ 2 * (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) +
          2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1))) / S =
          2 * h ^ 2 * A3 ^ 2 * r1 +
            (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1))) / S := by
        rw [add_div]
        rw [mul_div_assoc]
      have hright : (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1))) / S ≤
          2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0 := by
        rw [mul_div_assoc]
        have hmul := mul_le_mul_of_nonneg_left hre'
          (by positivity : (0 : ℝ) ≤ 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1))
        nlinarith only [hmul]
      calc
        (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖x k - x (k - 1)‖ ^ 2) / S ≤
            (2 * h ^ 2 * A3 ^ 2 * (∑ k ∈ Finset.Icc 1 n, (m * C3) ^ k) +
              2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1))) / S := hdiv
        _ = 2 * h ^ 2 * A3 ^ 2 * r1 +
            (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1))) / S := hrew
        _ ≤ 2 * h ^ 2 * A3 ^ 2 * r1 + 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0 := by
          exact add_le_add
            (le_rfl : (2 * h ^ 2 * A3 ^ 2 * r1) ≤ (2 * h ^ 2 * A3 ^ 2 * r1)) hright
    have hN2r' : (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖grad (x (k - 1))‖ ^ 2) / S ≤
        (2 * L0 * A1) * m * r0 := by
      have hdiv := div_le_div_of_nonneg_right (hN2 n hn) hS.le
      have hleft : (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) / S ≤
          (2 * L0 * A1) * m * r0 := by
        rw [mul_div_assoc]
        have hmul := mul_le_mul_of_nonneg_left hre' (by positivity : (0 : ℝ) ≤ 2 * L0 * A1)
        nlinarith only [hmul]
      calc
        (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖grad (x (k - 1))‖ ^ 2) / S ≤
            (2 * L0 * A1) * (∑ k ∈ Finset.Icc 1 n, m ^ k * C3 ^ (k - 1)) / S := hdiv
        _ ≤ (2 * L0 * A1) * m * r0 := hleft
    have hT1' : (1 / h ^ 2 - L * β / h) * (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖x k - x (k - 1)‖ ^ 2) / S ≤
        (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * r1 + 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hN1r hc0coef
    have hT2' : β ^ 2 * (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖grad (x (k - 1))‖ ^ 2) / S ≤
        β ^ 2 * ((2 * L0 * A1) * m * r0) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hN2r' (by positivity : (0 : ℝ) ≤ β ^ 2)
    have hmid : (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * r1 +
          2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0) +
        β ^ 2 * ((2 * L0 * A1) * m * r0) ≤ M' * R ^ n := by
      have h1 : (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * r1) ≤
          (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * (M2 * R ^ n)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hR1 (by positivity : (0 : ℝ) ≤ 2 * h ^ 2 * A3 ^ 2)) hc0coef
      have h2 : (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0) ≤
          (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * ((1 + M2) * R ^ n)) := by
        have hmul : (0 : ℝ) ≤ 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m := by positivity
        have hh : 2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0 ≤
            2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * ((1 + M2) * R ^ n) :=
          mul_le_mul_of_nonneg_left hR0 hmul
        exact mul_le_mul_of_nonneg_left hh hc0coef
      have h3 : β ^ 2 * ((2 * L0 * A1) * m * r0) ≤
          β ^ 2 * ((2 * L0 * A1) * m * ((1 + M2) * R ^ n)) := by
        have hmul : (0 : ℝ) ≤ (2 * L0 * A1) * m := by positivity
        have hh : (2 * L0 * A1) * m * r0 ≤ (2 * L0 * A1) * m * ((1 + M2) * R ^ n) :=
          mul_le_mul_of_nonneg_left hR0 hmul
        exact mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ β ^ 2)
      have hsum : (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * r1 +
            2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0) +
          β ^ 2 * ((2 * L0 * A1) * m * r0) ≤
        (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * (M2 * R ^ n)) +
          (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * ((1 + M2) * R ^ n)) +
          β ^ 2 * ((2 * L0 * A1) * m * ((1 + M2) * R ^ n)) := by
        nlinarith only [h1, h2, h3]
      calc
        (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * r1 +
              2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * r0) +
            β ^ 2 * ((2 * L0 * A1) * m * r0) ≤
          (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * A3 ^ 2 * (M2 * R ^ n)) +
              (1 / h ^ 2 - L * β / h) * (2 * h ^ 2 * β ^ 2 * (2 * L0 * A1) * m * ((1 + M2) * R ^ n)) +
              β ^ 2 * ((2 * L0 * A1) * m * ((1 + M2) * R ^ n)) := hsum
        _ = M' * R ^ n := by
          dsimp [M']
          ring
    have hW : (1 / h ^ 2 - L * β / h) * (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖x k - x (k - 1)‖ ^ 2) / S +
        β ^ 2 * (∑ k ∈ Finset.Icc 1 n, m ^ k * ‖grad (x (k - 1))‖ ^ 2) / S ≤ M' * R ^ n := by
      nlinarith only [hT1', hT2', hmid]
    simpa [S] using hW
  have hM'ge0 : 0 ≤ M' := by
    dsimp [M']
    positivity
  have hCdiv : ∀ n, (1 / R) ^ n = 1 / R ^ n := by
    intro n
    rw [div_pow, one_pow]
  refine ⟨1 / R, ?_, M' + 1, ?_, ?_⟩
  · exact (one_lt_div₀ hR_pos).mpr hR_lt1
  · nlinarith only [hM'ge0]
  · intro n hn
    have hW1 := hWbound n hn
    have hW : (1 / h ^ 2 - L * β / h) * (∑ k ∈ Finset.Icc 1 n,
          ((1 + h / (2 * β)) ^ k * ‖x k - x (k - 1)‖ ^ 2)) /
          (∑ k ∈ Finset.Icc 1 n, (1 + h / (2 * β)) ^ k) +
        β ^ 2 * (∑ k ∈ Finset.Icc 1 n, ((1 + h / (2 * β)) ^ k * ‖grad (x (k - 1))‖ ^ 2)) /
          (∑ k ∈ Finset.Icc 1 n, (1 + h / (2 * β)) ^ k) ≤ M' * R ^ n := by
      simpa [m] using hW1
    calc
      (1 / h ^ 2 - L * β / h) * (∑ k ∈ Finset.Icc 1 n,
            ((1 + h / (2 * β)) ^ k * ‖x k - x (k - 1)‖ ^ 2)) /
          (∑ k ∈ Finset.Icc 1 n, (1 + h / (2 * β)) ^ k) +
        β ^ 2 * (∑ k ∈ Finset.Icc 1 n, ((1 + h / (2 * β)) ^ k * ‖grad (x (k - 1))‖ ^ 2)) /
          (∑ k ∈ Finset.Icc 1 n, (1 + h / (2 * β)) ^ k) ≤ (M' + 1) * R ^ n := by
        exact le_trans hW (mul_le_mul_of_nonneg_right (by nlinarith only [hM'ge0]) (pow_nonneg hR0 n))
      _ = (M' + 1) / (1 / R) ^ n := by
        rw [hCdiv n, div_eq_mul_inv, inv_div]
        simp [div_one]
