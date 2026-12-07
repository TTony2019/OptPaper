import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1

/-- Square summability of norms implies convergence to zero. -/
private lemma tendsto_zero_of_summable_norm_sq_local {H : Type*} [NormedAddCommGroup H]
    (u : ℕ → H) (hsq : Summable (fun k => ‖u k‖ ^ 2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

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
      real_inner_comm] using (norm_sub_sq_real (z - prox z) (alpha • (w - prox z)))
  have hscaled :
      alpha * (inner ℝ (w - prox z) (z - prox z) + lam * φ (prox z)) ≤
        alpha * (lam * φ w + (alpha / 2) * ‖w - prox z‖ ^ 2) := by
    nlinarith [hstep, hnorm]
  have hbound :
      inner ℝ (w - prox z) (z - prox z) + lam * φ (prox z) ≤
        lam * φ w + (alpha / 2) * ‖w - prox z‖ ^ 2 := by
    exact le_of_mul_le_mul_left hscaled halpha
  nlinarith

private lemma driver_discrete_balance_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y p : ℕ → H) (φ : H → ℝ) (prox : H → H)
    (h γ β : ℝ) (hφconvex : ConvexOn ℝ Set.univ φ) (hφzero : φ 0 = 0)
    (hh : 0 < h) (hγ : 0 < γ) (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) (k : ℕ)
    (hy : y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • p k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • p k)) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ / h) * ‖x (k + 1) - x k‖ ^ 2 +
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (p k) +
      h * φ (y (k + 1)) + β * h * ‖p k‖ ^ 2 ≤ 0 := by
  let z := (1 + γ * h)⁻¹ • y k +
    (((γ * β - 1) * h) / (1 + γ * h)) • p k
  have ha : 0 < 1 + γ * h := by nlinarith [mul_pos hγ hh]
  have ha0 : 1 + γ * h ≠ 0 := ne_of_gt ha
  have hvar := prox_inner_add_phi_le_local φ prox (h / (1 + γ * h)) hlam hφconvex hprox z 0
  rw [← hy, hφzero] at hvar
  have haz : (1 + γ * h) • z = y k + ((γ * β - 1) * h) • p k := by
    dsimp [z]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    congr 1
    field_simp [ha0]
  have hvar' := mul_le_mul_of_nonneg_left hvar ha.le
  have hinner : (1 + γ * h) * inner ℝ z (y (k + 1)) =
      inner ℝ (y k + ((γ * β - 1) * h) • p k) (y (k + 1)) := by
    rw [← real_inner_smul_left, haz]
  have hprox_core : h * φ (y (k + 1)) + (1 + γ * h) * ‖y (k + 1)‖ ^ 2 ≤
      inner ℝ (y k + ((γ * β - 1) * h) • p k) (y (k + 1)) := by
    simp only [zero_sub, inner_sub_right, inner_neg_left, real_inner_self_eq_norm_sq] at hvar'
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
              (γ * h ^ 2 * (1 + γ * h)⁻¹ + h * (1 + γ * h)⁻¹) * φ (y (k + 1)) -
                inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by rw [hcoef]; ring
        _ = -(γ * h * inner ℝ z (y (k + 1))) + γ * h * ‖y (k + 1)‖ ^ 2 +
              γ * h ^ 2 * (1 + γ * h)⁻¹ * φ (y (k + 1)) +
                h * (1 + γ * h)⁻¹ * φ (y (k + 1)) -
                  inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by ring
        _ ≤ 0 := hvar'
    nlinarith [hvar'', hinner]
  have hh0 : h ≠ 0 := ne_of_gt hh
  rw [hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hnorm : ‖y (k + 1) - β • p k‖ ^ 2 = ‖y (k + 1)‖ ^ 2 -
      2 * inner ℝ (y (k + 1)) (β • p k) + ‖β • p k‖ ^ 2 := norm_sub_sq_real _ _
  have hsq : (h * ‖y (k + 1) - β • p k‖) ^ 2 =
      h ^ 2 * ‖y (k + 1) - β • p k‖ ^ 2 := by ring
  rw [hsq, hnorm, real_inner_smul_left, inner_sub_left, real_inner_smul_right]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hbnorm : ‖β • p k‖ ^ 2 = β ^ 2 * ‖p k‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|β| * ‖p k‖) ^ 2 = |β| ^ 2 * ‖p k‖ ^ 2 := by ring
      _ = β ^ 2 * ‖p k‖ ^ 2 := by rw [sq_abs]
  rw [hbnorm]
  rw [inner_add_left, real_inner_smul_left] at hprox_core
  have hA : inner ℝ (y k) (y (k + 1)) ≤ (‖y k‖ ^ 2 + ‖y (k + 1)‖ ^ 2) / 2 := by
    have hc := real_inner_le_norm (y k) (y (k + 1))
    nlinarith [sq_nonneg (‖y k‖ - ‖y (k + 1)‖)]
  rw [← real_inner_comm (p k) (y (k + 1))] at hprox_core
  field_simp [hh0] at *
  ring_nf at *
  nlinarith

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

/-- A summable nonnegative perturbation in a Lyapunov descent controls each
of the three nonnegative dissipation series. -/
private theorem perturbed_energy_summable_local
    (E a b c q : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 ≤ c k)
    (hq : ∀ k, 0 ≤ q k) (hqsum : Summable q)
    (hstep : ∀ k, E (k + 1) + a k + b k + c k ≤ E k + q k) :
    Summable a ∧ Summable b ∧ Summable c := by
  have htel (n : ℕ) :
      (∑ i ∈ Finset.range n, (a i + b i + c i)) + E n ≤
        E 0 + ∑ i ∈ Finset.range n, q i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      have hs := hstep n
      linarith
  have hforce (n : ℕ) : ∑ i ∈ Finset.range n, q i ≤ ∑' i, q i :=
    Summable.sum_le_tsum (s := Finset.range n) (fun i _ => hq i) hqsum
  have ha_bound (n : ℕ) : ∑ i ∈ Finset.range n, a i ≤ E 0 + ∑' i, q i := by
    have hrest : 0 ≤ ∑ i ∈ Finset.range n, (b i + c i) := by
      exact Finset.sum_nonneg fun i _ => add_nonneg (hb i) (hc i)
    have hsplit : (∑ i ∈ Finset.range n, (a i + b i + c i)) =
        (∑ i ∈ Finset.range n, a i) + ∑ i ∈ Finset.range n, (b i + c i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hs := htel n
    rw [hsplit] at hs
    linarith [hs, hforce n, hE n]
  have hb_bound (n : ℕ) : ∑ i ∈ Finset.range n, b i ≤ E 0 + ∑' i, q i := by
    have hrest : 0 ≤ ∑ i ∈ Finset.range n, (a i + c i) := by
      exact Finset.sum_nonneg fun i _ => add_nonneg (ha i) (hc i)
    have hsplit : (∑ i ∈ Finset.range n, (a i + b i + c i)) =
        (∑ i ∈ Finset.range n, b i) + ∑ i ∈ Finset.range n, (a i + c i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hs := htel n
    rw [hsplit] at hs
    linarith [hs, hforce n, hE n]
  have hc_bound (n : ℕ) : ∑ i ∈ Finset.range n, c i ≤ E 0 + ∑' i, q i := by
    have hrest : 0 ≤ ∑ i ∈ Finset.range n, (a i + b i) := by
      exact Finset.sum_nonneg fun i _ => add_nonneg (ha i) (hb i)
    have hsplit : (∑ i ∈ Finset.range n, (a i + b i + c i)) =
        (∑ i ∈ Finset.range n, c i) + ∑ i ∈ Finset.range n, (a i + b i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hs := htel n
    rw [hsplit] at hs
    linarith [hs, hforce n, hE n]
  exact ⟨summable_of_sum_range_le ha ha_bound,
    summable_of_sum_range_le hb hb_bound,
    summable_of_sum_range_le hc hc_bound⟩

private lemma perturbed_ipahdd_energy_step_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y e : ℕ → H)
    (f φ : H → ℝ) (grad prox : H → H) (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ)
    (hh : 0 < h) (hγ : 0 < γ) (hβ : 0 < β)
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) (k : ℕ)
    (hy : y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k)))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • (grad (x k) + e k))) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
      (γ / h - (γ * β + 1) * (L / 2)) * ‖x (k + 1) - x k‖ ^ 2 +
      h * r * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤
      h * ‖e k‖ * ‖y (k + 1)‖ + γ * β * ‖e k‖ * ‖x (k + 1) - x k‖ +
        h * β * ‖e k‖ * ‖grad (x k)‖ := by
  rcases hdf with ⟨hconv, _, hφzero, _, hfriction⟩
  have hbal := driver_discrete_balance_local x y (fun i => grad (x i) + e i) φ prox h γ β
    hconv hφzero hh hγ hlam hprox k hy hd
  have hsmooth := smooth_descent_upper_local f grad L hL (x k) (x (k + 1))
  have hweight : 0 ≤ γ * β + 1 := by positivity
  have hfdiff : (γ * β + 1) * (f (x (k + 1)) - f (x k)) ≤
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        (γ * β + 1) * (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [real_inner_comm]
    nlinarith
  have hcorrection :
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (e k) +
        β * h * (2 * inner ℝ (grad (x k)) (e k) + ‖e k‖ ^ 2) =
      h * inner ℝ (e k) (y (k + 1)) +
        γ * β * inner ℝ (x (k + 1) - x k) (e k) +
          h * β * inner ℝ (e k) (grad (x k)) := by
    rw [hd]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    rw [real_inner_comm (y (k + 1)) (e k)]
    rw [real_inner_comm (e k) (grad (x k))]
    ring
  have hnorm : ‖grad (x k) + e k‖ ^ 2 = ‖grad (x k)‖ ^ 2 +
      2 * inner ℝ (grad (x k)) (e k) + ‖e k‖ ^ 2 := norm_add_sq_real _ _
  simp only at hbal
  rw [hnorm] at hbal
  rw [inner_add_right] at hbal
  have hfr := hfriction (y (k + 1))
  have hfr' := mul_le_mul_of_nonneg_left hfr hh.le
  have hnegy := real_inner_le_norm (-e k) (y (k + 1))
  have hnegx := real_inner_le_norm (-e k) (x (k + 1) - x k)
  have hnegg := real_inner_le_norm (-e k) (grad (x k))
  simp only [inner_neg_left, norm_neg] at hnegy hnegx hnegg
  have hnegy' := mul_le_mul_of_nonneg_left hnegy hh.le
  have hnegx' := mul_le_mul_of_nonneg_left hnegx (mul_nonneg hγ.le hβ.le)
  have hnegg' := mul_le_mul_of_nonneg_left hnegg (mul_nonneg hh.le hβ.le)
  have hnegy'' : -(h * inner ℝ (e k) (y (k + 1))) ≤
      h * (‖e k‖ * ‖y (k + 1)‖) := by
    calc
      -(h * inner ℝ (e k) (y (k + 1))) =
          h * inner ℝ (-e k) (y (k + 1)) := by rw [inner_neg_left]; ring
      _ ≤ _ := by simpa [inner_neg_left] using hnegy'
  have hnegx'' : -(γ * β * inner ℝ (x (k + 1) - x k) (e k)) ≤
      γ * β * (‖e k‖ * ‖x (k + 1) - x k‖) := by
    calc
      -(γ * β * inner ℝ (x (k + 1) - x k) (e k)) =
          γ * β * inner ℝ (-e k) (x (k + 1) - x k) := by
            rw [inner_neg_left, real_inner_comm]
            ring
      _ ≤ _ := by simpa [inner_neg_left] using hnegx'
  have hnegg'' : -(h * β * inner ℝ (grad (x k)) (e k)) ≤
      h * β * (‖e k‖ * ‖grad (x k)‖) := by
    calc
      -(h * β * inner ℝ (grad (x k)) (e k)) =
          h * β * inner ℝ (-e k) (grad (x k)) := by
            rw [inner_neg_left, real_inner_comm]
            ring
      _ ≤ _ := by simpa [inner_neg_left] using hnegg'
  rw [← real_inner_comm (e k) (grad (x k))] at hcorrection
  have hraw :
      ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
        (γ / h - (γ * β + 1) * (L / 2)) * ‖x (k + 1) - x k‖ ^ 2 +
        h * r * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤
      -(h * inner ℝ (e k) (y (k + 1))) -
        (γ * β * inner ℝ (x (k + 1) - x k) (e k)) -
        (h * β * inner ℝ (grad (x k)) (e k)) := by
    nlinarith [hbal, hfdiff, hcorrection, hfr']
  nlinarith [hraw, hnegy'', hnegx'', hnegg'']

set_option maxHeartbeats 600000 in
/-- Theorem 4.1: finite identification with square-summable gradient errors.
    Makes the assumptions of Theorem 2.1, including `inf_H f > -∞`. -/
theorem thm_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y e : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ) (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L < 2 * γ / (γ * β + 1))
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (he : Summable (fun k => ‖e k‖ ^ 2)) (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • (grad (x (k - 1)) + e (k - 1)) ∧
      x (k + 1) = x k - (β * h) • (grad (x k) + e k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k))) :
    (∃ k0, ∀ k ≥ k0, h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = -β • e k) ∧
    Summable (fun k : ℕ => ‖grad (x (k + 1))‖ ^ 2) ∧
    Summable (fun k : ℕ => ‖x (k + 2) - x (k + 1)‖ ^ 2) ∧
    Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k => x (k + 1) - x k) Filter.atTop (nhds 0) := by
  rcases hparams with ⟨hh, hγ, hβ, hstrict⟩
  have hden : 0 < 1 + γ * h := by
    nlinarith [mul_pos hγ hh]
  have hlam : 0 < h / (1 + γ * h) := div_pos hh hden
  have hweight : 0 < γ * β + 1 := by positivity
  have hdelta : 0 < γ / h - (γ * β + 1) * (L / 2) := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hscaled : h * L * (γ * β + 1) < 2 * γ := by
      calc
        h * L * (γ * β + 1) < (2 * γ / (γ * β + 1)) * (γ * β + 1) := by
          gcongr
        _ = 2 * γ := by field_simp [hweight.ne']
    field_simp [hh0]
    nlinarith
  let z : ℕ → H := fun k =>
    (1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k)
  have hy_succ : ∀ k, 1 ≤ k → y (k + 1) = prox (z k) := by
    intro k hk
    rcases hgen k hk with ⟨_, hx⟩
    rcases hgen (k + 1) (by omega) with ⟨hy, _⟩
    simp only [Nat.add_sub_cancel] at hy
    rw [hx] at hy
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    have hinv_bh : h⁻¹ * (β * h) = β := by
      field_simp
    calc
      y (k + 1) = h⁻¹ • (x k - (β * h) • (grad (x k) + e k) +
          h • prox (z k) - x k) + β • (grad (x k) + e k) := hy
      _ = prox (z k) := by
        simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
        abel
  have hy_dx : ∀ k, x (k + 1) - x k =
      h • (y (k + 1) - β • (grad (x k) + e k)) := by
    intro k
    rw [(hgen (k + 1) (by omega)).1]
    simp [smul_smul, mul_inv_cancel₀ hh.ne']
  have he0 : Filter.Tendsto e Filter.atTop (nhds 0) :=
    tendsto_zero_of_summable_norm_sq_local e he
  let E : ℕ → ℝ := fun k => ‖y k‖ ^ 2 / 2 +
    (γ * β + 1) * (f (x k) - sInf (Set.range f))
  have hE : ∀ k, 0 ≤ E k := by
    intro k
    have hinf : sInf (Set.range f) ≤ f (x k) :=
      csInf_le hbdd ⟨x k, rfl⟩
    exact add_nonneg (by positivity) (mul_nonneg hweight.le (sub_nonneg.mpr hinf))
  obtain ⟨N₀, hN⟩ := Metric.tendsto_atTop.mp he0 (r / 2) (by linarith)
  let N := max 1 N₀
  have hN' : ∀ k ≥ N, ‖e k‖ < r / 2 := by
    intro k hk
    simpa [dist_zero_right] using hN k (le_trans (le_max_right 1 N₀) hk)
  let δ : ℝ := γ / h - (γ * β + 1) * (L / 2)
  have hδ : 0 < δ := hdelta
  let C : ℝ := (γ * β) ^ 2 / (2 * δ) + β * h / 2
  have htail_step : ∀ k ≥ N,
      E (k + 1) + h * r / 2 * ‖y (k + 1)‖ +
        β * h / 2 * ‖grad (x k)‖ ^ 2 +
        δ / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤ E k + C * ‖e k‖ ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left 1 N₀) hk
    have hs := perturbed_ipahdd_energy_step_local x y e f φ grad prox L r h γ β
      hL hdf hh hγ hβ hlam (isProxPoint_of_def_2 (hlam := hlam) hprox) k (hy_succ k hk1) (hy_dx k)
    have hdx_young : γ * β * ‖e k‖ * ‖x (k + 1) - x k‖ ≤
        δ / 2 * ‖x (k + 1) - x k‖ ^ 2 +
          (γ * β) ^ 2 / (2 * δ) * ‖e k‖ ^ 2 := by
      rw [show δ / 2 * ‖x (k + 1) - x k‖ ^ 2 +
          (γ * β) ^ 2 / (2 * δ) * ‖e k‖ ^ 2 =
          (δ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
            (γ * β) ^ 2 * ‖e k‖ ^ 2) / (2 * δ) by
          field_simp [hδ.ne']]
      apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
      nlinarith [sq_nonneg (δ * ‖x (k + 1) - x k‖ - γ * β * ‖e k‖)]
    have hgrad_young : h * β * ‖e k‖ * ‖grad (x k)‖ ≤
        β * h / 2 * ‖grad (x k)‖ ^ 2 + β * h / 2 * ‖e k‖ ^ 2 := by
      have hsq := sq_nonneg (‖e k‖ - ‖grad (x k)‖)
      nlinarith [mul_pos hh hβ]
    have hsE : E (k + 1) - E k + δ * ‖x (k + 1) - x k‖ ^ 2 +
        h * r * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤
        h * ‖e k‖ * ‖y (k + 1)‖ + γ * β * ‖e k‖ * ‖x (k + 1) - x k‖ +
          h * β * ‖e k‖ * ‖grad (x k)‖ := by
      dsimp [E, δ]
      nlinarith [hs]
    have hey : h * ‖e k‖ * ‖y (k + 1)‖ ≤ h * r / 2 * ‖y (k + 1)‖ := by
      calc
        h * ‖e k‖ * ‖y (k + 1)‖ = h * (‖e k‖ * ‖y (k + 1)‖) := by ring
        _ ≤ h * ((r / 2) * ‖y (k + 1)‖) := by
          apply mul_le_mul_of_nonneg_left _ hh.le
          exact mul_le_mul_of_nonneg_right (le_of_lt (hN' k hk)) (norm_nonneg _)
        _ = h * r / 2 * ‖y (k + 1)‖ := by ring
    dsimp [C]
    nlinarith [hsE, hdx_young, hgrad_young, hey]
  have hqsum : Summable (fun j => C * ‖e (N + j)‖ ^ 2) := by
    simpa [Nat.add_comm] using
      ((summable_nat_add_iff (f := fun k => ‖e k‖ ^ 2) N).mpr he).mul_left C
  have htel := perturbed_energy_summable_local
    (fun j => E (N + j))
    (fun j => h * r / 2 * ‖y (N + j + 1)‖)
    (fun j => β * h / 2 * ‖grad (x (N + j))‖ ^ 2)
    (fun j => δ / 2 * ‖x (N + j + 1) - x (N + j)‖ ^ 2)
    (fun j => C * ‖e (N + j)‖ ^ 2)
    (fun j => hE (N + j))
    (fun j => by positivity) (fun j => by positivity) (fun j => by positivity)
    (fun j => by positivity) hqsum (fun j => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail_step (N + j) (by omega))
  rcases htel with ⟨hy_sum, hgrad_scaled, hdx_scaled⟩
  have hbh : 0 < β * h / 2 := by positivity
  have hδhalf : 0 < δ / 2 := by positivity
  have hgrad_tail : Summable (fun j => ‖grad (x (N + j))‖ ^ 2) := by
    have hs := hgrad_scaled.div_const (β * h / 2)
    convert hs using 1
    ext j
    field_simp [hbh.ne']
  have hdx_tail : Summable (fun j => ‖x (N + j + 1) - x (N + j)‖ ^ 2) := by
    have hs := hdx_scaled.div_const (δ / 2)
    convert hs using 1
    ext j
    field_simp [hδhalf.ne']
  have hgrad_sum : Summable (fun k => ‖grad (x k)‖ ^ 2) := by
    apply (summable_nat_add_iff (f := fun k => ‖grad (x k)‖ ^ 2) N).mp
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hgrad_tail
  have hdx_sum : Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) := by
    apply (summable_nat_add_iff (f := fun k => ‖x (k + 1) - x k‖ ^ 2) N).mp
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hdx_tail
  have hy_tail0 : Filter.Tendsto (fun j => y (N + j + 1)) Filter.atTop (nhds 0) := by
    have hy_norm_sum : Summable (fun j => ‖y (N + j + 1)‖) := by
      have hs := hy_sum.div_const (h * r / 2)
      convert hs using 1
      ext j
      field_simp [show h * r / 2 ≠ 0 by positivity]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [norm_sub_rev] using hy_norm_sum.tendsto_atTop_zero
  have hy_shift : Filter.Tendsto (fun j => y (N + 1 + j)) Filter.atTop (nhds 0) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy_tail0
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat (N + 1)).mp (by
      simpa [Nat.add_comm] using hy_shift)
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) :=
    tendsto_zero_of_summable_norm_sq_local (fun k => grad (x k)) hgrad_sum
  have hz0 : Filter.Tendsto z Filter.atTop (nhds 0) := by
    dsimp [z]
    simpa using (hy0.const_smul ((1 + γ * h)⁻¹)).add
      ((hgrad0.add he0).const_smul (((γ * β - 1) * h) / (1 + γ * h)))
  have hrad : 0 < (h / (1 + γ * h)) * r := mul_pos hlam hr
  obtain ⟨k0, hk0⟩ := Metric.tendsto_atTop.mp hz0 ((h / (1 + γ * h)) * r) hrad
  have hthreshold := (lem_1 r (h / (1 + γ * h)) φ prox hdf hlam (by
    intro u ξ
    exact hprox u ξ)).2
  refine ⟨?_, (summable_nat_add_iff 1).mpr hgrad_sum, (summable_nat_add_iff 1).mpr hdx_sum,
    hgrad0, tendsto_zero_of_summable_norm_sq_local (fun k => x (k + 1) - x k) hdx_sum⟩
  refine ⟨max 1 k0, fun k hk => ?_⟩
  have hzk : ‖z k‖ ≤ (h / (1 + γ * h)) * r := by
    simpa [dist_zero_right] using le_of_lt (hk0 k (le_trans (le_max_right _ _) hk))
  have hyzero : y (k + 1) = 0 := by
    rw [hy_succ k (le_trans (le_max_left _ _) hk)]
    exact hthreshold (z k) hzk
  have hd := hy_dx k
  rw [hyzero] at hd
  rw [hd]
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
  have hinv_hβ : h⁻¹ * (h * β) = β := by
    rw [← mul_assoc, hinv_h, one_mul]
  simp only [zero_sub, smul_neg, smul_smul, hinv_hβ]
  module

/-- Lyapunov energy of the perturbed IPAHDD-C1 scheme of Theorem 4.1. -/
noncomputable def energy_lyap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (f : H → ℝ) (γ β : ℝ) (k : ℕ) : ℝ :=
  ‖y k‖ ^ 2 / 2 + (γ * β + 1) * (f (x k) - sInf (Set.range f))

/-- The energy-dissipation step of Theorem 4.1 (valid after finitely many
    iterations), exposed with the Lyapunov energy `energy_lyap` so that
    dependent items can consume it. -/
theorem thm_5_energy_tail_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y e : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ) (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ) (hr : 0 < r)
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L < 2 * γ / (γ * β + 1))
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (he : Summable (fun k => ‖e k‖ ^ 2)) (hgen : (k : ℕ) →
      y k = h⁻¹ • (x k - x (k - 1)) + β • (grad (x (k - 1)) + e (k - 1)) ∧
      x (k + 1) = x k - (β * h) • (grad (x k) + e k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k))) :
    ∃ N, ∀ k ≥ N,
      energy_lyap x y f γ β (k + 1) + h * r / 2 * ‖y (k + 1)‖ +
        β * h / 2 * ‖grad (x k)‖ ^ 2 +
        (γ / h - (γ * β + 1) * (L / 2)) / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤
        energy_lyap x y f γ β k +
          ((γ * β) ^ 2 / (2 * (γ / h - (γ * β + 1) * (L / 2))) + β * h / 2) * ‖e k‖ ^ 2 := by
  rcases hparams with ⟨hh, hγ, hβ, hstrict⟩
  have hden : 0 < 1 + γ * h := by
    nlinarith [mul_pos hγ hh]
  have hlam : 0 < h / (1 + γ * h) := div_pos hh hden
  have hweight : 0 < γ * β + 1 := by positivity
  have hdelta : 0 < γ / h - (γ * β + 1) * (L / 2) := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hscaled : h * L * (γ * β + 1) < 2 * γ := by
      calc
        h * L * (γ * β + 1) < (2 * γ / (γ * β + 1)) * (γ * β + 1) := by
          gcongr
        _ = 2 * γ := by field_simp [hweight.ne']
    field_simp [hh0]
    nlinarith
  let z : ℕ → H := fun k =>
    (1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k)
  have hy_succ : ∀ k, y (k + 1) = prox (z k) := by
    intro k
    rcases hgen k with ⟨_, hx⟩
    rcases hgen (k + 1) with ⟨hy, _⟩
    simp only [Nat.add_sub_cancel] at hy
    rw [hx] at hy
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    have hinv_bh : h⁻¹ * (β * h) = β := by
      field_simp
    calc
      y (k + 1) = h⁻¹ • (x k - (β * h) • (grad (x k) + e k) +
          h • prox (z k) - x k) + β • (grad (x k) + e k) := hy
      _ = prox (z k) := by
        simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
        abel
  have hy_dx : ∀ k, x (k + 1) - x k =
      h • (y (k + 1) - β • (grad (x k) + e k)) := by
    intro k
    rw [hy_succ k]
    rcases hgen k with ⟨_, hx⟩
    rw [hx]
    simp only [smul_sub, smul_add, smul_smul]
    have hcomm : h * β = β * h := mul_comm h β
    rw [hcomm]
    dsimp [z]
    have hzexpand : (((γ * β - 1) * h) / (1 + γ * h)) •
        (grad (x k) + e k) =
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
          (((γ * β - 1) * h) / (1 + γ * h)) • e k := by
      module
    rw [hzexpand]
    abel
  have he0 : Filter.Tendsto e Filter.atTop (nhds 0) :=
    tendsto_zero_of_summable_norm_sq_local e he
  let E : ℕ → ℝ := energy_lyap x y f γ β
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he0 (r / 2) (by linarith)
  have hN' : ∀ k ≥ N, ‖e k‖ < r / 2 := by
    intro k hk
    simpa [dist_zero_right] using hN k hk
  let δ : ℝ := γ / h - (γ * β + 1) * (L / 2)
  have hδ : 0 < δ := hdelta
  let C : ℝ := (γ * β) ^ 2 / (2 * δ) + β * h / 2
  refine ⟨N, fun k hk => ?_⟩
  have hs := perturbed_ipahdd_energy_step_local x y e f φ grad prox L r h γ β
    hL hdf hh hγ hβ hlam (isProxPoint_of_def_2 (hlam := hlam) hprox) k (hy_succ k) (hy_dx k)
  have hdx_young : γ * β * ‖e k‖ * ‖x (k + 1) - x k‖ ≤
      δ / 2 * ‖x (k + 1) - x k‖ ^ 2 +
        (γ * β) ^ 2 / (2 * δ) * ‖e k‖ ^ 2 := by
    rw [show δ / 2 * ‖x (k + 1) - x k‖ ^ 2 +
        (γ * β) ^ 2 / (2 * δ) * ‖e k‖ ^ 2 =
        (δ ^ 2 * ‖x (k + 1) - x k‖ ^ 2 +
          (γ * β) ^ 2 * ‖e k‖ ^ 2) / (2 * δ) by
        field_simp [hδ.ne']]
    apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
    nlinarith [sq_nonneg (δ * ‖x (k + 1) - x k‖ - γ * β * ‖e k‖)]
  have hgrad_young : h * β * ‖e k‖ * ‖grad (x k)‖ ≤
      β * h / 2 * ‖grad (x k)‖ ^ 2 + β * h / 2 * ‖e k‖ ^ 2 := by
    have hsq := sq_nonneg (‖e k‖ - ‖grad (x k)‖)
    nlinarith [mul_pos hh hβ]
  have hsE : E (k + 1) - E k + δ * ‖x (k + 1) - x k‖ ^ 2 +
      h * r * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤
      h * ‖e k‖ * ‖y (k + 1)‖ + γ * β * ‖e k‖ * ‖x (k + 1) - x k‖ +
        h * β * ‖e k‖ * ‖grad (x k)‖ := by
    dsimp [E, δ, energy_lyap]
    nlinarith [hs]
  have hey : h * ‖e k‖ * ‖y (k + 1)‖ ≤ h * r / 2 * ‖y (k + 1)‖ := by
    calc
      h * ‖e k‖ * ‖y (k + 1)‖ = h * (‖e k‖ * ‖y (k + 1)‖) := by ring
      _ ≤ h * ((r / 2) * ‖y (k + 1)‖) := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        exact mul_le_mul_of_nonneg_right (le_of_lt (hN' k hk)) (norm_nonneg _)
      _ = h * r / 2 * ‖y (k + 1)‖ := by ring
  have hfinal : E (k + 1) + h * r / 2 * ‖y (k + 1)‖ +
      β * h / 2 * ‖grad (x k)‖ ^ 2 +
      δ / 2 * ‖x (k + 1) - x k‖ ^ 2 ≤ E k + C * ‖e k‖ ^ 2 := by
    dsimp [C]
    nlinarith [hsE, hdx_young, hgrad_young, hey]
  simpa [E, δ, C] using hfinal

/-- Summability of the velocity sequence of the perturbed IPAHDD-C1 scheme,
    from the energy dissipation of Theorem 4.1. -/
theorem thm_5_y_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y e : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ) (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L < 2 * γ / (γ * β + 1))
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (he : Summable (fun k => ‖e k‖ ^ 2)) (hgen : (k : ℕ) →
      y k = h⁻¹ • (x k - x (k - 1)) + β • (grad (x (k - 1)) + e (k - 1)) ∧
      x (k + 1) = x k - (β * h) • (grad (x k) + e k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k))) :
    Summable (fun k => ‖y k‖) := by
  have hh : 0 < h := hparams.1
  have hγ : 0 < γ := hparams.2.1
  have hβ : 0 < β := hparams.2.2.1
  have hstrict : h * L < 2 * γ / (γ * β + 1) := hparams.2.2.2
  have hden : 0 < 1 + γ * h := by
    nlinarith [mul_pos hγ hh]
  have hlam : 0 < h / (1 + γ * h) := div_pos hh hden
  have hweight : 0 < γ * β + 1 := by positivity
  have hdelta : 0 < γ / h - (γ * β + 1) * (L / 2) := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hscaled : h * L * (γ * β + 1) < 2 * γ := by
      calc
        h * L * (γ * β + 1) < (2 * γ / (γ * β + 1)) * (γ * β + 1) := by
          gcongr
        _ = 2 * γ := by field_simp [hweight.ne']
    field_simp [hh0]
    nlinarith
  have hE : ∀ k, 0 ≤ energy_lyap x y f γ β k := by
    intro k
    have hinf : sInf (Set.range f) ≤ f (x k) :=
      csInf_le hbdd ⟨x k, rfl⟩
    exact add_nonneg (by positivity) (mul_nonneg hweight.le (sub_nonneg.mpr hinf))
  obtain ⟨N, hN⟩ := thm_5_energy_tail_step x y e f grad prox φ L r h γ β
    hL hdf hr hparams hprox he hgen
  let δ : ℝ := γ / h - (γ * β + 1) * (L / 2)
  let C : ℝ := (γ * β) ^ 2 / (2 * δ) + β * h / 2
  have hqsum : Summable (fun j => C * ‖e (N + j)‖ ^ 2) := by
    simpa [Nat.add_comm] using
      ((summable_nat_add_iff (f := fun k => ‖e k‖ ^ 2) N).mpr he).mul_left C
  have htel := perturbed_energy_summable_local
    (fun j => energy_lyap x y f γ β (N + j))
    (fun j => h * r / 2 * ‖y (N + j + 1)‖)
    (fun j => β * h / 2 * ‖grad (x (N + j))‖ ^ 2)
    (fun j => δ / 2 * ‖x (N + j + 1) - x (N + j)‖ ^ 2)
    (fun j => C * ‖e (N + j)‖ ^ 2)
    (fun j => hE (N + j))
    (fun j => by positivity) (fun j => by positivity) (fun j => by positivity)
    (fun j => by positivity) hqsum (fun j => by
      have hk : N + j ≥ N := by omega
      have hs := hN (N + j) hk
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs)
  rcases htel with ⟨hy_sum, _hgrad_scaled, _hdx_scaled⟩
  have hbh : 0 < h * r / 2 := by positivity
  have hy_tail : Summable (fun j => ‖y (N + j + 1)‖) := by
    have hs := hy_sum.div_const (h * r / 2)
    convert hs using 1
    ext j
    field_simp [show h * r / 2 ≠ 0 by positivity]
  apply (summable_nat_add_iff (f := fun k => ‖y k‖) (N + 1)).mp
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy_tail
