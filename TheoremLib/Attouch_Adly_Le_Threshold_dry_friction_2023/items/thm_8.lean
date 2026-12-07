import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_7
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_5

private theorem ipahdd_c3_residual_eq_prox
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x w : ℕ → H) (grad prox : H → H) (h beta : ℝ)
    (hh : h ≠ 0)
    (hx : x (k + 1) = x k - (beta * h) • grad (x k) + h • prox (w k)) :
    h⁻¹ • (x (k + 1) - x k) + beta • grad (x k) = prox (w k) := by
  have hinv_mul : h⁻¹ * h = 1 := inv_mul_cancel₀ hh
  have hgrad : h⁻¹ * (beta * h) = beta := by
    calc
      h⁻¹ * (beta * h) = beta * (h⁻¹ * h) := by ring
      _ = beta := by rw [hinv_mul, mul_one]
  rw [hx]
  simp only [smul_sub, smul_add, smul_smul, hgrad, hinv_mul, one_smul]
  abel

private theorem ipahdd_c3_w_normalized
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x z w y : ℕ → H) (grad : H → H) (h gamma beta : ℝ)
    (hh : h ≠ 0) (hden : 1 + gamma * h ≠ 0)
    (hy : ∀ k, y k = h⁻¹ • (x k - x (k - 1)) + beta • grad (x (k - 1)))
    (hgen : (k : ℕ) → 1 ≤ k →
      z k = x k + (h * (1 + gamma * h))⁻¹ • (x k - x (k - 1)) ∧
      w k = z k - x k + (beta / (1 + gamma * h)) • grad (x (k - 1)) +
        (h * beta * gamma / (1 + gamma * h)) • grad (x k) -
          (h / (1 + gamma * h)) • grad (z k))
    (k : ℕ) (hk : 1 ≤ k) :
    (1 + gamma * h) • w k =
      y k + (h * beta * gamma) • grad (x k) - h • grad (z k) := by
  have hmain : (1 + gamma * h) * (h * (1 + gamma * h))⁻¹ = h⁻¹ := by
    field_simp [hh, hden]
  have hbeta : (1 + gamma * h) * (beta * (1 + gamma * h)⁻¹) = beta := by
    field_simp [hden]
  have hbetagamma : (1 + gamma * h) * (h * beta * gamma * (1 + gamma * h)⁻¹) =
      h * beta * gamma := by
    field_simp [hden]
  have hhscale : (1 + gamma * h) * (h * (1 + gamma * h)⁻¹) = h := by
    field_simp [hden]
  rw [(hgen k hk).2, (hgen k hk).1, hy k]
  simp only [smul_sub, smul_add, smul_smul, div_eq_mul_inv]
  rw [hmain, hbeta, hbetagamma, hhscale]
  module

/-- Smooth descent, stated locally for the C3 energy calculation. -/
private theorem ipahdd_c3_descent_lemma
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hdiff : Differentiable ℝ f)
    (hgrad : ∀ x v, fderiv ℝ f x v = inner ℝ (grad x) v)
    (hlip : ∀ x y, ‖grad x - grad y‖ ≤ L * ‖x - y‖) (u v : H) :
    f v ≤ f u + inner ℝ (grad u) (v - u) + L / 2 * ‖v - u‖ ^ 2 := by
  let line : ℝ → H := fun t => AffineMap.lineMap u v t
  let remainder : ℝ → ℝ := fun t =>
    f (line t) - f u - t * inner ℝ (grad u) (v - u) -
      (L / 2) * t ^ 2 * ‖v - u‖ ^ 2
  have hrem0 : remainder 0 = 0 := by simp [remainder, line]
  have hline_f (t : ℝ) :
      HasDerivAt (fun s : ℝ => f (line s))
        (inner ℝ (grad (line t)) (v - u)) t := by
    have hline : HasDerivAt line (v - u) t := by
      simpa [line] using
        (AffineMap.hasDerivAt_lineMap (a := u) (b := v) (x := t))
    have hcomp := (hdiff (line t)).hasFDerivAt.comp_hasDerivAt t hline
    rw [hgrad (line t) (v - u)] at hcomp
    exact hcomp
  have hrem_deriv (t : ℝ) :
      HasDerivAt remainder
        (inner ℝ (grad (line t) - grad u) (v - u) - L * t * ‖v - u‖ ^ 2) t := by
    have h1 := hline_f t
    have h2 : HasDerivAt (fun _ : ℝ => f u) 0 t := hasDerivAt_const t (f u)
    have h3 : HasDerivAt (fun s : ℝ => s * inner ℝ (grad u) (v - u))
        (inner ℝ (grad u) (v - u)) t := by
      simpa using
        (hasDerivAt_id t |>.mul_const (inner ℝ (grad u) (v - u)))
    have h4 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖v - u‖ ^ 2)
        (L * t * ‖v - u‖ ^ 2) t := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      convert (hs.const_mul (L / 2)).mul_const (‖v - u‖ ^ 2) using 1
      ring
    have hderiv := ((h1.sub h2).sub h3).sub h4
    simpa [remainder, sub_sub, inner_sub_left] using hderiv
  have hrem_diff (t : ℝ) : DifferentiableAt ℝ remainder t :=
    (hrem_deriv t).differentiableAt
  have hrem_cont : Continuous remainder :=
    continuous_iff_continuousAt.mpr fun t => (hrem_diff t).continuousAt
  have hrem_nonpos {t : ℝ} (ht : 0 < t) :
      inner ℝ (grad (line t) - grad u) (v - u) - L * t * ‖v - u‖ ^ 2 ≤ 0 := by
    have hcauchy := real_inner_le_norm (grad (line t) - grad u) (v - u)
    have hlip' : ‖grad (line t) - grad u‖ ≤ L * ‖line t - u‖ :=
      hlip (line t) u
    have hline_norm : ‖line t - u‖ = t * ‖v - u‖ := by
      have hdist : dist u (AffineMap.lineMap u v t) = ‖t‖ * dist u v :=
        dist_left_lineMap u v t
      have htnorm : ‖t‖ = t := abs_of_pos ht
      simpa [line, dist_eq_norm, norm_sub_rev, htnorm, mul_comm] using hdist
    have hbound : inner ℝ (grad (line t) - grad u) (v - u) ≤
        L * t * ‖v - u‖ ^ 2 := by
      calc
        inner ℝ (grad (line t) - grad u) (v - u) ≤
            ‖grad (line t) - grad u‖ * ‖v - u‖ := hcauchy
        _ ≤ (L * ‖line t - u‖) * ‖v - u‖ := by
          nlinarith [hlip', norm_nonneg (v - u)]
        _ = L * t * ‖v - u‖ ^ 2 := by rw [hline_norm]; ring
    linarith
  have hmvt : ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      deriv remainder c = (remainder 1 - remainder 0) / (1 - 0) :=
    exists_deriv_eq_slope remainder (by norm_num : (0 : ℝ) < 1)
      hrem_cont.continuousOn (fun t _ => (hrem_diff t).differentiableWithinAt)
  rcases hmvt with ⟨c, hc, hc_eq⟩
  have hc_deriv : deriv remainder c =
      inner ℝ (grad (line c) - grad u) (v - u) - L * c * ‖v - u‖ ^ 2 :=
    (hrem_deriv c).deriv
  have hc_nonpos : deriv remainder c ≤ 0 := by
    rw [hc_deriv]
    exact hrem_nonpos hc.1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hrem0, sub_zero] at hc_eq
  have hrem1 : remainder 1 ≤ 0 := by linarith
  simp [remainder, line] at hrem1
  linarith

/-- The Cauchy--Schwarz and Young estimate with the C3 displacement scaling. -/
private theorem ipahdd_c3_lipschitz_young
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : H) (L h beta D : ℝ)
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hbeta : 0 ≤ beta) (hD : 0 < D)
    (ha : ‖a‖ ≤ L / D * ‖b - beta • c‖) :
    -(h * L / D) * ‖b‖ * ‖d‖ -
        (h * L * beta / (2 * D)) * (‖c‖ ^ 2 + ‖d‖ ^ 2) ≤
      h * inner ℝ a d := by
  have hd : 0 ≤ ‖d‖ := norm_nonneg _
  have hcoef : 0 ≤ h * (L / D) := by positivity
  have htri : ‖b - beta • c‖ ≤ ‖b‖ + beta * ‖c‖ := by
    calc
      ‖b - beta • c‖ ≤ ‖b‖ + ‖beta • c‖ := norm_sub_le _ _
      _ = ‖b‖ + beta * ‖c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hbeta]
  have hbound : h * ‖a‖ * ‖d‖ ≤ h * (L / D) * (‖b‖ + beta * ‖c‖) * ‖d‖ := by
    have hmul := mul_le_mul_of_nonneg_right ha (mul_nonneg hh hd)
    have hmul' : h * ‖a‖ * ‖d‖ ≤ h * (L / D * ‖b - beta • c‖) * ‖d‖ := by
      convert hmul using 1 <;> ring
    calc
      h * ‖a‖ * ‖d‖ ≤ h * (L / D * ‖b - beta • c‖) * ‖d‖ := hmul'
      _ ≤ h * (L / D * (‖b‖ + beta * ‖c‖)) * ‖d‖ := by gcongr
      _ = h * (L / D) * (‖b‖ + beta * ‖c‖) * ‖d‖ := by ring
  have hyoung : 2 * ‖c‖ * ‖d‖ ≤ ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    nlinarith [sq_nonneg (‖c‖ - ‖d‖)]
  have hcoef' : h * (L / D) = h * L / D := by
    field_simp [hD.ne']
  have hmain : h * ‖a‖ * ‖d‖ ≤
      (h * L / D) * ‖b‖ * ‖d‖ +
        (h * L * beta / (2 * D)) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    rw [← hcoef']
    have hhalf : h * L * beta / (2 * D) = h * (L / D) * beta / 2 := by
      rw [hcoef']
      ring
    rw [hhalf]
    have hnonneg : 0 ≤ h * (L / D) * beta := by positivity
    nlinarith [hbound, mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤
      h * (L / D) * beta / 2)]
  have hcauchy : -inner ℝ a d ≤ ‖a‖ * ‖d‖ := by
    rw [← inner_neg_left]
    simpa only [norm_neg] using (real_inner_le_norm (-a) d)
  have hscaled := mul_le_mul_of_nonneg_left hcauchy hh
  have hscaled' : -(h * inner ℝ a d) ≤ h * (‖a‖ * ‖d‖) := by
    convert hscaled using 1 <;> ring
  linarith

private theorem ipahdd_c3_prox_variational
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (prox : H → H) (lam : ℝ) (hlam : 0 < lam)
    (hconv : ConvexOn ℝ Set.univ φ)
    (hprox : ∀ z q : H, lam * φ (prox z) + ‖z - prox z‖ ^ 2 / 2 ≤
      lam * φ q + ‖z - q‖ ^ 2 / 2) (z w : H) :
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
      nlinarith [show 0 ≤ alpha from halpha.le]
    linarith
  let q : H := (1 - alpha) • prox z + alpha • w
  have hphi_q : φ q ≤ (1 - alpha) * φ (prox z) + alpha * φ w := by
    simpa [q, add_comm, add_left_comm, add_assoc] using
      hconv.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr halpha_one.le)
        halpha.le (by ring)
  have hstep :
      lam * φ (prox z) + ‖z - prox z‖ ^ 2 / 2 ≤
        lam * ((1 - alpha) * φ (prox z) + alpha * φ w) + ‖z - q‖ ^ 2 / 2 :=
    le_trans (hprox z q) (add_le_add (mul_le_mul_of_nonneg_left hphi_q hlam.le) le_rfl)
  have hnorm : ‖z - q‖ ^ 2 = ‖z - prox z‖ ^ 2
      - 2 * alpha * inner ℝ (w - prox z) (z - prox z)
      + alpha ^ 2 * ‖w - prox z‖ ^ 2 := by
    have hq : z - q = (z - prox z) - alpha • (w - prox z) := by
      dsimp [q]
      module
    rw [hq]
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
        lam * φ w + (alpha / 2) * ‖w - prox z‖ ^ 2 :=
    le_of_mul_le_mul_left hscaled halpha
  nlinarith

private theorem ipahdd_c3_balance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x z w y : ℕ → H) (φ : H → ℝ) (grad prox : H → H)
    (h γ β r : ℝ) (hdf : DryFriction r φ) (hlam : 0 < h / (1 + γ * h))
    (hden : 0 < 1 + γ * h)
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (hysucc : y (k + 1) = prox (w k))
    (hinc : ∀ k, x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (hnorm : (1 + γ * h) • w k =
      y k + (h * β * γ) • grad (x k) - h • grad (z k))
    :
    ‖y (k + 1)‖ ^ 2 - inner ℝ (y k) (y (k + 1)) +
      γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) +
      h * r * ‖y (k + 1)‖ + h * inner ℝ (grad (z k)) (y (k + 1)) ≤ 0 := by
  rcases hdf with ⟨hconv, _, hphi0, _, hfriction⟩
  have hvar := ipahdd_c3_prox_variational φ prox (h / (1 + γ * h))
    hlam hconv hprox (w k) 0
  rw [← hysucc, hphi0] at hvar
  have hvar' := mul_le_mul_of_nonneg_left hvar hden.le
  have hscale : (1 + γ * h) * (h / (1 + γ * h)) = h := by field_simp [hden.ne']
  have hinner : (1 + γ * h) * inner ℝ (w k) (y (k + 1)) =
      inner ℝ (y k + (h * β * γ) • grad (x k) - h • grad (z k))
        (y (k + 1)) := by rw [← real_inner_smul_left, hnorm]
  have hh : 0 < h := by
    rcases div_pos_iff.mp hlam with hpos | hneg
    · exact hpos.1
    · linarith [hden, hneg.2]
  have hphi : h * r * ‖y (k + 1)‖ ≤ h * φ (y (k + 1)) := by
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_left (hfriction (y (k + 1))) hh.le)
  have hphiscale : (1 + γ * h) *
      (h / (1 + γ * h) * φ (y (k + 1))) = h * φ (y (k + 1)) := by
    rw [← mul_assoc, hscale]
  have hvar'' : -(1 + γ * h) * inner ℝ (w k) (y (k + 1)) +
      (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) ≤ 0 := by
    calc
      -(1 + γ * h) * inner ℝ (w k) (y (k + 1)) +
          (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) =
          (1 + γ * h) *
            (inner ℝ (0 - y (k + 1)) (w k - y (k + 1)) +
              h / (1 + γ * h) * φ (y (k + 1))) := by
            simp only [zero_sub, inner_sub_right, inner_neg_left,
              real_inner_self_eq_norm_sq]
            rw [real_inner_comm]
            rw [mul_add, hphiscale]
            ring
      _ ≤ (1 + γ * h) * (h / (1 + γ * h) * 0) := hvar'
      _ = 0 := by ring
  have hvarcore : -inner ℝ
      (y k + (h * β * γ) • grad (x k) - h • grad (z k)) (y (k + 1)) +
      (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) ≤ 0 := by
    nlinarith [hvar'', hinner]
  rw [inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left] at hvarcore
  rw [hinc k, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left]
  rw [real_inner_self_eq_norm_sq]
  nlinarith [hvarcore]

private theorem ipahdd_c3_gamma_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (grad : H → H) (h γ β : ℝ) (hh : h ≠ 0)
    (hinc : ∀ k, x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (k : ℕ) :
    γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) =
      γ * h / 2 * ‖y (k + 1)‖ ^ 2 +
        γ / (2 * h) * ‖x (k + 1) - x k‖ ^ 2 -
          γ * h * β ^ 2 / 2 * ‖grad (x k)‖ ^ 2 := by
  have hsq := norm_sub_sq_real (y (k + 1)) (β • grad (x k))
  rw [norm_smul, Real.norm_eq_abs] at hsq
  rw [real_inner_smul_right] at hsq
  have hsq' : ‖y (k + 1) - β • grad (x k)‖ ^ 2 =
      ‖y (k + 1)‖ ^ 2 - 2 * β * inner ℝ (y (k + 1)) (grad (x k)) +
        β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    calc
      ‖y (k + 1) - β • grad (x k)‖ ^ 2 =
          ‖y (k + 1)‖ ^ 2 - 2 * (β * inner ℝ (y (k + 1)) (grad (x k))) +
            (|β| * ‖grad (x k)‖) ^ 2 := hsq
      _ = _ := by rw [mul_pow, sq_abs]; ring
  rw [hinc k, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have hinner : 2 * inner ℝ (y (k + 1) - β • grad (x k)) (y (k + 1)) =
      ‖y (k + 1)‖ ^ 2 + ‖y (k + 1) - β • grad (x k)‖ ^ 2 -
        β ^ 2 * ‖grad (x k)‖ ^ 2 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcomm : inner ℝ (grad (x k)) (y (k + 1)) =
        inner ℝ (y (k + 1)) (grad (x k)) := real_inner_comm _ _
    rw [hcomm]
    nlinarith [hsq']
  have hh2 : (2 * h) ≠ 0 := mul_ne_zero (by norm_num) hh
  field_simp [hh2]
  rw [← hinner]
  ring

private theorem ipahdd_c3_summable_of_step
    (E q : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (hq : ∀ k, 0 ≤ q k)
    (hstep : ∀ k, q k ≤ E k - E (k + 1)) : Summable q := by
  apply summable_of_sum_range_le hq
  intro n
  calc
    ∑ k ∈ Finset.range n, q k ≤ ∑ k ∈ Finset.range n, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = E 0 - E n := by rw [Finset.sum_range_sub']
    _ ≤ E 0 := sub_le_self _ (hE n)

private theorem ipahdd_c3_tendsto_zero_of_summable_norm_sq
    {H : Type*} [NormedAddCommGroup H] (u : ℕ → H)
    (hsq : Summable (fun k => ‖u k‖ ^ 2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
      (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

set_option maxHeartbeats 800000 in
/-- Theorem 5.2: finite identification and summability for IPAHDD-C3.
    Assumes `inf_H f > -∞` and `h, γ, β` are all positive. -/
theorem thm_8 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x z w : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ) (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ γ > max (L / (2 * h)) (max (2 * L) (L * h)) ∧
      β < min ((2 + 2 * γ * h - L) / (γ * (1 + γ * h)))
        ((γ + h * γ ^ 2 - 2 * L) / L))
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (hgen : (k : ℕ) → 1 ≤ k →
      z k = x k + (h * (1 + γ * h))⁻¹ • (x k - x (k - 1)) ∧
      w k = z k - x k + (β / (1 + γ * h)) • grad (x (k - 1)) +
        (h * β * γ / (1 + γ * h)) • grad (x k) - (h / (1 + γ * h)) • grad (z k) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox (w k)) :
    (∃ k0, ∀ k ≥ k0, h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = 0) ∧
    Summable (fun k : ℕ => ‖grad (x (k + 1))‖ ^ 2) ∧
    Summable (fun k : ℕ => ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
  rcases hparams with ⟨hh, hgamma, hbeta, hgammaBound, hbetaBound⟩
  have hLpos : 0 < L := by
    by_contra hL
    have hnum : 0 < γ + h * γ ^ 2 - 2 * L := by
      have hsq : 0 < h * γ ^ 2 := mul_pos hh (sq_pos_of_pos hgamma)
      nlinarith
    have hquot_nonpos : (γ + h * γ ^ 2 - 2 * L) / L ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum.le (le_of_not_gt hL)
    have hbetaquot : β < (γ + h * γ ^ 2 - 2 * L) / L :=
      lt_of_lt_of_le hbetaBound (min_le_right _ _)
    nlinarith
  have hden : 0 < 1 + γ * h := by
    nlinarith [mul_pos hgamma hh]
  have hlam : 0 < h / (1 + γ * h) := div_pos hh hden
  have hres : ∀ k, 1 ≤ k → h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = prox (w k) := by
    intro k hk
    exact ipahdd_c3_residual_eq_prox x w grad prox h β hh.ne' (hgen k hk).2.2
  have hthreshold : ∀ u, ‖u‖ ≤ (h / (1 + γ * h)) * r → prox u = 0 :=
    (lem_1 r (h / (1 + γ * h)) φ prox hdf hlam hprox).2
  let y : ℕ → H := fun k =>
    h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1))
  have hy : ∀ k, y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) := by
    intro k
    rfl
  have hysucc : ∀ k, 1 ≤ k → y (k + 1) = prox (w k) := by
    intro k hk
    rw [hy, Nat.add_sub_cancel]
    exact hres k hk
  have hinc : ∀ k, x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)) := by
    intro k
    rw [hy, Nat.add_sub_cancel]
    simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    abel
  have hnorm : ∀ k, 1 ≤ k → (1 + γ * h) • w k =
      y k + (h * β * γ) • grad (x k) - h • grad (z k) := by
    intro k hk
    exact ipahdd_c3_w_normalized x z w y grad h γ β hh.ne' hden.ne'
      hy (fun j hj => ⟨(hgen j hj).1, (hgen j hj).2.1⟩) k hk
  have hzsub (n : ℕ) :
      z (n + 1) - x (n + 1) =
        (h * (1 + γ * h))⁻¹ • (x (n + 1) - x n) := by
    rw [(hgen (n + 1) (by omega)).1, Nat.add_sub_cancel]
    abel
  have hdisp_norm (n : ℕ) :
      ‖z (n + 1) - x (n + 1)‖ =
        (1 + γ * h)⁻¹ * ‖y (n + 1) - β • grad (x n)‖ := by
    rw [hzsub n, hinc n, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have habs_h : |h| = h := abs_of_pos hh
    have habs_den : |1 + γ * h| = 1 + γ * h := abs_of_pos hden
    have habs_dinv : |(h * (1 + γ * h))⁻¹| =
        h⁻¹ * (1 + γ * h)⁻¹ := by
      rw [abs_inv, abs_mul, habs_h, habs_den]
      field_simp [hh.ne', hden.ne'] <;> ring
    rw [habs_h, habs_dinv]
    field_simp [hh.ne', hden.ne'] <;> ring
  have hgrad_diff (n : ℕ) :
      ‖grad (z (n + 1)) - grad (x (n + 1))‖ ≤
        L / (1 + γ * h) * ‖y (n + 1) - β • grad (x n)‖ := by
    calc
      ‖grad (z (n + 1)) - grad (x (n + 1))‖ ≤
          L * ‖z (n + 1) - x (n + 1)‖ := by
            simpa [dist_eq_norm] using (hL.2.2 (z (n + 1)) (x (n + 1)))
      _ = _ := by rw [hdisp_norm n]; field_simp [hden.ne'] <;> ring
  have hyoung (n : ℕ) := ipahdd_c3_lipschitz_young
    (grad (z (n + 1)) - grad (x (n + 1))) (y (n + 1)) (grad (x n))
    (y (n + 2)) L h β (1 + γ * h) hLpos.le hh.le hbeta.le hden (hgrad_diff n)
  have hgradz (n : ℕ) :
      -(h * L / (1 + γ * h)) * ‖y (n + 1)‖ * ‖y (n + 2)‖ -
          (h * L * β / (2 * (1 + γ * h))) *
            (‖grad (x n)‖ ^ 2 + ‖y (n + 2)‖ ^ 2) +
          β * h * ‖grad (x (n + 1))‖ ^ 2 +
          f (x (n + 2)) - f (x (n + 1)) -
            L / 2 * ‖x (n + 2) - x (n + 1)‖ ^ 2 ≤
        h * inner ℝ (grad (z (n + 1))) (y (n + 2)) := by
    have hlip_norm : ∀ u v : H, ‖grad u - grad v‖ ≤ L * ‖u - v‖ := by
      intro u v
      simpa [dist_eq_norm] using hL.2.2 u v
    have hdescent := ipahdd_c3_descent_lemma f grad L hL.1 hL.2.1 hlip_norm
      (x (n + 1)) (x (n + 2))
    have hinc_succ : x (n + 2) - x (n + 1) =
        h • (y (n + 2) - β • grad (x (n + 1))) := by
      simpa [Nat.add_assoc] using hinc (n + 1)
    have hdescent' := hdescent
    rw [hinc_succ, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hdescent'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow] at hdescent'
    have hdesc : β * h * ‖grad (x (n + 1))‖ ^ 2 +
        f (x (n + 2)) - f (x (n + 1)) -
          L / 2 * ‖x (n + 2) - x (n + 1)‖ ^ 2 ≤
        h * inner ℝ (grad (x (n + 1))) (y (n + 2)) := by
      rw [hinc_succ, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow]
      nlinarith [hdescent']
    have hsplit : grad (z (n + 1)) =
        (grad (z (n + 1)) - grad (x (n + 1))) + grad (x (n + 1)) := by
      abel
    rw [hsplit, inner_add_left]
    linarith [hyoung n, hdesc]
  have hbalance : ∀ k, 1 ≤ k → ‖y (k + 1)‖ ^ 2 - inner ℝ (y k) (y (k + 1)) +
      γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) +
      h * r * ‖y (k + 1)‖ + h * inner ℝ (grad (z k)) (y (k + 1)) ≤ 0 := by
    intro k hk
    exact ipahdd_c3_balance x z w y φ grad prox h γ β r hdf hlam hden
      hprox (hysucc k hk) hinc (hnorm k hk)
  have hgamma_inner : ∀ k,
      γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) =
        γ * h / 2 * ‖y (k + 1)‖ ^ 2 +
          γ / (2 * h) * ‖x (k + 1) - x k‖ ^ 2 -
            γ * h * β ^ 2 / 2 * ‖grad (x k)‖ ^ 2 := by
    intro k
    exact ipahdd_c3_gamma_inner x y grad h γ β hh.ne' hinc k
  let D : ℝ := 1 + γ * h
  let A : ℝ := h * L * β / (2 * D)
  let B : ℝ := h * L / D
  have hbleft : β < (2 + 2 * γ * h - L) / (γ * D) := by
    simpa [D] using lt_of_lt_of_le hbetaBound (min_le_left _ _)
  have hbright : β < (γ + h * γ ^ 2 - 2 * L) / L :=
    lt_of_lt_of_le hbetaBound (min_le_right _ _)
  have hcG : 0 < β * h - γ * h * β ^ 2 / 2 - A := by
    have hgd : 0 < γ * D := mul_pos hgamma hden
    have hmain : β * (γ * D) < 2 + 2 * γ * h - L := (lt_div_iff₀ hgd).mp hbleft
    have hfactor : 0 < h * β / (2 * D) := by positivity
    have hbracket : 0 < 2 * D - γ * β * D - L := by
      nlinarith
    have hid : β * h - γ * h * β ^ 2 / 2 - A =
        h * β / (2 * D) * (2 * D - γ * β * D - L) := by
      dsimp [A]
      have hD : D ≠ 0 := by dsimp [D]; exact hden.ne'
      field_simp [hD]
    rw [hid]
    exact mul_pos hfactor hbracket
  have hcX : 0 < γ / (2 * h) - L / 2 := by
    have hbound : L * h < γ :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgammaBound
    have hid : γ / (2 * h) - L / 2 = (γ - L * h) / (2 * h) := by
      field_simp [hh.ne']
    rw [hid]
    exact div_pos (by linarith) (mul_pos (by norm_num) hh)
  have hcY : 0 < γ * h / 2 - A - B := by
    have hmain' : β * L < γ + h * γ ^ 2 - 2 * L :=
      (lt_div_iff₀ hLpos).mp hbright
    have hmain : L * β < γ * D - 2 * L := by
      dsimp [D]
      nlinarith
    have hfactor : 0 < h / (2 * D) := by positivity
    have hbracket : 0 < γ * D - L * β - 2 * L := by nlinarith
    have hid : γ * h / 2 - A - B =
        h / (2 * D) * (γ * D - L * β - 2 * L) := by
      dsimp [A, B]
      have hD : D ≠ 0 := by dsimp [D]; exact hden.ne'
      field_simp [hD]
    rw [hid]
    exact mul_pos hfactor hbracket
  let E : ℕ → ℝ := fun n =>
    (1 / 2 + B / 2) * ‖y (n + 1)‖ ^ 2 +
      (f (x (n + 1)) - sInf (Set.range f)) + A * ‖grad (x n)‖ ^ 2
  have hE : ∀ n, 0 ≤ E n := by
    intro n
    have hfinf : sInf (Set.range f) ≤ f (x (n + 1)) :=
      csInf_le hbdd ⟨x (n + 1), rfl⟩
    have hA : 0 ≤ A := by dsimp [A, D]; positivity
    have hB : 0 ≤ B := by dsimp [B, D]; positivity
    dsimp [E]
    have hy0 : 0 ≤ ‖y (n + 1)‖ ^ 2 := sq_nonneg _
    have hg0 : 0 ≤ ‖grad (x n)‖ ^ 2 := sq_nonneg _
    nlinarith
  have hstep : ∀ n, E (n + 1) - E n +
      (β*h - γ*h*β^2/2 - A) * ‖grad (x (n + 1))‖^2 +
      (γ/(2*h) - L/2) * ‖x (n + 2) - x (n + 1)‖^2 +
      (γ*h/2 - A - B) * ‖y (n + 2)‖^2 +
      h*r * ‖y (n + 2)‖ + ‖y (n + 2) - y (n + 1)‖^2/2 ≤ 0 := by
    intro n
    have hbal := hbalance (n + 1) (by omega)
    have hgam := hgamma_inner (n + 1)
    have hsq := norm_sub_sq_real (y (n + 2)) (y (n + 1))
    have hyy : B * ‖y (n + 1)‖ * ‖y (n + 2)‖ ≤
        B / 2 * (‖y (n + 1)‖ ^ 2 + ‖y (n + 2)‖ ^ 2) := by
      have hB : 0 ≤ B := by dsimp [B, D]; positivity
      nlinarith [sq_nonneg (‖y (n + 1)‖ - ‖y (n + 2)‖)]
    rw [real_inner_comm] at hsq
    simp [Nat.add_assoc] at hbal hgam
    dsimp [E, A, B, D]
    simp [Nat.add_assoc]
    nlinarith [hbal, hgam, hgradz n, hsq, hyy]
  have hgrad_scaled : Summable (fun n =>
      (β*h - γ*h*β^2/2 - A) * ‖grad (x (n + 1))‖^2) := by
    apply ipahdd_c3_summable_of_step E
      (fun n => (β*h - γ*h*β^2/2 - A) * ‖grad (x (n + 1))‖^2) hE
      (fun n => mul_nonneg hcG.le (sq_nonneg _))
    intro n
    have hs := hstep n
    have h1 := mul_nonneg hcX.le (sq_nonneg (‖x (n + 2) - x (n + 1)‖))
    have h2 := mul_nonneg hcY.le (sq_nonneg (‖y (n + 2)‖))
    have h3 := mul_nonneg (mul_pos hh hr).le (norm_nonneg (y (n + 2)))
    nlinarith
  have hgrad_shift : Summable (fun n => ‖grad (x (n + 1))‖ ^ 2) := by
    have hs := hgrad_scaled.div_const (β*h - γ*h*β^2/2 - A)
    convert hs using 1
    funext n
    convert (mul_div_cancel_left₀ (‖grad (x (n + 1))‖ ^ 2) hcG.ne').symm using 1 <;> ring
  have hinc_scaled : Summable (fun n =>
      (γ/(2*h) - L/2) * ‖x (n + 2) - x (n + 1)‖^2) := by
    apply ipahdd_c3_summable_of_step E
      (fun n => (γ/(2*h) - L/2) * ‖x (n + 2) - x (n + 1)‖^2) hE
      (fun n => mul_nonneg hcX.le (sq_nonneg _))
    intro n
    have hs := hstep n
    have h1 := mul_nonneg hcG.le (sq_nonneg (‖grad (x (n + 1))‖))
    have h2 := mul_nonneg hcY.le (sq_nonneg (‖y (n + 2)‖))
    have h3 := mul_nonneg (mul_pos hh hr).le (norm_nonneg (y (n + 2)))
    nlinarith
  have hinc_shift : Summable (fun n => ‖x (n + 2) - x (n + 1)‖ ^ 2) := by
    have hs := hinc_scaled.div_const (γ/(2*h) - L/2)
    convert hs using 1
    funext n
    convert (mul_div_cancel_left₀ (‖x (n + 2) - x (n + 1)‖ ^ 2) hcX.ne').symm using 1 <;> ring
  have hgrad_sum : Summable (fun n => ‖grad (x n)‖ ^ 2) :=
    (_root_.summable_nat_add_iff 1).mp hgrad_shift
  have hinc_sum : Summable (fun n => ‖x (n + 1) - x n‖ ^ 2) :=
    (_root_.summable_nat_add_iff 1).mp hinc_shift
  have hy_scaled : Summable (fun n => h * r * ‖y (n + 2)‖) := by
    apply ipahdd_c3_summable_of_step E
      (fun n => h * r * ‖y (n + 2)‖) hE
      (fun n => mul_nonneg (mul_pos hh hr).le (norm_nonneg _))
    intro n
    have hs := hstep n
    have hg := mul_nonneg hcG.le (sq_nonneg (‖grad (x (n + 1))‖))
    have hx := mul_nonneg hcX.le (sq_nonneg (‖x (n + 2) - x (n + 1)‖))
    have hy' := mul_nonneg hcY.le (sq_nonneg (‖y (n + 2)‖))
    nlinarith
  have hy_shift : Summable (fun n => ‖y (n + 2)‖) := by
    have hs := hy_scaled.div_const (h * r)
    convert hs using 1
    funext n
    field_simp [mul_ne_zero hh.ne' hr.ne']
  have hy_norm_sum : Summable (fun n => ‖y n‖) :=
    (_root_.summable_nat_add_iff 2).mp hy_shift
  have hy_norm_zero : Filter.Tendsto (fun n => ‖y n‖) Filter.atTop (nhds 0) :=
    hy_norm_sum.tendsto_atTop_zero
  have hy_zero : Filter.Tendsto y Filter.atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa using hy_norm_zero
  have hgrad_zero :=
    ipahdd_c3_tendsto_zero_of_summable_norm_sq (fun n => grad (x n)) hgrad_sum
  have hinc_zero := ipahdd_c3_tendsto_zero_of_summable_norm_sq
    (fun n => x (n + 1) - x n) hinc_sum
  have hzsub_zero : Filter.Tendsto
      (fun n => z (n + 1) - x (n + 1)) Filter.atTop (nhds 0) := by
    have hscaled := (continuous_const_smul ((h * D)⁻¹) |>.tendsto 0).comp hinc_zero
    simpa [hzsub, D] using hscaled
  have hgrad_err_zero : Filter.Tendsto
      (fun n => grad (z (n + 1)) - grad (x (n + 1))) Filter.atTop (nhds 0) := by
    have hz_norm_zero : Filter.Tendsto
        (fun n => ‖z (n + 1) - x (n + 1)‖) Filter.atTop (nhds 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hzsub_zero)
    have hbound_zero : Filter.Tendsto
        (fun n => L * ‖z (n + 1) - x (n + 1)‖) Filter.atTop (nhds 0) := by
      simpa using hz_norm_zero.const_mul L
    apply squeeze_zero_norm (fun n => ?_) hbound_zero
    simpa [dist_eq_norm] using (hL.2.2 (z (n + 1)) (x (n + 1)))
  have hgrad_z_shift_zero : Filter.Tendsto
      (fun n => grad (z (n + 1))) Filter.atTop (nhds 0) := by
    have hgrad_shift_zero := hgrad_zero.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [sub_add_cancel] using hgrad_err_zero.add hgrad_shift_zero
  have hw_formula (k : ℕ) (hk : 1 ≤ k) : w k = D⁻¹ •
      (y k + (h * β * γ) • grad (x k) - h • grad (z k)) := by
    rw [← hnorm k hk]
    simpa [D] using (inv_smul_smul₀ hden.ne' (w k)).symm
  have hw_shift_zero : Filter.Tendsto (fun n => w (n + 1)) Filter.atTop (nhds 0) := by
    have hy_shift_zero := hy_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hgrad_shift_zero := hgrad_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hmain : Filter.Tendsto
        (fun n => D⁻¹ •
          (y (n + 1) + (h * β * γ) • grad (x (n + 1)) -
            h • grad (z (n + 1))))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_apply, smul_zero, add_zero, sub_zero] using
        ((hy_shift_zero.add
          (hgrad_shift_zero.const_smul (h * β * γ))).sub
          (hgrad_z_shift_zero.const_smul h)).const_smul D⁻¹
    simpa only [← hw_formula (_ + 1) (Nat.succ_le_succ (Nat.zero_le _))] using hmain
  have hw_zero : Filter.Tendsto w Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hw_shift_zero
  refine ⟨?_, hgrad_shift, hinc_shift⟩
  have hradius : 0 < (h / (1 + γ * h)) * r := mul_pos hlam hr
  rcases (Metric.tendsto_atTop.1 hw_zero) ((h / (1 + γ * h)) * r) hradius with
    ⟨k0, hk0⟩
  refine ⟨max 1 k0, fun k hk => ?_⟩
  have hnorm_lt : ‖w k‖ < (h / (1 + γ * h)) * r := by
    simpa [dist_zero_right] using hk0 k (le_trans (le_max_right _ _) hk)
  rw [hres k (le_trans (le_max_left _ _) hk)]
  exact hthreshold (w k) hnorm_lt.le
