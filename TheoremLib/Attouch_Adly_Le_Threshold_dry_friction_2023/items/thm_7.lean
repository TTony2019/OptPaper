import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_4
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.lem_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2

private theorem ipahdd_c2_residual_eq_prox
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x w : ℕ → H) (grad prox : H → H) (h β : ℝ)
    (hh : h ≠ 0)
    (hx : x (k + 1) = x k - (β * h) • grad (x k) + h • prox (w k)) :
    h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = prox (w k) := by
  have hinv_mul : h⁻¹ * h = 1 := inv_mul_cancel₀ hh
  have hgrad : h⁻¹ * (β * h) = β := by
    calc
      h⁻¹ * (β * h) = β * (h⁻¹ * h) := by ring
      _ = β := by rw [hinv_mul, mul_one]
  rw [hx]
  simp only [smul_sub, smul_add, smul_smul, hgrad, hinv_mul, one_smul]
  abel

/-- Smooth descent, reproduced locally because this item cannot import the
    cross-paper result that has the same proof. -/
private theorem ipahdd_c2_descent_lemma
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
    have hcauchy :
        inner ℝ (grad (line t) - grad u) (v - u) ≤
          ‖grad (line t) - grad u‖ * ‖v - u‖ :=
      real_inner_le_norm _ _
    have hlip' : ‖grad (line t) - grad u‖ ≤ L * ‖line t - u‖ :=
      hlip (line t) u
    have hline_norm : ‖line t - u‖ = t * ‖v - u‖ := by
      have hdist : dist u (AffineMap.lineMap u v t) = ‖t‖ * dist u v :=
        dist_left_lineMap u v t
      have htnorm : ‖t‖ = t := abs_of_pos ht
      simpa [line, dist_eq_norm, norm_sub_rev, htnorm, mul_comm] using hdist
    have hbound :
        inner ℝ (grad (line t) - grad u) (v - u) ≤ L * t * ‖v - u‖ ^ 2 := by
      calc
        inner ℝ (grad (line t) - grad u) (v - u)
            ≤ ‖grad (line t) - grad u‖ * ‖v - u‖ := hcauchy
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

/-- The Cauchy--Schwarz and Young estimate used in the C2 energy inequality. -/
private theorem ipahdd_c2_lipschitz_young
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c d : H) (L h beta D : ℝ)
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hbeta : 0 ≤ beta) (hD : 0 < D)
    (ha : ‖a‖ ≤ L * (h / D) * ‖b - beta • c‖) :
    -(h ^ 2 * L / D) * ‖b‖ * ‖d‖ -
        (h ^ 2 * L * beta / (2 * D)) * (‖c‖ ^ 2 + ‖d‖ ^ 2) ≤
      h * inner ℝ a d := by
  have hd : 0 ≤ ‖d‖ := norm_nonneg _
  have hcoef : 0 ≤ h * (L * (h / D)) := by positivity
  have htri : ‖b - beta • c‖ ≤ ‖b‖ + beta * ‖c‖ := by
    calc
      ‖b - beta • c‖ ≤ ‖b‖ + ‖beta • c‖ := norm_sub_le _ _
      _ = ‖b‖ + beta * ‖c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hbeta]
  have hbound : h * ‖a‖ * ‖d‖ ≤
      h * (L * (h / D)) * (‖b‖ + beta * ‖c‖) * ‖d‖ := by
    have hmul := mul_le_mul_of_nonneg_right ha (mul_nonneg hh hd)
    have hmul' : h * ‖a‖ * ‖d‖ ≤
        h * (L * (h / D) * ‖b - beta • c‖) * ‖d‖ := by
      convert hmul using 1 <;> ring
    calc
      h * ‖a‖ * ‖d‖ ≤ h * (L * (h / D) * ‖b - beta • c‖) * ‖d‖ := hmul'
      _ ≤ h * (L * (h / D) * (‖b‖ + beta * ‖c‖)) * ‖d‖ := by
        gcongr
      _ = h * (L * (h / D)) * (‖b‖ + beta * ‖c‖) * ‖d‖ := by ring
  have hyoung : 2 * ‖c‖ * ‖d‖ ≤ ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    nlinarith [sq_nonneg (‖c‖ - ‖d‖)]
  have hcoef' : h * (L * (h / D)) = h ^ 2 * L / D := by
    field_simp [hD.ne'] <;> ring
  have hcoefbeta : h * (L * (h / D)) * beta = h ^ 2 * L * beta / D := by
    field_simp [hD.ne'] <;> ring
  have hmain : h * ‖a‖ * ‖d‖ ≤
      (h ^ 2 * L / D) * ‖b‖ * ‖d‖ +
        (h ^ 2 * L * beta / (2 * D)) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    rw [← hcoef']
    have hhalf : h ^ 2 * L * beta / (2 * D) =
        h * (L * (h / D)) * beta / 2 := by
      rw [hcoefbeta]
      ring
    rw [hhalf]
    have hnonneg : 0 ≤ h * (L * (h / D)) * beta := by positivity
    nlinarith [hbound, mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤
      h * (L * (h / D)) * beta / 2)]
  have hcauchy : -inner ℝ a d ≤ ‖a‖ * ‖d‖ := by
    rw [← inner_neg_left]
    simpa only [norm_neg] using (real_inner_le_norm (-a) d)
  have hscaled := mul_le_mul_of_nonneg_left hcauchy hh
  have hscaled' : -(h * inner ℝ a d) ≤ h * (‖a‖ * ‖d‖) := by
    convert hscaled using 1 <;> ring
  linarith

private theorem ipahdd_c2_prox_variational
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
  have halpha_lt_delta : alpha < delta := by
    simpa [alpha] using hn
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
        lam * φ w + (alpha / 2) * ‖w - prox z‖ ^ 2 := by
    exact le_of_mul_le_mul_left hscaled halpha
  nlinarith

/-- The residual variable used in the C2 energy calculation is the proximal
    output at the preceding auxiliary point. -/
private theorem ipahdd_c2_y_succ
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x w y : ℕ → H) (grad prox : H → H) (h β : ℝ)
    (hy : ∀ k, y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)))
    (k : ℕ)
    (hres : h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = prox (w k)) :
    y (k + 1) = prox (w k) := by
  rw [hy, Nat.add_sub_cancel]
  exact hres

/-- Recover the primal increment from the C2 residual variable. -/
private theorem ipahdd_c2_increment
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (grad : H → H) (h β : ℝ) (hh : h ≠ 0)
    (hy : ∀ k, y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)))
    (k : ℕ) : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)) := by
  rw [hy, Nat.add_sub_cancel]
  simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hh, one_smul]
  abel

/-- Normalize the auxiliary C2 proximal input into the discrete balance form. -/
private theorem ipahdd_c2_w_normalized
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x z w y : ℕ → H) (grad : H → H) (h γ β : ℝ)
    (hh : h ≠ 0) (hden : 1 + γ * h ≠ 0)
    (hy : ∀ k, y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)))
    (k : ℕ)
    (hgen : z k = x k + (1 + γ * h)⁻¹ • (x k - x (k - 1)) ∧
      w k = h⁻¹ • (z k - x k) + (β / (1 + γ * h)) • grad (x (k - 1)) +
        (h * β * γ / (1 + γ * h)) • grad (x k) -
          (h / (1 + γ * h)) • grad (z k)) :
    (1 + γ * h) • w k =
      y k + (h * β * γ) • grad (x k) - h • grad (z k) := by
  have hmain : (1 + γ * h) * (h⁻¹ * (1 + γ * h)⁻¹) = h⁻¹ := by
    field_simp [hden]
  have hbeta : (1 + γ * h) * (β * (1 + γ * h)⁻¹) = β := by
    field_simp [hden]
  have hbetagamma : (1 + γ * h) * (h * β * γ * (1 + γ * h)⁻¹) =
      h * β * γ := by
    field_simp [hden]
  have hhscale : (1 + γ * h) * (h * (1 + γ * h)⁻¹) = h := by
    field_simp [hden]
  rw [hgen.2, hgen.1, hy k]
  simp only [smul_sub, smul_add, smul_smul, div_eq_mul_inv]
  rw [hmain, hbeta, hbetagamma, hhscale]
  module

private theorem ipahdd_c2_balance
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x z w y : ℕ → H) (φ : H → ℝ) (grad prox : H → H)
    (h γ β r : ℝ) (hdf : DryFriction r φ) (hlam : 0 < h / (1 + γ * h))
    (hden : 0 < 1 + γ * h)
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (k : ℕ)
    (hysucc : y (k + 1) = prox (w k))
    (hinc : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)))
    (hnorm : (1 + γ * h) • w k =
      y k + (h * β * γ) • grad (x k) - h • grad (z k)) :
    ‖y (k + 1)‖ ^ 2 - inner ℝ (y k) (y (k + 1)) +
      γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) +
      h * r * ‖y (k + 1)‖ + h * inner ℝ (grad (z k)) (y (k + 1)) ≤ 0 := by
  rcases hdf with ⟨hconv, _, hphi0, _, hfriction⟩
  have hvar := ipahdd_c2_prox_variational φ prox (h / (1 + γ * h))
    hlam hconv hprox (w k) 0
  rw [← hysucc, hphi0] at hvar
  have hvar' := mul_le_mul_of_nonneg_left hvar hden.le
  have hscale : (1 + γ * h) * (h / (1 + γ * h)) = h := by
    field_simp [hden.ne']
  have hinner : (1 + γ * h) * inner ℝ (w k) (y (k + 1)) =
      inner ℝ (y k + (h * β * γ) • grad (x k) - h • grad (z k))
        (y (k + 1)) := by
    rw [← real_inner_smul_left, hnorm]
  have hh : 0 < h := by
    rcases div_pos_iff.mp hlam with hpos | hneg
    · exact hpos.1
    · linarith [hden, hneg.2]
  have hphi : h * r * ‖y (k + 1)‖ ≤ h * φ (y (k + 1)) := by
    simpa [mul_assoc] using
      (mul_le_mul_of_nonneg_left (hfriction (y (k + 1))) hh.le)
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
  rw [hinc, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left]
  rw [real_inner_self_eq_norm_sq]
  nlinarith [hvarcore]

/-- The polarization identity used for the C2 energy balance. -/
private theorem ipahdd_c2_gamma_inner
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
      _ = ‖y (k + 1)‖ ^ 2 - 2 * β * inner ℝ (y (k + 1)) (grad (x k)) +
            β ^ 2 * ‖grad (x k)‖ ^ 2 := by
            rw [mul_pow, sq_abs]
            ring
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

private theorem ipahdd_c2_summable_of_step
    (E q : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (hq : ∀ k, 0 ≤ q k)
    (hstep : ∀ k, q k ≤ E k - E (k + 1)) : Summable q := by
  apply summable_of_sum_range_le hq
  intro n
  calc
    ∑ k ∈ Finset.range n, q k ≤ ∑ k ∈ Finset.range n, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = E 0 - E n := by rw [Finset.sum_range_sub']
    _ ≤ E 0 := sub_le_self _ (hE n)

private theorem ipahdd_c2_tendsto_zero_of_summable_norm_sq
    {H : Type*} [NormedAddCommGroup H] (u : ℕ → H)
    (hsq : Summable (fun k => ‖u k‖ ^ 2)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hsq0 : Filter.Tendsto (fun k => ‖u k‖ ^ 2) Filter.atTop (nhds 0) :=
    hsq.tendsto_atTop_zero
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
      (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hsqrt

set_option maxHeartbeats 600000 in
/-- Theorem 5.1: For IPAHDD-C2, after finitely many steps the iteration reduces to the
    steepest-descent recurrence, and `Σ‖∇f(x_k)‖² < +∞`, `Σ‖x_{k+1} - x_k‖² < +∞`.

    Hypotheses:
    - `f` has `L`-Lipschitz gradient and is bounded below,
    - `φ` satisfies the dry friction property `(DF)_r` for some `r > 0`,
    - positive parameters satisfy `γ > max{2hL, L/2}` and
      `β < min{(γ + γ²h - 2Lh)/(Lh), (2 + (2γ - L)h)/(γ²h + γ)}`,
    - `(x_k)` is generated by (IPAHDD-C2). -/
theorem thm_7 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x z w : ℕ → H) (f φ : H → ℝ) (grad prox : H → H)
    (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ γ > max (2 * h * L) (L / 2) ∧
      β < min ((γ + γ ^ 2 * h - 2 * L * h) / (L * h))
        ((2 + (2 * γ - L) * h) / (γ ^ 2 * h + γ)))
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (hgen : (k : ℕ) → 1 ≤ k →
      z k = x k + (1 + γ * h)⁻¹ • (x k - x (k - 1)) ∧
      w k = h⁻¹ • (z k - x k) + (β / (1 + γ * h)) • grad (x (k - 1)) +
        (h * β * γ / (1 + γ * h)) • grad (x k) - (h / (1 + γ * h)) • grad (z k) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox (w k)) :
    (∃ k₀ : ℕ, ∀ k, k₀ ≤ k → h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = 0) ∧
    (Summable fun k => ‖grad (x (k + 1))‖ ^ 2) ∧
    (Summable fun k => ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
  rcases hparams with ⟨hh, hγ, hβ, hγbound, hβbound⟩
  have hLpos : 0 < L := by
    by_contra hL
    have hLnonpos : L ≤ 0 := le_of_not_gt hL
    have hLh_nonpos : L * h ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hLnonpos hh.le
    have hγsqh : 0 < γ ^ 2 * h :=
      mul_pos (sq_pos_of_pos hγ) hh
    have hnum : 0 < γ + γ ^ 2 * h - 2 * L * h := by
      nlinarith
    have hquot_nonpos :
        (γ + γ ^ 2 * h - 2 * L * h) / (L * h) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos hnum.le hLh_nonpos
    have hβquot : β < (γ + γ ^ 2 * h - 2 * L * h) / (L * h) :=
      lt_of_lt_of_le hβbound (min_le_left _ _)
    linarith
  have hden : 0 < 1 + γ * h := by
    nlinarith [mul_pos hγ hh]
  have hlam : 0 < h / (1 + γ * h) := div_pos hh hden
  have hres (k : ℕ) (hk : 1 ≤ k) :
      h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = prox (w k) :=
    ipahdd_c2_residual_eq_prox x w grad prox h β hh.ne' (hgen k hk).2.2
  have hthreshold : ∀ u, ‖u‖ ≤ (h / (1 + γ * h)) * r → prox u = 0 :=
    (lem_1 r (h / (1 + γ * h)) φ prox hdf hlam hprox).2
  let y : ℕ → H := fun k =>
    h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1))
  have hy : ∀ k, y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) := by
    intro k
    rfl
  have hysucc (k : ℕ) (hk : 1 ≤ k) : y (k + 1) = prox (w k) :=
    ipahdd_c2_y_succ x w y grad prox h β hy k (hres k hk)
  have hinc : ∀ k, x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)) := by
    intro k
    exact ipahdd_c2_increment x y grad h β hh.ne' hy k
  have hnorm (k : ℕ) (hk : 1 ≤ k) : (1 + γ * h) • w k =
      y k + (h * β * γ) • grad (x k) - h • grad (z k) :=
    ipahdd_c2_w_normalized x z w y grad h γ β hh.ne' hden.ne'
      hy k ⟨(hgen k hk).1, (hgen k hk).2.1⟩
  have hbalance (k : ℕ) (hk : 1 ≤ k) :
      ‖y (k + 1)‖ ^ 2 - inner ℝ (y k) (y (k + 1)) +
      γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) +
      h * r * ‖y (k + 1)‖ + h * inner ℝ (grad (z k)) (y (k + 1)) ≤ 0 :=
    ipahdd_c2_balance x z w y φ grad prox h γ β r hdf hlam hden
      hprox k (hysucc k hk) (hinc k) (hnorm k hk)
  have hgamma : ∀ k,
      γ * inner ℝ (x (k + 1) - x k) (y (k + 1)) =
        γ * h / 2 * ‖y (k + 1)‖ ^ 2 +
          γ / (2 * h) * ‖x (k + 1) - x k‖ ^ 2 -
            γ * h * β ^ 2 / 2 * ‖grad (x k)‖ ^ 2 := by
    intro k
    exact ipahdd_c2_gamma_inner x y grad h γ β hh.ne' hinc k
  have hzsub (n : ℕ) :
      z (n + 1) - x (n + 1) =
        (1 + γ * h)⁻¹ • (x (n + 1) - x n) := by
    rw [(hgen (n + 1) (Nat.succ_pos n)).1]
    abel
  have hdisp_norm (n : ℕ) :
      ‖z (n + 1) - x (n + 1)‖ =
        (h / (1 + γ * h)) * ‖y (n + 1) - β • grad (x n)‖ := by
    rw [hzsub n, hinc n, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have habs_h : |h| = h := abs_of_pos hh
    have habs_den : |1 + γ * h| = 1 + γ * h := abs_of_pos hden
    have habs_dinv : |(1 + γ * h)⁻¹| = (1 + γ * h)⁻¹ := by
      rw [abs_inv, habs_den]
    rw [habs_h, habs_dinv]
    field_simp [hden.ne'] <;> ring
  have hgrad_diff (n : Nat) :
      ‖grad (z (n + 1)) - grad (x (n + 1))‖ ≤
        L * (h / (1 + γ * h)) * ‖y (n + 1) - β • grad (x n)‖ := by
    calc
      ‖grad (z (n + 1)) - grad (x (n + 1))‖ ≤
          L * ‖z (n + 1) - x (n + 1)‖ := by
            simpa [dist_eq_norm] using (hL.2.2 (z (n + 1)) (x (n + 1)))
      _ = _ := by rw [hdisp_norm n]; ring
  have hyoung (n : Nat) := ipahdd_c2_lipschitz_young
    (grad (z (n + 1)) - grad (x (n + 1))) (y (n + 1)) (grad (x n))
    (y (n + 2)) L h β (1 + γ * h) hLpos.le hh.le hβ.le hden (hgrad_diff n)
  have hgradz (n : Nat) :
      -(h ^ 2 * L / (1 + γ * h)) * ‖y (n + 1)‖ * ‖y (n + 2)‖ -
          (h ^ 2 * L * β / (2 * (1 + γ * h))) *
            (‖grad (x n)‖ ^ 2 + ‖y (n + 2)‖ ^ 2) +
          β * h * ‖grad (x (n + 1))‖ ^ 2 +
          f (x (n + 2)) - f (x (n + 1)) -
            L / 2 * ‖x (n + 2) - x (n + 1)‖ ^ 2 ≤
        h * inner ℝ (grad (z (n + 1))) (y (n + 2)) := by
    have hlip_norm : ∀ u v : H, ‖grad u - grad v‖ ≤ L * ‖u - v‖ := by
      intro u v
      simpa [dist_eq_norm] using hL.2.2 u v
    have hdescent := ipahdd_c2_descent_lemma f grad L hL.1 hL.2.1 hlip_norm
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
  -- Lyapunov assembly: combine the balance inequality at step k+1 with the
  -- shifted descent estimate, absorb the Young cross terms through the
  -- parameter bounds, telescope via the shifted energy, then conclude
  -- summability and finite activation through the dry-friction threshold.
  let E : ℕ → ℝ := fun k => ‖y k‖ ^ 2 / 2 + f (x k)
  let c1 : ℝ := γ * h / 2 - h ^ 2 * L / (2 * (1 + γ * h)) -
    h ^ 2 * L * β / (2 * (1 + γ * h))
  let c2 : ℝ := γ / (2 * h) - L / 2
  let c3 : ℝ := β * h - γ * h * β ^ 2 / 2
  let ρ1 : ℝ := h ^ 2 * L / (2 * (1 + γ * h))
  let ρ2 : ℝ := h ^ 2 * L * β / (2 * (1 + γ * h))
  have hc1 : ρ1 < c1 := by
    dsimp [ρ1, c1]
    have hLH : 0 < L * h := mul_pos hLpos hh
    have hβ1 : β * (L * h) < γ + γ ^ 2 * h - 2 * L * h :=
      (lt_div_iff₀ hLH).mp (lt_of_lt_of_le hβbound (min_le_left _ _))
    have hnum : 0 < γ * h * (1 + γ * h) - h ^ 2 * L * (β + 2) := by
      nlinarith [hβ1, hh]
    have hpos : 0 < γ * h / 2 - h ^ 2 * L / (2 * (1 + γ * h)) -
        h ^ 2 * L * β / (2 * (1 + γ * h)) -
          h ^ 2 * L / (2 * (1 + γ * h)) := by
      rw [show γ * h / 2 - h ^ 2 * L / (2 * (1 + γ * h)) -
            h ^ 2 * L * β / (2 * (1 + γ * h)) -
              h ^ 2 * L / (2 * (1 + γ * h)) =
          (γ * h * (1 + γ * h) - h ^ 2 * L * (β + 2)) / (2 * (1 + γ * h)) by
        field_simp [hden.ne'] <;> ring]
      exact div_pos hnum (by positivity)
    linarith
  have hc2 : 0 < c2 := by
    dsimp [c2]
    have hγL : 2 * h * L < γ :=
      lt_of_le_of_lt (le_max_left (2 * h * L) (L / 2)) hγbound
    have hγh : L * h < γ := by nlinarith [hγL, hh, hLpos]
    rw [show γ / (2 * h) - L / 2 = (γ - L * h) / (2 * h) by
      field_simp [hh.ne'] <;> ring]
    exact div_pos (sub_pos.mpr hγh) (by positivity)
  have hc3 : ρ2 < c3 := by
    dsimp [ρ2, c3]
    have hden2 : 0 < γ ^ 2 * h + γ := by positivity
    have hβ2 : β * (γ ^ 2 * h + γ) < 2 + (2 * γ - L) * h :=
      (lt_div_iff₀ hden2).mp (lt_of_lt_of_le hβbound (min_le_right _ _))
    have hnum2 : 0 < 2 * (1 + γ * h) - γ * β * (1 + γ * h) - h * L := by
      nlinarith [hβ2]
    have hpos : 0 < β * h - γ * h * β ^ 2 / 2 -
        h ^ 2 * L * β / (2 * (1 + γ * h)) := by
      rw [show β * h - γ * h * β ^ 2 / 2 - h ^ 2 * L * β / (2 * (1 + γ * h)) =
          β * h * (2 * (1 + γ * h) - γ * β * (1 + γ * h) - h * L) /
            (2 * (1 + γ * h)) by
        field_simp [hden.ne'] <;> ring]
      exact div_pos (mul_pos (mul_pos hβ hh) hnum2) (by positivity)
    linarith
  let a : ℝ := (c1 + ρ1) / 2
  let b : ℝ := (c3 + ρ2) / 2
  have hapos : 0 < a := by
    dsimp [a]
    have hρ1pos : 0 < ρ1 := by
      dsimp [ρ1]
      positivity
    nlinarith [hc1, hρ1pos]
  have hbpos : 0 < b := by
    dsimp [b]
    have hρ2pos : 0 < ρ2 := by
      dsimp [ρ2]
      positivity
    nlinarith [hc3, hρ2pos]
  have hρ1a : ρ1 < a := by
    dsimp [a]
    nlinarith [hc1]
  have ha1 : a < c1 := by
    dsimp [a]
    nlinarith [hc1]
  have hρ2b : ρ2 < b := by
    dsimp [b]
    nlinarith [hc3]
  have hb1 : b < c3 := by
    dsimp [b]
    nlinarith [hc3]
  let W : ℕ → ℝ := fun k => E k + a * ‖y k‖ ^ 2 + b * ‖grad (x (k - 1))‖ ^ 2
  have hmain : ∀ k,
      E (k + 2) - E (k + 1) ≤
        -c1 * ‖y (k + 2)‖ ^ 2 - h * r * ‖y (k + 2)‖ -
          c2 * ‖x (k + 2) - x (k + 1)‖ ^ 2 -
            c3 * ‖grad (x (k + 1))‖ ^ 2 +
              ρ1 * ‖y (k + 1)‖ ^ 2 + ρ2 * ‖grad (x k)‖ ^ 2 := by
    intro k
    have hb := hbalance (k + 1) (Nat.succ_pos k)
    have hg := hgamma (k + 1)
    rw [hg] at hb
    have hz' : -(h ^ 2 * L / (2 * (1 + γ * h))) *
          (‖y (k + 1)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) -
            (h ^ 2 * L * β / (2 * (1 + γ * h))) *
              (‖grad (x k)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) +
          β * h * ‖grad (x (k + 1))‖ ^ 2 + f (x (k + 2)) - f (x (k + 1)) -
            L / 2 * ‖x (k + 2) - x (k + 1)‖ ^ 2 ≤
        h * inner ℝ (grad (z (k + 1))) (y (k + 2)) := by
      have hz := hgradz k
      have hyyoung : -(h ^ 2 * L / (1 + γ * h)) * ‖y (k + 1)‖ * ‖y (k + 2)‖ ≥
          -(h ^ 2 * L / (2 * (1 + γ * h))) * (‖y (k + 1)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) := by
        have hyy : ‖y (k + 1)‖ * ‖y (k + 2)‖ ≤
            (‖y (k + 1)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖y (k + 1)‖ - ‖y (k + 2)‖)]
        have hP : 0 ≤ h ^ 2 * L / (1 + γ * h) := by positivity
        have hmult : (h ^ 2 * L / (1 + γ * h)) * (‖y (k + 1)‖ * ‖y (k + 2)‖) ≤
            (h ^ 2 * L / (1 + γ * h)) * ((‖y (k + 1)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hyy hP
        have hrewrite : -(h ^ 2 * L / (2 * (1 + γ * h))) *
              (‖y (k + 1)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) =
            -((h ^ 2 * L / (1 + γ * h)) * ((‖y (k + 1)‖ ^ 2 + ‖y (k + 2)‖ ^ 2) / 2)) := by
          field_simp [hden.ne']
        rw [hrewrite]
        nlinarith [hmult]
      linarith [hz, hyyoung]
    have hpol : ‖y (k + 2)‖ ^ 2 - inner ℝ (y (k + 1)) (y (k + 2)) =
        ‖y (k + 2)‖ ^ 2 / 2 - ‖y (k + 1)‖ ^ 2 / 2 +
          ‖y (k + 2) - y (k + 1)‖ ^ 2 / 2 := by
      have hsq := norm_sub_sq_real (y (k + 2)) (y (k + 1))
      rw [real_inner_comm] at hsq
      nlinarith
    dsimp [E, c1, c2, c3, ρ1, ρ2]
    nlinarith [hb, hz', hpol, sq_nonneg (‖y (k + 2) - y (k + 1)‖)]
  have hWstep : ∀ j, (c1 - a) * ‖y (j + 2)‖ ^ 2 + h * r * ‖y (j + 2)‖ +
        c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 +
          (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 ≤ W (j + 1) - W (j + 2) := by
    intro j
    have hmain' := hmain j
    dsimp [E] at hmain'
    dsimp [W, E]
    nlinarith [hmain', hρ1a, hρ2b, sq_nonneg (‖y (j + 1)‖),
      sq_nonneg (‖grad (x j)‖)]
  rcases hbdd with ⟨m, hm⟩
  have hW_nonneg : ∀ k, 0 ≤ W k - m := by
    intro k
    dsimp [W, E]
    have hmbk : m ≤ f (x k) := hm ⟨x k, rfl⟩
    have h1 : 0 ≤ ‖y k‖ ^ 2 / 2 + f (x k) - m := by
      linarith [hmbk, sq_nonneg (‖y k‖)]
    have h2 : 0 ≤ a * ‖y k‖ ^ 2 := by
      nlinarith [hapos, sq_nonneg (‖y k‖)]
    have h3 : 0 ≤ b * ‖grad (x (k - 1))‖ ^ 2 := by
      nlinarith [hbpos, sq_nonneg (‖grad (x (k - 1))‖)]
    linarith
  have hsum_y_sq : Summable (fun j => ‖y (j + 2)‖ ^ 2) := by
    have hq : Summable (fun j => (c1 - a) * ‖y (j + 2)‖ ^ 2) := by
      apply ipahdd_c2_summable_of_step (fun j => W (j + 1) - m)
        (fun j => (c1 - a) * ‖y (j + 2)‖ ^ 2)
      · intro j
        exact hW_nonneg (j + 1)
      · intro j
        have hc : 0 < c1 - a := sub_pos.mpr ha1
        exact mul_nonneg hc.le (sq_nonneg (‖y (j + 2)‖))
      · intro j
        have hstep := hWstep j
        have hA : 0 ≤ (c1 - a) * ‖y (j + 2)‖ ^ 2 := by
          have hc : 0 < c1 - a := sub_pos.mpr ha1
          exact mul_nonneg hc.le (sq_nonneg (‖y (j + 2)‖))
        have hB : 0 ≤ h * r * ‖y (j + 2)‖ := by
          exact mul_nonneg (mul_pos hh hr).le (norm_nonneg (y (j + 2)))
        have hC : 0 ≤ c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 := by
          exact mul_nonneg hc2.le (sq_nonneg (‖x (j + 2) - x (j + 1)‖))
        have hD : 0 ≤ (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 := by
          have hc : 0 < c3 - b := sub_pos.mpr hb1
          exact mul_nonneg hc.le (sq_nonneg (‖grad (x (j + 1))‖))
        calc
          (c1 - a) * ‖y (j + 2)‖ ^ 2 ≤
              (c1 - a) * ‖y (j + 2)‖ ^ 2 + h * r * ‖y (j + 2)‖ +
                c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 +
                  (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 := by
                    linarith [hA, hB, hC, hD]
          _ ≤ W (j + 1) - W (j + 2) := hstep
          _ = (W (j + 1) - m) - (W (j + 2) - m) := by abel
    have hc : (c1 - a) ≠ 0 := ne_of_gt (sub_pos.mpr ha1)
    have hqdiv := hq.div_const (c1 - a)
    have hcancel : ∀ i, (c1 - a) * ‖y (i + 2)‖ ^ 2 / (c1 - a) = ‖y (i + 2)‖ ^ 2 := by
      intro i
      field_simp [hc]
    simpa [hcancel] using hqdiv
  have hsum_grad : Summable (fun j => ‖grad (x (j + 1))‖ ^ 2) := by
    have hq : Summable (fun j => (c3 - b) * ‖grad (x (j + 1))‖ ^ 2) := by
      apply ipahdd_c2_summable_of_step (fun j => W (j + 1) - m)
        (fun j => (c3 - b) * ‖grad (x (j + 1))‖ ^ 2)
      · intro j
        exact hW_nonneg (j + 1)
      · intro j
        have hc : 0 < c3 - b := sub_pos.mpr hb1
        exact mul_nonneg hc.le (sq_nonneg (‖grad (x (j + 1))‖))
      · intro j
        have hstep := hWstep j
        have hA : 0 ≤ (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 := by
          have hc : 0 < c3 - b := sub_pos.mpr hb1
          exact mul_nonneg hc.le (sq_nonneg (‖grad (x (j + 1))‖))
        have hB : 0 ≤ h * r * ‖y (j + 2)‖ := by
          exact mul_nonneg (mul_pos hh hr).le (norm_nonneg (y (j + 2)))
        have hC : 0 ≤ c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 := by
          exact mul_nonneg hc2.le (sq_nonneg (‖x (j + 2) - x (j + 1)‖))
        have hD : 0 ≤ (c1 - a) * ‖y (j + 2)‖ ^ 2 := by
          have hc : 0 < c1 - a := sub_pos.mpr ha1
          exact mul_nonneg hc.le (sq_nonneg (‖y (j + 2)‖))
        calc
          (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 ≤
              (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 + h * r * ‖y (j + 2)‖ +
                c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 +
                  (c1 - a) * ‖y (j + 2)‖ ^ 2 := by
                    linarith [hA, hB, hC, hD]
          _ ≤ W (j + 1) - W (j + 2) := by linarith [hstep]
          _ = (W (j + 1) - m) - (W (j + 2) - m) := by abel
    have hc : (c3 - b) ≠ 0 := ne_of_gt (sub_pos.mpr hb1)
    have hqdiv := hq.div_const (c3 - b)
    have hcancel : ∀ i, (c3 - b) * ‖grad (x (i + 1))‖ ^ 2 / (c3 - b) =
        ‖grad (x (i + 1))‖ ^ 2 := by
      intro i
      field_simp [hc]
    simpa [hcancel] using hqdiv
  have hsum_xinc : Summable (fun j => ‖x (j + 2) - x (j + 1)‖ ^ 2) := by
    have hq : Summable (fun j => c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2) := by
      apply ipahdd_c2_summable_of_step (fun j => W (j + 1) - m)
        (fun j => c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2)
      · intro j
        exact hW_nonneg (j + 1)
      · intro j
        exact mul_nonneg hc2.le (sq_nonneg (‖x (j + 2) - x (j + 1)‖))
      · intro j
        have hstep := hWstep j
        have hA : 0 ≤ c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 := by
          exact mul_nonneg hc2.le (sq_nonneg (‖x (j + 2) - x (j + 1)‖))
        have hB : 0 ≤ h * r * ‖y (j + 2)‖ := by
          exact mul_nonneg (mul_pos hh hr).le (norm_nonneg (y (j + 2)))
        have hC : 0 ≤ (c1 - a) * ‖y (j + 2)‖ ^ 2 := by
          have hc : 0 < c1 - a := sub_pos.mpr ha1
          exact mul_nonneg hc.le (sq_nonneg (‖y (j + 2)‖))
        have hD : 0 ≤ (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 := by
          have hc : 0 < c3 - b := sub_pos.mpr hb1
          exact mul_nonneg hc.le (sq_nonneg (‖grad (x (j + 1))‖))
        calc
          c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 ≤
              c2 * ‖x (j + 2) - x (j + 1)‖ ^ 2 + h * r * ‖y (j + 2)‖ +
                (c1 - a) * ‖y (j + 2)‖ ^ 2 +
                  (c3 - b) * ‖grad (x (j + 1))‖ ^ 2 := by
                    linarith [hA, hB, hC, hD]
          _ ≤ W (j + 1) - W (j + 2) := by linarith [hstep]
          _ = (W (j + 1) - m) - (W (j + 2) - m) := by abel
    have hc : c2 ≠ 0 := ne_of_gt hc2
    have hqdiv := hq.div_const c2
    have hcancel : ∀ i, c2 * ‖x (i + 2) - x (i + 1)‖ ^ 2 / c2 =
        ‖x (i + 2) - x (i + 1)‖ ^ 2 := by
      intro i
      field_simp [hc]
    simpa [hcancel] using hqdiv
  have hsq_grad : Summable (fun k => ‖grad (x k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_grad
  have hsq_xinc : Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_xinc
  have hy0 : Filter.Tendsto (fun k => y (k + 2)) Filter.atTop (nhds 0) :=
    ipahdd_c2_tendsto_zero_of_summable_norm_sq (fun k => y (k + 2)) hsum_y_sq
  have hy1 : Filter.Tendsto (fun k => y (k + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mp hy0
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) :=
    ipahdd_c2_tendsto_zero_of_summable_norm_sq (fun k => grad (x k)) hsq_grad
  have hinc0 : Filter.Tendsto (fun k => x (k + 1) - x k) Filter.atTop
      (nhds 0) :=
    ipahdd_c2_tendsto_zero_of_summable_norm_sq (fun k => x (k + 1) - x k)
      hsq_xinc
  have hzxn0 : Filter.Tendsto (fun k => ‖z k - x k‖) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun k => (1 + γ * h)⁻¹ • (x (k + 1) - x k))
        Filter.atTop (nhds 0) := by
      simpa using hinc0.const_smul (1 + γ * h)⁻¹
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp (by
      simpa only [hzsub] using (tendsto_zero_iff_norm_tendsto_zero.mp ht))
  have hgradz0 : Filter.Tendsto (fun k => grad (z k)) Filter.atTop (nhds 0) := by
    have hlip : ∀ k, ‖grad (z k) - grad (x k)‖ ≤ L * ‖z k - x k‖ := by
      intro k
      simpa [dist_eq_norm] using (hL.2.2 (z k) (x k))
    have hLmul : Filter.Tendsto (fun k => L * ‖z k - x k‖) Filter.atTop
        (nhds 0) := by
      simpa using hzxn0.const_mul L
    have hdiff0 : Filter.Tendsto (fun k => grad (z k) - grad (x k))
        Filter.atTop (nhds 0) :=
      squeeze_zero_norm hlip hLmul
    simpa using hdiff0.add hgrad0
  have hwscaled0 : Filter.Tendsto (fun k => (1 + γ * h) • w k) Filter.atTop
      (nhds 0) := by
    have hgrad1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hgrad0
    have hgradz1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hgradz0
    have hnorm_succ (k : ℕ) := hnorm (k + 1) (Nat.succ_pos k)
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp (by
      simpa [hnorm_succ] using
        (hy1.add (hgrad1.const_smul (h * β * γ))).sub (hgradz1.const_smul h))
  have hw0 : Filter.Tendsto (fun k => w k) Filter.atTop (nhds 0) := by
    have hscaled : Filter.Tendsto
        (fun k => (1 + γ * h)⁻¹ • ((1 + γ * h) • w k)) Filter.atTop (nhds 0) := by
      simpa using hwscaled0.const_smul (1 + γ * h)⁻¹
    simpa [smul_smul, inv_mul_cancel₀ hden.ne'] using hscaled
  have hw0' : Filter.Tendsto (fun k => ‖w k‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hw0
  have hthreshold_eventual : ∃ k0 : ℕ, ∀ k, k0 ≤ k → prox (w k) = 0 := by
    have hdelta : 0 < (h / (1 + γ * h)) * r := mul_pos hlam hr
    rcases (Metric.tendsto_atTop.mp hw0') ((h / (1 + γ * h)) * r) hdelta with
      ⟨k0, hk0⟩
    refine ⟨k0, ?_⟩
    intro k hk
    exact hthreshold (w k) (le_of_lt (by
      simpa [dist_eq_norm, abs_of_nonneg (norm_nonneg (w k))] using hk0 k hk))
  rcases hthreshold_eventual with ⟨k0, hk0⟩
  refine ⟨⟨k0 + 1, ?_⟩, hsum_grad, hsum_xinc⟩
  intro k hk
  have hres0 := hres k (by omega)
  rw [hk0 k (by omega)] at hres0
  exact hres0
