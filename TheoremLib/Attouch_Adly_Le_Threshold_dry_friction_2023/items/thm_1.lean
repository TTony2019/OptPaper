import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.lem_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2

set_option maxHeartbeats 600000

private lemma ipahdd_c1_y_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (grad prox : H → H) (h γ β : ℝ) (hh : 0 < h)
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
  have hinv_bh : h⁻¹ * (β * h) = β := by
    field_simp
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
    have hcomm : h * β = β * h := mul_comm h β
    rw [hcomm]
    abel

private theorem smooth_descent_upper {H : Type*} [NormedAddCommGroup H]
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

private lemma prox_inner_add_phi_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi : H → ℝ) (prox : H → H) (lam : ℝ) (hlam : 0 < lam)
    (hconv : ConvexOn ℝ Set.univ phi) (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨lam, hlam⟩ : ERealFunction.PosReal) • phi.toEReal) x (prox x)) (z w : H) :
    inner ℝ (w - prox z) (z - prox z) + lam * phi (prox z) ≤ lam * phi w := by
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
  let u : H := (1 - alpha) • prox z + alpha • w
  have hphi_u : phi u ≤ (1 - alpha) * phi (prox z) + alpha * phi w := by
    simpa [u, add_comm, add_left_comm, add_assoc] using
      hconv.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr halpha_one.le)
        halpha.le (by ring)
  have hstep :
      lam * phi (prox z) + ‖z - prox z‖ ^ 2 / 2 ≤
        (lam * ((1 - alpha) * phi (prox z) + alpha * phi w)) + ‖z - u‖ ^ 2 / 2 :=
    le_trans (def_2_of_isProxPoint hprox z u) (add_le_add (mul_le_mul_of_nonneg_left hphi_u hlam.le) le_rfl)
  have hnorm : ‖z - u‖ ^ 2 = ‖z - prox z‖ ^ 2
      - 2 * alpha * inner ℝ (w - prox z) (z - prox z)
      + alpha ^ 2 * ‖w - prox z‖ ^ 2 := by
    have hu : z - u = (z - prox z) - alpha • (w - prox z) := by
      dsimp [u]
      module
    rw [hu]
    simpa [sub_smul,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg halpha.le, pow_two, mul_assoc, mul_left_comm, mul_comm,
      real_inner_comm] using
      (norm_sub_sq_real (z - prox z) (alpha • (w - prox z)))
  have hscaled :
      alpha * (inner ℝ (w - prox z) (z - prox z) + lam * phi (prox z)) ≤
        alpha * (lam * phi w + (alpha / 2) * ‖w - prox z‖ ^ 2) := by
    nlinarith [hstep, hnorm]
  have hbound :
      inner ℝ (w - prox z) (z - prox z) + lam * phi (prox z) ≤
        lam * phi w + (alpha / 2) * ‖w - prox z‖ ^ 2 := by
    exact le_of_mul_le_mul_left hscaled halpha
  nlinarith

private lemma ipahdd_c1_discrete_balance {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (phi : H → ℝ) (grad prox : H → H)
    (h gamma beta : ℝ) (hdf : DryFriction (0 : ℝ) phi) (hh : 0 < h)
    (hg : 0 < gamma) (hlam : 0 < h / (1 + gamma * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + gamma * h), hlam⟩ : ERealFunction.PosReal) • phi.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + beta • grad (x (k - 1)) ∧
      x (k + 1) = x k - (beta * h) • grad (x k) + h • prox
        ((1 + gamma * h)⁻¹ • y k + (((gamma * beta - 1) * h) / (1 + gamma * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
        (gamma / h) * ‖x (k + 1) - x k‖ ^ 2 +
        (gamma * beta + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        h * phi (y (k + 1)) + beta * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
  rcases hdf with ⟨hconv, _, hphi0, _, _⟩
  rcases ipahdd_c1_y_succ x y grad prox h gamma beta hh hgen k hk with ⟨hy, hd⟩
  let z := (1 + gamma * h)⁻¹ • y k +
    (((gamma * beta - 1) * h) / (1 + gamma * h)) • grad (x k)
  have ha : 0 < 1 + gamma * h := by nlinarith [mul_pos hg hh]
  have ha0 : 1 + gamma * h ≠ 0 := ne_of_gt ha
  have hvar := prox_inner_add_phi_le phi prox (h / (1 + gamma * h)) hlam hconv hprox z 0
  rw [← hy, hphi0] at hvar
  have haz : (1 + gamma * h) • z =
      y k + ((gamma * beta - 1) * h) • grad (x k) := by
    dsimp [z]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    congr 1
    field_simp [ha0]
  have hvar' := mul_le_mul_of_nonneg_left hvar ha.le
  have ham : (1 + gamma * h) * (h / (1 + gamma * h)) = h := by
    field_simp [ha0]
  have hinner : (1 + gamma * h) * inner ℝ z (y (k + 1)) =
      inner ℝ (y k + ((gamma * beta - 1) * h) • grad (x k)) (y (k + 1)) := by
    rw [← real_inner_smul_left, haz]
  have hprox_core : h * phi (y (k + 1)) + (1 + gamma * h) * ‖y (k + 1)‖ ^ 2 ≤
      inner ℝ (y k + ((gamma * beta - 1) * h) • grad (x k)) (y (k + 1)) := by
    simp only [zero_sub, inner_sub_right, inner_neg_left,
      real_inner_self_eq_norm_sq] at hvar'
    rw [real_inner_comm] at hvar'
    ring_nf at hvar'
    simp only [Nat.add_comm] at hvar'
    have hcoef : gamma * h ^ 2 * (1 + gamma * h)⁻¹ + h * (1 + gamma * h)⁻¹ = h := by
      field_simp [ha0]
      ring
    have hvar'' :
        -(1 + gamma * h) * inner ℝ z (y (k + 1)) +
          (1 + gamma * h) * ‖y (k + 1)‖ ^ 2 + h * phi (y (k + 1)) ≤ 0 := by
      calc
        -(1 + gamma * h) * inner ℝ z (y (k + 1)) +
            (1 + gamma * h) * ‖y (k + 1)‖ ^ 2 + h * phi (y (k + 1)) =
            -(gamma * h * inner ℝ z (y (k + 1))) + gamma * h * ‖y (k + 1)‖ ^ 2 +
              (gamma * h ^ 2 * (1 + gamma * h)⁻¹ + h * (1 + gamma * h)⁻¹) *
                phi (y (k + 1)) - inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by
              rw [hcoef]
              ring
        _ =
            -(gamma * h * inner ℝ z (y (k + 1))) + gamma * h * ‖y (k + 1)‖ ^ 2 +
              gamma * h ^ 2 * (1 + gamma * h)⁻¹ * phi (y (k + 1)) +
                h * (1 + gamma * h)⁻¹ * phi (y (k + 1)) -
                  inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by
              ring
        _ ≤ 0 := hvar'
    nlinarith [hvar'', hinner]
  have hh0 : h ≠ 0 := ne_of_gt hh
  rw [hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hnorm : ‖y (k + 1) - beta • grad (x k)‖ ^ 2 =
      ‖y (k + 1)‖ ^ 2 - 2 * inner ℝ (y (k + 1)) (beta • grad (x k)) +
        ‖beta • grad (x k)‖ ^ 2 := norm_sub_sq_real _ _
  have hsq : (h * ‖y (k + 1) - beta • grad (x k)‖) ^ 2 =
      h ^ 2 * ‖y (k + 1) - beta • grad (x k)‖ ^ 2 := by ring
  rw [hsq, hnorm, real_inner_smul_left, inner_sub_left, real_inner_smul_right]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hbnorm : ‖beta • grad (x k)‖ ^ 2 = beta ^ 2 * ‖grad (x k)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|beta| * ‖grad (x k)‖) ^ 2 = |beta| ^ 2 * ‖grad (x k)‖ ^ 2 := by ring
      _ = beta ^ 2 * ‖grad (x k)‖ ^ 2 := by rw [sq_abs]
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
  /-
  rcases hdf with ⟨_, _, hphi0, _, _⟩
  rcases ipahdd_c1_y_succ x y grad prox h gamma beta hh hgen k hk with ⟨hy, hd⟩
  let z := (1 + gamma * h)⁻¹ • y k +
    (((gamma * beta - 1) * h) / (1 + gamma * h)) • grad (x k)
  have ha : 0 < 1 + gamma * h := by nlinarith [mul_pos hg hh]
  have ha0 : 1 + gamma * h ≠ 0 := ne_of_gt ha
  have hprox0 := def_2_of_isProxPoint hprox z 0
  rw [← hy, hphi0] at hprox0
  have haz : (1 + gamma * h) • z =
      y k + ((gamma * beta - 1) * h) • grad (x k) := by
    dsimp [z]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    congr 1
    field_simp [ha0]
  have hprox' := mul_le_mul_of_nonneg_left hprox0 ha.le
  have ham : (1 + gamma * h) * (h / (1 + gamma * h)) = h := by
    field_simp [ha0]
  rw [norm_sub_sq_real] at hprox'
  have hinner : (1 + gamma * h) * inner ℝ z (y (k + 1)) =
      inner ℝ (y k + ((gamma * beta - 1) * h) • grad (x k)) (y (k + 1)) := by
    rw [← real_inner_smul_left, haz]
  have hprox_core : h * phi (y (k + 1)) + (1 + gamma * h) / 2 * ‖y (k + 1)‖ ^ 2 ≤
      inner ℝ (y k + ((gamma * beta - 1) * h) • grad (x k)) (y (k + 1)) := by
    simp only [sub_zero, mul_zero, zero_add] at hprox'
    ring_nf at hprox'
    simp [Nat.add_comm] at hprox'
    have hcoef : gamma * h ^ 2 * (1 + gamma * h)⁻¹ + h * (1 + gamma * h)⁻¹ = h := by
      field_simp [ha0]
      ring
    nlinarith [hprox', hinner, hcoef]
  have hh0 : h ≠ 0 := ne_of_gt hh
  rw [hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hnorm : ‖y (k + 1) - beta • grad (x k)‖ ^ 2 =
      ‖y (k + 1)‖ ^ 2 - 2 * inner ℝ (y (k + 1)) (beta • grad (x k)) +
        ‖beta • grad (x k)‖ ^ 2 := norm_sub_sq_real _ _
  have hsq : (h * ‖y (k + 1) - beta • grad (x k)‖) ^ 2 =
      h ^ 2 * ‖y (k + 1) - beta • grad (x k)‖ ^ 2 := by ring
  rw [hsq, hnorm, real_inner_smul_left, inner_sub_left,
    real_inner_smul_right]
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hbnorm : ‖beta • grad (x k)‖ ^ 2 = beta ^ 2 * ‖grad (x k)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      (|beta| * ‖grad (x k)‖) ^ 2 = |beta| ^ 2 * ‖grad (x k)‖ ^ 2 := by ring
      _ = beta ^ 2 * ‖grad (x k)‖ ^ 2 := by rw [sq_abs]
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
  -/

private lemma ipahdd_c1_energy_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (f phi : H → ℝ) (grad prox : H → H)
    (L h gamma beta : ℝ) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction 0 phi) (hh : 0 < h) (hg : 0 < gamma) (hb : 0 < beta)
    (hlam : 0 < h / (1 + gamma * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + gamma * h), hlam⟩ : ERealFunction.PosReal) • phi.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + beta • grad (x (k - 1)) ∧
      x (k + 1) = x k - (beta * h) • grad (x k) + h • prox
        ((1 + gamma * h)⁻¹ • y k +
          (((gamma * beta - 1) * h) / (1 + gamma * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (gamma * beta + 1) * (f (x (k + 1)) - f (x k)) +
      beta * h * ‖grad (x k)‖ ^ 2 +
      (gamma / h - (gamma * beta + 1) * (L / 2)) *
        ‖x (k + 1) - x k‖ ^ 2 + h * phi (y (k + 1)) ≤ 0 := by
  have hbal := ipahdd_c1_discrete_balance x y phi grad prox h gamma beta hdf hh hg hlam hprox hgen k hk
  have hsmooth := smooth_descent_upper f grad L hL (x k) (x (k + 1))
  have hweight : 0 ≤ gamma * beta + 1 := by positivity
  have hfdiff : (gamma * beta + 1) * (f (x (k + 1)) - f (x k)) ≤
      (gamma * beta + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        (gamma * beta + 1) * (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [real_inner_comm]
    nlinarith
  nlinarith

private lemma summable_of_nonnegative_le_successive_difference
    (E a : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (ha : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a k ≤ E k - E (k + 1)) : Summable a := by
  apply summable_of_sum_range_le ha
  intro n
  calc
    ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range n, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = E 0 - E n := by rw [Finset.sum_range_sub']
    _ ≤ E 0 := sub_le_self _ (hE n)

/-- Theorem 2.1: For IPAHDD-C1, the energy-like sequence `(E_k)` is non-increasing and
    `Σ‖∇f(x_k)‖² < +∞`, `Σ‖x_{k+1} - x_k‖² < +∞`, all starting at `k = 1`.

    Hypotheses:
    - `f` has `L`-Lipschitz gradient and is bounded below,
    - `φ` satisfies the dry friction property `(DF)_r` for some `r > 0`,
    - positive parameters `h, γ, β` satisfy `hL ≤ 2γ/(γβ+1)`,
    - `(x_k)` is generated by (IPAHDD-C1). -/
theorem thm_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (f φ : H → ℝ) (grad prox : H → H)
    (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hpos : 0 < h ∧ 0 < γ ∧ 0 < β)
    (hparams : h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    (∀ k : ℕ, ‖y (k + 2)‖ ^ 2 / 2 + (γ * β + 1) * (f (x (k + 2)) - sInf (Set.range f)) ≤
           ‖y (k + 1)‖ ^ 2 / 2 + (γ * β + 1) * (f (x (k + 1)) - sInf (Set.range f))) ∧
    (Summable fun k : ℕ => ‖grad (x (k + 1))‖ ^ 2) ∧
    (Summable fun k : ℕ => ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
  rcases hpos with ⟨hh, hgamma, hbeta⟩
  rcases hdf with ⟨hconv, hcont, hphi0, hphi_nonneg, hfriction⟩
  have hdf0 : DryFriction (0 : ℝ) φ :=
    ⟨hconv, hcont, hphi0, hphi_nonneg, fun xi => by simpa using hphi_nonneg xi⟩
  have hweight_pos : 0 < γ * β + 1 := by positivity
  have hresidual : 0 ≤ γ / h - (γ * β + 1) * (L / 2) := by
    have hh0 : h ≠ 0 := ne_of_gt hh
    have hscaled : h * L * (γ * β + 1) ≤ 2 * γ := by
      calc
        h * L * (γ * β + 1) ≤ (2 * γ / (γ * β + 1)) * (γ * β + 1) := by
          gcongr
        _ = 2 * γ := by field_simp [hweight_pos.ne']
    field_simp [hh0]
    nlinarith
  let xTail : ℕ → H := fun k => x (k + 1)
  let yTail : ℕ → H := fun k => y (k + 1)
  let E : ℕ → ℝ := fun k => ‖yTail k‖ ^ 2 / 2 +
    (γ * β + 1) * (f (xTail k) - sInf (Set.range f))
  have hE : ∀ k, 0 ≤ E k := by
    intro k
    have hinf : sInf (Set.range f) ≤ f (xTail k) :=
      csInf_le hbdd ⟨xTail k, rfl⟩
    exact add_nonneg (by positivity) (mul_nonneg hweight_pos.le (sub_nonneg.mpr hinf))
  have henergy : ∀ k,
      E (k + 1) - E k + β * h * ‖grad (xTail k)‖ ^ 2 +
        (γ / h - (γ * β + 1) * (L / 2)) * ‖xTail (k + 1) - xTail k‖ ^ 2 +
        h * φ (yTail (k + 1)) ≤ 0 := by
    intro k
    have hs := ipahdd_c1_energy_step x y f φ grad prox L h γ β hL hdf0 hh hgamma hbeta
      hlam hprox hgen (k + 1) (by omega)
    change ‖yTail (k + 1)‖ ^ 2 / 2 - ‖yTail k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (xTail (k + 1)) - f (xTail k)) +
      β * h * ‖grad (xTail k)‖ ^ 2 + (γ / h - (γ * β + 1) * (L / 2)) *
        ‖xTail (k + 1) - xTail k‖ ^ 2 + h * φ (yTail (k + 1)) ≤ 0 at hs
    dsimp [E]
    nlinarith
  have hmono : ∀ k, E (k + 1) ≤ E k := by
    intro k
    have hs := henergy k
    have hg0 : 0 ≤ β * h * ‖grad (xTail k)‖ ^ 2 := by positivity
    have hd0 : 0 ≤ (γ / h - (γ * β + 1) * (L / 2)) * ‖xTail (k + 1) - xTail k‖ ^ 2 :=
      mul_nonneg hresidual (sq_nonneg _)
    have hp0 : 0 ≤ h * φ (yTail (k + 1)) := mul_nonneg hh.le (hphi_nonneg _)
    linarith
  have hgrad_step : ∀ k, β * h * ‖grad (xTail k)‖ ^ 2 ≤ E k - E (k + 1) := by
    intro k
    have hs := henergy k
    have hd0 : 0 ≤ (γ / h - (γ * β + 1) * (L / 2)) * ‖xTail (k + 1) - xTail k‖ ^ 2 :=
      mul_nonneg hresidual (sq_nonneg _)
    have hp0 : 0 ≤ h * φ (yTail (k + 1)) := mul_nonneg hh.le (hphi_nonneg _)
    linarith
  have hgrad_weighted : Summable (fun k => β * h * ‖grad (xTail k)‖ ^ 2) :=
    summable_of_nonnegative_le_successive_difference E _ hE
      (fun k => by positivity) hgrad_step
  have hbh : 0 < β * h := mul_pos hbeta hh
  have hgrad : Summable (fun k => ‖grad (xTail k)‖ ^ 2) := by
    have hs := hgrad_weighted.div_const (β * h)
    convert hs using 1
    ext k
    field_simp [hbh.ne']
  refine ⟨?_, hgrad, ?_⟩
  · intro k
    exact hmono k
  · have hphi_step : ∀ k, h * φ (yTail (k + 1)) ≤ E k - E (k + 1) := by
      intro k
      have hs := henergy k
      have hg0 : 0 ≤ β * h * ‖grad (xTail k)‖ ^ 2 := by positivity
      have hd0 : 0 ≤ (γ / h - (γ * β + 1) * (L / 2)) * ‖xTail (k + 1) - xTail k‖ ^ 2 :=
        mul_nonneg hresidual (sq_nonneg _)
      linarith
    have hphi_sum : Summable (fun k => h * φ (yTail (k + 1))) :=
      summable_of_nonnegative_le_successive_difference E _ hE
        (fun k => mul_nonneg hh.le (hphi_nonneg _)) hphi_step
    have hhr : 0 < h * r := mul_pos hh hr
    have hynorm_scaled : Summable (fun k => h * r * ‖yTail (k + 1)‖) :=
      hphi_sum.of_nonneg_of_le (fun k => by positivity) (fun k => by
        calc
          h * r * ‖yTail (k + 1)‖ = h * (r * ‖yTail (k + 1)‖) := by ring
          _ ≤ h * φ (yTail (k + 1)) :=
            mul_le_mul_of_nonneg_left (hfriction (yTail (k + 1))) hh.le)
    have hynorm : Summable (fun k => ‖yTail (k + 1)‖) := by
      have hs := hynorm_scaled.div_const (h * r)
      convert hs using 1
      ext k
      field_simp [hhr.ne']
    have hsmall : ∀ᶠ k : ℕ in Filter.atTop, ‖yTail (k + 1)‖ ≤ 1 := by
      have hlt : ∀ᶠ k : ℕ in Filter.atTop, ‖yTail (k + 1)‖ < 1 := by
        simpa [Real.dist_eq, norm_neg] using
          hynorm.tendsto_atTop_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      exact hlt.mono fun _ hk => hk.le
    rcases (Filter.eventually_atTop.1 hsmall) with ⟨N, hN⟩
    have hynorm_tail : Summable (fun k => ‖yTail (N + k + 1)‖) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (summable_nat_add_iff (f := fun k => ‖yTail (k + 1)‖) N).mpr hynorm
    have hysq_tail : Summable (fun k => ‖yTail (N + k + 1)‖ ^ 2) :=
      hynorm_tail.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => by
        have hk : ‖yTail (N + k + 1)‖ ≤ 1 := hN _ (by omega)
        nlinarith [norm_nonneg (yTail (N + k + 1))])
    have hysq : Summable (fun k => ‖yTail (k + 1)‖ ^ 2) := by
      apply (summable_nat_add_iff (f := fun k => ‖yTail (k + 1)‖ ^ 2) N).mp
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hysq_tail
    have hstep_bound : ∀ k, ‖xTail (k + 1) - xTail k‖ ^ 2 ≤
        2 * h ^ 2 * (‖yTail (k + 1)‖ ^ 2 + β ^ 2 * ‖grad (xTail k)‖ ^ 2) := by
      intro k
      have hd := (ipahdd_c1_y_succ x y grad prox h γ β hh hgen (k + 1) (by omega)).2
      change xTail (k + 1) - xTail k = h • (yTail (k + 1) - β • grad (xTail k)) at hd
      rw [hd]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      have hsub := norm_sub_le (yTail (k + 1)) (β • grad (xTail k))
      have hb : ‖β • grad (xTail k)‖ ^ 2 = β ^ 2 * ‖grad (xTail k)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          (|β| * ‖grad (xTail k)‖) ^ 2 = |β| ^ 2 * ‖grad (xTail k)‖ ^ 2 := by ring
          _ = β ^ 2 * ‖grad (xTail k)‖ ^ 2 := by rw [sq_abs]
      have hb_nonneg : 0 ≤ ‖β • grad (xTail k)‖ := norm_nonneg _
      have hy_nonneg : 0 ≤ ‖yTail (k + 1)‖ := norm_nonneg _
      have hsq : ‖yTail (k + 1) - β • grad (xTail k)‖ ^ 2 ≤
          2 * (‖yTail (k + 1)‖ ^ 2 + ‖β • grad (xTail k)‖ ^ 2) := by
        calc
          ‖yTail (k + 1) - β • grad (xTail k)‖ ^ 2 ≤
              (‖yTail (k + 1)‖ + ‖β • grad (xTail k)‖) ^ 2 := by
                simpa [pow_two] using
                  (mul_self_le_mul_self (norm_nonneg _) hsub)
          _ ≤ 2 * (‖yTail (k + 1)‖ ^ 2 + ‖β • grad (xTail k)‖ ^ 2) := by
            nlinarith [sq_nonneg (‖yTail (k + 1)‖ - ‖β • grad (xTail k)‖)]
      rw [hb] at hsq
      nlinarith [sq_nonneg h]
    have hmajor : Summable (fun k =>
        2 * h ^ 2 * (‖yTail (k + 1)‖ ^ 2 + β ^ 2 * ‖grad (xTail k)‖ ^ 2)) := by
      exact (hysq.add (hgrad.mul_left (β ^ 2))).mul_left (2 * h ^ 2)
    exact hmajor.of_nonneg_of_le (fun k => sq_nonneg _) hstep_bound
