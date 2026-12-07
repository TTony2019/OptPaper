import Mathlib
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_3
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_4
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_5
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.lem_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_thm_3
import Foundation.Hilbert.WeakConvergence

set_option maxHeartbeats 600000

private lemma ipahdd_c1_pert_y_succ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y e : ℕ → H) (grad prox : H → H) (h γ β : ℝ) (hh : 0 < h)
    (hgen : ∀ k : ℕ, 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
          (h / (1 + γ * h)) • e k)) (k : ℕ) (hk : 1 ≤ k) :
    y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
          (h / (1 + γ * h)) • e k) ∧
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
          ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
            (h / (1 + γ * h)) • e k) - x k) + β • grad (x k) := hy
      _ = prox ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
            (h / (1 + γ * h)) • e k) := by
        simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
        abel
  · rw [show y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
          (h / (1 + γ * h)) • e k) by
      calc
        y (k + 1) = h⁻¹ • (x k - (β * h) • grad (x k) + h • prox
            ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
              (h / (1 + γ * h)) • e k) - x k) + β • grad (x k) := hy
        _ = prox ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
              (h / (1 + γ * h)) • e k) := by
          simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
          abel]
    rw [hx]
    simp only [smul_sub, smul_smul]
    have hcomm : h * β = β * h := mul_comm h β
    rw [hcomm]
    abel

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

/-- Descent inequality for an `L`-smooth function (standard descent lemma). -/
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

private lemma ipahdd_c1_pert_driver_balance_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y p e : ℕ → H) (φ : H → ℝ) (prox : H → H)
    (h γ β : ℝ) (hφconvex : ConvexOn ℝ Set.univ φ) (hφzero : φ 0 = 0)
    (hh : 0 < h) (hγ : 0 < γ) (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) (k : ℕ)
    (hy : y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • p k + (h / (1 + γ * h)) • e k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • p k)) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ / h) * ‖x (k + 1) - x k‖ ^ 2 +
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (p k) +
      h * φ (y (k + 1)) + β * h * ‖p k‖ ^ 2 ≤ h * ‖e k‖ * ‖y (k + 1)‖ := by
  let z := (1 + γ * h)⁻¹ • y k +
    (((γ * β - 1) * h) / (1 + γ * h)) • p k + (h / (1 + γ * h)) • e k
  have ha : 0 < 1 + γ * h := by nlinarith [mul_pos hγ hh]
  have ha0 : 1 + γ * h ≠ 0 := ne_of_gt ha
  have hvar := prox_inner_add_phi_le_local φ prox (h / (1 + γ * h)) hlam hφconvex hprox z 0
  rw [← hy, hφzero] at hvar
  have hcoefp : (1 + γ * h) * (((γ * β - 1) * h) / (1 + γ * h)) = (γ * β - 1) * h := by
    field_simp [ha0]
  have hcoefe : (1 + γ * h) * (h / (1 + γ * h)) = h := by
    field_simp [ha0]
  have haz : (1 + γ * h) • z = y k + ((γ * β - 1) * h) • p k + h • e k := by
    dsimp [z]
    simp only [smul_add, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    rw [hcoefp, hcoefe]
  have hvar' := mul_le_mul_of_nonneg_left hvar ha.le
  have hinner : (1 + γ * h) * inner ℝ z (y (k + 1)) =
      inner ℝ (y k + ((γ * β - 1) * h) • p k + h • e k) (y (k + 1)) := by
    rw [← real_inner_smul_left, haz]
  have hprox_core : h * φ (y (k + 1)) + (1 + γ * h) * ‖y (k + 1)‖ ^ 2 ≤
      inner ℝ (y k + ((γ * β - 1) * h) • p k + h • e k) (y (k + 1)) := by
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
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hprox_core
  have hA : inner ℝ (y k) (y (k + 1)) ≤ (‖y k‖ ^ 2 + ‖y (k + 1)‖ ^ 2) / 2 := by
    have hc := real_inner_le_norm (y k) (y (k + 1))
    nlinarith [sq_nonneg (‖y k‖ - ‖y (k + 1)‖)]
  rw [← real_inner_comm (p k) (y (k + 1))] at hprox_core
  have hebound : h * inner ℝ (e k) (y (k + 1)) ≤ h * (‖e k‖ * ‖y (k + 1)‖) := by
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm (e k) (y (k + 1))) hh.le
  field_simp [hh0] at *
  ring_nf at *
  nlinarith [hebound]

private lemma ipahdd_c1_pert_energy_step_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y e : ℕ → H) (f φ : H → ℝ) (grad prox : H → H)
    (L r h γ β : ℝ) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hdf : DryFriction r φ) (hh : 0 < h) (hγ : 0 < γ) (hβ : 0 < β)
    (hlam : 0 < h / (1 + γ * h)) (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x)) (k : ℕ)
    (hy : y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) + (h / (1 + γ * h)) • e k))
    (hd : x (k + 1) - x k = h • (y (k + 1) - β • grad (x k))) :
    ‖y (k + 1)‖ ^ 2 / 2 - ‖y k‖ ^ 2 / 2 +
      (γ * β + 1) * (f (x (k + 1)) - f (x k)) +
      (γ / h - (γ * β + 1) * (L / 2)) * ‖x (k + 1) - x k‖ ^ 2 +
      h * r * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤
      h * ‖e k‖ * ‖y (k + 1)‖ := by
  rcases hdf with ⟨hconv, _hcont, hφzero, _hnonneg, hfriction⟩
  have hbal := ipahdd_c1_pert_driver_balance_local x y (fun n => grad (x n)) e φ prox h γ β hconv hφzero hh hγ hlam hprox k hy hd
  have hdes := ipahdd_c1_descent_local f grad L hL (x k) (x (k + 1))
  have hweight : 0 ≤ γ * β + 1 := by positivity
  have hfdiff : (γ * β + 1) * (f (x (k + 1)) - f (x k)) ≤
      (γ * β + 1) * inner ℝ (x (k + 1) - x k) (grad (x k)) +
        (γ * β + 1) * (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    have hdes' : f (x (k + 1)) - f (x k) ≤
        inner ℝ (grad (x k)) (x (k + 1) - x k) + (L / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
      linarith [hdes]
    rw [real_inner_comm]
    nlinarith [hdes', hweight]
  have hfr : h * r * ‖y (k + 1)‖ ≤ h * φ (y (k + 1)) := by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hfriction (y (k + 1))) hh.le
  nlinarith [hbal, hfdiff, hfr]

/-- Telescoping summability: a nonnegative sequence `u` whose partial energy
    increments `E (k + 1) - E k + u k` are eventually nonpositive is summable
    from `N` on. -/
private lemma energy_tail_summable_local {E u : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k)
    (hu : ∀ k, 0 ≤ u k) (N : ℕ) (hstep : ∀ k ≥ N, E (k + 1) - E k + u k ≤ 0) :
    Summable (fun j => u (N + j)) := by
  apply summable_of_sum_range_le
  · intro j
    exact hu (N + j)
  · intro n
    calc
      ∑ j ∈ Finset.range n, u (N + j) ≤
          ∑ j ∈ Finset.range n, (E (N + j) - E (N + j + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hstep' := hstep (N + j) (by omega)
        linarith
      _ = E N - E (N + n) := by
        have htel := Finset.sum_range_sub' (f := fun j => E (N + j)) n
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htel
      _ ≤ E N := sub_le_self (E N) (hE (N + n))

private theorem ipahdd_c1_convex_supporting_gradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    (hconvex : ConvexOn ℝ Set.univ f) (hgrad : ∀ z, HasGradientAt f (grad z) z)
    (z u : H) : f z + inner ℝ (grad z) (u - z) ≤ f u := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap z u
  have hφconvex : ConvexOn ℝ Set.univ φ := by
    simpa [φ] using hconvex.comp_affineMap (AffineMap.lineMap z u)
  have hpath : HasDerivAt (fun t : ℝ ↦ z + t • (u - z)) (u - z) 0 := by
    convert (hasDerivAt_const (𝕜 := ℝ) 0 z).add
      ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (u - z)) using 1
    all_goals simp
  have houter : HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad z))
      ((fun t : ℝ ↦ z + t • (u - z)) 0) := by
    simpa using (hgrad z).hasFDerivAt
  have hφderiv : HasDerivAt φ (inner ℝ (grad z) (u - z)) 0 := by
    simpa [φ, Function.comp_def, AffineMap.lineMap_apply, add_comm, one_smul, add_zero,
      InnerProductSpace.toDual_apply_apply] using
      HasFDerivAt.comp_hasDerivAt 0 houter hpath
  have hslope := hφconvex.le_slope_of_hasDerivAt (by simp) (by simp) zero_lt_one hφderiv
  have : inner ℝ (grad z) (u - z) ≤ f u - f z := by
    simpa [φ, slope, Function.comp_def, AffineMap.lineMap_apply, zero_smul, one_smul,
      zero_add, add_zero] using hslope
  linarith

private theorem ipahdd_c1_smoothness_gradient_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H) (L : NNReal)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hlip : LipschitzWith L grad) (z u : H) :
    f u ≤ f z + inner ℝ (grad z) (u - z) + ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap z u t)
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (grad (AffineMap.lineMap z u t)) (u - z)
  let ρ : ℝ → ℝ := fun t ↦ inner ℝ (grad (AffineMap.lineMap z u t) - grad z) (u - z)
  have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t _
    simpa [φ, ψ, InnerProductSpace.toDual_apply_apply, real_inner_comm] using
      (hgrad (AffineMap.lineMap z u t)).hasFDerivAt.comp_hasDerivAt t
        (AffineMap.hasDerivAt (AffineMap.lineMap z u))
  have hgradCont : ContinuousOn (fun t : ℝ ↦ grad (AffineMap.lineMap z u t)) (Set.Icc (0 : ℝ) 1) := by
    exact hlip.continuous.continuousOn.comp AffineMap.lineMap_continuous.continuousOn
      (fun _ _ ↦ Set.mem_univ _)
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    simpa [ψ] using hgradCont.inner continuousOn_const
  have hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hψ_cont
  have hFTC : ∫ t in 0..1, ψ t = f u - f z := by
    simpa [φ, ψ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ_int
  have hρ_eq : (fun t : ℝ ↦ ψ t - ψ 0) = ρ := by
    funext t
    simp [ψ, ρ, AffineMap.lineMap_apply_zero, inner_sub_left]
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ ψ 0) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one continuousOn_const
  have hρ_int : IntervalIntegrable ρ MeasureTheory.volume 0 1 := by
    have hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := by
      simpa [ρ] using (hgradCont.sub continuousOn_const).inner continuousOn_const
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one hρ_cont
  have hrem : f u - f z - inner ℝ (grad z) (u - z) = ∫ t in 0..1, ρ t := by
    calc
      f u - f z - inner ℝ (grad z) (u - z) = (∫ t in 0..1, ψ t) - ψ 0 := by
        rw [← hFTC]
        simp [ψ, AffineMap.lineMap_apply_zero]
      _ = (∫ t in 0..1, ψ t) - ∫ t in 0..1, ψ 0 := by simp [intervalIntegral.integral_const]
      _ = ∫ t in 0..1, (ψ t - ψ 0) := by rw [intervalIntegral.integral_sub hψ_int hconst_int]
      _ = ∫ t in 0..1, ρ t := by rw [hρ_eq]
  have hρ_abs_int : IntervalIntegrable (fun t : ℝ ↦ |ρ t|) MeasureTheory.volume 0 1 := hρ_int.abs
  have hbound_int : IntervalIntegrable (fun t : ℝ ↦ (L : ℝ) * ‖u - z‖ ^ 2 * t)
      MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    continuity
  have hbound_mono : (∫ t in 0..1, |ρ t|) ≤ ∫ t in 0..1, (L : ℝ) * ‖u - z‖ ^ 2 * t := by
    refine intervalIntegral.integral_mono_on zero_le_one hρ_abs_int hbound_int ?_
    intro t ht
    have hnorm : ‖grad (AffineMap.lineMap z u t) - grad z‖ ≤ (L : ℝ) * ‖AffineMap.lineMap z u t - z‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul (AffineMap.lineMap z u t) z
    have hline : ‖AffineMap.lineMap z u t - z‖ = t * ‖u - z‖ := by
      have hdist := dist_left_lineMap z u t
      simpa [dist_eq_norm, norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm] using hdist
    calc
      |ρ t| ≤ ‖grad (AffineMap.lineMap z u t) - grad z‖ * ‖u - z‖ := abs_real_inner_le_norm _ _
      _ ≤ ((L : ℝ) * ‖AffineMap.lineMap z u t - z‖) * ‖u - z‖ := by gcongr
      _ = (L : ℝ) * ‖u - z‖ ^ 2 * t := by rw [hline]; ring
  have hbound : f u - f z - inner ℝ (grad z) (u - z) ≤ ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
    calc
      f u - f z - inner ℝ (grad z) (u - z) = ∫ t in 0..1, ρ t := hrem
      _ ≤ |∫ t in 0..1, ρ t| := le_abs_self _
      _ ≤ ∫ t in 0..1, |ρ t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in 0..1, (L : ℝ) * ‖u - z‖ ^ 2 * t := hbound_mono
      _ = ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
  linarith

private theorem ipahdd_c1_baillon_haddad_inner_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H) (L : NNReal)
    (hL : 0 < L) (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x, HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad x)) x)
    (hlip : LipschitzWith L grad) (x y : H) :
    (L : ℝ)⁻¹ * ‖grad x - grad y‖ ^ 2 ≤ inner ℝ (grad x - grad y) (x - y) := by
  have hHasGradient : ∀ z : H, HasGradientAt f (grad z) z := by
    intro z
    simpa using (hgrad z).hasGradientAt
  have hsmooth : ∀ z u : H,
      f u ≤ f z + inner ℝ (grad z) (u - z) + ((L : ℝ) / 2) * ‖u - z‖ ^ 2 := by
    intro z u
    exact ipahdd_c1_smoothness_gradient_local f grad L hHasGradient hlip z u
  have hBregman : ∀ a b : H,
      (2 * (L : ℝ))⁻¹ * ‖grad a - grad b‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
    intro a b
    let d : H := grad a - grad b
    let w : H := a - ((L : ℝ)⁻¹) • d
    have hlow := ipahdd_c1_convex_supporting_gradient_local f grad hconvex hHasGradient b w
    have hupp := hsmooth a w
    have h := hlow.trans hupp
    have hwx : w - a = -((L : ℝ)⁻¹) • d := by dsimp [w]; module
    have hwy : w - b = a - b - ((L : ℝ)⁻¹) • d := by dsimp [w]; module
    have hgd : inner ℝ (grad a) d - inner ℝ (grad b) d = ‖d‖ ^ 2 := by
      dsimp [d]
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hkey : (L : ℝ)⁻¹ * ‖d‖ ^ 2 - ((L : ℝ) / 2) * ‖-((L : ℝ)⁻¹ • d)‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
      rw [hwy, hwx, inner_sub_right, real_inner_smul_right] at h
      rw [show -((L : ℝ)⁻¹) • d = -((L : ℝ)⁻¹ • d) by module] at h
      rw [inner_neg_right, real_inner_smul_right] at h
      have hscaled := congrArg (fun t : ℝ ↦ (L : ℝ)⁻¹ * t) hgd
      ring_nf at hscaled
      nlinarith [hscaled]
    have hinv : 0 < (L : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hL)
    have hnorm : ‖-((L : ℝ)⁻¹ • d)‖ ^ 2 = ((L : ℝ)⁻¹) ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
      ring
    rw [hnorm] at hkey
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hL)
    have hcoef : (L : ℝ)⁻¹ * ‖d‖ ^ 2 - ((L : ℝ) / 2) * ((L : ℝ)⁻¹) ^ 2 * ‖d‖ ^ 2 =
        (2 * (L : ℝ))⁻¹ * ‖d‖ ^ 2 := by
      field_simp [hLne]
      ring
    have hkey' : (L : ℝ)⁻¹ * ‖d‖ ^ 2 - ((L : ℝ) / 2) * ((L : ℝ)⁻¹) ^ 2 * ‖d‖ ^ 2 ≤
        f a - f b - inner ℝ (grad b) (a - b) := by
      convert hkey using 1 ; ring
    rw [hcoef] at hkey'
    simpa [d] using hkey'
  have hxy := hBregman x y
  have hyx := hBregman y x
  have hsum := add_le_add hxy hyx
  have hnorm : ‖grad y - grad x‖ ^ 2 = ‖grad x - grad y‖ ^ 2 := by
    rw [show grad y - grad x = -(grad x - grad y) by abel, norm_neg]
  rw [hnorm] at hsum
  have hinner :
      (f x - f y - inner ℝ (grad y) (x - y)) +
        (f y - f x - inner ℝ (grad x) (y - x)) =
        inner ℝ (grad x - grad y) (x - y) := by
    rw [show y - x = - (x - y) by abel, inner_neg_right, inner_sub_left]
    ring
  rw [hinner] at hsum
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hL)
  have hcoef :
      (2 * (L : ℝ))⁻¹ * ‖grad x - grad y‖ ^ 2 +
          (2 * (L : ℝ))⁻¹ * ‖grad x - grad y‖ ^ 2 =
        (L : ℝ)⁻¹ * ‖grad x - grad y‖ ^ 2 := by
    field_simp [hLne]
    ring
  rw [hcoef] at hsum
  simpa [real_inner_comm] using hsum

private theorem ipahdd_c1_fejer_distances_and_residual_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (M : H → H) (x : ℕ → H) (β : ℝ) (z : H)
    (hβ : 1 / 2 < β)
    (hcoco : ∀ u v : H, β * ‖M u - M v‖ ^ 2 ≤ inner ℝ (M u - M v) (u - v))
    (hz : M z = 0) (hstep : ∀ k, x (k + 1) = x k - M (x k)) :
    (∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l)) ∧
      Filter.Tendsto (fun k => M (x k)) Filter.atTop (nhds 0) := by
  have hfejer : ∀ k, ‖x (k + 1) - z‖ ^ 2 + (2 * β - 1) * ‖M (x k)‖ ^ 2 ≤
      ‖x k - z‖ ^ 2 := by
    intro k
    have hc := hcoco (x k) z
    simp [hz] at hc
    rw [real_inner_comm] at hc
    have hupdate : x (k + 1) - z = (x k - z) - M (x k) := by
      rw [hstep k]
      abel
    rw [hupdate, norm_sub_sq_real]
    nlinarith
  have hanti : Antitone (fun k => ‖x k - z‖ ^ 2) := by
    apply antitone_nat_of_succ_le
    intro k
    have hf := hfejer k
    have hnonneg : 0 ≤ (2 * β - 1) * ‖M (x k)‖ ^ 2 := by
      apply mul_nonneg <;> nlinarith [sq_nonneg ‖M (x k)‖]
    nlinarith
  have hbdd : BddBelow (Set.range (fun k => ‖x k - z‖ ^ 2)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    positivity
  have hdist : ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l) := by
    refine ⟨Real.sqrt (⨅ k, ‖x k - z‖ ^ 2), ?_⟩
    have hfun : (fun k => Real.sqrt (‖x k - z‖ ^ 2)) = fun k => ‖x k - z‖ := by
      funext k
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [Function.comp_def, hfun] using
      Real.continuous_sqrt.tendsto _ |>.comp (tendsto_atTop_ciInf hanti hbdd)
  have hsum : Summable (fun k => (2 * β - 1) * ‖M (x k)‖ ^ 2) := by
    apply summable_of_sum_range_le
    · intro k
      apply mul_nonneg <;> nlinarith [sq_nonneg ‖M (x k)‖]
    · intro n
      calc
        ∑ k ∈ Finset.range n, (2 * β - 1) * ‖M (x k)‖ ^ 2 ≤
            ∑ k ∈ Finset.range n, (‖x k - z‖ ^ 2 - ‖x (k + 1) - z‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => by nlinarith [hfejer k]
        _ = ‖x 0 - z‖ ^ 2 - ‖x n - z‖ ^ 2 := by rw [Finset.sum_range_sub']
        _ ≤ ‖x 0 - z‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hmargin : 0 < 2 * β - 1 := by linarith
  have hsq : Filter.Tendsto (fun k => ‖M (x k)‖ ^ 2) Filter.atTop (nhds 0) := by
    have hscaled := hsum.tendsto_atTop_zero
    have hrescaled : Filter.Tendsto
        (fun k => (2 * β - 1)⁻¹ * ((2 * β - 1) * ‖M (x k)‖ ^ 2))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hscaled)
    convert hrescaled using 1
    ext k
    field_simp [ne_of_gt hmargin]
  have hnorm : Filter.Tendsto (fun k => ‖M (x k)‖) Filter.atTop (nhds 0) := by
    have hfun : (fun k => Real.sqrt (‖M (x k)‖ ^ 2)) = fun k => ‖M (x k)‖ := by
      funext k
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    simpa [Function.comp_def, hfun] using Real.continuous_sqrt.tendsto 0 |>.comp hsq
  exact ⟨hdist, tendsto_zero_iff_norm_tendsto_zero.mpr hnorm⟩

private lemma ipahdd_c1_gradient_eq_zero_of_global_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (grad : H → H)
    (hgrad : ∀ x, HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad x)) x)
    {x0 : H} (hmin : ∀ y, f x0 ≤ f y) : grad x0 = 0 := by
  have hminOn : IsMinOn f Set.univ x0 := by
    intro y _
    exact hmin y
  have hderiv_zero :=
    (hminOn.isLocalMin (by simp)).hasFDerivAt_eq_zero (hgrad x0)
  exact (InnerProductSpace.toDualMap ℝ H).injective (by
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hderiv_zero)

private lemma ipahdd_c1_inner_tendsto_zero_of_tendsto_zero_of_bounded_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℕ → H}
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hb : Bornology.IsBounded (Set.range b)) :
    Filter.Tendsto (fun n => inner ℝ (a n) (b n)) Filter.atTop (nhds 0) := by
  rcases isBounded_iff_forall_norm_le.mp hb with ⟨C, hC⟩
  have hnorm : Filter.Tendsto (fun n => ‖a n‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp ha
  have hprod : Filter.Tendsto (fun n => ‖a n‖ * C) Filter.atTop (nhds 0) := by
    simpa using hnorm.mul tendsto_const_nhds
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod ?_ ?_
  · intro n
    exact norm_nonneg (inner ℝ (a n) (b n))
  · intro n
    simpa only [Real.norm_eq_abs] using
      (abs_real_inner_le_norm (a n) (b n)).trans (mul_le_mul_of_nonneg_left
        (hC _ (Set.mem_range_self n)) (norm_nonneg (a n)))

private theorem ipahdd_c1_fixed_step_convex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (grad : H → H) (L s : ℝ) (x : ℕ → H) (xmin : H)
    (hconvex : ConvexOn ℝ Set.univ f) (hL : HasDifferentiableLipschitzGradient f L grad)
    (hs : 0 < s ∧ s < 2 / L) (hmin : ∀ z, f xmin ≤ f z)
    (hiter : ∀ k, x (k + 1) = x k - s • grad (x k)) :
    ∃ xLim, (∀ z, f xLim ≤ f z) ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
      (nhds (toWeakSpace ℝ H xLim)) := by
  rcases hL with ⟨hdiff, hgrad, hgradLip⟩
  have hxmin0 : grad xmin = 0 :=
    ipahdd_c1_gradient_eq_zero_of_global_min f grad (fun u ↦ by
      convert (hdiff u).hasFDerivAt using 1
      ext v
      simpa [InnerProductSpace.toDual_apply_apply] using (hgrad u v).symm) hmin
  have hLpos : 0 < L := by
    by_contra hnot
    have hLnonpos : L ≤ 0 := le_of_not_gt hnot
    have hupper : 2 / L ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hLnonpos
    linarith [hs.1, hs.2]
  let Lnn : NNReal := ⟨L, hLpos.le⟩
  have hgradAt : ∀ u, HasFDerivAt f (InnerProductSpace.toDual ℝ H (grad u)) u := by
    intro u
    convert (hdiff u).hasFDerivAt using 1
    ext v
    simpa [InnerProductSpace.toDual_apply_apply] using (hgrad u v).symm
  have hLip : LipschitzWith Lnn grad := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro u v
    simpa [Lnn] using hgradLip u v
  have hcoco : ∀ u v : H,
      L⁻¹ * ‖grad u - grad v‖ ^ 2 ≤ inner ℝ (grad u - grad v) (u - v) := by
    intro u v
    simpa [Lnn] using ipahdd_c1_baillon_haddad_inner_local f grad Lnn hLpos hconvex hgradAt hLip u v
  let M : H → H := fun u ↦ s • grad u
  have hsL : s * L < 2 := (lt_div_iff₀ hLpos).mp hs.2
  have hsLpos : 0 < s * L := mul_pos hs.1 hLpos
  let β : ℝ := (s * L)⁻¹
  have hβ : 1 / 2 < β := by
    have hinv := (inv_lt_inv₀ (by norm_num : 0 < (2 : ℝ)) hsLpos).mpr hsL
    simpa [β, div_eq_mul_inv] using hinv
  have hcocoM : ∀ u v : H,
      β * ‖M u - M v‖ ^ 2 ≤ inner ℝ (M u - M v) (u - v) := by
    intro u v
    have h := hcoco u v
    dsimp [M, β]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, inner_smul_left]
    have hLne : L ≠ 0 := ne_of_gt hLpos
    have hsne : s ≠ 0 := ne_of_gt hs.1
    have h' : ‖grad u - grad v‖ ^ 2 ≤
        L * inner ℝ (grad u - grad v) (u - v) := by
      calc
        ‖grad u - grad v‖ ^ 2 = L * (L⁻¹ * ‖grad u - grad v‖ ^ 2) := by
          field_simp [hLne]
        _ ≤ L * inner ℝ (grad u - grad v) (u - v) :=
          mul_le_mul_of_nonneg_left h hLpos.le
    have hscaled := mul_le_mul_of_nonneg_left h' hs.1.le
    field_simp [hLne, hsne]
    rw [starRingEnd_apply, star_trivial]
    nlinarith [hscaled]
  have hMmin : M xmin = 0 := by simp [M, hxmin0]
  have hMstep : ∀ k, x (k + 1) = x k - M (x k) := by
    intro k
    simpa [M] using hiter k
  have hdistres := ipahdd_c1_fejer_distances_and_residual_tendsto_zero M x β xmin hβ hcocoM hMmin hMstep
  rcases hdistres with ⟨hdistxmin, hM0⟩
  have hsne : s ≠ 0 := ne_of_gt hs.1
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) := by
    have hscaled := (tendsto_const_nhds.smul hM0 : Filter.Tendsto
      (fun k => s⁻¹ • M (x k)) Filter.atTop (nhds (s⁻¹ • (0 : H))) )
    simpa [M, smul_smul, inv_mul_cancel₀ hsne] using hscaled
  let C : Set H := {z | ∀ w, f z ≤ f w}
  have hcluster : ∀ z, IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H z) → z ∈ C := by
    intro z hz
    rcases hz.exists_subseq_tendsto with ⟨phi, hphi, hphiweak⟩
    have hphiBound : Bornology.IsBounded (Set.range fun j => x (phi j)) :=
      bounded_range_of_tendsto_weakly hphiweak
    have hphiGrad0 : Filter.Tendsto (fun j => grad (x (phi j))) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using hgrad0.comp hphi.tendsto_atTop
    have hmono : ∀ a b : H, 0 ≤ inner ℝ (grad a - grad b) (a - b) := by
      intro a b
      have hab := ipahdd_c1_convex_supporting_gradient_local f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) a b
      have hba := ipahdd_c1_convex_supporting_gradient_local f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) b a
      rw [show b - a = -(a - b) by abel, inner_neg_right] at hab
      rw [inner_sub_left]
      linarith
    have hlimit : ∀ y : H, 0 ≤ inner ℝ (grad y) (y - z) := by
      intro y
      have hrightBound : Bornology.IsBounded (Set.range fun j => y - x (phi j)) := by
        rcases isBounded_iff_forall_norm_le.mp hphiBound with ⟨B, hB⟩
        rw [isBounded_iff_forall_norm_le]
        refine ⟨‖y‖ + B, ?_⟩
        rintro _ ⟨j, rfl⟩
        exact (norm_sub_le _ _).trans (add_le_add_right (hB _ (Set.mem_range_self j)) _)
      have hinner0 : Filter.Tendsto
          (fun j => inner ℝ (grad (x (phi j))) (y - x (phi j))) Filter.atTop (nhds 0) :=
        ipahdd_c1_inner_tendsto_zero_of_tendsto_zero_of_bounded_right hphiGrad0 hrightBound
      have hcoord : Filter.Tendsto (fun j => inner ℝ (x (phi j)) (grad y)) Filter.atTop
          (nhds (inner ℝ z (grad y))) := by
        simpa [Function.comp_def] using
          ((weakSpace_continuous_inner_right (grad y)).tendsto (toWeakSpace ℝ H z)).comp hphiweak
      have hleft : Filter.Tendsto (fun j => inner ℝ (grad y) (y - x (phi j))) Filter.atTop
          (nhds (inner ℝ (grad y) (y - z))) := by
        simpa [inner_sub_right, real_inner_comm] using tendsto_const_nhds.sub hcoord
      have hscalar : Filter.Tendsto (fun j =>
          inner ℝ (grad y) (y - x (phi j)) -
            inner ℝ (grad (x (phi j))) (y - x (phi j))) Filter.atTop
          (nhds (inner ℝ (grad y) (y - z))) := by
        simpa using hleft.sub hinner0
      have hnonneg : ∀ j, 0 ≤
          inner ℝ (grad y) (y - x (phi j)) -
            inner ℝ (grad (x (phi j))) (y - x (phi j)) := by
        intro j
        simpa [inner_sub_left] using hmono y (x (phi j))
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hscalar
        (Filter.Eventually.of_forall hnonneg)
    have hgradz : grad z = 0 := by
      let c : ℝ := (2 * L)⁻¹
      let y : H := z - c • grad z
      have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hLpos)
      have hy : 0 ≤ inner ℝ (grad y) (y - z) := hlimit y
      have hygrad : inner ℝ (grad y) (grad z) ≤ 0 := by
        rw [show y - z = -c • grad z by dsimp [y]; module,
          real_inner_smul_right] at hy
        nlinarith
      have hdiff : ‖grad z - grad y‖ ≤ (1 / 2 : ℝ) * ‖grad z‖ := by
        have hl : ‖grad z - grad y‖ ≤ L * ‖z - y‖ := by
          simpa only [dist_eq_norm] using hgradLip z y
        have hzy : ‖z - y‖ = c * ‖grad z‖ := by
          rw [show z - y = c • grad z by dsimp [y]; module, norm_smul,
            Real.norm_eq_abs, abs_of_pos hc]
        rw [hzy] at hl
        calc
          ‖grad z - grad y‖ ≤ L * ((2 * L)⁻¹ * ‖grad z‖) := by
            simpa [c] using hl
          _ = (1 / 2 : ℝ) * ‖grad z‖ := by
            field_simp [ne_of_gt hLpos]
      have hinner : inner ℝ (grad z - grad y) (grad z) ≤
          (1 / 2 : ℝ) * ‖grad z‖ ^ 2 := by
        calc
          inner ℝ (grad z - grad y) (grad z) ≤ |inner ℝ (grad z - grad y) (grad z)| :=
            le_abs_self _
          _ ≤ ‖grad z - grad y‖ * ‖grad z‖ := abs_real_inner_le_norm _ _
          _ ≤ ((1 / 2 : ℝ) * ‖grad z‖) * ‖grad z‖ := by gcongr
          _ = (1 / 2 : ℝ) * ‖grad z‖ ^ 2 := by ring
      have hsq : ‖grad z‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖grad z‖ ^ 2 := by
        have hid : ‖grad z‖ ^ 2 =
            inner ℝ (grad z - grad y) (grad z) + inner ℝ (grad y) (grad z) := by
          rw [inner_sub_left, real_inner_self_eq_norm_sq]
          ring
        linarith
      apply norm_eq_zero.mp
      nlinarith [sq_nonneg ‖grad z‖]
    simpa [C, hgradz] using
      (ipahdd_c1_convex_supporting_gradient_local f grad hconvex
        (fun u => by simpa using (hgradAt u).hasGradientAt) z)
  have hCnonempty : C.Nonempty := ⟨xmin, hmin⟩
  have hdist : ∀ z ∈ C, ∃ l : ℝ, Filter.Tendsto (fun k => ‖x k - z‖) Filter.atTop (nhds l) := by
    intro z hz
    have hgradz : grad z = 0 := ipahdd_c1_gradient_eq_zero_of_global_min f grad hgradAt hz
    have hMz : M z = 0 := by simp [M, hgradz]
    exact (ipahdd_c1_fejer_distances_and_residual_tendsto_zero M x β z hβ hcocoM hMz hMstep).1
  rcases opial_lemma hCnonempty x hdist hcluster with ⟨xLim, hxLimC, hxLim⟩
  exact ⟨xLim, hxLimC, hxLim⟩

/-- Theorem 4.2: convergence of IPAHDD-C1 under vanishing perturbations.
    Inherits `inf_H f > -∞` from Theorem 2.1.

    Cases (i), (ii) hold in any real Hilbert space without convexity.
    Case (iii)(a) (convex convergence) requires `ConvexOn ℝ Set.univ f`
    as a branch hypothesis, not a global one.
    Case (iii)(b) (KL convergence) requires `FiniteDimensional ℝ H`,
    supplied as a typeclass argument to the KL branch of the conclusion,
    and the trajectory bound `Bornology.IsBounded (Set.range x)` (which
    supplies the bounded subsequence required by the KL argument, cf.
    `ext_thm_3_generic`); cf. the remark in rem_2.  The strict positivity
    `0 < L` of the Lipschitz constant is the standard assumption of the
    fixed-step gradient-descent theory used in case (iii). -/
theorem thm_6 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y e : ℕ → H) (f : H → ℝ) (grad prox : H → H) (φ : H → ℝ)
    (L r h γ β : ℝ) (hL : HasDifferentiableLipschitzGradient f L grad) (hLpos : 0 < L)
    (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L ≤ 2 * γ / (γ * β + 1))
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (he : Filter.Tendsto (fun k => ‖e k‖) Filter.atTop (nhds 0))
    (hgen : ∀ k : ℕ, 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) +
          (h / (1 + γ * h)) • e k)) :
    (∃ k0, ∀ k ≥ k0, h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = 0) ∧
    Summable (fun k => ‖grad (x k)‖ ^ 2) ∧ Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) ∧
    ((ConvexOn ℝ Set.univ f ∧ ∃ xmin, (∀ z, f xmin ≤ f z)) →
      ∃ xlim, (∀ z, f xlim ≤ f z) ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k))
      Filter.atTop (nhds (toWeakSpace ℝ H xlim))) ∧
    (∀ [FiniteDimensional ℝ H], HasKLProperty f grad →
      Bornology.IsBounded (Set.range x) → ∃ xLim : H,
      Filter.Tendsto x Filter.atTop (nhds xLim) ∧ IsCriticalPoint grad xLim) := by
  rcases hparams with ⟨hh, hγ, hβ, hres⟩
  have hw : 0 < γ * β + 1 := by positivity
  have hweight : 0 ≤ γ * β + 1 := le_of_lt hw
  have hh0 : h ≠ 0 := ne_of_gt hh
  let E : ℕ → ℝ := fun k => ‖y k‖ ^ 2 / 2 + (γ * β + 1) * (f (x k) - sInf (Set.range f))
  have hE : ∀ k, 0 ≤ E k := by
    intro k
    have hinf : sInf (Set.range f) ≤ f (x k) := csInf_le hbdd ⟨x k, rfl⟩
    exact add_nonneg (by positivity) (mul_nonneg hweight (sub_nonneg.mpr hinf))
  have hδ0 : 0 ≤ γ / h - (γ * β + 1) * (L / 2) := by
    have hscaled : h * L * (γ * β + 1) ≤ 2 * γ := by
      calc
        h * L * (γ * β + 1) ≤ (2 * γ / (γ * β + 1)) * (γ * β + 1) := by
          exact mul_le_mul_of_nonneg_right hres (le_of_lt hw)
        _ = 2 * γ := by field_simp [ne_of_gt hw]
    have hmul : 2 * h * (γ / h - (γ * β + 1) * (L / 2)) =
        2 * γ - h * L * (γ * β + 1) := by
      field_simp [hh0]
    have hnonneg : 0 ≤ 2 * γ - h * L * (γ * β + 1) := by
      linarith [hscaled]
    have hpos2h : 0 < 2 * h := by positivity
    exact (mul_nonneg_iff_of_pos_left hpos2h).mp (hmul ▸ hnonneg)
  let δ : ℝ := γ / h - (γ * β + 1) * (L / 2)
  have hδ0' : 0 ≤ δ := hδ0
  have hy_succ : ∀ k, 1 ≤ k → y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
      (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) + (h / (1 + γ * h)) • e k) := by
    intro k hk
    exact (ipahdd_c1_pert_y_succ x y e grad prox h γ β hh hgen k hk).1
  have hy_dx : ∀ k, 1 ≤ k → x (k + 1) - x k = h • (y (k + 1) - β • grad (x k)) := by
    intro k hk
    exact (ipahdd_c1_pert_y_succ x y e grad prox h γ β hh hgen k hk).2
  obtain ⟨N₀, hN⟩ := Metric.tendsto_atTop.mp he (r / 2) (by linarith)
  let N := max N₀ 1
  have hN' : ∀ k ≥ N, ‖e k‖ < r / 2 := by
    intro k hk
    simpa [dist_zero_right] using hN k ((le_max_left N₀ 1).trans hk)
  have htail_step : ∀ k ≥ N,
      E (k + 1) + (h * r / 2) * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 +
        δ * ‖x (k + 1) - x k‖ ^ 2 ≤ E k := by
    intro k hk
    have hk_pos : 1 ≤ k := (le_max_right N₀ 1).trans hk
    have hs := ipahdd_c1_pert_energy_step_local x y e f φ grad prox L r h γ β hL hdf hh hγ hβ
      hlam hprox k (hy_succ k hk_pos) (hy_dx k hk_pos)
    have hsE : E (k + 1) - E k + δ * ‖x (k + 1) - x k‖ ^ 2 +
        h * r * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤
        h * ‖e k‖ * ‖y (k + 1)‖ := by
      dsimp [E, δ]
      nlinarith [hs]
    have hey : h * ‖e k‖ * ‖y (k + 1)‖ ≤ (h * r / 2) * ‖y (k + 1)‖ := by
      calc
        h * ‖e k‖ * ‖y (k + 1)‖ = h * (‖e k‖ * ‖y (k + 1)‖) := by ring
        _ ≤ h * ((r / 2) * ‖y (k + 1)‖) := by
          apply mul_le_mul_of_nonneg_left _ hh.le
          exact mul_le_mul_of_nonneg_right (le_of_lt (hN' k hk)) (norm_nonneg (y (k + 1)))
        _ = (h * r / 2) * ‖y (k + 1)‖ := by ring
    have hmain : E (k + 1) - E k + δ * ‖x (k + 1) - x k‖ ^ 2 +
        (h * r / 2) * ‖y (k + 1)‖ + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
      nlinarith [hsE, hey]
    linarith
  have hgrad_tail : Summable (fun j => ‖grad (x (N + j))‖ ^ 2) := by
    have hstep : ∀ k ≥ N, E (k + 1) - E k + β * h * ‖grad (x k)‖ ^ 2 ≤ 0 := by
      intro k hk
      have ht := htail_step k hk
      have hypos : 0 ≤ (h * r / 2) * ‖y (k + 1)‖ := by positivity
      have hdpos : 0 ≤ δ * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg hδ0' (sq_nonneg _)
      nlinarith
    have htel := energy_tail_summable_local hE
      (fun k => by positivity : ∀ k, 0 ≤ β * h * ‖grad (x k)‖ ^ 2) N hstep
    have hdiv := htel.div_const (β * h)
    convert hdiv using 1
    ext j
    field_simp [show β * h ≠ 0 by positivity]
  have hgrad_sum : Summable (fun k => ‖grad (x k)‖ ^ 2) := by
    have hgrad_tail' : Summable (fun n => ‖grad (x (n + N))‖ ^ 2) := by
      simpa [Nat.add_comm] using hgrad_tail
    exact (summable_nat_add_iff (f := fun k => ‖grad (x k)‖ ^ 2) N).mp hgrad_tail'
  have hy_tail : Summable (fun j => (h * r / 2) * ‖y (N + j + 1)‖) := by
    have hstep : ∀ k ≥ N, E (k + 1) - E k + (h * r / 2) * ‖y (k + 1)‖ ≤ 0 := by
      intro k hk
      have ht := htail_step k hk
      have hgpos : 0 ≤ β * h * ‖grad (x k)‖ ^ 2 := by positivity
      have hdpos : 0 ≤ δ * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg hδ0' (sq_nonneg _)
      nlinarith
    exact energy_tail_summable_local hE
      (fun k => by positivity : ∀ k, 0 ≤ (h * r / 2) * ‖y (k + 1)‖) N hstep
  have hy_norm_sum : Summable (fun j => ‖y (N + j + 1)‖) := by
    have hdiv := hy_tail.div_const (h * r / 2)
    convert hdiv using 1
    ext j
    field_simp [show h * r / 2 ≠ 0 by positivity]
  have hy_tail0 : Filter.Tendsto (fun j => y (N + j + 1)) Filter.atTop (nhds 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [norm_sub_rev] using hy_norm_sum.tendsto_atTop_zero
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) := by
    have hy_shift : Filter.Tendsto (fun n => y (N + 1 + n)) Filter.atTop (nhds 0) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hy_tail0
    exact (Filter.tendsto_add_atTop_iff_nat (N + 1)).mp (by simpa [Nat.add_comm] using hy_shift)
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) :=
    tendsto_zero_of_summable_norm_sq_local (fun k => grad (x k)) hgrad_sum
  let z : ℕ → H := fun k => (1 + γ * h)⁻¹ • y k +
    (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k) + (h / (1 + γ * h)) • e k
  have he0 : Filter.Tendsto e Filter.atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.mpr he
  have hz0 : Filter.Tendsto z Filter.atTop (nhds 0) := by
    dsimp [z]
    have h1 : Filter.Tendsto (fun k => (1 + γ * h)⁻¹ • y k) Filter.atTop (nhds 0) := by
      simpa using hy0.const_smul ((1 + γ * h)⁻¹)
    have h2 : Filter.Tendsto (fun k => (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))
        Filter.atTop (nhds 0) := by
      simpa using hgrad0.const_smul (((γ * β - 1) * h) / (1 + γ * h))
    have h3 : Filter.Tendsto (fun k => (h / (1 + γ * h)) • e k) Filter.atTop (nhds 0) := by
      simpa using he0.const_smul (h / (1 + γ * h))
    simpa using (h1.add h2).add h3
  have hrad : 0 < (h / (1 + γ * h)) * r := mul_pos hlam hr
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz0 ((h / (1 + γ * h)) * r) hrad
  let k0 := max K 1
  have hthreshold : ∀ x : H, ‖x‖ ≤ (h / (1 + γ * h)) * r → prox x = 0 :=
    (lem_1 r (h / (1 + γ * h)) φ prox hdf hlam (def_2_of_isProxPoint hprox)).2
  have hident : ∀ k ≥ k0, h⁻¹ • (x (k + 1) - x k) + β • grad (x k) = 0 := by
    intro k hk
    have hk_pos : 1 ≤ k := (le_max_right K 1).trans hk
    have hzk : ‖z k‖ ≤ (h / (1 + γ * h)) * r := by
      simpa [dist_zero_right] using le_of_lt (hK k ((le_max_left K 1).trans hk))
    have hyzero : y (k + 1) = 0 := by
      rw [hy_succ k hk_pos]
      exact hthreshold (z k) hzk
    have hd := hy_dx k hk_pos
    rw [hyzero] at hd
    have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
    have hinv_hβ : h⁻¹ * (h * β) = β := by
      rw [← mul_assoc, hinv_h, one_mul]
    rw [hd]
    simp only [zero_sub, smul_neg, smul_smul, hinv_hβ]
    module
  have hstep0 : ∀ k ≥ k0, x (k + 1) - x k = -((h * β) • grad (x k)) := by
    intro k hk
    have hid := hident k hk
    have hscaled := congrArg (fun t : H => h • t) hid
    have hc : x (k + 1) - x k + (h * β) • grad (x k) = 0 := by
      simpa [smul_add, smul_smul, mul_inv_cancel₀ hh0, one_smul] using hscaled
    exact eq_neg_of_add_eq_zero_left hc
  have hdx_tail : Summable (fun j => ‖x (k0 + j + 1) - x (k0 + j)‖ ^ 2) := by
    have hscaled := hgrad_sum.mul_left ((h * β) ^ 2)
    have htail := (summable_nat_add_iff (f := fun k => (h * β) ^ 2 * ‖grad (x k)‖ ^ 2) k0).mpr hscaled
    convert htail using 1
    ext j
    rw [Nat.add_comm j k0]
    have hstep := hstep0 (k0 + j) (by omega)
    rw [hstep]
    simp only [norm_neg, norm_smul, Real.norm_eq_abs]
    have hpos : 0 ≤ h * β := mul_nonneg hh.le hβ.le
    rw [abs_of_nonneg hpos]
    ring
  have hdx_sum : Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) := by
    have hdx_tail' : Summable (fun n => ‖x (n + k0 + 1) - x (n + k0)‖ ^ 2) := by
      simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hdx_tail
    exact (summable_nat_add_iff (f := fun k => ‖x (k + 1) - x k‖ ^ 2) k0).mp hdx_tail'
  have hs : 0 < h * β ∧ h * β < 2 / L := by
    constructor
    · exact mul_pos hh hβ
    · have h2 : h * L * β ≤ (2 * γ / (γ * β + 1)) * β := by
        exact mul_le_mul_of_nonneg_right hres hβ.le
      have h3 : (2 * γ / (γ * β + 1)) * β < 2 := by
        rw [show (2 * γ / (γ * β + 1)) * β = (2 * γ * β) / (γ * β + 1) by
          field_simp [ne_of_gt hw]]
        exact (div_lt_iff₀ hw).mpr (by nlinarith)
      have hsL : h * β * L < 2 := by
        have h4 : (h * L) * β < 2 := lt_of_le_of_lt h2 h3
        nlinarith
      exact (lt_div_iff₀ hLpos).mpr (by nlinarith [hsL])
  refine ⟨⟨k0, hident⟩, hgrad_sum, hdx_sum, ?_, ?_⟩
  · rintro ⟨hconv, xmin, hmin⟩
    let xt : ℕ → H := fun n => x (k0 + n)
    have hxt : ∀ n, xt (n + 1) = xt n - (h * β) • grad (xt n) := by
      intro n
      have hstep := hstep0 (k0 + n) (by omega)
      have hx' : x (k0 + (n + 1)) = x (k0 + n) - (h * β) • grad (x (k0 + n)) := by
        have hstep' : x (k0 + (n + 1)) - x (k0 + n) = -((h * β) • grad (x (k0 + n))) := by
          simpa [Nat.add_assoc] using hstep
        rw [sub_eq_iff_eq_add.mp hstep']
        rw [sub_eq_add_neg]
        abel
      simpa [xt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx'
    obtain ⟨xLim, hxMin, hxTail⟩ := ipahdd_c1_fixed_step_convex f grad L (h * β) xt xmin hconv hL hs hmin hxt
    have hxShift : Filter.Tendsto (fun n => toWeakSpace ℝ H (x (k0 + n))) Filter.atTop
        (nhds (toWeakSpace ℝ H xLim)) := by
      simpa [xt] using hxTail
    have hxShift' : Filter.Tendsto (fun n => toWeakSpace ℝ H (x (n + k0))) Filter.atTop
        (nhds (toWeakSpace ℝ H xLim)) := by
      simpa [Nat.add_comm] using hxShift
    exact ⟨xLim, hxMin, (Filter.tendsto_add_atTop_iff_nat k0).mp hxShift'⟩
  · intro _ hkl hbounded
    let xt : ℕ → H := fun n => x (k0 + n)
    let s : ℝ := h * β
    have hs' : 0 < s ∧ s < 2 / L := by simpa [s] using hs
    have hxt : ∀ n, xt (n + 1) = xt n - s • grad (xt n) := by
      intro n
      have hstep := hstep0 (k0 + n) (by omega)
      have hx' : x (k0 + (n + 1)) = x (k0 + n) - (h * β) • grad (x (k0 + n)) := by
        have hstep' : x (k0 + (n + 1)) - x (k0 + n) = -((h * β) • grad (x (k0 + n))) := by
          simpa [Nat.add_assoc] using hstep
        rw [sub_eq_iff_eq_add.mp hstep']
        rw [sub_eq_add_neg]
        abel
      simpa [xt, s, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx'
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
      · have hsL : s * L < 2 := (lt_div_iff₀ hLpos).mp hs'.2
        have hden : 0 < 2 * s := mul_pos (by norm_num : 0 < (2 : ℝ)) hs'.1
        have hformula : 1 / s - L / 2 = (2 - s * L) / (2 * s) := by
          field_simp [ne_of_gt hs'.1]
        rw [hformula]
        exact div_pos (by nlinarith) hden
      · intro k
        have hdes := ipahdd_c1_descent_local f grad L hL (xt k) (xt (k + 1))
        have hinner : inner ℝ (grad (xt k)) (xt (k + 1) - xt k) =
            -s * ‖grad (xt k)‖ ^ 2 := by
          rw [hxt k]
          abel_nf
          simp [inner_neg_right, real_inner_smul_right]
        have hnorm : ‖xt (k + 1) - xt k‖ ^ 2 = s ^ 2 * ‖grad (xt k)‖ ^ 2 := by
          rw [hxt k]
          abel_nf
          simp [norm_smul, abs_of_pos hs'.1]
          ring
        rw [hinner, hnorm] at hdes
        rw [hnorm]
        rw [← mul_assoc]
        have hcoef : (1 / s - L / 2) * s ^ 2 = s - (L / 2) * s ^ 2 := by
          rw [sub_mul]
          rw [show (1 / s) * s ^ 2 = s by field_simp [ne_of_gt hs'.1]]
        rw [hcoef]
        nlinarith [hdes]
    have herror : ∃ b : ℝ, 0 < b ∧
        ∀ k, ‖grad (xt (k + 1))‖ ≤ b * ‖xt (k + 1) - xt k‖ := by
      have hpos_s : 0 < 1 / s := div_pos zero_lt_one hs'.1
      refine ⟨L + 1 / s, ?_, ?_⟩
      · nlinarith
      · intro k
        have hlipk : ‖grad (xt (k + 1)) - grad (xt k)‖ ≤ L * ‖xt (k + 1) - xt k‖ := by
          simpa [dist_eq_norm] using hL.2.2 (xt (k + 1)) (xt k)
        have hnorm' : ‖xt (k + 1) - xt k‖ = s * ‖grad (xt k)‖ := by
          rw [hxt k]
          abel_nf
          simp [norm_smul, abs_of_pos hs'.1]
        have hgrad0 : ‖grad (xt k)‖ = ‖xt (k + 1) - xt k‖ / s := by
          rw [hnorm']
          field_simp [ne_of_gt hs'.1]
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
        exact Set.mem_range_self (k0 + n)
      have hxtbounded : Bornology.IsBounded (Set.range xt) := hbounded.subset hxtrange
      obtain ⟨xbar, _hxcl, kj, hkj, hxkj⟩ := tendsto_subseq_of_bounded hxtbounded
        (fun n => Set.mem_range_self n)
      have hfxkj : Filter.Tendsto (fun n => f (xt (kj n))) Filter.atTop (nhds (f xbar)) := by
        simpa [Function.comp_def] using (hdiff.continuous.tendsto xbar).comp hxkj
      exact ⟨xbar, kj, hkj, hxkj, hfxkj⟩
    obtain ⟨xLim, hxLim, hcrit⟩ := ext_thm_3_generic f grad xt s hkl hgrad_cont hxt
      hdecrease herror hbounded3
    have hxLim' : Filter.Tendsto (fun n => x (n + k0)) Filter.atTop (nhds xLim) := by
      simpa [xt, Nat.add_comm] using hxLim
    exact ⟨xLim, (Filter.tendsto_add_atTop_iff_nat k0).mp hxLim', hcrit⟩
