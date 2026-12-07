import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.algo_1

open ERealFunction

private lemma proximal_gradient_local_descent (N : ℕ)
    (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (L R : ℝ)
    (center : EuclideanSpace ℝ (Fin N))
    (hgradf : ∀ u q, HasDerivAt (fun s : ℝ ↦ f (u + s • q))
      (inner ℝ (gradf u) q) 0)
    (hgrad : ∀ y z, ‖y - center‖ ≤ R → ‖z - center‖ ≤ R →
      ‖gradf z - gradf y‖ ≤ L * ‖z - y‖)
    {y z : EuclideanSpace ℝ (Fin N)} (hy : ‖y - center‖ ≤ R)
    (hz : ‖z - center‖ ≤ R) :
    f z ≤ f y + inner ℝ (gradf y) (z - y) + (L / 2) * ‖z - y‖ ^ 2 := by
  let line : ℝ → EuclideanSpace ℝ (Fin N) := fun t => y + t • (z - y)
  let r : ℝ → ℝ := fun t =>
    f (line t) - f y - t * inner ℝ (gradf y) (z - y) -
      (L / 2) * t ^ 2 * ‖z - y‖ ^ 2
  have hr0 : r 0 = 0 := by simp [r, line]
  have hline_f (t : ℝ) : HasDerivAt (fun s : ℝ => f (line s))
      (inner ℝ (gradf (line t)) (z - y)) t := by
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have houter : HasDerivAt (fun s : ℝ => f (line t + s • (z - y)))
        (inner ℝ (gradf (line t)) (z - y)) (t - t) := by
      simpa only [sub_self] using hgradf (line t) (z - y)
    have hcomp := houter.comp_of_eq t hshift (by simp)
    have heq : (fun s : ℝ => f (line t + (s - t) • (z - y))) =
        (fun s : ℝ => f (line s)) := by
      funext s
      congr 1
      simp [line]
      module
    change HasDerivAt (fun s : ℝ => f (line t + (s - t) • (z - y)))
      (inner ℝ (gradf (line t)) (z - y) * 1) t at hcomp
    rw [heq] at hcomp
    simpa using hcomp
  have hr_deriv (t : ℝ) : HasDerivAt r
      (inner ℝ (gradf (line t) - gradf y) (z - y) - L * t * ‖z - y‖ ^ 2) t := by
    have h1 := hline_f t
    have h2 : HasDerivAt (fun _ : ℝ => f y) 0 t := hasDerivAt_const t (f y)
    have h3 : HasDerivAt (fun s : ℝ => s * inner ℝ (gradf y) (z - y))
        (inner ℝ (gradf y) (z - y)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradf y) (z - y))
    have h4 : HasDerivAt (fun s : ℝ => (L / 2) * s ^ 2 * ‖z - y‖ ^ 2)
        (L * t * ‖z - y‖ ^ 2) t := by
      have hs : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (hs.const_mul (L / 2)).mul_const (‖z - y‖ ^ 2) using 1
      all_goals ring
    simpa [r, sub_sub, inner_sub_left] using ((h1.sub h2).sub h3).sub h4
  have hr_diff (t : ℝ) : DifferentiableAt ℝ r t := (hr_deriv t).differentiableAt
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr fun t => (hr_diff t).continuousAt
  have hline_ball {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖line t - center‖ ≤ R := by
    have hline : line t - center = (1 - t) • (y - center) + t • (z - center) := by
      dsimp [line]
      module
    rw [hline]
    calc
      _ ≤ ‖(1 - t) • (y - center)‖ + ‖t • (z - center)‖ := norm_add_le _ _
      _ = (1 - t) * ‖y - center‖ + t * ‖z - center‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1),
          abs_of_nonneg ht0]
      _ ≤ R := by nlinarith
  have hr_deriv_nonpos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
      inner ℝ (gradf (line t) - gradf y) (z - y) - L * t * ‖z - y‖ ^ 2 ≤ 0 := by
    have hlip := hgrad y (line t) hy (hline_ball ht0.le ht1.le)
    have hdist : line t - y = t • (z - y) := by simp [line]
    rw [hdist, norm_smul] at hlip
    simp only [Real.norm_eq_abs, abs_of_pos ht0] at hlip
    have hinner := real_inner_le_norm (gradf (line t) - gradf y) (z - y)
    nlinarith [norm_nonneg (z - y)]
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope r (by norm_num : (0 : ℝ) < 1)
    hr_cont.continuousOn (fun t _ => (hr_diff t).differentiableWithinAt)
  have hderiv_c : deriv r c =
      inner ℝ (gradf (line c) - gradf y) (z - y) - L * c * ‖z - y‖ ^ 2 :=
    (hr_deriv c).deriv
  have hderiv_nonpos : deriv r c ≤ 0 := by
    rw [hderiv_c]
    exact hr_deriv_nonpos hc.1 hc.2
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hr0, sub_zero] at hc_eq
  have hr1 : r 1 ≤ 0 := by linarith
  dsimp [r, line] at hr1
  have hline1 : y + (z - y) = z := by module
  simp only [one_smul] at hr1
  rw [hline1] at hr1
  ring_nf at hr1 ⊢
  linarith

/-- The discrete energy descent estimate for the proximal-gradient algorithm. -/
theorem proximal_gradient_energy_descent (N : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (W : ℕ → ℝ) (x u : ℕ → EuclideanSpace ℝ (Fin N))
    (gradf : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (h L γ : ℝ) (hh : 0 < h) (_hL : 0 ≤ L)
    (center : EuclideanSpace ℝ (Fin N)) (R : ℝ)
    (hiterates_ball : ∀ n, ‖x n - center‖ ≤ R)
    (hgradf : ∀ y, HasGradientAt f (gradf y) y)
    (hgrad : ∀ y z, ‖y - center‖ ≤ R → ‖z - center‖ ≤ R →
      ‖gradf z - gradf y‖ ≤ L * ‖z - y‖)
    (hbelow : ∃ m, ∀ y, m ≤ f y)
    (hdamping : IsDampingPotential φ)
    (hφ_growth : ∀ q : EuclideanSpace ℝ (Fin N), γ * ‖q‖ ^ 2 ≤ φ q)
    (hiterate : ∀ n, x (n + 1) - x n = h • u n)
    (hupdate : ∀ n, x (n + 2) = proximalGradientUpdate φ f hdamping h hh (x n) (x (n + 1)))
    (hW : ∃ C : ℝ, ∀ n, W n = f (x (n + 1)) + ‖u n‖ ^ 2 / 2 + C) :
    (∀ n, W (n + 1) - W n + h * (γ - L * h / 2) * ‖u (n + 1)‖ ^ 2 ≤ 0) ∧
    (γ > L * h / 2 → Summable (fun n ↦ ‖u n‖ ^ 2) ∧ Filter.Tendsto u Filter.atTop (nhds 0)) := by
  obtain ⟨C, hW⟩ := hW
  have hdir (y q : EuclideanSpace ℝ (Fin N)) :
      HasDerivAt (fun s : ℝ ↦ f (y + s • q)) (inner ℝ (gradf y) q) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • q) q 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const q).const_add y)
    have hf : HasFDerivAt f (innerSL ℝ (gradf y)) (y + (0 : ℝ) • q) := by
      simpa using (hgradf y).hasFDerivAt
    simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hline
  have hdamp_lower {q w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ subdifferential φ q) :
      γ * ‖q‖ ^ 2 ≤ inner ℝ w q := by
    rw [mem_subdifferential_iff] at hw
    have hs := hw 0
    change (inner ℝ (0 - q) w : EReal) + (φ q : EReal) ≤ (φ 0 : EReal) at hs
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, hdamping.2.2.2.1,
      zero_sub, inner_neg_left, real_inner_comm w q] at hs
    linarith [hφ_growth q]
  have henergy (n : ℕ) : W (n + 1) - W n + h * (γ - L * h / 2) * ‖u (n + 1)‖ ^ 2 ≤ 0 := by
    have hprev := hiterate n
    have hnext : x (n + 2) - x (n + 1) = h • u (n + 1) := hiterate (n + 1)
    have hinput : h⁻¹ • (x (n + 1) - x n) = u n := by
      rw [hprev]
      simp [smul_smul, hh.ne']
    have hprox := hupdate n
    unfold proximalGradientUpdate at hprox
    rw [hinput, (hgradf (x (n + 1))).gradient] at hprox
    obtain ⟨p, hp, hres⟩ :
        ∃ p, x (n + 2) = x (n + 1) + h • p ∧
          h⁻¹ • (u n - h • gradf (x (n + 1)) - p) ∈ subdifferential φ p := by
      exact ⟨_, hprox, scaledProximityOperator_residual_mem _ _ _⟩
    have hpn : p = u (n + 1) := by
      have heq : h • p = h • u (n + 1) := by
        calc
          _ = x (n + 2) - x (n + 1) := by rw [hp]; abel
          _ = _ := hnext
      exact (smul_right_injective _ hh.ne') heq
    rw [hpn] at hres
    let w := h⁻¹ • (u n - h • gradf (x (n + 1)) - u (n + 1))
    have hvelocity : u (n + 1) - u n + h • w + h • gradf (x (n + 1)) = 0 := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    have hkin : ‖u (n + 1)‖ ^ 2 / 2 - ‖u n‖ ^ 2 / 2 ≤
        inner ℝ (u (n + 1) - u n) (u (n + 1)) := by
      have hsquare := norm_sub_sq_real (u (n + 1)) (u n)
      rw [real_inner_comm] at hsquare
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖u (n + 1) - u n‖]
    have hdes := proximal_gradient_local_descent N f gradf L R center hdir hgrad
      (hiterates_ball (n + 1)) (hiterates_ball (n + 2))
    rw [hnext, inner_smul_right, norm_smul] at hdes
    simp only [Real.norm_eq_abs, abs_of_pos hh] at hdes
    have hnormsq : (h * ‖u (n + 1)‖) ^ 2 = h ^ 2 * ‖u (n + 1)‖ ^ 2 := by ring
    rw [hnormsq] at hdes
    have hup := congrArg (fun v => inner ℝ v (u (n + 1))) hvelocity
    change inner ℝ (u (n + 1) - u n + h • w +
      h • gradf (x (n + 1))) (u (n + 1)) = inner ℝ 0 (u (n + 1)) at hup
    simp only [inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hup
    have hdamp : γ * ‖u (n + 1)‖ ^ 2 ≤ inner ℝ w (u (n + 1)) := hdamp_lower hres
    have hdamp_h := mul_le_mul_of_nonneg_left hdamp hh.le
    have hkin' : ‖u (n + 1)‖ ^ 2 / 2 - ‖u n‖ ^ 2 / 2 ≤
        ‖u (n + 1)‖ ^ 2 - inner ℝ (u n) (u (n + 1)) := by
      calc
        _ ≤ inner ℝ (u (n + 1) - u n) (u (n + 1)) := hkin
        _ = _ := by rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hraw : f (x (n + 2)) - f (x (n + 1)) +
        (‖u (n + 1)‖ ^ 2 / 2 - ‖u n‖ ^ 2 / 2) +
        h * γ * ‖u (n + 1)‖ ^ 2 - L / 2 * (h ^ 2 * ‖u (n + 1)‖ ^ 2) ≤ 0 := by
      linarith only [hkin', hdes, hup, hdamp_h]
    rw [hW (n + 1), hW n]
    have hidx : n + 1 + 1 = n + 2 := by omega
    rw [hidx]
    nlinarith [hraw]
  refine ⟨henergy, ?_⟩
  intro hstrict
  let c : ℝ := h * (γ - L * h / 2)
  have hc : 0 < c := by dsimp [c]; nlinarith
  obtain ⟨m, hm⟩ := hbelow
  have hstep (n : ℕ) : c * ‖u (n + 1)‖ ^ 2 ≤ W n - W (n + 1) := by
    dsimp [c]
    linarith [henergy n]
  have hWlower (n : ℕ) : m + C ≤ W n := by
    rw [hW n]
    nlinarith [hm (x (n + 1)), sq_nonneg ‖u n‖]
  have htelescope (k : ℕ) : c * (Finset.range k).sum (fun i => ‖u (i + 1)‖ ^ 2) ≤ W 0 - W k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hs := hstep k
      nlinarith
  have hsum (k : ℕ) :
      c * (Finset.range k).sum (fun i => ‖u (i + 1)‖ ^ 2) ≤ W 0 - (m + C) := by
    exact (htelescope k).trans (sub_le_sub_left (hWlower k) _)
  have hsum_range : ∀ k : ℕ,
      (Finset.range k).sum (fun i => ‖u (i + 1)‖ ^ 2) ≤ (W 0 - (m + C)) / c := by
    intro k
    apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using hsum k
  have htail : Summable (fun i => ‖u (i + 1)‖ ^ 2) :=
    summable_of_sum_range_le (fun i => sq_nonneg _) hsum_range
  have hsumm : Summable (fun i => ‖u i‖ ^ 2) :=
    (summable_nat_add_iff (f := fun i => ‖u i‖ ^ 2) 1).mp htail
  refine ⟨hsumm, ?_⟩
  have hsq := hsumm.tendsto_atTop_zero
  have hnorm := (Real.continuous_sqrt.tendsto 0).comp hsq
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg] using hnorm
