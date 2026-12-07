import Mathlib
import Foundation.Analysis.ExtendedRealFunctions
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.algo_2
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_lem_3
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_3

namespace AttouchChbaniRiahi2019

open Filter

private theorem theta_nonneg_local (g : ℕ → ℝ) (θ : ℝ) (θk : ℕ → ℝ)
    (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (hθk : ∀ k ≥ 1,
      θk k = 1 / g k + θ * (1 / g (k - 1) - 1 / g k - 1)) :
    ∀ k ≥ 1, 0 ≤ θk k := by
  intro k hk
  rw [hθk k hk]
  have hgk : 0 < g k := (hg k).1
  have hgkm1 : 0 < g (k - 1) := (hg (k - 1)).1
  have hrecip_k : 1 ≤ 1 / g k := by
    apply (le_div_iff₀ hgk).mpr
    simpa using (hg k).2
  have hrecip_km1 : 1 ≤ 1 / g (k - 1) := by
    apply (le_div_iff₀ hgkm1).mpr
    simpa using (hg (k - 1)).2
  have hfirst : 0 ≤ (1 - θ) * (1 / g k) :=
    mul_nonneg (sub_nonneg.mpr hθ.2) (div_nonneg zero_le_one hgk.le)
  have hsecond : 0 ≤ θ * (1 / g (k - 1) - 1) :=
    mul_nonneg hθ.1 (sub_nonneg.mpr hrecip_km1)
  nlinarith

private theorem subdiff_at_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (eps : ℝ) (p u y : H)
    (hp : p ∈ epsilonSubdifferentialEReal Φ eps u)
    {fy : ℝ} (hy : Φ y = ↑fy) :
    fy + eps ≥ (Φ u).toReal + inner ℝ p (y - u) := by
  obtain ⟨fu, hu, hsupport⟩ := hp
  have hineq := hsupport y
  rw [hy] at hineq
  rw [hu, EReal.toReal_coe]
  exact sub_le_iff_le_add.mp (EReal.coe_le_coe_iff.mp hineq)

private theorem summable_nonneg_bounded_tail_local {f : ℕ → ℝ}
    (h0 : ∀ n, 0 ≤ f n) (C : ℝ)
    (hC : ∀ N, (Finset.range N).sum f ≤ C) : Summable f := by
  exact summable_of_sum_range_le h0 (by
    intro N
    simpa using hC N)

private theorem summable_shift_tail_local {f : ℕ → ℝ} (K : ℕ)
    (h : Summable (fun n => f (K + n))) : Summable f := by
  apply (summable_nat_add_iff (f := f) K).mp
  simpa [Nat.add_comm] using h

private theorem energy_telescope_tail_local {E u v : ℕ → ℝ} {K N : ℕ}
    (hKN : K ≤ N) (hstep : ∀ j ≥ K, E (j + 1) ≤ E j + u j + v j) :
    E (N + 1) ≤ E K + (∑ j ∈ Finset.Icc K N, u j) + ∑ j ∈ Finset.Icc K N, v j := by
  induction N, hKN using Nat.le_induction with
  | base =>
      simp
      linarith [hstep K le_rfl]
  | succ N hKN ih =>
      rw [Finset.sum_Icc_succ_top (f := u) (by omega),
        Finset.sum_Icc_succ_top (f := v) (by omega)]
      linarith [hstep (N + 1) (by omega)]

private theorem dissipation_telescope_tail_local {E w u v : ℕ → ℝ} {K N : ℕ}
    (hKN : K ≤ N) (hstep : ∀ j ≥ K, w j ≤ E j - E (j + 1) + u j + v j) :
    (∑ j ∈ Finset.Icc K N, w j) ≤ E K - E (N + 1) +
      (∑ j ∈ Finset.Icc K N, u j) + ∑ j ∈ Finset.Icc K N, v j := by
  induction N, hKN using Nat.le_induction with
  | base =>
      simp
      linarith [hstep K le_rfl]
  | succ N hKN ih =>
      rw [Finset.sum_Icc_succ_top (f := w) (by omega),
        Finset.sum_Icc_succ_top (f := u) (by omega),
        Finset.sum_Icc_succ_top (f := v) (by omega)]
      linarith [hstep (N + 1) (by omega)]

private theorem coefficient_nonneg_local (g ell θk : ℕ → ℝ) (θ : ℝ)
    (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (hell : ∀ k, 0 < ell k)
    (hθk : ∀ k ≥ 1,
      θk k = 1 / g k + θ * (1 / g (k - 1) - 1 / g k - 1))
    (hgrowth : ∃ k1, ∀ k ≥ k1,
      ell (k + 1) ≤ g (k + 1) / g k * (θk (k + 1) + 1) / θk (k + 2) * ell k) :
    ∃ K, ∀ k ≥ K,
      0 ≤ ell (k - 1) / g (k - 1) * (1 + θk k) - ell k / g k * θk (k + 1) := by
  rcases hgrowth with ⟨k1, hgrowth⟩
  refine ⟨k1 + 1, fun k hk => ?_⟩
  have hkm1 : k - 1 ≥ k1 := by omega
  have hgr := hgrowth (k - 1) hkm1
  have hkone : 1 ≤ k := by omega
  simp [Nat.sub_add_cancel hkone] at hgr
  have hidx : k - 1 + 2 = k + 1 := by omega
  rw [hidx] at hgr
  have hkpos : 1 ≤ k + 1 := by omega
  have htheta_nonneg : 0 ≤ θk (k + 1) :=
    theta_nonneg_local g θ θk hg hθ hθk (k + 1) hkpos
  have htheta_ne : θk (k + 1) ≠ 0 := by
    intro hz
    rw [hz] at hgr
    simp at hgr
    exact (not_le_of_gt (hell k)) hgr
  have htheta_pos : 0 < θk (k + 1) := lt_of_le_of_ne htheta_nonneg (Ne.symm htheta_ne)
  have hscaled := mul_le_mul_of_nonneg_right hgr htheta_nonneg
  have hgk : 0 < g k := (hg k).1
  have hgkm1_ne : g (k - 1) ≠ 0 := ne_of_gt (hg (k - 1)).1
  have htheta_ne' : θk (k + 1) ≠ 0 := ne_of_gt htheta_pos
  have hscale :
      (g k / g (k - 1) * (θk k + 1) / θk (k + 1) * ell (k - 1)) * θk (k + 1) =
        g k * (ell (k - 1) / g (k - 1) * (1 + θk k)) := by
    field_simp
    ring
  rw [hscale] at hscaled
  have hdiv : ell k / g k * θk (k + 1) ≤
      ell (k - 1) / g (k - 1) * (1 + θk k) := by
    have hleft : ell k / g k * θk (k + 1) =
        (ell k * θk (k + 1)) / g k := by
      field_simp
    rw [hleft]
    apply (div_le_iff₀ hgk).mpr
    convert hscaled using 1 <;> ring
  linarith

/-- The energy-based value estimate of Theorem 6.1. -/
theorem theorem_6_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → EReal) (m : ℝ) (x : ℕ → H) (r : ℕ → H) (ε : ℕ → ℝ)
    (g ell : ℕ → ℝ) (θ : ℝ)
    (_hproper : ERealFunction.IsProper Φ)
    (hlsc : LowerSemicontinuous Φ)
    (hconvex : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)}) (hε : ∀ k, 0 ≤ ε k)
    (hmin : ∃ xstar : H, Φ xstar = (m : EReal) ∧ ∀ y, Φ xstar ≤ Φ y)
    (hg : ∀ k, 0 < g k ∧ g k ≤ 1) (hθ : 0 ≤ θ ∧ θ ≤ 1)
    (hell : ∀ k, 0 < ell k)
    (θk : ℕ → ℝ) (hθk : ∀ k ≥ 1, θk k = 1 / g k + θ * (1 / g (k - 1) - 1 / g k - 1))
    (hgrowth : ∃ k1, ∀ k ≥ k1, ell (k + 1) ≤ g (k + 1) / g k * (θk (k + 1) + 1) / θk (k + 2) * ell k)
    (herrors : Summable (fun k => (1 + θk (k + 1)) * ‖r k‖) ∧
      Summable (fun k => (1 + θk (k + 1)) * ell k * ε k / g k))
    (halgo : ∀ k ≥ 1, (g k * (1 + θk (k + 1)) / ell k) •
      (x k + (θk k / (1 + θk (k + 1))) • (x k - x (k - 1)) - x (k + 1) - r k) ∈
      epsilonSubdifferentialEReal Φ (ε k) (x (k + 1))) :
  (∀ k ≥ 2, Φ (x k) = ((Φ (x k)).toReal : EReal)) ∧
  (∃ C : ℝ, ∀ᶠ k in atTop, |(Φ (x k)).toReal - m| ≤
    C * g (k - 1) / (ell (k - 1) * (1 + θk k))) ∧
    (∃ K, ∀ k ≥ K, 0 ≤ ell (k - 1) / g (k - 1) * (1 + θk k) - ell k / g k * θk (k + 1)) ∧
    Summable (fun n => (ell (n + 1) / g (n + 1) * (1 + θk (n + 2)) -
      ell (n + 2) / g (n + 2) * θk (n + 3)) * ((Φ (x (n + 2))).toReal - m)) := by
  rcases hmin with ⟨xstar, hxstar, hxstar_min⟩
  have hfinite : ∀ k ≥ 2, Φ (x k) = ((Φ (x k)).toReal : EReal) := by
    intro k hk
    obtain ⟨f, hf, _⟩ := halgo (k - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hf
    rw [hf, EReal.toReal_coe]
  have hcoefficient := coefficient_nonneg_local g ell θk θ hg hθ hell hθk hgrowth
  let q : ℕ → ℝ := fun k => 1 + θk (k + 1)
  let a : ℕ → ℝ := fun k => ell k / g k
  let gap : ℕ → ℝ := fun k => (Φ (x k)).toReal - m
  let y : ℕ → H := fun k =>
    x k + (θk k / q k) • (x k - x (k - 1))
  let z : ℕ → H := fun k => x k + θk k • (x k - x (k - 1))
  let d : ℕ → ℝ := fun k =>
    a (k - 1) * (1 + θk k) - a k * θk (k + 1)
  let E : ℕ → ℝ := fun k =>
    a (k - 1) * (1 + θk k) * gap k + (1 / 2) * ‖z k - xstar‖ ^ 2
  have hq_pos : ∀ k, 0 < q k := by
    intro k
    dsimp [q]
    have htheta : 0 ≤ θk (k + 1) :=
      theta_nonneg_local g θ θk hg hθ hθk (k + 1) (by omega)
    linarith
  have ha_pos : ∀ k, 0 < a k := by
    intro k
    dsimp [a]
    exact div_pos (hell k) (hg k).1
  have hgap : ∀ k ≥ 2, 0 ≤ gap k := by
    intro k hk
    have hle := hxstar_min (x k)
    rw [hxstar, hfinite k hk] at hle
    exact sub_nonneg.mpr (EReal.coe_le_coe_iff.mp hle)
  have hE_nonneg : ∀ k ≥ 2, 0 ≤ E k := by
    intro k hk
    dsimp [E]
    have htheta : 0 ≤ θk k := theta_nonneg_local g θ θk hg hθ hθk k (by omega)
    have hmain : 0 ≤ a (k - 1) * (1 + θk k) * gap k := by
      exact mul_nonneg (mul_nonneg (ha_pos (k - 1)).le (by linarith)) (hgap k hk)
    positivity
  have hscalar : ∀ k, (θk (k + 1) + 1) * (θk k / q k) = θk k := by
    intro k
    have hq_ne : q k ≠ 0 := ne_of_gt (hq_pos k)
    have hq : θk (k + 1) + 1 = q k := by
      dsimp [q]
      ring
    calc
      (θk (k + 1) + 1) * (θk k / q k) =
          ((θk (k + 1) + 1) / q k) * θk k := by ring
      _ = θk k := by rw [hq, div_self hq_ne, one_mul]
  have hzy : ∀ k, θk (k + 1) • (y k - x k) + y k = z k := by
    intro k
    calc
      θk (k + 1) • (y k - x k) + y k =
          x k + ((θk (k + 1) + 1) * (θk k / q k)) • (x k - x (k - 1)) := by
            dsimp [y]
            module
      _ = x k + θk k • (x k - x (k - 1)) := by rw [hscalar]
      _ = z k := by rfl
  have hznext : ∀ k, θk (k + 1) • (x (k + 1) - x k) + x (k + 1) = z (k + 1) := by
    intro k
    dsimp [z]
    module
  have hdiff : ∀ k, z (k + 1) - z k = q k • (x (k + 1) - y k) := by
    intro k
    rw [← hznext k, ← hzy k]
    dsimp [q]
    module
  have hshift : ∀ k, z (k + 1) - xstar =
      (z k - xstar) + q k • (x (k + 1) - y k) := by
    intro k
    calc
      z (k + 1) - xstar = (z (k + 1) - z k) + (z k - xstar) := by abel
      _ = (z k - xstar) + q k • (x (k + 1) - y k) := by rw [hdiff]; abel
  have hinner_norm : ∀ k,
      inner ℝ (x (k + 1) - y k) (z k - xstar) =
        (‖z (k + 1) - xstar‖ ^ 2 - ‖z k - xstar‖ ^ 2) / (2 * q k) -
          q k * ‖x (k + 1) - y k‖ ^ 2 / 2 := by
    intro k
    have hq_ne : q k ≠ 0 := ne_of_gt (hq_pos k)
    have hsquare : ‖z (k + 1) - xstar‖ ^ 2 =
        ‖z k - xstar‖ ^ 2 + 2 * q k * inner ℝ (x (k + 1) - y k) (z k - xstar) +
          (q k) ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
      rw [hshift k, norm_add_sq_real]
      rw [real_inner_smul_right, real_inner_comm]
      simp [norm_smul, abs_of_pos (hq_pos k)]
      ring
    field_simp [hq_ne]
    nlinarith [hsquare]
  have hsub_x : ∀ k ≥ 2,
      (Φ (x k)).toReal + ε k ≥ (Φ (x (k + 1))).toReal +
        inner ℝ ((g k * q k / ell k) • (y k - x (k + 1) - r k)) (x k - x (k + 1)) := by
    intro k hk
    apply subdiff_at_local Φ (ε k) _ (x (k + 1)) (x k) _ (hfinite k hk)
    simpa [q, y] using halgo k (by omega)
  have hsub_star : ∀ k ≥ 1,
      m + ε k ≥ (Φ (x (k + 1))).toReal +
        inner ℝ ((g k * q k / ell k) • (y k - x (k + 1) - r k))
          (xstar - x (k + 1)) := by
    intro k hk
    apply subdiff_at_local Φ (ε k) _ (x (k + 1)) xstar _ hxstar
    simpa [q, y] using halgo k hk
  /- Attempted one-step energy derivation; see round-5 feedback for the remaining
     scalar normalization issue after the checked vector identity. -/
  /- have hone_step : ∀ k ≥ 1,
      E (k + 1) + d k * gap k + q k * inner ℝ (r k) (z (k + 1) - xstar) ≤
        E k + a k * q k * ε k := by
    intro k hk
    have htheta : 0 ≤ θk (k + 1) :=
      theta_nonneg_local g θ θk hg hθ hθk (k + 1) (by omega)
    have hx := mul_le_mul_of_nonneg_left (hsub_x k hk) htheta
    have hs := hsub_star k hk
    have hcombine :
        θk (k + 1) * (Φ (x k) + ε k) + (Φ xstar + ε k) ≥
          θk (k + 1) * (Φ (x (k + 1)) +
            inner ℝ ((g k * q k / ell k) • (y k - x (k + 1) - r k))
              (x k - x (k + 1))) +
          (Φ (x (k + 1)) +
            inner ℝ ((g k * q k / ell k) • (y k - x (k + 1) - r k))
              (xstar - x (k + 1))) := by
      linarith
    have hscale_pos : 0 < ell k / (g k * q k) := by
      exact div_pos (hell k) (mul_pos (hg k).1 (hq_pos k))
    have hscaled := mul_le_mul_of_nonneg_left hcombine hscale_pos.le
    have hcancel : (ell k / (g k * q k)) * (g k * q k / ell k) = 1 := by
      field_simp [ne_of_gt (hell k), ne_of_gt (hg k).1, ne_of_gt (hq_pos k)]
    have hleft :
        inner ℝ (y k - x (k + 1) - r k)
          (θk (k + 1) • (x k - x (k + 1)) + (xstar - x (k + 1))) =
          inner ℝ (x (k + 1) - y k) (z k - xstar) +
            inner ℝ (r k) (z (k + 1) - xstar) +
              q k * ‖x (k + 1) - y k‖ ^ 2 := by
      have hvector : θk (k + 1) • (x k - x (k + 1)) + (xstar - x (k + 1)) =
          -(z (k + 1) - xstar) := by
        rw [← hznext k]
        module
      rw [hvector, inner_neg_right]
      have hsplit :
          -inner ℝ (y k - x (k + 1) - r k) (z (k + 1) - xstar) =
            inner ℝ (x (k + 1) - y k) (z (k + 1) - xstar) +
              inner ℝ (r k) (z (k + 1) - xstar) := by
        simp only [inner_sub_left]
        ring
      rw [hsplit, hshift k, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    simp only [real_inner_smul_left] at hscaled
    have hscaled' :
        (ell k / (g k * q k)) *
            ((θk (k + 1) + 1) * Φ (x (k + 1)) +
              (g k * q k / ell k) *
                inner ℝ (y k - x (k + 1) - r k)
                  (θk (k + 1) • (x k - x (k + 1)) + (xstar - x (k + 1)))) ≤
          (ell k / (g k * q k)) *
            (θk (k + 1) * (Φ (x k) + ε k) + (Φ xstar + ε k)) := by
      convert hscaled using 1 <;>
        rw [inner_add_right, real_inner_smul_right] <;> ring_nf
    rw [hleft] at hscaled'
    have hpreweighted :
        a k * q k * ε k + a k * θk (k + 1) * gap k +
            0 ≥ a k * q k * gap (k + 1) +
            q k * (inner ℝ (x (k + 1) - y k) (z k - xstar) +
              inner ℝ (r k) (z (k + 1) - xstar) +
              q k * ‖x (k + 1) - y k‖ ^ 2) := by
      rw [hxstar] at hscaled'
      rw [show Φ (x k) = gap k + m by dsimp [gap]; ring,
        show Φ (x (k + 1)) = gap (k + 1) + m by dsimp [gap]; ring] at hscaled'
      dsimp [a]
      have hqscaled := mul_le_mul_of_nonneg_left hscaled' (hq_pos k).le
      dsimp [s, q] at hqscaled ⊢
      field_simp [ne_of_gt (hg k).1, ne_of_gt (hq_pos k), ne_of_gt (hell k)] at hqscaled ⊢
      nlinarith [hqscaled]
    rw [hinner_norm k] at hpreweighted
    have hsq : 0 ≤ (q k / 2) * ‖x (k + 1) - y k‖ ^ 2 := by positivity
    dsimp [E, d]
    field_simp [ne_of_gt (hq_pos k)] at hpreweighted
    nlinarith [hpreweighted] -/
  have hone_step : ∀ k ≥ 2,
      E (k + 1) + d k * gap k + q k * inner ℝ (r k) (z (k + 1) - xstar) ≤
        E k + a k * q k * ε k := by
    intro k hk
    have htheta : 0 ≤ θk (k + 1) :=
      theta_nonneg_local g θ θk hg hθ hθk (k + 1) (by omega)
    have hcombine :
        θk (k + 1) * ((Φ (x k)).toReal + ε k) + (m + ε k) ≥
          θk (k + 1) * ((Φ (x (k + 1))).toReal +
            inner ℝ ((g k * q k / ell k) • (y k - x (k + 1) - r k))
              (x k - x (k + 1))) +
          ((Φ (x (k + 1))).toReal +
            inner ℝ ((g k * q k / ell k) • (y k - x (k + 1) - r k))
              (xstar - x (k + 1))) := by
      have hx := mul_le_mul_of_nonneg_left (hsub_x k hk) htheta
      have hs := hsub_star k (by omega)
      linarith
    let s : ℝ := ell k / (g k * q k)
    have hs_pos : 0 < s := by
      dsimp [s]
      exact div_pos (hell k) (mul_pos (hg k).1 (hq_pos k))
    have hcancel : s * (g k * q k / ell k) = 1 := by
      dsimp [s]
      field_simp [ne_of_gt (hell k), ne_of_gt (hg k).1, ne_of_gt (hq_pos k)]
    have hscaled := mul_le_mul_of_nonneg_left hcombine hs_pos.le
    simp only [real_inner_smul_left] at hscaled
    have hleft :
        inner ℝ (y k - x (k + 1) - r k)
          (θk (k + 1) • (x k - x (k + 1)) + (xstar - x (k + 1))) =
          inner ℝ (x (k + 1) - y k) (z k - xstar) +
            inner ℝ (r k) (z (k + 1) - xstar) +
              q k * ‖x (k + 1) - y k‖ ^ 2 := by
      have hvector : θk (k + 1) • (x k - x (k + 1)) + (xstar - x (k + 1)) =
          -(z (k + 1) - xstar) := by
        rw [← hznext k]
        module
      rw [hvector, inner_neg_right]
      have hsplit :
          -inner ℝ (y k - x (k + 1) - r k) (z (k + 1) - xstar) =
            inner ℝ (x (k + 1) - y k) (z (k + 1) - xstar) +
              inner ℝ (r k) (z (k + 1) - xstar) := by
        simp only [inner_sub_left]
        ring
      rw [hsplit, hshift k, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hscaled' :
        s * ((θk (k + 1) + 1) * (Φ (x (k + 1))).toReal +
          (g k * q k / ell k) *
            inner ℝ (y k - x (k + 1) - r k)
              (θk (k + 1) • (x k - x (k + 1)) + (xstar - x (k + 1)))) ≤
          s * (θk (k + 1) * ((Φ (x k)).toReal + ε k) + (m + ε k)) := by
      convert hscaled using 1 <;>
        rw [inner_add_right, real_inner_smul_right] <;> ring_nf
    rw [hleft] at hscaled'
    have hpreweighted :
        a k * q k * ε k + a k * θk (k + 1) * gap k ≥
          a k * q k * gap (k + 1) +
            q k * (inner ℝ (x (k + 1) - y k) (z k - xstar) +
              inner ℝ (r k) (z (k + 1) - xstar) +
                q k * ‖x (k + 1) - y k‖ ^ 2) := by
      rw [show (Φ (x k)).toReal = gap k + m by dsimp [gap]; ring,
        show (Φ (x (k + 1))).toReal = gap (k + 1) + m by dsimp [gap]; ring] at hscaled'
      have hqscaled := mul_le_mul_of_nonneg_left hscaled' (hq_pos k).le
      have hleft_scalar :
          q k * (s * (θk (k + 1) * (gap k + m + ε k) + (m + ε k))) =
            a k * q k * m + a k * q k * ε k + a k * θk (k + 1) * gap k := by
        change q k * (ell k / (g k * q k) *
          (θk (k + 1) * (gap k + m + ε k) + (m + ε k))) = _
        dsimp [a, q]
        field_simp [ne_of_gt (hg k).1, ne_of_gt (hq_pos k), ne_of_gt (hell k)]
        ring
      have hright_scalar :
          q k * (s * ((θk (k + 1) + 1) * (gap (k + 1) + m) +
            (g k * q k / ell k) *
              (inner ℝ (x (k + 1) - y k) (z k - xstar) +
                inner ℝ (r k) (z (k + 1) - xstar) +
                  q k * ‖x (k + 1) - y k‖ ^ 2))) =
            a k * q k * m + a k * q k * gap (k + 1) +
              q k * (inner ℝ (x (k + 1) - y k) (z k - xstar) +
                inner ℝ (r k) (z (k + 1) - xstar) +
                  q k * ‖x (k + 1) - y k‖ ^ 2) := by
        change q k * (ell k / (g k * q k) *
          ((θk (k + 1) + 1) * (gap (k + 1) + m) +
            (g k * q k / ell k) * _)) = _
        dsimp [a, q]
        field_simp [ne_of_gt (hg k).1, ne_of_gt (hq_pos k), ne_of_gt (hell k)]
        ring
      have hqscaled := mul_le_mul_of_nonneg_left hscaled' (hq_pos k).le
      rw [hright_scalar, hleft_scalar] at hqscaled
      linarith
    rw [hinner_norm k] at hpreweighted
    have hsq : 0 ≤ (q k / 2) * ‖x (k + 1) - y k‖ ^ 2 := by positivity
    dsimp [E, d]
    field_simp [ne_of_gt (hq_pos k)] at hpreweighted
    nlinarith [hpreweighted, hsq]
  rcases hcoefficient with ⟨K0, hK0⟩
  let K : ℕ := max 2 K0
  let u : ℕ → ℝ := fun k => q k * ‖r k‖
  let v : ℕ → ℝ := fun k => a k * q k * ε k
  have hu_sum : Summable u := by
    simpa [u, q] using herrors.1
  have hv_sum : Summable v := by
    convert herrors.2 using 1
    ext k
    dsimp [v, a, q]
    field_simp [ne_of_gt (hg k).1]
  have htail_step : ∀ k ≥ K,
      E (k + 1) ≤ E k + u k * ‖z (k + 1) - xstar‖ + v k := by
    intro k hk
    have hktwo : 2 ≤ k := le_trans (le_max_left _ _) hk
    have hkK0 : K0 ≤ k := le_trans (le_max_right _ _) hk
    have hd_nonneg : 0 ≤ d k * gap k := by
      have hd : 0 ≤ d k := by
        dsimp [d, a]
        exact hK0 k hkK0
      exact mul_nonneg hd (hgap k hktwo)
    have hneg_inner : -inner ℝ (r k) (z (k + 1) - xstar) ≤
        ‖r k‖ * ‖z (k + 1) - xstar‖ := by
      calc
        -inner ℝ (r k) (z (k + 1) - xstar) ≤ |inner ℝ (r k) (z (k + 1) - xstar)| := neg_le_abs _
        _ ≤ ‖r k‖ * ‖z (k + 1) - xstar‖ := abs_real_inner_le_norm _ _
    have hqneg := mul_le_mul_of_nonneg_left hneg_inner (hq_pos k).le
    have hstep := hone_step k hktwo
    calc
      E (k + 1) ≤ E k + a k * q k * ε k - d k * gap k -
          q k * inner ℝ (r k) (z (k + 1) - xstar) := by linarith
      _ ≤ E k + q k * ‖r k‖ * ‖z (k + 1) - xstar‖ + a k * q k * ε k := by
        nlinarith
      _ = E k + u k * ‖z (k + 1) - xstar‖ + v k := by
        dsimp [u, v]
  have henergy_tail : ∀ N ≥ K,
      E (N + 1) ≤ E K + (∑ j ∈ Finset.Icc K N, u j * ‖z (j + 1) - xstar‖) +
        ∑ j ∈ Finset.Icc K N, v j := by
    intro N hKN
    exact energy_telescope_tail_local hKN (fun j hj => htail_step j hj)
  have hbound_z : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≥ K, ‖z k - xstar‖ ≤ M := by
    have hv_nonneg : ∀ j, 0 ≤ v j := by
      intro j
      dsimp [v]
      exact mul_nonneg (mul_nonneg (ha_pos j).le (hq_pos j).le) (hε j)
    let V : ℝ := ∑' j, v j
    have hV_nonneg : 0 ≤ V := by
      dsimp [V]
      exact tsum_nonneg hv_nonneg
    have hv_Icc : ∀ N, (∑ j ∈ Finset.Icc K N, v j) ≤ V := by
      intro N
      exact hv_sum.sum_le_tsum _ (fun j _ => hv_nonneg j)
    let C0 : ℝ := 2 * (E K + V)
    have hC0 : 0 ≤ C0 := by
      dsimp [C0]
      have hEK : 0 ≤ E K := hE_nonneg K (le_max_left _ _)
      nlinarith
    have hnorm_sq : ∀ N ≥ K,
        ‖z (N + 1) - xstar‖ ^ 2 ≤ C0 +
          ∑ j ∈ Finset.Icc K N, (2 * u j) * ‖z (j + 1) - xstar‖ := by
      intro N hNK
      have htail := henergy_tail N hNK
      have hEN : (1 / 2 : ℝ) * ‖z (N + 1) - xstar‖ ^ 2 ≤ E (N + 1) := by
        dsimp [E]
        have ht : 0 ≤ θk (N + 1) :=
          theta_nonneg_local g θ θk hg hθ hθk (N + 1) (by omega)
        have hh : 0 ≤ a N * (1 + θk (N + 1)) * gap (N + 1) := by
          exact mul_nonneg (mul_nonneg (ha_pos N).le (by linarith))
            (hgap _ (le_trans (le_max_left _ _) (by omega : K ≤ N + 1)))
        linarith
      have hvN := hv_Icc N
      have hsum : 2 * (∑ j ∈ Finset.Icc K N, u j * ‖z (j + 1) - xstar‖) =
          ∑ j ∈ Finset.Icc K N, (2 * u j) * ‖z (j + 1) - xstar‖ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      dsimp [C0]
      rw [← hsum]
      nlinarith
    let A : ℕ → ℝ := fun n => ‖z (K + n) - xstar‖
    let B : ℕ → ℝ := fun n => if n = 0 then 0 else 2 * u (K + n - 1)
    let c : ℝ := Real.sqrt C0
    have hc : 0 ≤ c := Real.sqrt_nonneg _
    have hc_sq : c ^ 2 = C0 := by
      dsimp [c]
      exact Real.sq_sqrt hC0
    have hA : ∀ n, 0 ≤ A n := fun n => norm_nonneg _
    have hu_nonneg : ∀ j, 0 ≤ u j := by
      intro j
      dsimp [u]
      exact mul_nonneg (hq_pos j).le (norm_nonneg _)
    have hB : ∀ n, 0 ≤ B n := by
      intro n
      rcases n with _ | t
      · simp [B]
      · change 0 ≤ if t + 1 = 0 then 0 else 2 * u (K + (t + 1) - 1)
        rw [if_neg (by omega : t + 1 ≠ 0)]
        have hindex : K + (t + 1) - 1 = K + t := by omega
        rw [hindex]
        exact mul_nonneg (by norm_num) (hu_nonneg (K + t))
    have hu2_shift : Summable (fun n => 2 * u (n + K)) :=
      (summable_nat_add_iff (f := fun n => 2 * u n) K).mpr
        (Summable.mul_left 2 hu_sum)
    have hu2_sum : Summable (fun n => 2 * u (K + n)) := by
      simpa only [Nat.add_comm] using hu2_shift
    have hB_shift_eq : (fun n => B (n + 1)) = fun n => 2 * u (K + n) := by
      funext n
      change (if n + 1 = 0 then 0 else 2 * u (K + (n + 1) - 1)) =
        2 * u (K + n)
      rw [if_neg (by omega : n + 1 ≠ 0)]
      have hindex : K + (n + 1) - 1 = K + n := by omega
      rw [hindex]
    have hBsum : Summable B := by
      apply (summable_nat_add_iff (f := B) 1).mp
      simpa [Nat.add_comm, hB_shift_eq] using hu2_sum
    have hreindex : ∀ t,
        (∑ j ∈ Finset.Icc K (K + t), (2 * u j) * ‖z (j + 1) - xstar‖) =
          ∑ i ∈ Finset.Icc 1 (t + 1), B i * A i := by
      intro t
      apply Finset.sum_bij (fun j _ => j - K + 1)
      · intro j hj
        simp only [Finset.mem_Icc] at hj ⊢
        omega
      · intro j hj l hl heq
        simp only [Finset.mem_Icc] at hj hl
        omega
      · intro i hi
        simp only [Finset.mem_Icc] at hi
        refine ⟨K + i - 1, ?_, ?_⟩
        · simp only [Finset.mem_Icc]
          omega
        · omega
      · intro j hj
        have hjK : K ≤ j := (Finset.mem_Icc.mp hj).1
        have hpos : j - K + 1 ≠ 0 := by omega
        have hBindex : K + (j - K + 1) - 1 = j := by omega
        have hAindex : K + (j - K + 1) = j + 1 := by omega
        change (2 * u j) * ‖z (j + 1) - xstar‖ =
          (if j - K + 1 = 0 then 0 else 2 * u (K + (j - K + 1) - 1)) *
            ‖z (K + (j - K + 1)) - xstar‖
        rw [if_neg hpos, hBindex, hAindex]
    have hAbound : ∀ n, A n ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 n, B j * A j := by
      intro n
      rcases n with _ | t
      · have hthetaK : 0 ≤ θk K :=
          theta_nonneg_local g θ θk hg hθ hθk K
            ((by decide : 1 ≤ 2).trans (le_max_left 2 K0))
        have hvalueK : 0 ≤ a (K - 1) * (1 + θk K) * gap K := by
          exact mul_nonneg (mul_nonneg (ha_pos (K - 1)).le (by linarith))
            (hgap K (le_max_left _ _))
        have hnormK : (1 / 2 : ℝ) * ‖z K - xstar‖ ^ 2 ≤ E K := by
          dsimp [E]
          linarith
        have hsqK : ‖z K - xstar‖ ^ 2 ≤ C0 := by
          dsimp [C0]
          nlinarith [hV_nonneg]
        dsimp [A]
        rw [hc_sq]
        simp [B]
        simpa using hsqK
      · have hs := hnorm_sq (K + t) (by omega)
        rw [hreindex t] at hs
        dsimp [A] at hs ⊢
        rw [hc_sq]
        simpa [C0] using hs
    have hG := discrete_gronwall A B c hA hB hc hBsum hAbound
    let M : ℝ := c + ∑' j, B j
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      exact add_nonneg hc (tsum_nonneg hB)
    refine ⟨M, hM_nonneg, ?_⟩
    intro k hk
    have h := hG (k - K)
    dsimp [A, M] at h ⊢
    simpa [Nat.add_sub_of_le hk] using h
  refine ⟨hfinite, ?_, ⟨K0, hK0⟩, ?_⟩
  · rcases hbound_z with ⟨M, hM_nonneg, hM⟩
    have hv_nonneg : ∀ j, 0 ≤ v j := by
      intro j
      dsimp [v]
      exact mul_nonneg (mul_nonneg (ha_pos j).le (hq_pos j).le) (hε j)
    let V : ℝ := ∑' j, v j
    have hV_nonneg : 0 ≤ V := by
      dsimp [V]
      exact tsum_nonneg hv_nonneg
    have hv_Icc : ∀ N, (∑ j ∈ Finset.Icc K N, v j) ≤ V := by
      intro N
      exact hv_sum.sum_le_tsum _ (fun j _ => hv_nonneg j)
    let U : ℝ := ∑' j, u j
    have hu_nonneg : ∀ j, 0 ≤ u j := by
      intro j
      dsimp [u]
      exact mul_nonneg (hq_pos j).le (norm_nonneg _)
    have hu_Icc : ∀ N, (∑ j ∈ Finset.Icc K N, u j) ≤ U := by
      intro N
      exact hu_sum.sum_le_tsum _ (fun j _ => hu_nonneg j)
    let CE : ℝ := E K + M * U + V
    have hEbound : ∀ N ≥ K, E (N + 1) ≤ CE := by
      intro N hNK
      have ht := henergy_tail N hNK
      have huM : (∑ j ∈ Finset.Icc K N, u j * ‖z (j + 1) - xstar‖) ≤
          M * U := by
        calc
          (∑ j ∈ Finset.Icc K N, u j * ‖z (j + 1) - xstar‖) ≤
              ∑ j ∈ Finset.Icc K N, u j * M := by
                apply Finset.sum_le_sum
                intro j hj
                exact mul_le_mul_of_nonneg_left (hM (j + 1) (by
                  simp only [Finset.mem_Icc] at hj
                  omega)) (hu_nonneg j)
          _ = (∑ j ∈ Finset.Icc K N, u j) * M := by rw [Finset.sum_mul]
          _ ≤ U * M := mul_le_mul_of_nonneg_right (hu_Icc N) hM_nonneg
          _ = M * U := by ring
      dsimp [CE]
      linarith [hv_Icc N]
    refine ⟨CE, Filter.eventually_atTop.2 ?_⟩
    refine ⟨K + 1, fun k hk => ?_⟩
    have hN : K ≤ k - 1 := by omega
    have hE := hEbound (k - 1) hN
    have hmain : a (k - 1) * (1 + θk k) * gap k ≤ CE := by
      have hidx : k - 1 + 1 = k := by omega
      rw [hidx] at hE
      dsimp [E] at hE
      have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z k - xstar‖ ^ 2 := by positivity
      linarith
    have ht : 0 ≤ θk k := theta_nonneg_local g θ θk hg hθ hθk k (by omega)
    have hcoef : 0 < a (k - 1) * (1 + θk k) :=
      mul_pos (ha_pos _) (by linarith)
    have hktwo : 2 ≤ k := (le_max_left 2 K0).trans (by omega : K ≤ k)
    rw [abs_of_nonneg (show 0 ≤ (Φ (x k)).toReal - m from hgap k hktwo)]
    have hrate : CE * g (k - 1) / (ell (k - 1) * (1 + θk k)) =
        CE / (a (k - 1) * (1 + θk k)) := by
      dsimp [a]
      field_simp [ne_of_gt (hell _), ne_of_gt (hg _).1]
    rw [hrate]
    exact (le_div_iff₀ hcoef).mpr (by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmain)
  · rcases hbound_z with ⟨M, hM_nonneg, hM⟩
    have hv_nonneg : ∀ j, 0 ≤ v j := by
      intro j
      dsimp [v]
      exact mul_nonneg (mul_nonneg (ha_pos j).le (hq_pos j).le) (hε j)
    have hu_nonneg : ∀ j, 0 ≤ u j := by
      intro j
      dsimp [u]
      exact mul_nonneg (hq_pos j).le (norm_nonneg _)
    let U : ℝ := ∑' j, u j
    let V : ℝ := ∑' j, v j
    have hu_Icc : ∀ N, (∑ j ∈ Finset.Icc K N, u j) ≤ U := by
      intro N
      exact hu_sum.sum_le_tsum _ (fun j _ => hu_nonneg j)
    have hv_Icc : ∀ N, (∑ j ∈ Finset.Icc K N, v j) ≤ V := by
      intro N
      exact hv_sum.sum_le_tsum _ (fun j _ => hv_nonneg j)
    let w : ℕ → ℝ := fun k => d k * gap k
    have hw_nonneg : ∀ k ≥ K, 0 ≤ w k := by
      intro k hk
      dsimp [w]
      apply mul_nonneg
      · dsimp [d, a]
        exact hK0 k (le_trans (le_max_right _ _) hk)
      · exact hgap k (le_trans (le_max_left _ _) hk)
    have hw_step : ∀ k ≥ K, w k ≤ E k - E (k + 1) + M * u k + v k := by
      intro k hk
      have hktwo : 2 ≤ k := le_trans (le_max_left _ _) hk
      have hs := hone_step k hktwo
      have hinner : -inner ℝ (r k) (z (k + 1) - xstar) ≤
          ‖r k‖ * ‖z (k + 1) - xstar‖ := by
        calc
          -inner ℝ (r k) (z (k + 1) - xstar) ≤
              |inner ℝ (r k) (z (k + 1) - xstar)| := neg_le_abs _
          _ ≤ ‖r k‖ * ‖z (k + 1) - xstar‖ := abs_real_inner_le_norm _ _
      have hqinner := mul_le_mul_of_nonneg_left hinner (hq_pos k).le
      have hz := hM (k + 1) (by omega)
      have huM : -q k * inner ℝ (r k) (z (k + 1) - xstar) ≤ M * u k := by
        dsimp [u]
        calc
          -q k * inner ℝ (r k) (z (k + 1) - xstar) =
              q k * (-inner ℝ (r k) (z (k + 1) - xstar)) := by ring
          _ ≤ q k * (‖r k‖ * ‖z (k + 1) - xstar‖) := hqinner
          _ ≤ q k * (‖r k‖ * M) := by
            have hprod : ‖r k‖ * ‖z (k + 1) - xstar‖ ≤ ‖r k‖ * M :=
              mul_le_mul_of_nonneg_left hz (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hprod (hq_pos k).le
          _ = M * u k := by ring
      dsimp [w]
      linarith
    have htail : ∀ N ≥ K,
        (∑ j ∈ Finset.Icc K N, w j) ≤ E K + M * U + V := by
      intro N hNK
      have ht := dissipation_telescope_tail_local hNK (fun j hj => hw_step j hj)
      have hEN : 0 ≤ E (N + 1) := hE_nonneg (N + 1)
        ((le_max_left 2 K0).trans (by omega : K ≤ N + 1))
      have huM : (∑ j ∈ Finset.Icc K N, M * u j) ≤ M * U := by
        calc
          (∑ j ∈ Finset.Icc K N, M * u j) = M * (∑ j ∈ Finset.Icc K N, u j) := by
            rw [Finset.mul_sum]
          _ ≤ M * U := mul_le_mul_of_nonneg_left (hu_Icc N) hM_nonneg
      linarith [hv_Icc N]
    change Summable (fun n => w (n + 2))
    apply (summable_nat_add_iff (f := w) 2).2
    apply summable_shift_tail_local (f := w) K
    refine summable_nonneg_bounded_tail_local
      (f := fun n => w (K + n)) (C := E K + M * U + V) ?_ ?_
    · intro n
      exact hw_nonneg (K + n) (by omega)
    · intro N
      by_cases hN : N = 0
      · subst N
        have hEK_nonneg : 0 ≤ E K := hE_nonneg K (le_max_left _ _)
        have hU_nonneg : 0 ≤ U := by
          dsimp [U]
          exact tsum_nonneg hu_nonneg
        have hV_nonneg : 0 ≤ V := by
          dsimp [V]
          exact tsum_nonneg hv_nonneg
        have hC_nonneg : 0 ≤ E K + M * U + V := by
          nlinarith [mul_nonneg hM_nonneg hU_nonneg]
        simpa using hC_nonneg
      · have hsum : (∑ n ∈ Finset.range N, w (K + n)) =
            ∑ j ∈ Finset.Icc K (K + N - 1), w j := by
          apply Finset.sum_bij (fun n _ => K + n)
          · intro n hn
            simp only [Finset.mem_range] at hn
            simp only [Finset.mem_Icc]
            omega
          · intro n hn n' hn' heq
            omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            refine ⟨j - K, ?_, ?_⟩
            · simp only [Finset.mem_range]
              omega
            · omega
          · intro n hn
            rfl
        rw [hsum]
        exact htail (K + N - 1) (by omega)

end AttouchChbaniRiahi2019
