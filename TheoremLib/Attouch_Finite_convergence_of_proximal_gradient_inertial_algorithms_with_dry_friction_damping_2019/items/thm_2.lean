import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.lem_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.thm_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_1
import Mathlib

open scoped InnerProductSpace

open ERealFunction

namespace Attouch2019

/-- Monotonicity of the real-valued convex subdifferential. -/
private theorem convex_subgradient_monotone_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) {u v p s : H}
    (hp : p ∈ subdifferential φ u)
    (hs : s ∈ subdifferential φ v) :
    0 ≤ inner ℝ (p - s) (u - v) := by
  change ∀ y, (⟪y - u, p⟫_ℝ : EReal) + (φ u : EReal) ≤ (φ y : EReal) at hp
  change ∀ y, (⟪y - v, s⟫_ℝ : EReal) + (φ v : EReal) ≤ (φ y : EReal) at hs
  norm_cast at hp hs
  have hpv := hp v
  have hsu := hs u
  rw [real_inner_comm] at hpv
  rw [real_inner_comm] at hsu
  simp only [inner_sub_right] at hpv hsu
  simp only [inner_sub_left, inner_sub_right]
  linarith

/-- The IPGDF update rewritten as a discrete subgradient recurrence. -/
private theorem ipgdf_discrete_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (prox : ℝ → H → H) (grad : H → H)
    (h γ : ℝ) (x : ℕ → H) (hφconv : ConvexOn ℝ Set.univ φ)
    (hh : 0 < h) (hγ : 0 < γ) {f : H → ℝ} (halgo : IsIPGDF φ f prox grad h γ x) :
    ∀ k : ℕ, 1 ≤ k → ∃ p : H,
      p ∈ subdifferential φ (h⁻¹ • (x (k + 1) - x k)) ∧
      h⁻¹ • ((h⁻¹ • (x (k + 1) - x k)) -
        (h⁻¹ • (x k - x (k - 1)))) + γ • (h⁻¹ • (x (k + 1) - x k)) +
        p + grad (x k) = 0 := by
  rcases halgo with ⟨hprox, _, hrec⟩
  have hden : 0 < 1 + h * γ := by nlinarith [mul_pos hh hγ]
  have hlam : 0 < h / (1 + h * γ) := div_pos hh hden
  intro k hk
  let lam : ℝ := h / (1 + h * γ)
  let q : H := (h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - lam • grad (x k)
  have hupdate := (hrec k hk).2
  have hprox_eq : prox lam q = h⁻¹ • (x (k + 1) - x k) := by
    rw [show x (k + 1) = x k + h • prox lam q by simpa [lam, q] using hupdate]
    simp [smul_smul, hh.ne']
  have hopt := hprox lam q hlam
  change IsProximalPoint φ lam q (prox lam q) at hopt
  rcases (proximal_optimality_iff φ hφconv hlam _ _).mp hopt with ⟨p, hp, heq⟩
  rw [hprox_eq] at heq hp
  refine ⟨p, hp, ?_⟩
  have heqzero : q - h⁻¹ • (x (k + 1) - x k) - lam • p = 0 := by
    rw [heq]
    abel
  have hformula :
      h⁻¹ • ((h⁻¹ • (x (k + 1) - x k)) - (h⁻¹ • (x k - x (k - 1)))) +
          γ • (h⁻¹ • (x (k + 1) - x k)) + p + grad (x k) =
        -((1 + h * γ) / h) • (q - h⁻¹ • (x (k + 1) - x k) - lam • p) := by
    apply (IsUnit.smul_left_cancel
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hh.ne'))).mp
    dsimp [q, lam]
    simp only [smul_sub, smul_add, smul_smul]
    field_simp [hh.ne']
    module
  rw [hformula, heqzero]
  simp

/-- Polarization in the form used by the tail energy estimate. -/
private theorem ipgdf_polarization_tail_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) :
    inner ℝ (u - v) u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
  have hnorm : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ v u + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v]
    ring
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hnorm]
  ring

/-- The estimate for the proximal input used in the finite-stopping argument. -/
private theorem ipgdf_input_bound_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (grad : H → H) (L h γ : ℝ) (x : ℕ → H) (xlim : H) (k : ℕ)
    (hh : 0 < h) (hγ : 0 < γ) (hL : HasLipschitzGradient grad L) :
    (h / (1 + h * γ))⁻¹ * ‖(h * (1 + h * γ))⁻¹ •
        (x k - x (k - 1)) - (h / (1 + h * γ)) • grad (x k)‖ ≤
      (h⁻¹) ^ 2 * ‖x k - x (k - 1)‖ + ‖grad xlim‖ + L * ‖x k - xlim‖ := by
  have hden : 0 < 1 + h * γ := by nlinarith [mul_pos hh hγ]
  have hlam : 0 < h / (1 + h * γ) := div_pos hh hden
  have hgrad : ‖grad (x k)‖ ≤ ‖grad xlim‖ + L * ‖x k - xlim‖ := by
    calc
      ‖grad (x k)‖ = ‖(grad (x k) - grad xlim) + grad xlim‖ := by abel
      _ ≤ ‖grad (x k) - grad xlim‖ + ‖grad xlim‖ := norm_add_le _ _
      _ ≤ L * ‖x k - xlim‖ + ‖grad xlim‖ :=
        add_le_add (hL (x k) xlim) le_rfl
      _ = ‖grad xlim‖ + L * ‖x k - xlim‖ := add_comm _ _
  have hscale : (h / (1 + h * γ))⁻¹ = (1 + h * γ) / h := by
    field_simp [hh.ne', hden.ne']
  have hcoef : ((1 + h * γ) / h) * (h * (1 + h * γ))⁻¹ = (h⁻¹) ^ 2 := by
    field_simp [hh.ne', hden.ne']
  have hgradcoef : ((1 + h * γ) / h) * (h / (1 + h * γ)) = 1 := by
    field_simp [hh.ne', hden.ne']
  rw [hscale]
  have houter : 0 ≤ (1 + h * γ) / h := le_of_lt (div_pos hden hh)
  calc
    ((1 + h * γ) / h) * ‖(h * (1 + h * γ))⁻¹ •
        (x k - x (k - 1)) - (h / (1 + h * γ)) • grad (x k)‖ ≤
        ((1 + h * γ) / h) *
          (‖(h * (1 + h * γ))⁻¹ • (x k - x (k - 1))‖ +
            ‖(h / (1 + h * γ)) • grad (x k)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) houter
    _ = (h⁻¹) ^ 2 * ‖x k - x (k - 1)‖ + ‖grad (x k)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_of_pos (inv_pos.mpr (mul_pos hh hden)), abs_of_pos hlam]
      rw [mul_add]
      rw [← mul_assoc, ← mul_assoc]
      rw [hcoef, hgradcoef]
      simp
    _ ≤ (h⁻¹) ^ 2 * ‖x k - x (k - 1)‖ + ‖grad xlim‖ +
        L * ‖x k - xlim‖ := by linarith

/-- Iteration of a nonnegative scalar one-step geometric bound on a tail. -/
private theorem ipgdf_geometric_tail_local {q : ℝ} {a : ℕ → ℝ} {K : ℕ}
    (hq : 0 ≤ q) (hstep : ∀ k, K ≤ k → a (k + 1) ≤ q * a k)
    (ha : ∀ k, 0 ≤ a k) :
    ∀ k, K ≤ k → a k ≤ q ^ (k - K) * a K := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk hbound =>
      calc
        a (k + 1) ≤ q * a k := hstep k hk
        _ ≤ q * (q ^ (k - K) * a K) :=
          mul_le_mul_of_nonneg_left hbound hq
        _ = q ^ (k + 1 - K) * a K := by
          rw [Nat.succ_sub hk, pow_succ]
          ring

/-- A summable increment tail controls the distance to its limit. -/
private theorem ipgdf_distance_le_tail_tsum_local {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (xlim : H) (k : ℕ)
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xlim))
    (hsum : Summable (fun i : ℕ => ‖x (k + i + 1) - x (k + i)‖)) :
    ‖x k - xlim‖ ≤ ∑' i : ℕ, ‖x (k + i + 1) - x (k + i)‖ := by
  have hhas : HasSum (fun i : ℕ => x (k + i + 1) - x (k + i)) (xlim - x k) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
    have hshift : Filter.Tendsto (fun n : ℕ => k + n) Filter.atTop Filter.atTop :=
      by simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat k
    have hxshift : Filter.Tendsto (fun n : ℕ => x (k + n)) Filter.atTop (nhds xlim) :=
      hlimit.comp hshift
    have htarget : Filter.Tendsto (fun n : ℕ => x (k + n) - x k)
        Filter.atTop (nhds (xlim - x k)) := hxshift.sub tendsto_const_nhds
    refine htarget.congr' (Filter.Eventually.of_forall ?_)
    intro n
    simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun i => x (k + i)) n).symm
  calc
    ‖x k - xlim‖ = ‖xlim - x k‖ := by rw [norm_sub_rev]
    _ = ‖tsum (fun i : ℕ => x (k + i + 1) - x (k + i))‖ := by rw [hhas.tsum_eq]
    _ ≤ ∑' i : ℕ, ‖x (k + i + 1) - x (k + i)‖ := norm_tsum_le_tsum_norm hsum

set_option maxHeartbeats 500000

/-- Theorem 2.2: an interior dry-friction force yields geometric and finite convergence. -/
theorem ipgdf_geometric_and_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (subd : H → Set H) (prox : ℝ → H → H) (grad : H → H)
    (L h γ r : ℝ) (x : ℕ → H) (xlim : H)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L)
    (hinf : ∃ m, ∀ z, m ≤ f z) (hh : 0 < h) (hγ : 0 < γ) (hLpos : 0 < L)
    (hφconv : ConvexOn ℝ Set.univ φ) (hφcont : Continuous φ) (hφ0 : φ 0 = 0)
    (hproper : ∃ z, φ z = φ z) (hDF : HasDryFriction φ subd r)
    (hstep : h ≤ 2 * γ / L) (halgo : IsIPGDF φ f prox grad h γ x)
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xlim))
    (hinterior : -grad xlim ∈ interior (subd 0)) (hball : Metric.ball 0 r ⊆ subd 0) :
    ∃ K, (∀ k ≥ K, ‖x (k + 1) - x k‖ ≤
      (1 / Real.sqrt (1 + 2 * h * γ)) ^ (k - K) * ‖x (K + 1) - x K‖) ∧
    (∀ k ≥ K, ‖x k - xlim‖ ≤
      ((1 / Real.sqrt (1 + 2 * h * γ)) ^ (k - K) /
        (1 - 1 / Real.sqrt (1 + 2 * h * γ))) * ‖x (K + 1) - x K‖) ∧
    (∃ k₀, ∀ k ≥ k₀,
      ‖x (k + 1) - x k‖ ≤ (1 / Real.sqrt (1 + 2 * h * γ)) ^ k * ‖x 1 - x 0‖ ∧
      ‖x k - xlim‖ ≤ ((1 / Real.sqrt (1 + 2 * h * γ)) ^ k /
        (1 - 1 / Real.sqrt (1 + 2 * h * γ))) * ‖x 1 - x 0‖) ∧
    (‖grad xlim‖ < r → (∃ N, ∀ k ≥ N, x k = x N) ∧
      ∀ k, K + 1 ≤ k →
        let q := 1 / Real.sqrt (1 + 2 * h * γ)
        q ^ (k - 1 - K) * ((h⁻¹) ^ 2 + L * (q / (1 - q))) *
          ‖x (K + 1) - x K‖ ≤ r - ‖grad xlim‖ →
        ∀ j ≥ k, x j = x k) := by
  obtain ⟨ylimit, hylimit, hsuccessive, hlength, hacceleration, hstationary⟩ :=
    ipgdf_converges f φ subd prox grad hgrad L h γ r hL hinf hh hγ hLpos
      hφconv hφcont hφ0 hproper hDF hstep x halgo
  have hlimit_eq : ylimit = xlim := tendsto_nhds_unique hylimit hlimit
  subst ylimit
  let vel : ℕ → H := fun k => h⁻¹ • (x k - x (k - 1))
  have hdiscrete : ∀ k : ℕ, 1 ≤ k → ∃ p : H,
      p ∈ subdifferential φ (vel (k + 1)) ∧
      h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + p + grad (x k) = 0 := by
    intro k hk
    simpa [vel] using
      (ipgdf_discrete_local φ prox grad h γ x hφconv hh hγ halgo k hk)
  have hsuccessive_zero : Filter.Tendsto
      (fun n => ‖x (n + 2) - x (n + 1)‖) Filter.atTop (nhds 0) :=
    hsuccessive.tendsto_atTop_zero
  have hinc_zero : Filter.Tendsto
      (fun n => x (n + 2) - x (n + 1)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hsuccessive_zero
  have hvel_zero : Filter.Tendsto (fun n => vel (n + 2)) Filter.atTop (nhds 0) := by
    simpa [vel] using hinc_zero.const_smul h⁻¹
  have hsubd : ∀ z, subd z = subdifferential φ z := by
    intro z
    rw [hDF.1]
  obtain ⟨ρ, hρ, hρball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hinterior)
  have hinterior_ball : Metric.ball (-grad xlim) ρ ⊆ subdifferential φ 0 := by
    simpa [hsubd 0] using hρball
  let ε : ℝ := ρ / 8
  have hε : 0 < ε := div_pos hρ (by norm_num)
  have hgrad_eventual : ∃ Kgrad, ∀ k ≥ Kgrad,
      ‖grad (x k) - grad xlim‖ < ε := by
    rcases Metric.tendsto_atTop.mp hlimit (ε / L) (div_pos hε hLpos) with
      ⟨Kgrad, hKgrad⟩
    refine ⟨Kgrad, fun k hk => ?_⟩
    have hx : ‖x k - xlim‖ < ε / L := by
      simpa [dist_eq_norm] using hKgrad k hk
    calc
      ‖grad (x k) - grad xlim‖ ≤ L * ‖x k - xlim‖ := hL _ _
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hx hLpos
      _ = ε := by field_simp [hLpos.ne']
  rcases hgrad_eventual with ⟨Kgrad, hgrad_tail⟩
  have hfourε : 4 * ε < ρ := by
    dsimp [ε]
    nlinarith [hρ]
  have hfriction_pair : ∀ k, Kgrad ≤ k → ∀ p : H,
      p ∈ subdifferential φ (vel (k + 1)) →
      ε * ‖vel (k + 1)‖ ≤ inner ℝ (p + grad (x k)) (vel (k + 1)) := by
    intro k hk p hp
    by_cases hv : vel (k + 1) = 0
    · simp [hv]
    let v : H := vel (k + 1)
    let u : H := (4 * ε) • (‖v‖⁻¹ • v)
    let s : H := -grad xlim + u
    have huv : ‖u‖ = 4 * ε := by
      dsimp [u]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : 0 < 4 * ε),
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (by simpa [v] using hv)))]
      field_simp [norm_ne_zero_iff.mpr (by simpa [v] using hv)]
      rw [div_self (norm_ne_zero_iff.mpr (by simpa [v] using hv))]
    have hs : s ∈ subdifferential φ 0 := by
      apply hinterior_ball
      simpa [s, dist_eq_norm] using (show ‖u‖ < ρ by rw [huv]; exact hfourε)
    have hmono := convex_subgradient_monotone_local φ hp hs
    have hmono' : inner ℝ p v ≥ inner ℝ s v := by
      change 0 ≤ inner ℝ (p - s) (v - 0) at hmono
      rw [sub_zero, inner_sub_left] at hmono
      linarith
    have huinner : inner ℝ u v = 4 * ε * ‖v‖ := by
      dsimp [u]
      rw [inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      field_simp [norm_ne_zero_iff.mpr (by simpa [v] using hv)]
    have hmono'' : -inner ℝ (grad xlim) v + 4 * ε * ‖v‖ ≤ inner ℝ p v := by
      rw [show inner ℝ s v = -inner ℝ (grad xlim) v + inner ℝ u v by
        simp [s, inner_add_left, inner_neg_left]] at hmono'
      rw [huinner] at hmono'
      exact hmono'
    have hcauchy : -‖grad (x k) - grad xlim‖ * ‖v‖ ≤
        inner ℝ (grad (x k) - grad xlim) v := by
      have h := real_inner_le_norm (-(grad (x k) - grad xlim)) v
      rw [inner_neg_left, norm_neg] at h
      linarith
    have htail := hgrad_tail k hk
    have hdiff : -ε * ‖v‖ ≤ inner ℝ (grad (x k) - grad xlim) v := by
      calc
        -ε * ‖v‖ ≤ -‖grad (x k) - grad xlim‖ * ‖v‖ := by
          nlinarith [norm_nonneg v]
        _ ≤ inner ℝ (grad (x k) - grad xlim) v := hcauchy
    change ε * ‖v‖ ≤ inner ℝ (p + grad (x k)) v
    rw [inner_add_left]
    have hdecomp : inner ℝ (grad (x k)) v =
        inner ℝ (grad xlim) v + inner ℝ (grad (x k) - grad xlim) v := by
      calc
        inner ℝ (grad (x k)) v =
            inner ℝ ((grad (x k) - grad xlim) + grad xlim) v := by congr 1 <;> abel
        _ = inner ℝ (grad xlim) v + inner ℝ (grad (x k) - grad xlim) v := by
          rw [inner_add_left]
          ac_rfl
    rw [hdecomp]
    nlinarith [norm_nonneg v]
  let K : ℕ := max Kgrad 1
  have henergy_tail : ∀ k, K ≤ k →
      ((1 / 2 : ℝ) * ‖vel (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖vel k‖ ^ 2 +
        (1 / 2 : ℝ) * ‖vel (k + 1) - vel k‖ ^ 2 +
        γ * h * ‖vel (k + 1)‖ ^ 2 + h * ε * ‖vel (k + 1)‖ ≤ 0) ∧
      h * ε * ‖vel (k + 1)‖ ≤ ‖vel k‖ * ‖vel (k + 1)‖ := by
    intro k hk
    rcases hdiscrete k (le_trans (le_max_right _ _) hk) with ⟨p, hp, hrec⟩
    have hpair := congrArg (fun z : H => inner ℝ z (h • vel (k + 1))) hrec
    have hinert : inner ℝ (h⁻¹ • (vel (k + 1) - vel k)) (h • vel (k + 1)) =
        inner ℝ (vel (k + 1) - vel k) (vel (k + 1)) := by
      rw [inner_smul_left, inner_smul_right]
      simp only [starRingEnd_apply, star_trivial]
      field_simp [hh.ne']
    have hdamp : inner ℝ (γ • vel (k + 1)) (h • vel (k + 1)) =
        γ * h * ‖vel (k + 1)‖ ^ 2 := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hforce : inner ℝ (p + grad (x k)) (h • vel (k + 1)) =
        h * inner ℝ (p + grad (x k)) (vel (k + 1)) := by
      rw [inner_smul_right]
    have hpair_nf : inner ℝ (vel (k + 1) - vel k) (vel (k + 1)) +
        γ * h * ‖vel (k + 1)‖ ^ 2 +
        h * inner ℝ (p + grad (x k)) (vel (k + 1)) = 0 := by
      have hpair_expanded :
          inner ℝ (h⁻¹ • (vel (k + 1) - vel k)) (h • vel (k + 1)) +
            inner ℝ (γ • vel (k + 1)) (h • vel (k + 1)) +
            inner ℝ p (h • vel (k + 1)) +
            inner ℝ (grad (x k)) (h • vel (k + 1)) = 0 := by
        simpa only [inner_add_left, inner_zero_left, add_zero] using hpair
      have hpforce : inner ℝ p (h • vel (k + 1)) =
          h * inner ℝ p (vel (k + 1)) := by rw [inner_smul_right]
      have hgforce : inner ℝ (grad (x k)) (h • vel (k + 1)) =
          h * inner ℝ (grad (x k)) (vel (k + 1)) := by rw [inner_smul_right]
      rw [hinert, hdamp, hpforce, hgforce] at hpair_expanded
      rw [inner_add_left, mul_add]
      linarith
    have hfric : h * ε * ‖vel (k + 1)‖ ≤
        h * inner ℝ (p + grad (x k)) (vel (k + 1)) :=
      by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left
          (hfriction_pair k (le_trans (le_max_left _ _) hk) p hp) hh.le
    constructor
    · rw [ipgdf_polarization_tail_local] at hpair_nf
      linarith
    · rw [inner_sub_left, real_inner_self_eq_norm_sq] at hpair_nf
      have hcross := real_inner_le_norm (vel k) (vel (k + 1))
      have hnonneg : 0 ≤ γ * h * ‖vel (k + 1)‖ ^ 2 := by positivity
      linarith only [hpair_nf, hfric, hcross, hnonneg, sq_nonneg ‖vel (k + 1)‖]
  have hsq : ∀ k, K ≤ k →
      (1 + 2 * h * γ) * ‖vel (k + 1)‖ ^ 2 ≤ ‖vel k‖ ^ 2 := by
    intro k hk
    have he := (henergy_tail k hk).1
    have hacc : 0 ≤ (1 / 2 : ℝ) * ‖vel (k + 1) - vel k‖ ^ 2 := by positivity
    have hdamp : 0 ≤ γ * h * ‖vel (k + 1)‖ ^ 2 := by positivity
    have hfric : 0 ≤ h * ε * ‖vel (k + 1)‖ := by positivity
    nlinarith
  let q : ℝ := 1 / Real.sqrt (1 + 2 * h * γ)
  have hApos : 0 < 1 + 2 * h * γ := by
    nlinarith [mul_pos hh hγ]
  have hsqrtA : 0 < Real.sqrt (1 + 2 * h * γ) := Real.sqrt_pos.mpr hApos
  have hqpos : 0 < q := by
    dsimp [q]
    exact one_div_pos.mpr hsqrtA
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [div_lt_one₀ hsqrtA]
    have hsquare : Real.sqrt (1 + 2 * h * γ) ^ 2 = 1 + 2 * h * γ :=
      Real.sq_sqrt hApos.le
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + 2 * h * γ) := Real.sqrt_nonneg _
    nlinarith [mul_pos hh hγ]
  have hq_denom : 0 < 1 - q := sub_pos.mpr hq_lt_one
  have hq_sq : q ^ 2 = (1 + 2 * h * γ)⁻¹ := by
    dsimp [q]
    rw [pow_two, div_eq_mul_inv]
    field_simp [hsqrtA.ne']
    rw [Real.sq_sqrt hApos.le]
  have hvel_step : ∀ k, K ≤ k → ‖vel (k + 1)‖ ≤ q * ‖vel k‖ := by
    intro k hk
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hqpos.le (norm_nonneg _))).mp
    rw [mul_pow, hq_sq]
    apply (le_inv_mul_iff₀ hApos).mpr
    simpa [mul_assoc, mul_left_comm, mul_comm] using hsq k hk
  have hinc_step : ∀ k, K ≤ k →
      ‖x (k + 1) - x k‖ ≤ q * ‖x k - x (k - 1)‖ := by
    intro k hk
    have hv := hvel_step k hk
    have hscale_next : h • vel (k + 1) = x (k + 1) - x k := by
      dsimp [vel]
      simp [smul_smul, hh.ne']
    have hscale : h • vel k = x k - x (k - 1) := by
      dsimp [vel]
      simp [smul_smul, hh.ne']
    have hmul := mul_le_mul_of_nonneg_left hv hh.le
    have hnormscale (z : H) : ‖h • z‖ = h * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    calc
      ‖x (k + 1) - x k‖ = ‖h • vel (k + 1)‖ := by rw [hscale_next]
      _ = h * ‖vel (k + 1)‖ := hnormscale _
      _ ≤ h * (q * ‖vel k‖) := hmul
      _ = q * (h * ‖vel k‖) := by ring
      _ = q * ‖h • vel k‖ := by rw [hnormscale]
      _ = q * ‖x k - x (k - 1)‖ := by rw [hscale]
  have hinc_geo : ∀ k, K ≤ k →
      ‖x (k + 1) - x k‖ ≤ q ^ (k - K) * ‖x (K + 1) - x K‖ :=
    ipgdf_geometric_tail_local hqpos.le
      (fun k hk => by simpa [Nat.add_assoc] using hinc_step (k + 1) (by omega))
      (fun _ => norm_nonneg _)
  have hpos_geo : ∀ k ≥ K,
      ‖x k - xlim‖ ≤ (q ^ (k - K) / (1 - q)) * ‖x (K + 1) - x K‖ := by
    intro k hk
    let C : ℝ := q ^ (k - K) * ‖x (K + 1) - x K‖
    have hCnonneg : 0 ≤ C := mul_nonneg (pow_nonneg hqpos.le _) (norm_nonneg _)
    have hterm : ∀ i : ℕ, ‖x (k + i + 1) - x (k + i)‖ ≤ C * q ^ i := by
      intro i
      calc
        ‖x (k + i + 1) - x (k + i)‖ ≤
            q ^ (k + i - K) * ‖x (K + 1) - x K‖ := by
              simpa [Nat.add_assoc] using hinc_geo (k + i) (by omega)
        _ = C * q ^ i := by
              dsimp [C]
              have hindex : k + i - K = (k - K) + i := by omega
              rw [hindex, pow_add]
              ring
    have hscalar : Summable (fun i : ℕ => ‖x (k + i + 1) - x (k + i)‖) := by
      have hbig : (fun i : ℕ => ‖x (k + i + 1) - x (k + i)‖) =O[Filter.atTop]
          (fun i : ℕ => q ^ i) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨C, Filter.Eventually.of_forall ?_⟩
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_pow,
          Real.norm_eq_abs, abs_of_nonneg hqpos.le]
        exact hterm i
      exact summable_of_isBigO_nat (summable_geometric_of_lt_one hqpos.le hq_lt_one) hbig
    have hdist := ipgdf_distance_le_tail_tsum_local x xlim k hlimit hscalar
    have hmajor : Summable (fun i : ℕ => C * q ^ i) :=
      (summable_geometric_of_lt_one hqpos.le hq_lt_one).mul_left C
    have hsumle : (∑' i : ℕ, ‖x (k + i + 1) - x (k + i)‖) ≤
        ∑' i : ℕ, C * q ^ i :=
      Summable.tsum_le_tsum hterm hscalar hmajor
    calc
      ‖x k - xlim‖ ≤ ∑' i : ℕ, ‖x (k + i + 1) - x (k + i)‖ := hdist
      _ ≤ ∑' i : ℕ, C * q ^ i := hsumle
      _ = C * (1 - q)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hqpos.le hq_lt_one]
      _ = (q ^ (k - K) / (1 - q)) * ‖x (K + 1) - x K‖ := by
        dsimp [C]
        rw [div_eq_mul_inv]
        ring
  have hstationary_tail : ∃ N, ∀ k ≥ N, x k = xlim := by
    have hvel_norm_zero : Filter.Tendsto (fun n => ‖vel (n + 2)‖) Filter.atTop
        (nhds 0) := by simpa using hvel_zero.norm
    have hsmall := hvel_norm_zero.eventually
      (eventually_lt_nhds (show (0 : ℝ) < h * ε by positivity))
    rcases Filter.eventually_atTop.1 hsmall with ⟨N, hN⟩
    let M := max K (N + 2)
    have hnext (k : ℕ) (hk : M ≤ k) : x (k + 1) = x k := by
      have hk' : N + 2 ≤ k := le_trans (le_max_right _ _) hk
      have hindex : k - 2 + 2 = k := by omega
      have hv : ‖vel k‖ < h * ε := by
        simpa [hindex] using hN (k - 2) (by omega)
      have hz : ‖vel (k + 1)‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖vel (k + 1)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (not_lt_of_ge (henergy_tail k (le_trans (le_max_left _ _) hk)).2)
          (mul_lt_mul_of_pos_right hv hpos)
      have hzero := congrArg (h • ·) (norm_eq_zero.mp hz)
      exact sub_eq_zero.mp (by simpa [vel, smul_smul, hh.ne'] using hzero)
    have hconst : ∀ k ≥ M, x k = x M := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => exact (hnext k hk).trans ih
    have heq : x M = xlim := tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨M, fun k hk => (hconst k hk).symm⟩))
      hlimit
    exact ⟨M, fun k hk => (hconst k hk).trans heq⟩
  refine ⟨K, hinc_geo, hpos_geo, ?_, ?_⟩
  · rcases hstationary_tail with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [hN k hk, hN (k + 1) (by omega), sub_self, norm_zero]
    change 0 ≤ q ^ k * ‖x 1 - x 0‖ ∧ 0 ≤ (q ^ k / (1 - q)) * ‖x 1 - x 0‖
    exact ⟨by positivity, by positivity⟩
  · intro hgradlim
    constructor
    · rcases hstationary_tail with ⟨N, hN⟩
      exact ⟨N, fun k hk => (hN k hk).trans (hN N le_rfl).symm⟩
    let lam : ℝ := h / (1 + h * γ)
    let ξ : ℕ → H := fun k =>
      (h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - lam • grad (x k)
    have hden : 0 < 1 + h * γ := by nlinarith [mul_pos hh hγ]
    have hlam : 0 < lam := by dsimp [lam]; exact div_pos hh hden
    rcases halgo with ⟨hprox, _, hrec⟩
    have hnext (k : ℕ) (hk1 : 1 ≤ k)
        (hsmall : (h⁻¹) ^ 2 * ‖x k - x (k - 1)‖ + ‖grad xlim‖ +
          L * ‖x k - xlim‖ ≤ r) : x (k + 1) = x k := by
      have hinput : lam⁻¹ * ‖ξ k‖ ≤ r := by
        have hb := ipgdf_input_bound_local grad L h γ x xlim k hh hγ hL
        change lam⁻¹ * ‖ξ k‖ ≤ _
        simpa [lam, ξ] using le_trans hb hsmall
      have hnorm : ‖ξ k‖ ≤ lam * r := by
        calc
          ‖ξ k‖ = lam * (lam⁻¹ * ‖ξ k‖) := by field_simp [hlam.ne']
          _ ≤ lam * r := mul_le_mul_of_nonneg_left hinput hlam.le
      have hzero : IsProximalPoint φ lam (ξ k) 0 :=
        proximal_eq_zero_of_norm_le φ subd hsubd hφconv hφcont hDF hlam (ξ k) hnorm
      have hpmap : IsProximalPoint φ lam (ξ k) (prox lam (ξ k)) := hprox lam (ξ k) hlam
      rcases (proximal_optimality_iff φ hφconv hlam _ _).mp hpmap with ⟨p, hp, hp_eq⟩
      rcases (proximal_optimality_iff φ hφconv hlam _ _).mp hzero with ⟨p0, hp0, hp0_eq⟩
      have hp_formula : p = lam⁻¹ • (ξ k - prox lam (ξ k)) := by
        calc
          p = lam⁻¹ • (lam • p) := by
            rw [smul_smul, inv_mul_cancel₀ hlam.ne']
            simp
          _ = lam⁻¹ • (ξ k - prox lam (ξ k)) := by
            have hsub : ξ k - prox lam (ξ k) = lam • p := by
              nth_rewrite 1 [hp_eq]
              abel
            rw [hsub]
      have hp0_formula : p0 = lam⁻¹ • ξ k := by
        calc
          p0 = lam⁻¹ • (lam • p0) := by
            rw [smul_smul, inv_mul_cancel₀ hlam.ne']
            simp
          _ = lam⁻¹ • ξ k := by rw [hp0_eq]; simp
      have hmono := convex_subgradient_monotone_local φ hp hp0
      have hmono' : 0 ≤ -lam⁻¹ * ‖prox lam (ξ k)‖ ^ 2 := by
        rw [hp_formula, hp0_formula, sub_zero, inner_sub_left,
          inner_smul_left, inner_smul_left] at hmono
        rw [inner_sub_left, real_inner_self_eq_norm_sq] at hmono
        ring_nf at hmono
        simp only [starRingEnd_apply, star_trivial] at hmono
        nlinarith
      have hprox_eq : prox lam (ξ k) = 0 := by
        apply norm_eq_zero.mp
        have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
        have hsquare : ‖prox lam (ξ k)‖ ^ 2 ≤ 0 := by nlinarith
        exact (sq_eq_zero_iff).mp (le_antisymm hsquare (sq_nonneg _))
      have hupdate := (hrec k hk1).2
      have harg : (h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) -
          (h / (1 + h * γ)) • grad (x k) = ξ k := by rfl
      rw [show h / (1 + h * γ) = lam by rfl, harg, hprox_eq] at hupdate
      simpa using hupdate
    intro k hk
    change q ^ (k - 1 - K) * ((h⁻¹) ^ 2 + L * (q / (1 - q))) *
      ‖x (K + 1) - x K‖ ≤ r - ‖grad xlim‖ → _
    intro hthreshold j hj
    have hcoef : 0 ≤ ((h⁻¹) ^ 2 + L * (q / (1 - q))) *
        ‖x (K + 1) - x K‖ := by positivity
    have htail (i : ℕ) (hi : k ≤ i) : x (i + 1) = x i := by
      apply hnext i (by omega)
      have hprev := hinc_geo (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hprev
      have hdist := hpos_geo i (by omega)
      rw [show i - K = (i - 1 - K) + 1 by omega, pow_succ] at hdist
      have hpowers : q ^ (i - 1 - K) ≤ q ^ (k - 1 - K) :=
        pow_le_pow_of_le_one hqpos.le hq_lt_one.le (by omega)
      calc
        _ ≤ (h⁻¹) ^ 2 * (q ^ (i - 1 - K) * ‖x (K + 1) - x K‖) +
            ‖grad xlim‖ + L * ((q ^ (i - 1 - K) * q / (1 - q)) *
              ‖x (K + 1) - x K‖) :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hprev (sq_nonneg _)) le_rfl)
            (mul_le_mul_of_nonneg_left hdist hLpos.le)
        _ = q ^ (i - 1 - K) * (((h⁻¹) ^ 2 + L * (q / (1 - q))) *
            ‖x (K + 1) - x K‖) + ‖grad xlim‖ := by ring
        _ ≤ q ^ (k - 1 - K) * (((h⁻¹) ^ 2 + L * (q / (1 - q))) *
            ‖x (K + 1) - x K‖) + ‖grad xlim‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hpowers hcoef) le_rfl
        _ ≤ r := by simpa [mul_assoc] using (le_sub_iff_add_le.mp hthreshold)
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (htail i hi).trans ih

end Attouch2019
