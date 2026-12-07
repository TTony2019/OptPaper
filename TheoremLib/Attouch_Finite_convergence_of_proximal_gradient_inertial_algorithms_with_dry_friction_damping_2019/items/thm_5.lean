import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.lem_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_3
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_3
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_4
import Mathlib

open scoped InnerProductSpace

open ERealFunction
namespace Attouch2019

/-- The perturbed update rewritten as the discrete subgradient recurrence. -/
private theorem perturbed_ipgdf_discrete_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ f : H → ℝ) (prox : ℝ → H → H) (grad : H → H)
    (e : ℕ → H) (h γ : ℝ) (x : ℕ → H) (hφconv : ConvexOn ℝ Set.univ φ)
    (hh : 0 < h) (halgo : IsIPGDFPerturbed φ f prox grad e h γ x) :
    ∀ k : ℕ, 1 ≤ k → ∃ p : H,
      p ∈ subdifferential φ (h⁻¹ • (x (k + 1) - x k)) ∧
      h⁻¹ • ((h⁻¹ • (x (k + 1) - x k)) -
        (h⁻¹ • (x k - x (k - 1)))) + γ • (h⁻¹ • (x (k + 1) - x k)) +
        p + grad (x k) - e k = 0 := by
  rcases halgo with ⟨hprox, hlam, hrec⟩
  have hden : 1 + h * γ ≠ 0 := by
    intro hz
    simp [hz] at hlam
  intro k hk
  let lam : ℝ := h / (1 + h * γ)
  let q : H := (h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - lam • grad (x k) + lam • e k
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
          γ • (h⁻¹ • (x (k + 1) - x k)) + p + grad (x k) - e k =
        -((1 + h * γ) / h) • (q - h⁻¹ • (x (k + 1) - x k) - lam • p) := by
    apply (IsUnit.smul_left_cancel
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hh.ne'))).mp
    dsimp [q, lam]
    simp only [smul_sub, smul_add, smul_smul]
    field_simp [hh.ne', hden]
    module
  rw [hformula, heqzero]
  simp

/-- A sequence with summable successive distances converges in a complete normed group. -/
private theorem tendsto_of_summable_successive_norm_local
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] (u : ℕ → H)
    (hu : Summable (fun n => ‖u (n + 1) - u n‖)) :
    ∃ xlim, Filter.Tendsto u Filter.atTop (nhds xlim) := by
  let d : ℕ → H := fun n => u (n + 1) - u n
  have hd : Summable d := by
    apply Summable.of_norm
    simpa [d] using hu
  refine ⟨u 0 + ∑' n, d n, ?_⟩
  have hsum (n : ℕ) : u n = u 0 + ∑ i ∈ Finset.range n, d i := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          u (n + 1) = (u (n + 1) - u n) + u n := (sub_add_cancel _ _).symm
          _ = u n + (u (n + 1) - u n) := add_comm _ _
          _ = u 0 + (∑ i ∈ Finset.range n, d i) + d n := by
            rw [← ih]
          _ = u 0 + ∑ i ∈ Finset.range (n + 1), d i := by
            rw [Finset.sum_range_succ, add_assoc]
  have hpartial : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, d i)
      Filter.atTop (nhds (∑' n, d n)) := hd.hasSum.tendsto_sum_nat
  have ht : Filter.Tendsto (fun n => u 0 + ∑ i ∈ Finset.range n, d i)
      Filter.atTop (nhds (u 0 + ∑' n, d n)) := tendsto_const_nhds.add hpartial
  apply Filter.Tendsto.congr (f₁ := fun n => u 0 + ∑ i ∈ Finset.range n, d i)
    (f₂ := u) (fun n => (hsum n).symm) ht

set_option maxHeartbeats 1500000

/-- Theorem 3.1: vanishing perturbations preserve convergence and eventual stopping. -/
theorem perturbed_ipgdf_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (subd : H → Set H) (prox : ℝ → H → H) (grad : H → H) (L h γ r : ℝ) (x e : ℕ → H)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L) (hinf : ∃ m, ∀ z, m ≤ f z)
    (hh : 0 < h) (hγ : 0 < γ) (hLpos : 0 < L) (hφconv : ConvexOn ℝ Set.univ φ)
    (hφcont : Continuous φ) (hφ0 : φ 0 = 0) (hproper : ∃ z, φ z = φ z)
    (hlsc : LowerSemicontinuous φ) (hDF : HasDryFriction φ subd r) (hstep : h ≤ 2 * γ / L)
    (he : Filter.Tendsto e Filter.atTop (nhds 0)) (halgo : IsIPGDFPerturbed φ f prox grad e h γ x) :
    ∃ xlim, Summable (fun k => ‖x (k + 1) - x k‖) ∧
      Filter.Tendsto x Filter.atTop (nhds xlim) ∧
      (∃ p ∈ subd 0, p + grad xlim = 0) ∧
      (-grad xlim ∈ interior (subd 0) → ∃ K, ∀ k ≥ K,
        ‖x k - xlim‖ ≤ ((1 / Real.sqrt (1 + 2 * h * γ)) ^ k /
          (1 - 1 / Real.sqrt (1 + 2 * h * γ))) * ‖x 1 - x 0‖) ∧
      (‖grad xlim‖ < r →
        ∃ N, ∀ k ≥ N, x k = x N) := by
  have hsubd := hDF.subd_eq
  have hr := hDF.radius_pos
  have hball := hDF.ball_subset
  have hden : 0 < 1 + h * γ := by nlinarith [mul_pos hh hγ]
  have hlam : 0 < h / (1 + h * γ) := div_pos hh hden
  have hcoef : 0 ≤ γ / h - L / 2 := by
    rw [sub_nonneg]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hh).2
    have hstep' : h * L ≤ 2 * γ := (le_div_iff₀ hLpos).mp hstep
    nlinarith
  let vel : ℕ → H := fun k => h⁻¹ • (x k - x (k - 1))
  have hdiscrete : ∀ k : ℕ, 1 ≤ k → ∃ p : H,
      p ∈ subdifferential φ (vel (k + 1)) ∧
      h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + p + grad (x k) - e k = 0 := by
    intro k hk
    simpa [vel] using
      perturbed_ipgdf_discrete_local φ f prox grad e h γ x hφconv hh
        ⟨halgo.1, halgo.2⟩ k hk
  have hvel_step (k : ℕ) : h • vel (k + 1) = x (k + 1) - x k := by
    simp [vel, smul_smul, hh.ne']
  have hfriction (w : H) : (r / 2) * ‖w‖ ≤ φ w := by
    by_cases hw : w = 0
    · simp [hw, hφ0]
    let p : H := (r / 2) • (‖w‖⁻¹ • w)
    have hp_norm : ‖p‖ = r / 2 := by
      dsimp [p]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2),
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw))]
      field_simp [norm_ne_zero_iff.mpr hw]
    have hp : p ∈ subdifferential φ 0 := by
      apply hball
      simp only [Metric.mem_ball, dist_zero_right, hp_norm]
      linarith
    have hpw := hp w
    change (inner ℝ (w - 0) p : EReal) + (φ 0 : EReal) ≤ (φ w : EReal) at hpw
    rw [sub_zero, hφ0, real_inner_comm p w, ← EReal.coe_add, EReal.coe_le_coe_iff,
      add_zero] at hpw
    have hpair : inner ℝ p w = (r / 2) * ‖w‖ := by
      dsimp [p]
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hw]
    rwa [hpair] at hpw
  rcases hinf with ⟨m, hm⟩
  let E : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖vel k‖ ^ 2 + f (x k) - m
  have hE (k : ℕ) : 0 ≤ E k := by
    dsimp [E]
    linarith [sq_nonneg ‖vel k‖, hm (x k)]
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp he) (r / 4) (by positivity)
  let N := max 1 N₀
  have hdrop (k : ℕ) (hk : N ≤ k) :
      E (k + 1) - E k + (r / 4) * ‖x (k + 1) - x k‖ ≤ 0 := by
    obtain ⟨p, hp, heq⟩ := hdiscrete k ((le_max_left _ _).trans hk)
    let w := vel (k + 1)
    change h⁻¹ • (w - vel k) + γ • w + p + grad (x k) - e k = 0 at heq
    have heq' := congrArg (fun y : H => inner ℝ y w) heq
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_zero_left, real_inner_self_eq_norm_sq] at heq'
    have hpolar : inner ℝ (vel (k + 1) - vel k) w =
        (1 / 2 : ℝ) * (‖w‖ ^ 2 - ‖vel k‖ ^ 2 + ‖w - vel k‖ ^ 2) := by
      change inner ℝ (w - vel k) w = _
      rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
        real_inner_comm w (vel k)]
      ring
    have heq'' : inner ℝ (vel (k + 1) - vel k) w +
        γ * h * ‖w‖ ^ 2 + h * inner ℝ p w +
        inner ℝ (grad (x k)) (x (k + 1) - x k) - h * inner ℝ (e k) w = 0 := by
      have hg : inner ℝ (grad (x k)) (x (k + 1) - x k) =
          h * inner ℝ (grad (x k)) w := by
        rw [← hvel_step k, real_inner_smul_right]
      rw [hg, inner_sub_left, real_inner_self_eq_norm_sq]
      have heqH := congrArg (fun q : ℝ => h * q) heq'
      field_simp [hh.ne'] at heqH
      linarith
    have hinorm : ‖x (k + 1) - x k‖ = h * ‖w‖ := by
      rw [← hvel_step k, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hdissip : (r / 2) * ‖w‖ ≤ inner ℝ p w :=
      (hfriction w).trans (inner_subgradient_ge_value φ hφ0 hp)
    have hErr : inner ℝ (e k) w ≤ (r / 4) * ‖w‖ := by
      apply (real_inner_le_norm _ _).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (by simpa [dist_eq_norm] using hN₀ k ((le_max_right _ _).trans hk) :
        ‖e k‖ < r / 4).le
    have hDesc := descent_inequality f grad L hgrad hL (x k) (x (k + 1))
    have hcoef' : 0 ≤ γ * h - (L / 2) * h ^ 2 := by
      have hi := (le_div_iff₀ hLpos).mp hstep
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) hh.le]
    rw [hpolar] at heq''
    dsimp [E]
    rw [hinorm] at hDesc ⊢
    change 1 / 2 * ‖w‖ ^ 2 + f (x (k + 1)) - m -
      (1 / 2 * ‖vel k‖ ^ 2 + f (x k) - m) + r / 4 * (h * ‖w‖) ≤ 0
    nlinarith [mul_le_mul_of_nonneg_left hdissip hh.le, mul_le_mul_of_nonneg_left hErr hh.le,
      mul_nonneg hcoef' (sq_nonneg ‖w‖), sq_nonneg ‖w - vel k‖]
  have hprefix (K : ℕ) :
      (r / 4) * (∑ i ∈ Finset.range K, ‖x (N + i + 1) - x (N + i)‖) ≤ E N - E (N + K) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hd := hdrop (N + K) (Nat.le_add_right _ _)
      change _ ≤ E N - E (N + K + 1)
      linarith
  have hsum : Summable (fun k => ‖x (k + 1) - x k‖) := by
    apply (summable_nat_add_iff N).mp
    apply summable_of_sum_range_le (fun _ => norm_nonneg _) (c := E N / (r / 4))
    intro K
    apply (le_div_iff₀ (by positivity : 0 < r / 4)).2
    simpa only [Nat.add_comm N, mul_comm (r / 4)] using
      (hprefix K).trans (sub_le_self _ (hE (N + K)))
  obtain ⟨xlim, hxlim⟩ := tendsto_of_summable_successive_norm_local x hsum
  have hgrad_cont : Continuous grad := by
    have hLip : LipschitzWith ⟨L, hLpos.le⟩ grad := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simpa only [dist_eq_norm] using hL a b
    exact hLip.continuous
  have hforce : Filter.Tendsto (fun k => -grad (x (k + 1)) + e (k + 1))
      Filter.atTop (nhds (-grad xlim)) := by
    have hx : Filter.Tendsto (fun k => x (k + 1)) Filter.atTop (nhds xlim) :=
      hxlim.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using ((hgrad_cont.continuousAt.tendsto.comp hx).neg.add
      (he.comp (Filter.tendsto_add_atTop_nat 1)))
  have hv1 : Filter.Tendsto (fun k => vel (k + 1)) Filter.atTop (nhds 0) := by
    have hi := tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_atTop_zero
    simpa [vel] using hi.const_smul h⁻¹
  have hv2 : Filter.Tendsto (fun k => vel (k + 2)) Filter.atTop (nhds 0) := by
    simpa [Nat.add_assoc] using hv1.comp (Filter.tendsto_add_atTop_nat 1)
  choose p hp hpeq using fun k => hdiscrete (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hp_limit : Filter.Tendsto p Filter.atTop (nhds (-grad xlim)) := by
    have hpEq (k : ℕ) : p k = (-grad (x (k + 1)) + e (k + 1)) -
        (h⁻¹ • (vel (k + 2) - vel (k + 1)) + γ • vel (k + 2)) := by
      have hd := hpeq k
      change h⁻¹ • (vel (k + 2) - vel (k + 1)) + γ • vel (k + 2) +
        p k + grad (x (k + 1)) - e (k + 1) = 0 at hd
      apply sub_eq_zero.mp
      convert hd using 1
      abel
    have hu := (((hv2.sub hv1).const_smul h⁻¹).add (hv2.const_smul γ))
    have hlim := hforce.sub hu
    simpa only [sub_self, zero_smul, smul_zero, add_zero, sub_zero, ← hpEq] using hlim
  have hstationary : -grad xlim ∈ subd 0 := by
    rw [hsubd]
    have hclosed := convexSubdifferential_closed_graph φ hproper hlsc hφconv
    exact hclosed.mem_of_tendsto (hv2.prodMk_nhds hp_limit)
      (Filter.Eventually.of_forall hp)
  have hstop (hi : -grad xlim ∈ interior (subd 0)) :
      ∃ K, ∀ k ≥ K, x k = x K := by
    let lam := h / (1 + h * γ)
    have hlam_ne : lam ≠ 0 := hlam.ne'
    let q : ℕ → H := fun k => (h * (1 + h * γ))⁻¹ •
      (x (k + 1) - x k) - lam • grad (x (k + 1)) + lam • e (k + 1)
    have hstep_lim := tendsto_zero_iff_norm_tendsto_zero.mpr hsum.tendsto_atTop_zero
    have hinput_lim : Filter.Tendsto (fun k => lam⁻¹ • q k) Filter.atTop (nhds (-grad xlim)) := by
      have hiL := ((hstep_lim.const_smul (h * (1 + h * γ))⁻¹).add
        (hforce.const_smul lam)).const_smul lam⁻¹
      have hq (k : ℕ) : q k = (h * (1 + h * γ))⁻¹ • (x (k + 1) - x k) +
          lam • (-grad (x (k + 1)) + e (k + 1)) := by
        simp only [q, smul_add, smul_neg]
        abel
      simpa only [← hq, smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul] using hiL
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      (hinput_lim.eventually (mem_interior_iff_mem_nhds.mp hi))
    have hconst (k : ℕ) (hk : K ≤ k) : x (k + 2) = x (k + 1) := by
      have hprox_zero : IsProximalPoint φ lam (q k) 0 := by
        apply (proximal_optimality_iff φ hφconv hlam _ _).mpr
        refine ⟨lam⁻¹ • q k, ?_, ?_⟩
        · rw [← hsubd]
          exact hK k hk
        · change q k = 0 + lam • (lam⁻¹ • q k)
          simp [smul_smul, hlam_ne]
      have hp := halgo.1 lam (q k) hlam
      have huniq : prox lam (q k) = 0 := by
        by_contra hn
        have hmin := hp 0
        have hz := hprox_zero (prox lam (q k))
        have hmid := hp ((1 / 2 : ℝ) • prox lam (q k))
        have hconv := hφconv.2 (Set.mem_univ (prox lam (q k))) (Set.mem_univ (0 : H))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
        simp only [smul_zero, add_zero, smul_eq_mul] at hconv
        have hnorm : ‖q k - (1 / 2 : ℝ) • prox lam (q k)‖ ^ 2 =
            (‖q k - prox lam (q k)‖ ^ 2 + ‖q k‖ ^ 2) / 2 -
              ‖prox lam (q k)‖ ^ 2 / 4 := by
          rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_right,
            Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          ring
        simp only [sub_zero] at hmin hz
        rw [hnorm] at hmid
        have hpos := norm_pos_iff.mpr hn
        nlinarith [mul_le_mul_of_nonneg_left hconv hlam.le, sq_pos_of_pos hpos]
      have hr := (halgo.2.2 (k + 1) (by omega)).2
      have hx : x (k + 2) = x (k + 1) + h • prox lam (q k) := by
        simpa [q, lam, Nat.add_assoc] using hr
      simpa [huniq] using hx
    refine ⟨K + 1, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih]
      have hk' : K ≤ k - 1 := by omega
      convert hconst (k - 1) hk' using 2 <;> omega
  refine ⟨xlim, hsum, hxlim, ⟨-grad xlim, hstationary, neg_add_cancel _⟩, ?_, ?_⟩
  · intro hi
    obtain ⟨K, hK⟩ := hstop hi
    have hKlim : x K = xlim := by
      have hconst : Filter.Tendsto x Filter.atTop (nhds (x K)) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨K, fun k hk => (hK k hk).symm⟩)
      exact tendsto_nhds_unique hconst hxlim
    refine ⟨K, fun k hk => ?_⟩
    have hsqrt : 1 < Real.sqrt (1 + 2 * h * γ) := by
      have hradicand : (1 : ℝ) < 1 + 2 * h * γ := by nlinarith [mul_pos hh hγ]
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) hradicand
    have hq : 1 / Real.sqrt (1 + 2 * h * γ) < 1 := by
      apply (div_lt_iff₀ (lt_trans zero_lt_one hsqrt)).2
      simpa only [one_mul] using hsqrt
    rw [hK k hk, hKlim, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) (sub_nonneg.mpr hq.le))
      (norm_nonneg _)
  · intro hb
    apply hstop
    apply mem_interior_iff_mem_nhds.mpr
    rw [hsubd]
    apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) hball
    simpa [Metric.mem_ball, dist_zero_right] using hb
end Attouch2019
